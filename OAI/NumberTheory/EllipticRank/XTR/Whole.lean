-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import Mathlib.Data.Int.Interval
public import OAI.NumberTheory.RankCircuits.Flags.Cone

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits
open NSA Growth
set_option synthInstance.maxSize 4096

namespace NSA

theorem hceil_le {t : ℝˢ} {z : ℤˢ} : hceil t ≤ z ↔ t ≤ z := by
  (suffices q0 : ∀ {t : ℝ} {z : ℤ}, ⌈t⌉ ≤ z ↔ t ≤ Int.cast z from (by
      set_option backward.isDefEq.respectTransparency false in
      have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ t _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hceil._proof_1 t) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hceil t) _ (fun i => ⌈q2 i⌉) (@Transfer.Prog.models_empty q1) q7 :); have q18 := (fun
        (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 z q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ z _ q4 q8 q5 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9 :);
        have q11 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ z _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast z) _ q11 :);
        have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast z) _ (fun i => Int.cast (q4 i)) q6 q12 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q13 :); have q16 := (fun
        (q15 : ShelfModel.Sample) => @q0 (q2 q15) (q4 q15) :); have q17 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q10 q14) q16 :); (Transfer.doneBase q1 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℤ) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q20 :)
      exact Transfer.doneClose _ _ q22); clear t z; intro t z); exact Int.ceil_le
theorem le_hceil (t : ℝˢ) : t ≤ hceil t := hceil_le.mp le_rfl
@[simp] theorem hceil_coe (z : ℤˢ) : hceil z = z := by (suffices q0 : ∀ (z : ℤ), Int.ceil (α := ℝ) (Int.cast z) = z from (by
                                                           set_option backward.isDefEq.respectTransparency false in
                                                           have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 z q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                                             (fixed ℤ) _ z _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast z) _ q4 :);
                                                             have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast z) _ (fun i => Int.cast (q2 i)) (@Transfer.Prog.models_empty q1) q5 :);
                                                             have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hceil._proof_1 (hintCast z)) _ q6 :); have q8 := (Transfer.tr_eq _ _ (hceil (hintCast z)) _ _ _ q7 q3 :);
                                                             have q10 := (Transfer.finish _ _ q8 (fun (q9 : ShelfModel.Sample) => q0 (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :);
                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q11 :)
                                                           exact Transfer.doneClose _ _ q13); clear z; intro z); simp

def ZSeg (a b : ℤˢ) : Obj := Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc (delta% (delta% ρ.1).2) (delta% ρ.2))) (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty a) b)

namespace ZSeg

variable {a b : ℤˢ}

def val (i : ZSeg a b) : ℤˢ := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => ℤ) (fun ρ => (delta% ρ.2).val) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ)
  (fun ρ => ↥(Finset.Icc (delta% (delta% ρ.1).2) (delta% ρ.2))) (ZSeg a b) (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty a) b) i) (fixed ℤ) (by
                                   (set_option backward.isDefEq.respectTransparency false in
                                    have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 a q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ q2
                                      (@Transfer.Prog.models_empty q1) q3 :); have q17 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 b q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ q4 q6 q5 :);
                                      have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) _ _ q7 :); have q16 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → ↥(Finset.Icc (q2 (q9.run i)) (q4 (q9.run i))))
                                      (q11 : Rep q9.stage i q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
                                      have q13 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (@Transfer.Prog.models_push q9.stage ((_ : (_ : PUnit.{1}) × ℤ) × ℤ)
                                      (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (ZSeg a b) (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty a) b) i (fun i =>
                                      ⟨⟨PUnit.unit, q2 (q9.run i)⟩, q4 (q9.run i)⟩) q10 q13 q11 :); have q15 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.2.val) _ (fixed ℤ) _ q14 (@Transfer.tr_std q9.stage Type ℤ) :);
                                      (Transfer.doneBase q9.stage _ q15 :) :); (Transfer.discharge _ _ (ZSeg a b) _ _ q8 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q17 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q19 :)
                                    exact Transfer.doneClose _ _ q21))
def mk (x : ℤˢ) (l : a ≤ x) (r : x ≤ b) : ZSeg a b :=
  Transfer.Prog.read { ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ // (delta% (delta% (delta% ρ.1).1).2) ≤ (delta% ρ.2) } // (delta% (delta% ρ.1).2) ≤ (delta% (delta% (delta% ρ.1).1).2) } (fun
    (ρ : { ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ // (delta% (delta% (delta% ρ.1).1).2) ≤ (delta% ρ.2) } // (delta% (delta% ρ.1).2) ≤ (delta% (delta% (delta% ρ.1).1).2) }) => ↥(Finset.Icc
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun
    (ρ : { ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ // (delta% (delta% (delta% ρ.1).1).2) ≤ (delta% ρ.2) } // (delta% (delta% ρ.1).2) ≤ (delta% (delta% (delta% ρ.1).1).2) }) => ⟨(delta% (delta% (delta% ρ.1).1).2), ((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       have q1 := @Finset.mem_Icc ℤ ConditionallyCompleteLattice.toConditionallyCompletePartialOrder.toPreorder Int.instLocallyFiniteOrder hpb0.val.val.fst.fst.snd hpb0.val.val.fst.snd hpb0.val.val.snd
       have q2 := @Subtype.property ((_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ) (fun ρ => ρ.1.1.2 ≤ ρ.2) hpb0.val
       have q3 := @Subtype.property ({ ρ : (_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ // ρ.1.1.2 ≤ ρ.2 }) (fun ρ => ρ.1.2 ≤ ρ.1.1.2) hpb0
       exact Iff.mpr q1 (And.intro q2 q3)))) : ∀ (ρ : { ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ // (delta% (delta% (delta% ρ.1).1).2) ≤ (delta% ρ.2) } // (delta% (delta% ρ.1).2) ≤ (delta% (delta% (delta% ρ.1).1).2) }), (delta% (delta% (delta% ρ.1).1).2) ∈ Finset.Icc (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) ρ⟩) (Transfer.Prog.assumeProof { ρ : (_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ // (delta% (delta% (delta% ρ.1).1).2) ≤ (delta% ρ.2) } (fun (ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ // (delta% (delta% (delta% ρ.1).1).2) ≤ (delta% ρ.2) }) => (delta% (delta% ρ.1).2) ≤ (delta% (delta% (delta% ρ.1).1).2)) (x ≤ b) (Transfer.Prog.assumeProof ((_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ) => (delta% (delta% (delta% ρ.1).1).2) ≤ (delta% ρ.2)) (a ≤ x) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) => ℤ) (fixed ℤ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun (ρ : (_ : PUnit.{1}) × ℤ) => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℤ) (fixed ℤ) Transfer.Prog.empty a) b) x) l) r) (ZSeg a b) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q23 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty a) b) x
       have q26 := @Finset.mem_Icc ℤ ConditionallyCompleteLattice.toConditionallyCompletePartialOrder.toPreorder Int.instLocallyFiniteOrder
       have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 x q2) => have q33 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 a q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
         (fixed ℤ) _ a _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ q2 q6 q3 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q32 := (fun
         (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q4 (q9.run i) ≤ q2 (q9.run i)) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage)
         (Rep.reidx q3 q9) :); have q30 := (fun (q11 : ShelfModel.Sample → ℤ) (q12 : Rep q9.stage b q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ q11 q13 q12 :); have q15 := (Transfer.Prog.tr_readProp _
         (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q29 := (fun (q16 : Reidx q9.stage) (q17 : ∀ (i : ShelfModel.Sample), q2 (q9.run (q16.run i)) ≤ q11 (q16.run i)) => have q19 := (fun (q18 : ShelfModel.Sample) => q10 (q16.run q18) :);
         have q20 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ (fun i => q4 (q9.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q5 q9) q16) :); have q21 := (Transfer.Prog.models_push _
         (fun ρ => ℤ) (fixed ℤ) _ b _ (fun i => q11 (q16.run i)) q20 (Rep.reidx q12 q16) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ (fun i => q2 (q9.run (q16.run i))) q21 (Rep.reidx (Rep.reidx q3 q9) q16) :);
         have q24 := (@Transfer.Prog.models_assumeProof q16.stage ((_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ) (fun ρ => ρ.1.1.2 ≤ ρ.2) _ q23 l (fun i => ⟨⟨⟨PUnit.unit, q4 (q9.run (q16.run i))⟩, q11 (q16.run i)⟩, q2 (q9.run
         (q16.run i))⟩) q19 q22 :); have q25 := (@Transfer.Prog.models_assumeProof q16.stage ({ ρ : (_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ // ρ.1.1.2 ≤ ρ.2 }) (fun ρ => ρ.1.2 ≤ ρ.1.1.2) _ (Transfer.Prog.assumeProof
         ((_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ) (fun ρ => ρ.1.1.2 ≤ ρ.2) (a ≤ x) q23 l) r (fun i => ⟨⟨⟨⟨PUnit.unit, q4 (q9.run (q16.run i))⟩, q11 (q16.run i)⟩, q2 (q9.run (q16.run i))⟩, q10 (q16.run i)⟩) q17 q24 :);
         have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) _ _ q21 :); have q28 := (@Transfer.Prog.fits q16.stage ({ ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ // ρ.1.1.2 ≤ ρ.2 } // ρ.1.2 ≤ ρ.1.1.2 })
         (fun ρ => ↥(Finset.Icc ρ.1.1.1.1.2 ρ.1.1.1.2)) (fun ρ => ⟨ρ.1.1.2, q26.mpr ⟨ρ.1.2, ρ.2⟩⟩) (Transfer.Prog.assumeProof { ρ : (_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ // ρ.1.1.2 ≤ ρ.2 } (fun
         (ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ // ρ.1.1.2 ≤ ρ.2 }) => ρ.1.2 ≤ ρ.1.1.2) (x ≤ b) (Transfer.Prog.assumeProof ((_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ) =>
         ρ.1.1.2 ≤ ρ.2) (a ≤ x) q23 l) r) (ZSeg a b) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q4 (q9.run (q16.run i))⟩, q11 (q16.run i)⟩, q2 (q9.run (q16.run i))⟩, q10 (q16.run i)⟩, q17 i⟩) q25 q27 :); (Transfer.doneBase q16.stage _ q28 :) :);
         (Transfer.dischargeProof _ _ _ r _ q15 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℤ) q30 :) :); (Transfer.dischargeProof _ _ _ l _ q8 q32 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type ℤ) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q35 :)
       exact Transfer.doneClose _ _ q37))
@[simp] theorem val_mk (x : ℤˢ) (l : a ≤ x) (r : x ≤ b) :
    val (mk x l r) = x := by (suffices q0 : ∀ {x6 : ℤ}, ∀ {x7 : ℤ}, ∀ (x8 : ℤ), ∀ (x9 : x6 ≤ x8), ∀ (x10 : x8 ≤ x7), @Eq ℤ (@Subtype.val ℤ (fun x => x ∈ Finset.Icc x6 x7) (⟨x8, mk._proof_1
                                ⟨⟨⟨⟨⟨PUnit.unit, x6⟩, x7⟩, x8⟩, x9⟩, x10⟩⟩)) x8 from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 let q10 := fun (ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) => ρ.1.2 ≤ ρ.2
                                 let q24 := fun (ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) => ↥(Finset.Icc ρ.1.2 ρ.2)
                                 let q28 := Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty a) b
                                 have q37 := fun (q17 : ShelfModel.Stage) => have q35 := (fun (q18 : ShelfModel.Sample → ℤ) (q19 : Rep q17 a q18) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ q18
                                   (@Transfer.Prog.models_empty q17) q19 :); have q33 := (fun (q20 : ShelfModel.Sample → ℤ) (q21 : Rep q17 b q20) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ q20 q22 q21 :);
                                   have q31 := (fun (q25 : Reidx q17) (q26 : (i : ShelfModel.Sample) → ↥(Finset.Icc (q18 (q25.run i)) (q20 (q25.run i)))) (q27 : Rep q25.stage (mk x l r) q26) =>
                                   have q29 := (@Transfer.Prog.models_push q25.stage ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) q24 (ZSeg a b) q28 (mk x l r) (fun i => ⟨⟨PUnit.unit, (fun i => q18 (q25.run i)) i⟩, (fun i => q20 (q25.run i)) i⟩) q26
                                   (@Transfer.Prog.models_push _ _ _ _ _ b _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ a _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q17 _ _ a q18 q19 q25))
                                   (@Rep.reidx q17 _ _ b q20 q21 q25)) q27 :); have q30 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.2.val) _ (fixed ℤ) _ q29 (@Transfer.tr_std q25.stage Type ℤ) :);
                                   (Transfer.doneBase q25.stage _ q30 :) :); (Transfer.discharge _ _ (ZSeg a b) _ _ (Transfer.Prog.rep_readType _ q24 _ _ q23) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                   (@Transfer.tr_std q17 Type ℤ) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type ℤ) q35 :)
                                 let q61 := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ) => ρ.1.1.2 ≤ ρ.2
                                 let q62 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fixed ℤ) q28 x
                                 let q64 := fun (ρ : Subtype q61) => ρ.1.2 ≤ ρ.1.1.2
                                 let q65 := Transfer.Prog.assumeProof ((_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ) q61 (a ≤ x) q62 l
                                 have q67 := @Finset.mem_Icc ℤ ConditionallyCompleteLattice.toConditionallyCompletePartialOrder.toPreorder Int.instLocallyFiniteOrder
                                 have q72 := fun (q69 : Subtype q64) => have q70 := (@q67 q69.val.val.fst.fst.snd q69.val.val.fst.snd q69.val.val.snd :); (Iff.mpr q70 (@And.intro _ _ (@Subtype.property _ q61 _)
                                   (@Subtype.property _ q64 q69)) :)
                                 have q82 := fun (q40 : ShelfModel.Stage) => have q80 := (fun (q41 : ShelfModel.Sample → ℤ) (q42 : Rep q40 x q41) => have q78 := (fun (q43 : ShelfModel.Sample → ℤ) (q44 : Rep q40 a q43) =>
                                   have q45 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ q43 (@Transfer.Prog.models_empty q40) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ q41 q45 q42 :);
                                   have q76 := (fun (q47 : Reidx q40) (q48 : ∀ (i : ShelfModel.Sample), q43 (q47.run i) ≤ q41 (q47.run i)) => have q74 := (fun (q49 : ShelfModel.Sample → ℤ) (q50 : Rep q47.stage b q49) =>
                                   have q51 := (Transfer.Prog.tr_readProp _ q10 _ _ (@Transfer.Prog.models_push _ _ _ _ _ b _ q49 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ x _ _ (@Transfer.Prog.models_empty _)
                                   (@Rep.reidx q40 _ _ x q41 q42 q47)) q50) :); have q73 : (∀ (q52 : Reidx q47.stage), (∀ (i : ShelfModel.Sample), (fun i => q41 (q47.run i)) (q52.run i) ≤ q49
                                                                                  (q52.run i)) → Transfer.Need q52.stage ShelfModel.Stage.first (Transfer.Prog.Fits (Subtype q64) (fun ρ =>
                                                                                  ↥(Finset.Icc ρ.val.val.fst.fst.snd ρ.val.val.fst.snd)) (fun ρ => ⟨ρ.val.val.snd, q72 ρ⟩) (Transfer.Prog.assumeProof (Subtype q61) q64 (x ≤ b) q65 r)
                                                                                  (ZSeg a b))) := (fun (q52 : Reidx q47.stage) (q53 : ∀ (i : ShelfModel.Sample), (fun i => q41 (q47.run i)) (q52.run i) ≤ q49 (q52.run i)) => have q55 := (fun
                                   (q54 : ShelfModel.Sample) => q48 (q52.run q54) :); let q56 := (fun i => (fun i => q43 (q47.run i)) (q52.run i) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ q56
                                   (@Transfer.Prog.models_empty q52.stage) (Rep.reidx (Rep.reidx q44 q47) q52) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ (fun i => q49 (q52.run i)) q57 (Rep.reidx q50 q52) :);
                                   let q59 := (fun i => (fun i => q41 (q47.run i)) (q52.run i) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ q59 q58 (Rep.reidx (Rep.reidx q42 q47) q52) :);
                                   have q63 := (@Transfer.Prog.models_assumeProof q52.stage ((_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ) q61 _ q62 l (fun i => ⟨⟨⟨PUnit.unit, (fun i => (fun i => q43 (q47.run i)) (q52.run i)) i⟩, (fun i => q49
                                   (q52.run i)) i⟩, (fun i => (fun i => q41 (q47.run i)) (q52.run i)) i⟩) q55 q60 :); have q66 := (@Transfer.Prog.models_assumeProof q52.stage (Subtype q61) q64 _ q65 r (fun i => ⟨⟨⟨⟨PUnit.unit, (fun i =>
                                   (fun i => q43 (q47.run i)) (q52.run i)) i⟩, (fun i => q49 (q52.run i)) i⟩, (fun i => (fun i => q41 (q47.run i)) (q52.run i)) i⟩, (fun i => q48 (q52.run i)) i⟩) q53 q63 :);
                                   have q68 := (@Transfer.Prog.fits q52.stage (Subtype q64) (fun ρ => ↥(Finset.Icc ρ.1.1.1.1.2 ρ.1.1.1.2)) (fun ρ => ⟨ρ.1.1.2, q67.mpr ⟨ρ.1.2, ρ.2⟩⟩) (Transfer.Prog.assumeProof (Subtype q61) q64
                                   (x ≤ b) q65 r) (ZSeg a b) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, (fun i => (fun i => q43 (q47.run i)) (q52.run i)) i⟩, (fun i => q49 (q52.run i)) i⟩, (fun i => (fun i => q41 (q47.run i)) (q52.run i)) i⟩, (fun i => q48
                                   (q52.run i)) i⟩, q53 i⟩) q66 (Transfer.Prog.rep_readType _ q24 _ _ q58) :); (Transfer.doneBase q52.stage _ q68 :) :); (Transfer.dischargeProof _ _ _ r _ q51 q73 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                   (@Transfer.tr_std q47.stage Type ℤ) q74 :) :); (Transfer.dischargeProof _ _ _ l _ (Transfer.Prog.tr_readProp _ q10 _ _ q46) q76 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                   (@Transfer.tr_std q40 Type ℤ) q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40 Type ℤ) q80 :)
                                 have q104 := fun (q1 : ShelfModel.Stage) => have q102 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 a q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q100 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 b q4) => have q98 := (fun (q6 : ShelfModel.Sample → ℤ) (q7 : Rep q1 x q6) =>
                                   have q9 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ q6 q8 q7 :); have q96 := (fun (q11 : Reidx q1) (q12 : ∀ (i : ShelfModel.Sample), q2 (q11.run i) ≤ q6 (q11.run i)) =>
                                   have q13 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ (fun i => q6 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q7 q11) :); have q14 := (Transfer.Prog.models_push _
                                   (fun ρ => ℤ) (fixed ℤ) _ b _ (fun i => q4 (q11.run i)) q13 (Rep.reidx q5 q11) :); have q94 := (fun (q15 : Reidx q11.stage) (q16 : ∀ (i : ShelfModel.Sample), q6 (q11.run (q15.run i)) ≤ q4 (q11.run
                                   (q15.run i))) => have q38 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ (fun i => q2 (q11.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q11) q15) :);
                                   have q39 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ (fun i => q4 (q11.run (q15.run i))) q38 (Rep.reidx (Rep.reidx q5 q11) q15) :); have q84 := (fun (q83 : ShelfModel.Sample) => q12
                                   (q15.run q83) :); have q85 := (@Transfer.Prog.models_assumeProof q15.stage ((_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ) q61 _ q62 l (fun i => ⟨⟨⟨PUnit.unit, q2 (q11.run (q15.run i))⟩, q4 (q11.run
                                   (q15.run i))⟩, q6 (q11.run (q15.run i))⟩) q84 (@Transfer.Prog.models_push _ _ _ _ q28 x _ _ q39 (@Rep.reidx _ _ _ x _ (Rep.reidx q7 q11) q15)) :); have q86 := (@Transfer.Prog.models_assumeProof q15.stage
                                   (Subtype q61) q64 _ q65 r (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q11.run (q15.run i))⟩, q4 (q11.run (q15.run i))⟩, q6 (q11.run (q15.run i))⟩, q12 (q15.run i)⟩) q16 q85 :);
                                   have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q82) _ q86 :); have q88 := (@Transfer.Prog.models_push q15.stage ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) q24 (ZSeg a b) q28 (mk x l r)
                                   (fun i => ⟨⟨PUnit.unit, q2 (q11.run (q15.run i))⟩, q4 (q11.run (q15.run i))⟩) (fun i => ⟨q6 (q11.run (q15.run i)), mk._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, q2 (q11.run (q15.run i))⟩, q4 (q11.run (q15.run i))⟩, q6
                                   (q11.run (q15.run i))⟩, q12 (q15.run i)⟩, q16 i⟩⟩) q39 q87 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q37) _ q88 :); have q90 := (Transfer.tr_eq _ _ (val
                                   (mk x l r)) _ _ _ q89 (Rep.reidx (Rep.reidx q7 q11) q15) :); have q92 := (fun (q91 : ShelfModel.Sample) => q0 _ (q12 (q15.run q91)) (q16 q91) :); (Transfer.doneBase q15.stage _
                                   (Transfer.finish _ _ q90 q92) :) :); (Transfer.dischargeProof _ _ _ r _ (Transfer.Prog.tr_readProp _ q10 _ _ q14) q94 :) :); (Transfer.dischargeProof _ _ _ l _
                                   (Transfer.Prog.tr_readProp _ q10 _ _ q9) q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q100 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q102 :)
                                 exact Transfer.doneClose _ _ q104); clear a b val_mk x l r; intro a b x l r); rfl
theorem lo (i : ZSeg a b) : a ≤ val i := by (suffices q0 : ∀ {a b : ℤ} (i : ↥(Finset.Icc a b)), a ≤ i.val from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                have q33 := fun (q13 : ShelfModel.Stage) => have q31 := (fun (q14 : ShelfModel.Sample → ℤ) (q15 : Rep q13 a q14) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ q14
                                                  (@Transfer.Prog.models_empty q13) q15 :); have q29 := (fun (q16 : ShelfModel.Sample → ℤ) (q17 : Rep q13 b q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                                  (fixed ℤ) _ b _ q16 q18 q17 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) _ _ q19 :); have q28 := (fun (q21 : Reidx q13)
                                                  (q22 : (i : ShelfModel.Sample) → ↥(Finset.Icc (q14 (q21.run i)) (q16 (q21.run i)))) (q23 : Rep q21.stage i q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _
                                                  (fun i => q14 (q21.run i)) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q15 q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ (fun i => q16
                                                  (q21.run i)) q24 (Rep.reidx q17 q21) :); have q26 := (@Transfer.Prog.models_push q21.stage ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (ZSeg a b) (Transfer.Prog.push
                                                  ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty a) b) i (fun i => ⟨⟨PUnit.unit, q14 (q21.run i)⟩, q16
                                                  (q21.run i)⟩) q22 q25 q23 :); have q27 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.2.val) _ (fixed ℤ) _ q26 (@Transfer.tr_std q21.stage Type ℤ) :);
                                                  (Transfer.doneBase q21.stage _ q27 :) :); (Transfer.discharge _ _ (ZSeg a b) _ _ q20 q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type ℤ) q29 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type ℤ) q31 :)
                                                have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 a q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ q2
                                                  (@Transfer.Prog.models_empty q1) q3 :); have q44 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 b q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ q4 q6 q5 :);
                                                  have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) _ _ q7 :); have q43 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → ↥(Finset.Icc (q2 (q9.run i)) (q4
                                                  (q9.run i)))) (q11 : Rep q9.stage i q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage)
                                                  (Rep.reidx q3 q9) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :);
                                                  have q35 := (@Transfer.Prog.models_push q9.stage ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (ZSeg a b) (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ)
                                                  (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty a) b) i (fun i => ⟨⟨PUnit.unit, q2 (q9.run i)⟩, q4 (q9.run i)⟩) q10 q34 q11 :);
                                                  have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (val i) _ (fun i =>
                                                  (q10 i).val) q12 q36 :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q37 :); have q41 := (fun (q39 : ShelfModel.Sample) => @q0 (q2 (q9.run q39)) (q4 (q9.run q39))
                                                  (q10 q39) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q38 q41) :) :); (Transfer.discharge _ _ (ZSeg a b) _ _ q8 q43 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                  (@Transfer.tr_std q1 Type ℤ) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q46 :)
                                                exact Transfer.doneClose _ _ q48); clear a b lo i; intro a b i); exact (Finset.mem_Icc.mp i.2).1
theorem hi (i : ZSeg a b) : val i ≤ b := by (suffices q0 : ∀ {a b : ℤ} (i : ↥(Finset.Icc a b)), i.val ≤ b from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                let q25 := Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty a) b
                                                have q33 := fun (q12 : ShelfModel.Stage) => have q31 := (fun (q13 : ShelfModel.Sample → ℤ) (q14 : Rep q12 a q13) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ q13
                                                  (@Transfer.Prog.models_empty q12) q14 :); have q29 := (fun (q15 : ShelfModel.Sample → ℤ) (q16 : Rep q12 b q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                                  (fixed ℤ) _ b _ q15 q17 q16 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) _ _ q18 :); have q28 := (fun (q20 : Reidx q12)
                                                  (q21 : (i : ShelfModel.Sample) → ↥(Finset.Icc (q13 (q20.run i)) (q15 (q20.run i)))) (q22 : Rep q20.stage i q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _
                                                  (fun i => q13 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q14 q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ (fun i => q15
                                                  (q20.run i)) q23 (Rep.reidx q16 q20) :); have q26 := (@Transfer.Prog.models_push q20.stage ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (ZSeg a b) q25 i (fun i =>
                                                  ⟨⟨PUnit.unit, q13 (q20.run i)⟩, q15 (q20.run i)⟩) q21 q24 q22 :); have q27 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.2.val) _ (fixed ℤ) _ q26 (@Transfer.tr_std q20.stage Type ℤ) :);
                                                  (Transfer.doneBase q20.stage _ q27 :) :); (Transfer.discharge _ _ (ZSeg a b) _ _ q19 q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type ℤ) q29 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type ℤ) q31 :)
                                                have q50 := fun (q1 : ShelfModel.Stage) => have q48 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 a q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ q2
                                                  (@Transfer.Prog.models_empty q1) q3 :); have q46 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 b q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ q4 q6 q5 :);
                                                  have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) _ _ q7 :); have q45 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → ↥(Finset.Icc (q2 (q9.run i)) (q4
                                                  (q9.run i)))) (q11 : Rep q9.stage i q10) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage)
                                                  (Rep.reidx q3 q9) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ (fun i => q4 (q9.run i)) q34 (Rep.reidx q5 q9) :);
                                                  have q36 := (@Transfer.Prog.models_push q9.stage ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (ZSeg a b) q25 i (fun i => ⟨⟨PUnit.unit, q2 (q9.run i)⟩, q4
                                                  (q9.run i)⟩) q10 q35 q11 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (val i) _
                                                  (fun i => (q10 i).val) (@Transfer.Prog.models_empty q9.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ (fun i => q4 (q9.run i)) q38 (Rep.reidx q5 q9) :);
                                                  have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q39 :); have q43 := (fun (q41 : ShelfModel.Sample) => @q0 (q2 (q9.run q41)) (q4 (q9.run q41)) (q10 q41) :);
                                                  (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q40 q43) :) :); (Transfer.discharge _ _ (ZSeg a b) _ _ q8 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                  (@Transfer.tr_std q1 Type ℤ) q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q48 :)
                                                exact Transfer.doneClose _ _ q50); clear a b hi i; intro a b i); exact (Finset.mem_Icc.mp i.2).2

@[simp] theorem eta (i : ZSeg a b) : mk (val i) (lo i) (hi i) = i := by
  (suffices q0 : ∀ {a b : ℤ} (i : ↥(Finset.Icc a b)) (capture : a ≤ i.val) (capture_1 : i.val ≤ b), ⟨i.val, mk._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, a⟩, b⟩, i.val⟩, capture⟩, capture_1⟩⟩ = i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q26 := Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty a) b
      have q34 := fun (q13 : ShelfModel.Stage) => have q32 := (fun (q14 : ShelfModel.Sample → ℤ) (q15 : Rep q13 a q14) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ q14 (@Transfer.Prog.models_empty q13) q15 :);
        have q30 := (fun (q16 : ShelfModel.Sample → ℤ) (q17 : Rep q13 b q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ q16 q18 q17 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ↥(Finset.Icc ρ.1.2 ρ.2)) _ _ q19 :); have q29 := (fun (q21 : Reidx q13) (q22 : (i : ShelfModel.Sample) → ↥(Finset.Icc (q14 (q21.run i)) (q16 (q21.run i)))) (q23 : Rep q21.stage i q22) => have q24 := (Transfer.Prog.models_push _
        (fun ρ => ℤ) (fixed ℤ) _ a _ (fun i => q14 (q21.run i)) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q15 q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ (fun i => q16 (q21.run i)) q24
        (Rep.reidx q17 q21) :); have q27 := (@Transfer.Prog.models_push q21.stage ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (ZSeg a b) q26 i (fun i => ⟨⟨PUnit.unit, q14 (q21.run i)⟩, q16
        (q21.run i)⟩) q22 q25 q23 :); have q28 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.2.val) _ (fixed ℤ) _ q27 (@Transfer.tr_std q21.stage Type ℤ) :); (Transfer.doneBase q21.stage _ q28 :) :); (Transfer.discharge _ _
        (ZSeg a b) _ _ q20 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type ℤ) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type ℤ) q32 :)
      let q69 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fixed ℤ) q26 (val i)
      have q71 := @lo a b i
      let q72 := Transfer.Prog.assumeProof ((_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ) (fun ρ => ρ.1.1.2 ≤ ρ.2) (a ≤ val i) q69 q71
      have q74 := @Finset.mem_Icc ℤ ConditionallyCompleteLattice.toConditionallyCompletePartialOrder.toPreorder Int.instLocallyFiniteOrder
      have q76 := @hi a b i
      have q88 := fun (q47 : ShelfModel.Stage) => have q86 := (fun (q48 : ShelfModel.Sample → ℤ) (q49 : Rep q47 (val i) q48) => have q84 := (fun (q50 : ShelfModel.Sample → ℤ) (q51 : Rep q47 a q50) => have q52 := (Transfer.Prog.models_push _
        (fun ρ => ℤ) (fixed ℤ) _ a _ q50 (@Transfer.Prog.models_empty q47) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (val i) _ q48 q52 q49 :); have q54 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q53 :); have q82 := (fun (q55 : Reidx q47) (q56 : ∀ (i : ShelfModel.Sample), q50 (q55.run i) ≤ q48 (q55.run i)) => have q59 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (val i) _ (fun i => q48
        (q55.run i)) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q49 q55) :); have q80 := (fun (q57 : ShelfModel.Sample → ℤ) (q58 : Rep q55.stage b q57) => have q60 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
        (fixed ℤ) _ b _ q57 q59 q58 :); have q61 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q60 :); have q78 := (fun (q62 : Reidx q55.stage) (q63 : ∀ (i : ShelfModel.Sample), q48 (q55.run (q62.run i)) ≤ q57 (q62.run i)) =>
        have q65 := (fun (q64 : ShelfModel.Sample) => q56 (q62.run q64) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ (fun i => q50 (q55.run (q62.run i))) (@Transfer.Prog.models_empty q62.stage) (Rep.reidx
        (Rep.reidx q51 q55) q62) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ (fun i => q57 (q62.run i)) q66 (Rep.reidx q58 q62) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (val i) _
        (fun i => q48 (q55.run (q62.run i))) q67 (Rep.reidx (Rep.reidx q49 q55) q62) :); have q70 := (@Transfer.Prog.models_assumeProof q62.stage ((_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ) (fun ρ => ρ.1.1.2 ≤ ρ.2) _ q69 (@lo a b i) (fun i =>
        ⟨⟨⟨PUnit.unit, q50 (q55.run (q62.run i))⟩, q57 (q62.run i)⟩, q48 (q55.run (q62.run i))⟩) q65 q68 :); have q73 := (@Transfer.Prog.models_assumeProof q62.stage ({ ρ : (_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ // ρ.1.1.2 ≤ ρ.2 })
        (fun ρ => ρ.1.2 ≤ ρ.1.1.2) _ q72 (@hi a b i) (fun i => ⟨⟨⟨⟨PUnit.unit, q50 (q55.run (q62.run i))⟩, q57 (q62.run i)⟩, q48 (q55.run (q62.run i))⟩, q56 (q62.run i)⟩) q63 q70 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ↥(Finset.Icc ρ.1.2 ρ.2)) _ _ q67 :); have q77 := (@Transfer.Prog.fits q62.stage ({ ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ // ρ.1.1.2 ≤ ρ.2 } // ρ.1.2 ≤ ρ.1.1.2 }) (fun ρ => ↥(Finset.Icc ρ.1.1.1.1.2 ρ.1.1.1.2)) (fun ρ =>
        ⟨ρ.1.1.2, q74.mpr ⟨ρ.1.2, ρ.2⟩⟩) (Transfer.Prog.assumeProof { ρ : (_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ // ρ.1.1.2 ≤ ρ.2 } (fun (ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ // ρ.1.1.2 ≤ ρ.2 }) => ρ.1.2 ≤ ρ.1.1.2)
        (val i ≤ b) q72 q76) (ZSeg a b) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q50 (q55.run (q62.run i))⟩, q57 (q62.run i)⟩, q48 (q55.run (q62.run i))⟩, q56 (q62.run i)⟩, q63 i⟩) q73 q75 :); (Transfer.doneBase q62.stage _ q77 :) :);
        (Transfer.dischargeProof _ _ _ (@hi a b i) _ q61 q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55.stage Type ℤ) q80 :) :); (Transfer.dischargeProof _ _ _ (@lo a b i) _ q54 q82 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 Type ℤ) q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 Type ℤ) q86 :)
      have q111 := fun (q1 : ShelfModel.Stage) => have q109 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 a q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q107 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 b q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ↥(Finset.Icc ρ.1.2 ρ.2)) _ _ q7 :); have q106 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → ↥(Finset.Icc (q2 (q9.run i)) (q4 (q9.run i)))) (q11 : Rep q9.stage i q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
        ℤ) (fixed ℤ) _ a _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q34) _ (@Transfer.Prog.models_push _ _ _ _ q26 i _ q10
        (@Transfer.Prog.models_push _ _ _ _ _ b _ _ q12 (@Rep.reidx q1 _ _ b q4 q5 q9)) q11) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (val i) _ (fun i => (q10 i).val) q12 q35 :);
        have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q36 :); have q104 := (fun (q38 : Reidx q9.stage) (q39 : ∀ (i : ShelfModel.Sample), q2 (q9.run (q38.run i)) ≤ (q10 (q38.run i)).val) =>
        have q40 := (@Transfer.Prog.models_push q38.stage ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (ZSeg a b) q26 i (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q38.run i))⟩, q4 (q9.run (q38.run i))⟩) (fun i => q10
        (q38.run i)) (@Transfer.Prog.models_push _ _ _ _ _ b _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ a _ _ (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx _ _ _ a _ (Rep.reidx q3 q9) q38)) (@Rep.reidx _ _ _ b _
        (@Rep.reidx q1 _ _ b q4 q5 q9) q38)) (@Rep.reidx _ _ _ i q10 q11 q38) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q34) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _
        (val i) _ (fun i => (q10 (q38.run i)).val) (@Transfer.Prog.models_empty q38.stage) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ (fun i => q4 (q9.run (q38.run i))) q42 (Rep.reidx
        (Rep.reidx q5 q9) q38) :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q43 :); have q102 := (fun (q45 : Reidx q38.stage) (q46 : ∀ (i : ShelfModel.Sample), (q10 (q38.run (q45.run i))).val ≤ q4 (q9.run (q38.run
        (q45.run i)))) => have q90 := (fun (q89 : ShelfModel.Sample) => q39 (q45.run q89) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ (fun i => q2 (q9.run (q38.run (q45.run i))))
        (@Transfer.Prog.models_empty q45.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q38) q45) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ (fun i => q4 (q9.run (q38.run (q45.run i)))) q91 (Rep.reidx
        (Rep.reidx (Rep.reidx q5 q9) q38) q45) :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q34) _ (@Transfer.Prog.models_push _ _ _ _ q26 i _ _ q92 (@Rep.reidx _ _ _ i _
        (@Rep.reidx _ _ _ i q10 q11 q38) q45)) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (val i) _ (fun i => (q10 (q38.run (q45.run i))).val) q92 q93 :); have q95 := (@Transfer.Prog.models_assumeProof q45.stage
        ((_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ) (fun ρ => ρ.1.1.2 ≤ ρ.2) _ q69 q71 (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q38.run (q45.run i)))⟩, q4 (q9.run (q38.run (q45.run i)))⟩, (q10 (q38.run (q45.run i))).val⟩) q90 q94 :);
        have q96 := (@Transfer.Prog.models_assumeProof q45.stage ({ ρ : (_ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ℤ // ρ.1.1.2 ≤ ρ.2 }) (fun ρ => ρ.1.2 ≤ ρ.1.1.2) _ q72 q76 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q38.run (q45.run i)))⟩, q4
        (q9.run (q38.run (q45.run i)))⟩, (q10 (q38.run (q45.run i))).val⟩, q39 (q45.run i)⟩) q46 q95 :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q88) _ q96 :); have q98 := (Transfer.tr_eq _ _ (mk
        (val i) q71 q76) _ _ _ q97 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q10 q11 q38) q45) :); have q100 := (fun (q99 : ShelfModel.Sample) => q0 _ (q39 (q45.run q99)) (q46 q99) :); (Transfer.doneBase q45.stage _
        (Transfer.finish _ _ q98 q100) :) :); (Transfer.dischargeProof _ _ _ (id (@hi a b i)) _ q44 q102 :) :); (Transfer.dischargeProof _ _ _ (id (@lo a b i)) _ q37 q104 :) :); (Transfer.discharge _ _ (ZSeg a b) _ _ q8 q106 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q109 :)
      exact Transfer.doneClose _ _ q111); clear a b eta i; intro a b i capture capture); rfl

theorem val_injective : Function.Injective (@val a b) := by
  unfold Function.Injective; (suffices q0 : ∀ {a b : ℤ} ⦃a₁ a₂ : ↥(Finset.Icc a b)⦄, a₁.val = a₂.val → a₁ = a₂ from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 let q10 := ZSeg a b
                                 let q34 := Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty a) b
                                 have q81 := fun (q1 : ShelfModel.Stage) => have q79 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 a q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q77 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 b q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ q4 q6 q5 :);
                                   have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) _ _ q7 :); have q72 := (fun (q9 : Obj.El q10) (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → ↥(Finset.Icc (q2 (q11.run i)) (q4
                                   (q11.run i)))) (q13 : Rep q11.stage q9 q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :);
                                   have q15 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ (fun i => q4 (q11.run i)) q14 (Rep.reidx q5 q11) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                   ↥(Finset.Icc ρ.1.2 ρ.2)) _ _ q15 :); have q42 := (fun (q21 : ShelfModel.Stage) => have q40 := (fun (q22 : ShelfModel.Sample → ℤ) (q23 : Rep q21 a q22) => have q26 := (Transfer.Prog.models_push _ (fun ρ =>
                                   ℤ) (fixed ℤ) _ a _ q22 (@Transfer.Prog.models_empty q21) q23 :); have q38 := (fun (q24 : ShelfModel.Sample → ℤ) (q25 : Rep q21 b q24) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                   (fixed ℤ) _ b _ q24 q26 q25 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) _ _ q27 :); have q37 := (fun (q29 : Reidx q21) (q30 : (i : ShelfModel.Sample) → ↥(Finset.Icc
                                   (q22 (q29.run i)) (q24 (q29.run i)))) (q31 : Rep q29.stage q9 q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ (fun i => q22 (q29.run i))
                                   (@Transfer.Prog.models_empty q29.stage) (Rep.reidx q23 q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ (fun i => q24 (q29.run i)) q32 (Rep.reidx q25 q29) :);
                                   have q35 := (@Transfer.Prog.models_push q29.stage ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) q10 q34 q9 (fun i => ⟨⟨PUnit.unit, q22 (q29.run i)⟩, q24 (q29.run i)⟩) q30 q33 q31 :);
                                   have q36 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.2.val) _ (fixed ℤ) _ q35 (@Transfer.tr_std q29.stage Type ℤ) :); (Transfer.doneBase q29.stage _ q36 :) :);
                                   (Transfer.discharge _ _ q10 _ _ q28 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 Type ℤ) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 Type ℤ) q40 :) :);
                                   have q70 := (fun (q17 : Obj.El q10) (q18 : Reidx q11.stage) (q19 : (i : ShelfModel.Sample) → ↥(Finset.Icc (q2 (q11.run (q18.run i))) (q4 (q11.run (q18.run i))))) (q20 : Rep q18.stage q17 q19) =>
                                   have q43 := (@Transfer.Prog.models_push q18.stage ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) q10 q34 q9 (fun i => ⟨⟨PUnit.unit, q2 (q11.run (q18.run i))⟩, q4 (q11.run (q18.run i))⟩)
                                   (fun i => q12 (q18.run i)) (@Transfer.Prog.models_push _ _ _ _ _ b _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ a _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ a _ (Rep.reidx q3 q11) q18))
                                   (@Rep.reidx _ _ _ b _ (Rep.reidx q5 q11) q18)) (@Rep.reidx _ q10 _ q9 q12 q13 q18) :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q42) _ q43 :); have q65 := (fun
                                   (q45 : ShelfModel.Stage) => have q63 := (fun (q46 : ShelfModel.Sample → ℤ) (q47 : Rep q45 a q46) => have q50 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ q46
                                   (@Transfer.Prog.models_empty q45) q47 :); have q61 := (fun (q48 : ShelfModel.Sample → ℤ) (q49 : Rep q45 b q48) => have q51 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ q48 q50 q49 :);
                                   have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) _ _ q51 :); have q60 := (fun (q53 : Reidx q45) (q54 : (i : ShelfModel.Sample) → ↥(Finset.Icc (q46 (q53.run i)) (q48
                                   (q53.run i)))) (q55 : Rep q53.stage q17 q54) => have q56 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ (fun i => q46 (q53.run i)) (@Transfer.Prog.models_empty q53.stage)
                                   (Rep.reidx q47 q53) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ (fun i => q48 (q53.run i)) q56 (Rep.reidx q49 q53) :); have q58 := (@Transfer.Prog.models_push q53.stage
                                   ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) q10 q34 q17 (fun i => ⟨⟨PUnit.unit, q46 (q53.run i)⟩, q48 (q53.run i)⟩) q54 q57 q55 :); have q59 := (Transfer.Prog.fits _ (fun ρ => ℤ)
                                   (fun ρ => ρ.2.val) _ (fixed ℤ) _ q58 (@Transfer.tr_std q53.stage Type ℤ) :); (Transfer.doneBase q53.stage _ q59 :) :); (Transfer.discharge _ _ q10 _ _ q52 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                   (@Transfer.tr_std q45 Type ℤ) q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q45 Type ℤ) q63 :) :); have q66 := (@Transfer.Prog.models_push q18.stage ((_ : (_ : PUnit.{1}) × ℤ) × ℤ)
                                   (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) q10 q34 q17 (fun i => ⟨⟨PUnit.unit, q2 (q11.run (q18.run i))⟩, q4 (q11.run (q18.run i))⟩) q19 (@Transfer.Prog.models_push _ _ _ _ _ b _ _ (@Transfer.Prog.models_push _
                                   (PUnit.{1}) _ _ _ a _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ a _ (Rep.reidx q3 q11) q18)) (@Rep.reidx _ _ _ b _ (Rep.reidx q5 q11) q18)) q20 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _
                                   (Transfer.doneClose _ _ q65) _ q66 :); have q68 := (Transfer.tr_eq _ _ (val q9) (val q17) _ _ q44 q67 :); (Transfer.tr_arrow _ _ _ _ q68 (@Transfer.tr_eq _ q10 _ q9 q17 _ q19
                                   (@Rep.reidx _ q10 _ q9 q12 q13 q18) q20) :) :); (@Transfer.tr_all q11.stage q10 (fun i => ↥(Finset.Icc (q2 (q11.run i)) (q4 (q11.run i)))) (fun ⦃a₂⦄ => val q9 = val a₂ → q9 = a₂) (fun i ⦃a₂⦄ =>
                                   (q12 i).val = a₂.val → q12 i = a₂) q16 q70 :) :); have q73 := (@Transfer.tr_all q1 q10 (fun i => ↥(Finset.Icc (q2 i) (q4 i))) (fun ⦃a₁⦄ => ∀ ⦃a₂ : Obj.El q10⦄, val a₁ = val a₂ → a₁ = a₂) (fun i ⦃a₁⦄ =>
                                   ∀ ⦃a₂ : ↥(Finset.Icc (q2 i) (q4 i))⦄, a₁.val = a₂.val → a₁ = a₂) q8 q72 :); have q75 := (fun (q74 : ShelfModel.Sample) => @q0 (q2 q74) (q4 q74) :); (Transfer.doneBase q1 _
                                   (Transfer.finish _ _ q73 q75) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q79 :)
                                 exact Transfer.doneClose _ _ q81); clear a b val_injective; intro a b); exact fun _ _ => Subtype.ext

instance : HFinite (ZSeg a b) := by (suffices q0 : ∀ {a b : ℤ}, Finite ↥(Finset.Icc a b) from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 a q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ q2
                                          (@Transfer.Prog.models_empty q1) q3 :); have q14 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 b q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ q4 q6 q5 :);
                                          have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ZSeg a b) _ (fun i =>
                                          ↥(Finset.Icc (q2 i) (q4 i))) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q9 :); have q12 := (fun (q11 : ShelfModel.Sample) => @q0
                                          (q2 q11) (q4 q11) :); have q13 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (ZSeg a b)) _ q10) q12 :); (Transfer.doneBase q1 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                          (@Transfer.tr_std q1 Type ℤ) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q16 :)
                                        exact Transfer.doneClose _ _ q18); clear a b instHFinite; intro a b); infer_instance

theorem card (a b : ℤˢ) : (hcard (ZSeg a b) : ℝˢ) = max ((b:ℝˢ) + 1 - a) 0 := by
  (suffices q0 : ∀ (x3 : ℤ), ∀ (x4 : ℤ), @Eq ℝ (Nat.cast (Nat.card ↥(Finset.Icc x3 x4))) (max (Int.cast x4 + 1 - Int.cast x3) 0) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q6 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (ZSeg a b))
      let q13 : (Hy ℝ) := hintCast b + 1
      have q14 := @instMaxHy._proof_1 ℝ Real.instMax (q13 - hintCast a) 0
      have q15 := @instSubHy._proof_1 ℝ Real.instSub q13 (hintCast a)
      have q16 := @instAddHy._proof_1 ℝ Real.instAdd (hintCast b) 1
      have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 a q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast a) _ q7 :); have q30 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 b q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
        (fixed ℤ) _ b _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ZSeg a b) _ (fun i =>
        ↥(Finset.Icc (q2 i) (q4 i))) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (ZSeg a b)) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard
        (ZSeg a b)) _ (fun i => Nat.card ↥(Finset.Icc (q2 i) (q4 i))) (@Transfer.Prog.models_empty q1) q11 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ q4 (@Transfer.Prog.models_empty q1) q5 :);
        have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast b) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast b) _ (fun i => Int.cast (q4 i))
        (@Transfer.Prog.models_empty q1) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q19 (@Transfer.tr_std q1 ℝ 1) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q13 _
        (fun i => Int.cast (q4 i) + 1) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q20) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast a) _ (fun i => Int.cast (q2 i)) q21 q22 :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q13 - hintCast a) _ (fun i => Int.cast (q4 i) + 1 - Int.cast (q2 i)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q23) :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q24 (@Transfer.tr_std q1 ℝ 0) :); have q26 := (Transfer.tr_eq _ _ (hnatCast (hcard (ZSeg a b))) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q12)
        (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q25) :); have q28 := (fun (q27 : ShelfModel.Sample) => q0 (q2 q27) (q4 q27) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q26 q28) :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℤ) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q32 :)
      exact Transfer.doneClose _ _ q34); clear a b; intro a b)
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,Int.card_Icc]
  exact_mod_cast (show ((b+1-a).toNat : ℤ) = max (b+1-a) 0 by omega)

theorem small {G : Scale} (a b : ℤˢ) (ma : G.Mod a) (mb : G.Mod b) :
    G.Small (ZSeg a b) := ⟨inferInstance, by rw [card]; (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 : (Hy ℝ) := hintCast b + 1 - hintCast a
                                                         let q3 := max q2 0
                                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                         let q6 := Tropic.Step.zero q5
                                                         let q7 := Tropic.Step.one q5
                                                         let q8 := Tropic.Op.sub q5 q3 q2
                                                         let q9 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 q6) fun h => q6) (Tropic.fork q5 2 (fun h => q3)
                                                                                           fun h => hintCast b)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q7) fun h => hintCast b + 1) (Tropic.fork q5 6 (fun h => q2) (Tropic.fork q5 7
                                                           (fun h => hintCast a) fun h => q8))) }
                                                         have q10 := Tropic.spot_intro q5 q9 0 (Tropic.Op.sub q5 q3 q6) 15 rfl rfl
                                                         have q11 := Tropic.Lin.radd _ _ _ _ q10 _ _ (Tropic.spot_intro q5 q9 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q9 2 q3 15 rfl rfl) (Tropic.Op.subRow q5 q3 q6)
                                                         have q12 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzNeg _ _ _ q11)
                                                         have q13 := Tropic.Lin.ofGood _ _ false q3 false _ _ (Tropic.spot_intro q5 q9 1 q6 15 rfl rfl) rfl
                                                         let q15 := Tropic.Step.two q5
                                                         have q16 := Tropic.spot_intro q5 q9 7 (hintCast a) 15 rfl rfl
                                                         have q17 := Tropic.spot_intro q5 q9 5 (hintCast b + 1) 15 rfl rfl
                                                         have q18 := Tropic.Op.subRow q5 (hintCast b + 1) (hintCast a)
                                                         have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q9 6 q2 15 rfl rfl) _ _ q16 _ _ q17 q18
                                                         have q20 := Tropic.Lin.rzPlus _ _ _ q19 _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 q8 _ (@Tropic.spot_intro q5 q9 8 q8 15 rfl rfl) q2 _
                                                           (Tropic.spot_intro q5 q9 6 q2 15 rfl rfl) q3 _ (Tropic.spot_intro q5 q9 2 q3 15 rfl rfl) (@Tropic.Op.subRow q5 q3 q2)))
                                                         have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 3 _ 15 rfl rfl) q7 _
                                                           (@Tropic.spot_intro q5 q9 4 q7 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 5 _ 15 rfl rfl) rfl)) _ q20
                                                         have q25 := fun (q23 : Tropic.Good q5 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q23)
                                                         have q27 := Tropic.checked q5 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) 15 rfl rfl
                                                         have q32 := Tropic.spot_intro q5 q9 3 (hintCast b) 15 rfl rfl
                                                         have q49 := Tropic.checked q5 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot
                                                           (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.swap
                                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 2)) 1))) 15 rfl rfl
                                                         have q51 := fun (q1 : ¬Scale.Mod G q3) => have q29 := (fun (q22 : Tropic.Cmp q5 q15 q3 q7) => have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q9 2 q3 15 rfl rfl) _ _
                                                           (Tropic.spot_intro q5 q9 4 q7 15 rfl rfl) q22 (Tropic.Step.cmp_z q5 (Scale.v G) q3 q7 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                           (Tropic.spot_intro q5 q9 4 q7 15 rfl rfl) _ _ (Tropic.spot_intro q5 q9 2 q3 15 rfl rfl) q1 q25 _ q26 q27 :); (Tropic.Mag.finish _ _ q28 :) :);
                                                           have q30 := (Tropic.Lin.ofSmall q5 q9 false q3 false q7 (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q5 q9 4 q7 15 rfl rfl) q29 :);
                                                           have q31 := (Tropic.Lin.plus q5 q9 false q3 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot
                                                           (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot
                                                           (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot
                                                           (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))))) (Tropic.Lin.ofZero _ _ false q3 _ q21) (Tropic.Pack.spot (Nat.pow 15 4)) q30 :); have q35 := (fun
                                                           (q33 : Tropic.Cmp q5 q15 q3 (hintCast b)) => have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q9 4 q7 15 rfl rfl) _ _
                                                           (Tropic.spot_intro q5 q9 2 q3 15 rfl rfl) q1 q25 _ (@Tropic.Mag.plus q5 q9 _ _ (@Tropic.Mag.weak q5 q9 _ _ _ _ q32 q7 _ (Tropic.spot_intro q5 q9 4 q7 15 rfl rfl) mb
                                                           (@Tropic.Step.cmp_link q5 q15 q3 _ q33 (Tropic.Step.cmp_z q5 (Scale.v G) q3 q7 q1)) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 q9 _ q15 q3 _
                                                           (Tropic.spot_intro q5 q9 2 q3 15 rfl rfl) _ _ q32 q33 (Tropic.Step.cmp_z q5 (Scale.v G) q3 q7 q1) (Tropic.Mag.twoMark q5 (Scale.v G)))) (@Tropic.checked q5 q9 _ 15 rfl rfl) :);
                                                           (Tropic.Mag.finish _ _ q34 :) :); have q36 := (Tropic.Lin.ofSmall q5 q9 false q3 false (hintCast b) (Tropic.Pack.spot (Nat.pow 15 3)) q32 q35 :); have q39 := (fun
                                                           (q37 : Tropic.Cmp q5 q15 q3 (hintCast a)) => have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q9 4 q7 15 rfl rfl) _ _
                                                           (Tropic.spot_intro q5 q9 2 q3 15 rfl rfl) q1 q25 _ (@Tropic.Mag.plus q5 q9 _ _ (@Tropic.Mag.weak q5 q9 _ _ _ _ q16 q7 _ (Tropic.spot_intro q5 q9 4 q7 15 rfl rfl) ma
                                                           (@Tropic.Step.cmp_link q5 q15 q3 _ q37 (Tropic.Step.cmp_z q5 (Scale.v G) q3 q7 q1)) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 q9 _ q15 q3 _
                                                           (Tropic.spot_intro q5 q9 2 q3 15 rfl rfl) _ _ q16 q37 (Tropic.Step.cmp_z q5 (Scale.v G) q3 q7 q1) (Tropic.Mag.twoMark q5 (Scale.v G)))) (@Tropic.checked q5 q9 _ 15 rfl rfl) :);
                                                           (Tropic.Mag.finish _ _ q38 :) :); have q40 := (Tropic.Lin.ofSmall q5 q9 false q3 true (hintCast a) (Tropic.Pack.spot (Nat.pow 15 7)) q16 q39 :); have q45 := (fun
                                                           (q14 : ¬Tropic.Cmp q5 q15 q3 q8) => have q41 := (Tropic.Lin.ofSmall q5 q9 false q3 false q8 (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.spot_intro q5 q9 8 q8 15 rfl rfl) q14 :);
                                                           have q42 := (Tropic.Lin.plus q5 q9 false q3 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q40 (Tropic.Pack.spot (Nat.pow 15 8)) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _
                                                           (Tropic.Pack.spot (Nat.pow 15 3)) q36 _ q42 :); (Tropic.Lin.finish q5 q9 false q3 false (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q5 q9 2 q3 15 rfl rfl) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 15 2))))))) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 15 7))) (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q43) 0 (@Tropic.checked q5 q9 _ 15 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q3 q7 q1) :) :);
                                                           have q46 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) (Tropic.Step.cmp_z q5 (Scale.v G) q3 q7 q1) :); have q47 := (Tropic.Lin.ofGood _ _ false q3 false _ _ q10
                                                           (Tropic.Op.maxComp q5 q2 q6 q46) :); have q48 := (Tropic.Lin.plus q5 q9 false q3 (Tropic.Pack.spot (Nat.pow 15 1)) q13 (Tropic.Pack.spot (Nat.pow 15 0)) q47 :);
                                                           (Tropic.Lin.finish _ _ _ _ false _ (Tropic.spot_intro q5 q9 2 q3 15 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q12 _ q48) 0 q49 (Tropic.Step.cmp_z q5 (Scale.v G) q3 q7 q1) :)
                                                         exact Classical.byContradiction q51)⟩

def grain (G : Scale) (a b : ℤˢ) (le : a ≤ b)
    (ma : G.Mod a) (mb : G.Mod b) : Grain G :=
  letI := small a b ma mb
  letI : Nonempty (ZSeg a b) := ⟨mk a le_rfl le⟩
  Grain.image (l := by exact fun I => plot_fun fun J r x a_1 => Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J)
    (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto
    (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty a) b) J) a_1)))) (fun i : ZSeg a b => (val i : ℝˢ)) (by
    intro i
    have l : (a:ℝˢ) ≤ val i := by exact_mod_cast lo i
    have r : (val i : ℝˢ) ≤ b := by exact_mod_cast hi i
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hintCast (val i)
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Step.two q5
     let q8 := Tropic.Step.one q5
     have q10 := fun (q7 : Tropic.Good q5 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
     let q12 := Tropic.Op.sub q5 q2 (hintCast b)
     let q13 := Tropic.Op.sub q5 (hintCast a) q2
     let q14 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => hintCast b) (Tropic.fork q5 1 (fun h => q2) fun h => q12)) (Tropic.fork q5 3 (fun h => q8) (Tropic.fork q5 4 (fun h => q13) fun h =>
       hintCast a)) }
     have q15 := Tropic.spot_intro q5 q14 0 (hintCast b) 11 rfl rfl
     have q18 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
     have q22 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.radd q5 q14 q13 _ (@Tropic.spot_intro q5 q14 4 q13 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) _ _
       (@Tropic.spot_intro q5 q14 5 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q2)) _ (@Tropic.Lin.radd q5 q14 q12 _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) _ _ q15 q2 _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl)
       (@Tropic.Op.subRow q5 q2 _)))
     have q23 := Tropic.spot_intro q5 q14 5 (hintCast a) 11 rfl rfl
     have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) _ _ q15 _ _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) (Tropic.Op.subRow q5 q2 (hintCast b))
     have q40 := @Iff.mp _ (Tropic.Good q5 true true q13) (Tropic.Op.leSub q5 (hintCast a) q2) l
     have q41 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q5 q14 4 q13 11 rfl rfl) q40
     have q52 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
     have q54 := fun (q1 : ¬Scale.Mod G q2) => have q20 := (fun (q3 : Tropic.Cmp q5 q6 q2 (hintCast b)) => have q11 := (Tropic.Step.cmp_link _ _ _ _ q3 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) :);
       have q16 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q5 q14 3 q8 11 rfl rfl) mb q11 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q17 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) _ _ q15 q3 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q19 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 3 q8 11 rfl rfl) _ _
       (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q16 _ q17) q18 :); (Tropic.Mag.finish _ _ q19 :) :); have q31 := (fun (q25 : ¬Tropic.Cmp q5 q6 q2 q12) =>
       have q26 := (Tropic.Lin.ofSmall q5 q14 false q2 true q12 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) q25 :); have q27 := (Tropic.Lin.plus q5 q14 false q2 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q15 q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q26 :); have q29 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q28) _ q27 :);
       (Tropic.Lin.finish _ _ _ _ true _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) _ q29 0 (@Tropic.checked q5 q14 _ 11 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) :) :); have q32 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) :); have q37 := (fun (q24 : Tropic.Promo q5 false q12 (hintCast a)) => have q33 := (Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q24) q32 :);
       have q34 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q5 q14 3 q8 11 rfl rfl) ma q33 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q35 := (Tropic.Mag.plus _ _ _ _ q34 _ (@Tropic.Mag.plus q5 q14 _ _
       (@Tropic.Mag.weak q5 q14 _ q6 q2 _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) q12 _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) (Tropic.Mag.twoMark q5
       (Scale.v G))) _ (@Tropic.Mag.weak q5 q14 _ q6 q12 _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) _ _ q23 (Tropic.Step.promo_cmp _ _ _ _ q24) q32 (Tropic.Mag.twoMark q5 (Scale.v G)))) :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q5 q14 3 q8 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) q1 q10 _ q35 (@Tropic.checked q5 q14 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q36 :) :); have q38 := (Tropic.Lin.ofNotPromo q5 q14 q12 false
       (hintCast a) (Tropic.Pack.spot (Nat.pow 11 5)) q23 q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.spot (Nat.pow 11 5)) q38 :); have q46 := (fun (q43 : Tropic.Good q5 true false q12) =>
       have q44 := (Tropic.Step.sign_zero _ _ q43 (@Iff.mp _ _ (@Tropic.Op.leSub q5 q2 _) r) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) q44 :) :); have q48 := (fun
       (q21 : ¬Tropic.Promo q5 true q12 (hintCast b)) => have q42 := (Tropic.Lin.plus q5 q14 true q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q15 q21) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 4))) q41 :); (Tropic.Lin.finish q5 q14 true q12 false (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 0)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))
       (Tropic.Lin.plus _ _ _ _ _ q39 _ q42) 0 (@Tropic.checked q5 q14 _ 11 rfl rfl) q46 :) :); have q49 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) (Tropic.Mag.rootMark q5 q6) :);
       have q51 := (Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) _ _ q15 q49 q32 (Tropic.Mag.rootMark q5 q6) :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) q20
       (Tropic.Step.cmp_link _ q6 _ _ q49 q32) _ (Tropic.Mag.plus _ _ _ _ q50 _ q51) q52 :); (Tropic.Mag.finish _ _ q53 :)
     exact Classical.byContradiction q54))
set_option maxRecDepth 100000 in
theorem legal_grain (G : Scale) : Legal (@grain G) := by unfold grain; (set_option backward.isDefEq.respectTransparency false in
                                                                                 let q6 := internalSpace Dyn
                                                                                 let q15 := trivialSpace Unit
                                                                                 let q31 := fun (ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) => ↥(Finset.Icc ρ.1.2 ρ.2)
                                                                                 have q92 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                 let q93 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q92 }
                                                                                 let q94 := Tropic.Step.two q93
                                                                                 let q97 := Tropic.Step.one q93
                                                                                 have q99 := fun (q96 : Tropic.Good q93 false false q97) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q96)
                                                                                 let q102 := fun (h : ℕ) => q97
                                                                                 have q184 := instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × ℤ) × ℤ)))
                                                                                 have q193 := @small G
                                                                                 have q249 : (∀ (q194 q195 : Obj.El (fixed ℤ)), Scale.Mod G (hintCast q194) → Scale.Mod G (hintCast q195) → ∀ (q198 : Obj.El (ZSeg q194 q195)), Scale.Mod G
                                                                                   (hintCast (val q198))) := fun (q194 : Obj.El (fixed ℤ)) (q195 : Obj.El (fixed ℤ)) (q196 : Scale.Mod G (hintCast q194)) (q197 : Scale.Mod G (hintCast q195))
                                                                                   (q198 : Obj.El (ZSeg q194 q195)) => let q200 : (Hy ℝ) := hintCast (val q198); let q203 := (Tropic.Op.sub q93 q200 (hintCast q195) :);
                                                                                   let q204 := (Tropic.Op.sub q93 (hintCast q194) q200 :); have q205 := (Tropic.spot_intro q93
                                                                                   ({ base := 11, env := Tropic.fork q93 2 (Tropic.fork q93 0 (fun h => hintCast q195) (Tropic.fork q93 1 (fun h => q200) fun h => q203))
                                                                                        (Tropic.fork q93 3 q102 (Tropic.fork q93 4 (fun h => q204) fun h => hintCast q194)) }) 0 (hintCast q195) 11 rfl rfl :);
                                                                                   have q206 := (Tropic.spot_intro q93 ({ base := 11, env := Tropic.fork q93 2 (Tropic.fork q93 0 (fun h => hintCast q195) (Tropic.fork q93 1 (fun h => q200)
                                                                                                                            fun h => q203)) (Tropic.fork q93 3 q102 (Tropic.fork q93 4 (fun h => q204) fun h =>
                                                                                   hintCast q194)) }) 3 q97 11 rfl rfl :); have q212 := (Tropic.Lin.ofZero _ _ true q203 _ (@Tropic.Lin.rzPlus q93 _ _ (@Tropic.Lin.radd q93 _ q204 _
                                                                                   (@Tropic.spot_intro q93 _ 4 q204 11 rfl rfl) q200 _ (@Tropic.spot_intro q93 _ 1 q200 11 rfl rfl) _ _ (@Tropic.spot_intro q93 _ 5 _ 11 rfl rfl)
                                                                                   (@Tropic.Op.subRow q93 _ q200)) _ (@Tropic.Lin.radd q93 _ q203 _ (@Tropic.spot_intro q93 _ 2 q203 11 rfl rfl) _ _ q205 q200 _
                                                                                   (@Tropic.spot_intro q93 _ 1 q200 11 rfl rfl) (@Tropic.Op.subRow q93 q200 _))) :); have q215 := (Tropic.Lin.ofZero _ _ false q200 _
                                                                                   (@Tropic.Lin.radd q93 _ q203 _ (@Tropic.spot_intro q93 _ 2 q203 11 rfl rfl) _ _ q205 q200 _ (@Tropic.spot_intro q93 _ 1 q200 11 rfl rfl)
                                                                                   (@Tropic.Op.subRow q93 q200 _)) :); have q217 := (Tropic.spot_intro q93
                                                                                   ({ base := 11, env := Tropic.fork q93 2 (Tropic.fork q93 0 (fun h => hintCast q195) (Tropic.fork q93 1 (fun h => q200) fun h => q203))
                                                                                        (Tropic.fork q93 3 q102 (Tropic.fork q93 4 (fun h => q204) fun h => hintCast q194)) }) 2 q203 11 rfl rfl :); have q228 := (Tropic.spot_intro q93
                                                                                   ({ base := 11, env := Tropic.fork q93 2 (Tropic.fork q93 0 (fun h => hintCast q195) (Tropic.fork q93 1 (fun h => q200) fun h => q203))
                                                                                        (Tropic.fork q93 3 q102 (Tropic.fork q93 4 (fun h => q204) fun h => hintCast q194)) }) 5 (hintCast q194) 11 rfl rfl :);
                                                                                   have q230 := (@hintCast_le _ _ _ Real.instIsStrictOrderedRing q194 (val q198) :); have q231 := (cast (Eq.symm (propext q230)) (@lo q194 q195 q198) :);
                                                                                   have q232 := (@Iff.mp _ (Tropic.Good q93 true true q204) (Tropic.Op.leSub q93 (hintCast q194) q200) q231 :); have q233 := (Tropic.spot_intro q93
                                                                                   ({ base := 11, env := Tropic.fork q93 2 (Tropic.fork q93 0 (fun h => hintCast q195) (Tropic.fork q93 1 (fun h => q200) fun h => q203))
                                                                                        (Tropic.fork q93 3 q102 (Tropic.fork q93 4 (fun h => q204) fun h => hintCast q194)) }) 4 q204 11 rfl rfl :);
                                                                                   have q236 := (@hintCast_le _ _ _ Real.instIsStrictOrderedRing (val q198) q195 :); have q237 := (cast (Eq.symm (propext q236)) (@hi q194 q195 q198) :);
                                                                                   have q238 := (@Iff.mp _ (Tropic.Good q93 true true q203) (Tropic.Op.leSub q93 q200 (hintCast q195)) q237 :); have q244 := (Tropic.spot_intro q93
                                                                                   ({ base := 11, env := Tropic.fork q93 2 (Tropic.fork q93 0 (fun h => hintCast q195) (Tropic.fork q93 1 (fun h => q200) fun h => q203))
                                                                                        (Tropic.fork q93 3 q102 (Tropic.fork q93 4 (fun h => q204) fun h => hintCast q194)) }) 1 q200 11 rfl rfl :); have q246 := (Tropic.checked q93
                                                                                   ({ base := 11, env := Tropic.fork q93 2 (Tropic.fork q93 0 (fun h => hintCast q195) (Tropic.fork q93 1 (fun h => q200) fun h => q203))
                                                                                        (Tropic.fork q93 3 q102 (Tropic.fork q93 4 (fun h => q204) fun h => hintCast q194)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                   (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap
                                                                                   (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 11 2)))))) 11 rfl rfl :); have q248 := (fun (q199 : ¬Scale.Mod G q200) => have q210 := (fun (q201 : Tropic.Cmp q93 q94 q200 (hintCast q195)) =>
                                                                                   have q202 := (Tropic.Step.cmp_link _ _ _ _ q201 (Tropic.Step.cmp_z q93 (Scale.v G) q200 q97 q199) :);
                                                                                   have q207 := (Tropic.Mag.weak _ _ _ _ _ _ q205 _ _ q206 q197 q202 (Tropic.Mag.rootMark q93 (Scale.v G)) :); have q208 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                   (@Tropic.spot_intro q93 _ 1 q200 11 rfl rfl) _ _ q205 q201 (Tropic.Step.cmp_z q93 (Scale.v G) q200 q97 q199) (Tropic.Mag.twoMark q93 (Scale.v G)) :);
                                                                                   have q209 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q93 _ 3 q97 11 rfl rfl) _ _ (@Tropic.spot_intro q93 _ 1 q200 11 rfl rfl) q199 q99 _
                                                                                   (Tropic.Mag.plus _ _ _ _ q207 _ q208) (@Tropic.checked q93 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q209 :) :);
                                                                                   have q216 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q205 q210 :); have q221 := (fun (q214 : ¬Tropic.Cmp q93 q94 q200 q203) =>
                                                                                   have q218 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q217 q214 :); have q219 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 11 0))) q216 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q218 :); (Tropic.Lin.finish _ _ _ _ true _
                                                                                   (@Tropic.spot_intro q93 _ 1 q200 11 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q215 _ q219) 0 (@Tropic.checked q93 _ _ 11 rfl rfl) (Tropic.Step.cmp_z q93
                                                                                   (Scale.v G) q200 q97 q199) :) :); have q222 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q221) (Tropic.Step.cmp_z q93
                                                                                   (Scale.v G) q200 q97 q199) :); have q227 := (fun (q213 : Tropic.Promo q93 false q203 (hintCast q194)) => have q223 := (Tropic.Step.cmp_link _ q94 _ _
                                                                                   (Tropic.Step.promo_cmp _ _ _ _ q213) q222 :); have q224 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q93 _ 5 _ 11 rfl rfl) _ _ q206 q196 q223
                                                                                   (Tropic.Mag.rootMark q93 (Scale.v G)) :); have q225 := (Tropic.Mag.plus _ _ _ _ q224 _ (@Tropic.Mag.plus q93 _ _ _ (@Tropic.Mag.weak q93 _ _ q94 q200 _
                                                                                   (@Tropic.spot_intro q93 _ 1 q200 11 rfl rfl) q203 _ q217 (Classical.byContradiction q221) (Tropic.Step.cmp_z q93 (Scale.v G) q200 q97 q199)
                                                                                   (Tropic.Mag.twoMark q93 (Scale.v G))) _ (@Tropic.Mag.weak q93 _ _ q94 q203 _ q217 _ _ (@Tropic.spot_intro q93 _ 5 _ 11 rfl rfl)
                                                                                   (Tropic.Step.promo_cmp _ _ _ _ q213) q222 (Tropic.Mag.twoMark q93 (Scale.v G)))) :); have q226 := (Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _
                                                                                   (@Tropic.spot_intro q93 _ 1 q200 11 rfl rfl) q199 q99 _ q225 (@Tropic.checked q93 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q226 :) :);
                                                                                   have q229 := (Tropic.Lin.plus _ _ _ _ _ q212 (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q228 q227) :); have q240 := (fun
                                                                                   (q235 : Tropic.Good q93 true false q203) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q221) (Tropic.Step.cmp_z q93 (Scale.v G) q200 q97 q199)
                                                                                   (Tropic.Step.sign_zero _ _ q235 q238) :); have q242 := (fun (q211 : ¬Tropic.Promo q93 true q203 (hintCast q195)) => have q234 := (Tropic.Lin.plus _ _ _ _
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (@Tropic.Lin.ofNotPromo q93 _ q203 _ _ _ q205 q211) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                                                                                   (Tropic.Lin.ofGood _ _ _ q203 _ _ _ q233 q232) :); (Tropic.Lin.finish q93
                                                                                   ({ base := 11, env := Tropic.fork q93 2 (Tropic.fork q93 0 (fun h => hintCast q195) (Tropic.fork q93 1 (fun h => q200) fun h => q203))
                                                                                        (Tropic.fork q93 3 q102 (Tropic.fork q93 4 (fun h => q204) fun h => hintCast q194)) }) true q203 false (Tropic.Pack.spot (Nat.pow 11 2))
                                                                                   (@Tropic.spot_intro q93 _ 2 q203 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                   (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.spot
                                                                                   (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))
                                                                                   (Tropic.Lin.plus _ _ _ _ _ q229 _ q234) 0 (@Tropic.checked q93 _ _ 11 rfl rfl) q240 :) :); have q243 := (Tropic.Step.promo_cmp _ _ _ _
                                                                                   (Classical.byContradiction q242) :); have q245 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q93 _ q94 q94 q200 _ q244 q203 _ q217
                                                                                   (Classical.byContradiction q221) (Tropic.Step.cmp_z q93 (Scale.v G) q200 q97 q199) (@Tropic.Mag.rootMark q93 q94)) _
                                                                                   (@Tropic.Mag.weak q93 _ q94 q94 q203 _ q217 _ _ q205 q243 q222 (@Tropic.Mag.rootMark q93 q94)) :);
                                                                                   have q247 := (Tropic.Mag.forceOut _ _ _ _ _ _ q205 _ _ q244 q210 (Tropic.Step.cmp_link _ q94 _ _ q243 q222) _ q245 q246 :);
                                                                                   (Tropic.Mag.finish _ _ q247 :) :); (Classical.byContradiction q248 :)
                                                                                 let q254 := Space.hom q15 (Space.hom q15 q6)
                                                                                 let q257 := Space.hom q15 q254
                                                                                 exact fun (q1 : Probe) => have q259 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Obj.El (fixed ℤ)) (q5 : Plot q4) =>
                                                                                   have q256 := (fun (q7 : Probe) (q8 : Obj.El (Arr q7.obj q2.obj)) (q9 : Obj.El q7.obj → Obj.El (fixed ℤ)) (q10 : Plot q9) => have q253 := (fun (q11 : Probe)
                                                                                   (q12 : Obj.El (Arr q11.obj q7.obj)) (q13 : ∀ (j : Obj.El q11.obj), q4 (ieval q8 (ieval q12 j)) ≤ q9 (ieval q12 j)) (q14 : Plot q13) => have q251 := (fun
                                                                                   (q16 : Probe) (q17 : Obj.El (Arr q16.obj q11.obj)) (q18 : ∀ (j : Obj.El q16.obj), Scale.Mod G (hintCast (q4 (ieval q8 (ieval q12 (ieval q17 j))))))
                                                                                   (q19 : Plot q18) => have q192 := (fun (q20 : Probe) (q21 : Obj.El (Arr q20.obj q16.obj)) (q22 : ∀ (j : Obj.El q20.obj), Scale.Mod G (hintCast (q9 (ieval q12
                                                                                   (ieval q17 (ieval q21 j)))))) (q23 : Plot q22) => have q24 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q20 :);
                                                                                   have q25 := (Plot.app (@legal_ieval_const q20.obj q16.obj q21 q20) (plot_id q20) :); have q26 := (Plot.app
                                                                                   (@legal_ieval_const q16.obj q11.obj q17 q20) q25 :); have q27 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q20) q26 :); have q28 := (Plot.app
                                                                                   (@legal_ieval_const q7.obj q2.obj q8 q20) q27 :); have q29 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) q24 (Plot.app (Plot.asLegal q5 q20) q28) :);
                                                                                   have q30 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) q29 (Plot.app (Plot.asLegal q10 q20) q27) :); have q32 := (@Plot.app _ _ _ _ _ _ _ _
                                                                                   (@Grain.legal_image G q20) (fun i => ZSeg (q4 (ieval q8 (ieval q12 (ieval q17 (ieval q21 i))))) (q9 (ieval q12 (ieval q17 (ieval q21 i)))))
                                                                                   (Transfer.Prog.plot_readType _ q31 q30) :); have q34 := (fun (q33 : Obj.El q20.obj) => small _ _ (q18 (ieval q21 q33)) (q22 q33) :);
                                                                                   have q35 := (@Plot.app _ _ _ _ _ _ _ _ q32 q34 (@plot_proof q20 _ q34) :);
                                                                                   have q42 : (∀ (q36 : Obj.El q20.obj), Nonempty (Obj.El (ZSeg (q4 (ieval q8 (ieval q12 (ieval q17 (ieval q21 q36))))) (q9 (ieval q12 (ieval q17
                                                                                     (ieval q21 q36))))))) := (fun (q36 : Obj.El q20.obj) => let q37 := (ieval q17 (ieval q21 q36) :); let q38 := (q4 (ieval q8 (ieval q12 q37)) :);
                                                                                   have q39 := (@le_rfl (Obj.El (fixed ℤ)) instPreorderHy q38 :); have q40 := (q13 q37 :); (@Nonempty.intro (Obj.El (ZSeg q38 (q9 (ieval q12 q37))))
                                                                                   (mk q38 q39 q40) :) :); have q43 := (@Plot.app _ _ _ _ _ _ _ _ q35 q42 (@plot_proof q20 _ q42) :); have q83 := (fun (q44 : Probe) (q45 : Obj.El
                                                                                   (Arr q44.obj q20.obj)) (q46 : (j : Obj.El q44.obj) → Obj.El (ZSeg (q4 (ieval q8 (ieval q12 (ieval q17 (ieval q21 (ieval q45 j)))))) (q9 (ieval q12 (ieval q17
                                                                                   (ieval q21 (ieval q45 j))))))) (q47 : Plot q46) => have q50 := (fun (q48 : Obj.El q44.obj) => @hintCast._proof_1 ℝ Real.instIntCast (val (q46 q48)) :);
                                                                                   have q51 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q44 :);
                                                                                   have q73 : (∀ (q52 : Obj.El q44.obj), Transfer.Prog.Fits (Sigma q31) (fun ρ => ℤ) (fun ρ => ρ.snd.val) (Transfer.Prog.push
                                                                                     ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) q31 (ZSeg (q4 (ieval q8 (ieval q12 (ieval q17 (ieval q21 (ieval q45 q52)))))) (q9 (ieval q12 (ieval q17 (ieval q21
                                                                                     (ieval q45 q52)))))) (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ)
                                                                                     (fixed ℤ) Transfer.Prog.empty (q4 (ieval q8 (ieval q12 (ieval q17 (ieval q21 (ieval q45 q52))))))) (q9 (ieval q12 (ieval q17 (ieval q21
                                                                                     (ieval q45 q52)))))) (q46 q52)) (fixed ℤ)) := (fun (q52 : Obj.El q44.obj) => let q56 := (q4 (ieval q8 (ieval q12 (ieval q17 (ieval q21
                                                                                   (ieval q45 q52))))) :); let q59 := (q9 (ieval q12 (ieval q17 (ieval q21 (ieval q45 q52)))) :); let q64 := (ZSeg q56 q59 :); have q72 := (fun
                                                                                   (q53 : ShelfModel.Stage) => have q70 := (fun (q54 : ShelfModel.Sample → ℤ) (q55 : Rep q53 q56 q54) => have q68 := (fun (q57 : ShelfModel.Sample → ℤ)
                                                                                   (q58 : Rep q53 q59 q57) => have q60 := (Transfer.Prog.rep_readType _ q31 _ _ (@Transfer.Prog.models_push q53 _ _ _ _ q59 _ q57
                                                                                   (@Transfer.Prog.models_push q53 (PUnit.{1}) _ _ _ q56 _ q54 (@Transfer.Prog.models_empty q53) q55) q58) :); have q67 := (fun (q61 : Reidx q53)
                                                                                   (q62 : (i : ShelfModel.Sample) → ↥(Finset.Icc (q54 (q61.run i)) (q57 (q61.run i)))) (q63 : Rep q61.stage (q46 q52) q62) =>
                                                                                   have q65 := (@Transfer.Prog.models_push q61.stage ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) q31 q64 (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ)
                                                                                   (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty q56) q59) (q46 q52) (fun i => ⟨⟨PUnit.unit, (fun i => q54 (q61.run i)) i⟩, (fun i =>
                                                                                   q57 (q61.run i)) i⟩) q62 (@Transfer.Prog.models_push _ _ _ _ _ q59 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q56 _ _
                                                                                   (@Transfer.Prog.models_empty _) (@Rep.reidx q53 _ _ q56 q54 q55 q61)) (@Rep.reidx q53 _ _ q59 q57 q58 q61)) q63 :); have q66 := (Transfer.Prog.fits _
                                                                                   (fun ρ => ℤ) (fun ρ => ρ.2.val) _ (fixed ℤ) _ q65 (@Transfer.tr_std q61.stage Type ℤ) :); (Transfer.doneBase q61.stage _ q66 :) :);
                                                                                   (Transfer.discharge _ _ q64 _ _ q60 q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53 Type ℤ) q68 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                   (@Transfer.tr_std q53 Type ℤ) q70 :) :); (Transfer.doneClose _ _ q72 :) :); have q74 := (Plot.app (@legal_ieval_const q44.obj q20.obj q45 q44)
                                                                                   (plot_id q44) :); have q75 := (Plot.app (@legal_ieval_const q20.obj q16.obj q21 q44) q74 :); have q76 := (Plot.app
                                                                                   (@legal_ieval_const q16.obj q11.obj q17 q44) q75 :); have q77 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q44) q76 :); have q78 := (Plot.app
                                                                                   (@legal_ieval_const q7.obj q2.obj q8 q44) q77 :); have q79 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) q51 (Plot.app (Plot.asLegal q5 q44) q78) :);
                                                                                   have q80 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) q79 (Plot.app (Plot.asLegal q10 q44) q77) :); have q81 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q73
                                                                                   (Transfer.Prog.plot_push _ q31 q80 q47) :); have q82 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => val (q46 i)) q51 q81 :);
                                                                                   (@Transfer.Prog.plot_read _ _ _ _ _ _ q50 q82 :) :); have q84 := (@plot_fun q20 (fun i => Obj.El (ZSeg (q4 (ieval q8 (ieval q12 (ieval q17 (ieval q21 i)))))
                                                                                   (q9 (ieval q12 (ieval q17 (ieval q21 i)))))) (fun i x => Hy ℝ) q6 q6 (fun i => instLawElInternalSpaceDyn (ZSeg (q4 (ieval q8 (ieval q12 (ieval q17
                                                                                   (ieval q21 i))))) (q9 (ieval q12 (ieval q17 (ieval q21 i)))))) (fun i x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i i_1 => hintCast (val i_1)) q83 :);
                                                                                   have q149 : (∀ (q85 : Obj.El q20.obj) (q86 : Obj.El (ZSeg (q4 (ieval q8 (ieval q12 (ieval q17 (ieval q21 q85))))) (q9 (ieval q12 (ieval q17
                                                                                     (ieval q21 q85)))))), Scale.Mod G (hintCast (val q86))) := (fun (q85 : Obj.El q20.obj) => let q87 := (ieval q12 (ieval q17 (ieval q21 q85)) :);
                                                                                   let q88 := (q9 q87 :); let q95 : (Hy ℝ) := hintCast q88; let q103 : (Hy ℝ) := hintCast (q4 (ieval q8 q87));
                                                                                   have q148 : (∀ (q86 : Obj.El (ZSeg (q4 (ieval q8 q87)) q88)), Scale.Mod G (hintCast (val q86))) := (fun (q86 : Obj.El (ZSeg (q4 (ieval q8 q87)) q88)) =>
                                                                                   let q90 : (Hy ℝ) := hintCast (val q86); let q101 := (Tropic.Op.sub q93 q90 q95 :); let q104 := (Tropic.Op.sub q93 q103 q90 :);
                                                                                   have q105 := (Tropic.spot_intro q93 ({ base := 11, env := Tropic.fork q93 2 (Tropic.fork q93 0 (fun h => q95) (Tropic.fork q93 1 (fun h => q90) fun h =>
                                                                                                                            q101)) (Tropic.fork q93 3 q102 (Tropic.fork q93 4 (fun h => q104) fun h => q103)) }) 0 q95 11 rfl rfl :);
                                                                                   have q106 := (Tropic.spot_intro q93 ({ base := 11, env := Tropic.fork q93 2 (Tropic.fork q93 0 (fun h => q95) (Tropic.fork q93 1 (fun h => q90) fun h =>
                                                                                                                            q101)) (Tropic.fork q93 3 q102 (Tropic.fork q93 4 (fun h => q104) fun h => q103)) }) 3 q97 11 rfl rfl :);
                                                                                   have q109 := (Tropic.spot_intro q93 ({ base := 11, env := Tropic.fork q93 2 (Tropic.fork q93 0 (fun h => q95) (Tropic.fork q93 1 (fun h => q90) fun h =>
                                                                                                                            q101)) (Tropic.fork q93 3 q102 (Tropic.fork q93 4 (fun h => q104) fun h => q103)) }) 1 q90 11 rfl rfl :);
                                                                                   have q110 := (Tropic.checked q93 ({ base := 11, env := Tropic.fork q93 2 (Tropic.fork q93 0 (fun h => q95) (Tropic.fork q93 1 (fun h => q90) fun h => q101))
                                                                                                                         (Tropic.fork q93 3 q102 (Tropic.fork q93 4 (fun h => q104) fun h => q103)) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 11 1)))))) 11 rfl rfl :); have q114 := (Tropic.Lin.ofZero _ _ true q101 _ (@Tropic.Lin.rzPlus q93 _ _ (@Tropic.Lin.radd q93 _ q104 _
                                                                                   (@Tropic.spot_intro q93 _ 4 q104 11 rfl rfl) q90 _ q109 q103 _ (@Tropic.spot_intro q93 _ 5 q103 11 rfl rfl) (@Tropic.Op.subRow q93 q103 q90)) _
                                                                                   (@Tropic.Lin.radd q93 _ q101 _ (@Tropic.spot_intro q93 _ 2 q101 11 rfl rfl) q95 _ q105 q90 _ q109 (@Tropic.Op.subRow q93 q90 q95))) :);
                                                                                   have q117 := (Tropic.Lin.ofZero _ _ false q90 _ (@Tropic.Lin.radd q93 _ q101 _ (@Tropic.spot_intro q93 _ 2 q101 11 rfl rfl) q95 _ q105 q90 _ q109
                                                                                   (@Tropic.Op.subRow q93 q90 q95)) :); have q119 := (Tropic.spot_intro q93
                                                                                   ({ base := 11, env := Tropic.fork q93 2 (Tropic.fork q93 0 (fun h => q95) (Tropic.fork q93 1 (fun h => q90) fun h => q101)) (Tropic.fork q93 3 q102
                                                                                   (Tropic.fork q93 4 (fun h => q104) fun h => q103)) }) 2 q101 11 rfl rfl :); have q130 := (Tropic.spot_intro q93
                                                                                   ({ base := 11, env := Tropic.fork q93 2 (Tropic.fork q93 0 (fun h => q95) (Tropic.fork q93 1 (fun h => q90) fun h => q101)) (Tropic.fork q93 3 q102
                                                                                   (Tropic.fork q93 4 (fun h => q104) fun h => q103)) }) 5 q103 11 rfl rfl :); have q132 := (@hintCast_le _ _ _ Real.instIsStrictOrderedRing (q4 (ieval q8 q87))
                                                                                   (val q86) :); have q133 := (@Iff.mp _ (Tropic.Good q93 true true q104) (Tropic.Op.leSub q93 q103 q90) (cast (Eq.symm (propext q132)) (@lo _ q88 q86)) :);
                                                                                   have q134 := (Tropic.spot_intro q93 ({ base := 11, env := Tropic.fork q93 2 (Tropic.fork q93 0 (fun h => q95) (Tropic.fork q93 1 (fun h => q90) fun h =>
                                                                                                                            q101)) (Tropic.fork q93 3 q102 (Tropic.fork q93 4 (fun h => q104) fun h => q103)) }) 4 q104 11 rfl rfl :);
                                                                                   have q137 := (@hintCast_le _ _ _ Real.instIsStrictOrderedRing (val q86) q88 :); have q138 := (@Iff.mp _ (Tropic.Good q93 true true q101)
                                                                                   (Tropic.Op.leSub q93 q90 q95) (cast (Eq.symm (propext q137)) (@hi _ q88 q86)) :); have q145 := (Tropic.checked q93
                                                                                   ({ base := 11, env := Tropic.fork q93 2 (Tropic.fork q93 0 (fun h => q95) (Tropic.fork q93 1 (fun h => q90) fun h => q101)) (Tropic.fork q93 3 q102
                                                                                   (Tropic.fork q93 4 (fun h => q104) fun h => q103)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
                                                                                   (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl :);
                                                                                   have q147 := (fun (q89 : ¬Scale.Mod G q90) => have q112 := (fun (q91 : Tropic.Cmp q93 q94 q90 q95) => have q100 := (Tropic.Step.cmp_link _ _ _ _ q91
                                                                                   (Tropic.Step.cmp_z q93 (Scale.v G) q90 q97 q89) :); have q107 := (Tropic.Mag.weak _ _ _ _ _ _ q105 _ _ q106 (q22 q85) q100 (Tropic.Mag.rootMark q93
                                                                                   (Scale.v G)) :); have q108 := (Tropic.Mag.plus _ _ _ _ q107 _ (@Tropic.Mag.weak q93 _ _ q94 q90 _ (@Tropic.spot_intro q93 _ 1 q90 11 rfl rfl) q95 _ q105 q91
                                                                                   (Tropic.Step.cmp_z q93 (Scale.v G) q90 q97 q89) (@Tropic.Mag.twoMark q93 _)) :);
                                                                                   have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _ q106 _ _ q109 q89 q99 _ q108 q110 :); (Tropic.Mag.finish _ _ q111 :) :);
                                                                                   have q118 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q105 q112 :); have q123 := (fun (q116 : ¬Tropic.Cmp q93 q94 q90 q101) =>
                                                                                   have q120 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q119 q116 :); have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 11 0))) q118 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q120 :); (Tropic.Lin.finish _ _ _ _ true _ q109 _
                                                                                   (Tropic.Lin.plus _ _ _ _ _ q117 _ q121) 0 (@Tropic.checked q93 _ _ 11 rfl rfl) (Tropic.Step.cmp_z q93 (Scale.v G) q90 q97 q89) :) :);
                                                                                   have q124 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q123) (Tropic.Step.cmp_z q93 (Scale.v G) q90 q97 q89) :); have q129 := (fun
                                                                                   (q115 : Tropic.Promo q93 false q101 q103) => have q125 := (Tropic.Step.cmp_link _ q94 _ _ (Tropic.Step.promo_cmp _ _ _ _ q115) q124 :);
                                                                                   have q126 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q93 _ 5 q103 11 rfl rfl) _ _ q106 (q18 (ieval q21 q85)) q125 (Tropic.Mag.rootMark q93
                                                                                   (Scale.v G)) :); have q127 := (Tropic.Mag.plus _ _ _ _ q126 _ (@Tropic.Mag.plus q93 _ _ _ (@Tropic.Mag.weak q93 _ _ q94 q90 _ q109 q101 _ q119
                                                                                   (Classical.byContradiction q123) (Tropic.Step.cmp_z q93 (Scale.v G) q90 q97 q89) (@Tropic.Mag.twoMark q93 _)) _
                                                                                   (@Tropic.Mag.weak q93 _ _ q94 q101 _ q119 q103 _ (@Tropic.spot_intro q93 _ 5 q103 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q115) q124
                                                                                   (@Tropic.Mag.twoMark q93 _))) :); have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _ q106 _ _ q109 q89 q99 _ q127 (@Tropic.checked q93 _ _ 11 rfl rfl) :);
                                                                                   (Tropic.Mag.finish _ _ q128 :) :); have q131 := (Tropic.Lin.plus _ _ _ _ _ q114 (Tropic.Pack.spot (Nat.pow 11 5))
                                                                                   (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q130 q129) :); have q140 := (fun (q136 : Tropic.Good q93 true false q101) => Tropic.Step.cmp_link _ _ _ _
                                                                                   (Classical.byContradiction q123) (Tropic.Step.cmp_z q93 (Scale.v G) q90 q97 q89) (Tropic.Step.sign_zero _ _ q136 q138) :); have q142 := (fun
                                                                                   (q113 : ¬Tropic.Promo q93 true q101 q95) => have q135 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))
                                                                                   (@Tropic.Lin.ofNotPromo q93 _ q101 _ q95 _ q105 q113) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ _ q101 _ _ _ q134 q133) :);
                                                                                   (Tropic.Lin.finish q93 ({ base := 11, env := Tropic.fork q93 2 (Tropic.fork q93 0 (fun h => q95) (Tropic.fork q93 1 (fun h => q90) fun h => q101))
                                                                                                               (Tropic.fork q93 3 q102 (Tropic.fork q93 4 (fun h => q104) fun h => q103)) }) true q101 false (Tropic.Pack.spot (Nat.pow 11 2))
                                                                                   (@Tropic.spot_intro q93 _ 2 q101 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                   (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.spot
                                                                                   (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))
                                                                                   (Tropic.Lin.plus _ _ _ _ _ q131 _ q135) 0 (@Tropic.checked q93 _ _ 11 rfl rfl) q140 :) :); have q143 := (Tropic.Step.promo_cmp _ _ _ _
                                                                                   (Classical.byContradiction q142) :); have q144 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q93 _ q94 q94 q90 _ q109 q101 _ q119
                                                                                   (Classical.byContradiction q123) (Tropic.Step.cmp_z q93 (Scale.v G) q90 q97 q89) (@Tropic.Mag.rootMark q93 q94)) _
                                                                                   (@Tropic.Mag.weak q93 _ q94 q94 q101 _ q119 q95 _ q105 q143 q124 (@Tropic.Mag.rootMark q93 q94)) :);
                                                                                   have q146 := (Tropic.Mag.forceOut _ _ _ _ _ _ q105 _ _ q109 q112 (Tropic.Step.cmp_link _ q94 _ _ q143 q124) _ q144 q145 :);
                                                                                   (Tropic.Mag.finish _ _ q146 :) :); (Classical.byContradiction q147 :) :); (q148 :) :); have q150 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q43 q84) q149
                                                                                   (@plot_proof q20 _ q149) :); have q190 : (∀ (q151 : Obj.El q20.obj) (q152 : Probe), Plot (α := fun (i : Obj.El q152.obj) => Obj.El (ZSeg (q4 (ieval q8
                                                                                                                  (ieval q12 (ieval q17 (ieval q21 q151))))) (q9 (ieval q12 (ieval q17 (ieval q21 q151))))) → Hy ℝ) (S := Space.hom q6 q6) fun
                                                                                                                  (i : Obj.El q152.obj) (i_1 : Obj.El (ZSeg (q4 (ieval q8 (ieval q12 (ieval q17 (ieval q21 q151))))) (q9 (ieval q12 (ieval q17
                                                                                                                  (ieval q21 q151)))))) => hintCast (val i_1)) := (fun (q151 : Obj.El q20.obj) => let q156 := (q4 (ieval q8 (ieval q12
                                                                                   (ieval q17 (ieval q21 q151)))) :); let q157 := (q9 (ieval q12 (ieval q17 (ieval q21 q151))) :); let q158 := (ZSeg q156 q157 :);
                                                                                   let q174 := (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ)
                                                                                   (fixed ℤ) Transfer.Prog.empty q156) q157 :); (fun (q152 : Probe) => have q187 := (fun (q153 : Probe) (q154 : Obj.El (Arr q153.obj q152.obj))
                                                                                   (q155 : Obj.El q153.obj → Obj.El q158) (q159 : Plot q155) => have q162 := (fun (q160 : Obj.El q153.obj) => @hintCast._proof_1 ℝ Real.instIntCast (val
                                                                                   (q155 q160)) :); have q163 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q153 :); have q183 := (fun
                                                                                   (q164 : Obj.El q153.obj) => have q182 := (fun (q165 : ShelfModel.Stage) => have q180 := (fun (q166 : ShelfModel.Sample → ℤ) (q167 : Rep q165 q156 q166) =>
                                                                                   have q178 := (fun (q168 : ShelfModel.Sample → ℤ) (q169 : Rep q165 q157 q168) => have q170 := (Transfer.Prog.rep_readType _ q31 _ _
                                                                                   (@Transfer.Prog.models_push q165 _ _ _ _ q157 _ q168 (@Transfer.Prog.models_push q165 (PUnit.{1}) _ _ _ q156 _ q166
                                                                                   (@Transfer.Prog.models_empty q165) q167) q169) :); have q177 := (fun (q171 : Reidx q165) (q172 : (i : ShelfModel.Sample) → ↥(Finset.Icc (q166 (q171.run i))
                                                                                   (q168 (q171.run i)))) (q173 : Rep q171.stage (q155 q164) q172) => have q175 := (@Transfer.Prog.models_push q171.stage
                                                                                   ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) q31 q158 q174 (q155 q164) (fun i => ⟨⟨PUnit.unit, (fun i => q166 (q171.run i)) i⟩, (fun i => q168 (q171.run i)) i⟩) q172
                                                                                   (@Transfer.Prog.models_push _ _ _ _ _ q157 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q156 _ _ (@Transfer.Prog.models_empty _)
                                                                                   (@Rep.reidx q165 _ _ q156 q166 q167 q171)) (@Rep.reidx q165 _ _ q157 q168 q169 q171)) q173 :); have q176 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ =>
                                                                                   ρ.2.val) _ (fixed ℤ) _ q175 (@Transfer.tr_std q171.stage Type ℤ) :); (Transfer.doneBase q171.stage _ q176 :) :);
                                                                                   (Transfer.discharge _ _ q158 _ _ q170 q177 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q165 Type ℤ) q178 :) :);
                                                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q165 Type ℤ) q180 :) :); (Transfer.doneClose _ _ q182 :) :); have q185 := (Transfer.Prog.plot_push _ q31
                                                                                   (@legal_auto _ _ _ q184 q174 q153) q159 :); have q186 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => val (q155 i)) q163
                                                                                   (@Transfer.Prog.plot_read _ _ _ _ _ _ q183 q185) :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q162 q186 :) :); (@plot_fun q152 (fun i => Obj.El q158)
                                                                                   (fun i x => Hy ℝ) q6 q6 (fun i => instLawElInternalSpaceDyn q158) (fun i x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i i_1 => hintCast
                                                                                   (val i_1)) q187 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ q150 q190 (@plot_proof q20 _ q190) :) :); (@plot_fun q16 (fun i => Scale.Mod G (hintCast (q9 (ieval q12
                                                                                   (ieval q17 i))))) (fun i x => Grain G) q15 q6 (fun i => instLawTrivialSpaceUnit (Scale.Mod G (hintCast (q9 (ieval q12 (ieval q17 i)))))) (fun i x =>
                                                                                   Grain.instLawInternalSpaceDyn) (fun (i : Obj.El q16.obj) => fun (mb : Scale.Mod G (hintCast (q9 (ieval q12 (ieval q17 i))))) => @Grain.image G (ZSeg (q4
                                                                                   (ieval q8 (ieval q12 (ieval q17 i)))) (q9 (ieval q12 (ieval q17 i)))) (q193 (q4 (ieval q8 (ieval q12 (ieval q17 i)))) (q9 (ieval q12 (ieval q17 i)))
                                                                                   (q18 i) mb) (grain._proof_3 (q4 (ieval q8 (ieval q12 (ieval q17 i)))) (q9 (ieval q12 (ieval q17 i))) (q13 (ieval q17 i))) (fun i_1 => hintCast (val i_1))
                                                                                   (q249 (q4 (ieval q8 (ieval q12 (ieval q17 i)))) (q9 (ieval q12 (ieval q17 i))) (q18 i) mb) (grain._proof_2 (q4 (ieval q8 (ieval q12 (ieval q17 i)))) (q9
                                                                                   (ieval q12 (ieval q17 i))))) q192 :) :); (@plot_fun q11 (fun i => Scale.Mod G (hintCast (q4 (ieval q8 (ieval q12 i))))) (fun i x => Scale.Mod G (hintCast (q9
                                                                                   (ieval q12 i))) → Grain G) q15 (Space.hom q15 q6) (fun i => instLawTrivialSpaceUnit (Scale.Mod G (hintCast (q4 (ieval q8 (ieval q12 i)))))) (fun i x =>
                                                                                   instLawForallHom) (fun (i : Obj.El q11.obj) => fun (ma : Scale.Mod G (hintCast (q4 (ieval q8 (ieval q12 i))))) => fun (mb : Scale.Mod G (hintCast (q9
                                                                                   (ieval q12 i)))) => @Grain.image G (ZSeg (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i))) (q193 (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) ma mb)
                                                                                   (grain._proof_3 (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i)) (fun i_1 => hintCast (val i_1)) (q249 (q4 (ieval q8 (ieval q12 i))) (q9
                                                                                   (ieval q12 i)) ma mb) (grain._proof_2 (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)))) q251 :) :); (@plot_fun q7 (fun i => q4 (ieval q8 i) ≤ q9 i)
                                                                                   (fun i x => Scale.Mod G (hintCast (q4 (ieval q8 i))) → Scale.Mod G (hintCast (q9 i)) → Grain G) q15 q254 (fun i => instLawTrivialSpaceUnit (q4
                                                                                   (ieval q8 i) ≤ q9 i)) (fun i x => instLawForallHom) (fun (i : Obj.El q7.obj) => fun (le : q4 (ieval q8 i) ≤ q9 i) => fun (ma : Scale.Mod G (hintCast (q4
                                                                                   (ieval q8 i)))) => fun (mb : Scale.Mod G (hintCast (q9 i))) => @Grain.image G (ZSeg (q4 (ieval q8 i)) (q9 i)) (q193 (q4 (ieval q8 i)) (q9 i) ma mb)
                                                                                   (grain._proof_3 (q4 (ieval q8 i)) (q9 i) le) (fun i_1 => hintCast (val i_1)) (q249 (q4 (ieval q8 i)) (q9 i) ma mb) (grain._proof_2 (q4 (ieval q8 i))
                                                                                   (q9 i))) q253 :) :); (@plot_fun q2 (fun i => Obj.El (fixed ℤ)) (fun i x => q4 i ≤ x → Scale.Mod G (hintCast (q4 i)) → Scale.Mod G
                                                                                   (hintCast x) → Grain G) q6 q257 (fun i => instLawElInternalSpaceDyn (fixed ℤ)) (fun i x => instLawForallHom) (fun (i : Obj.El q2.obj) => fun (b : Obj.El
                                                                                   (fixed ℤ)) => fun (le : q4 i ≤ b) => fun (ma : Scale.Mod G (hintCast (q4 i))) => fun (mb : Scale.Mod G (hintCast b)) => @Grain.image G (ZSeg (q4 i) b) (q193
                                                                                   (q4 i) b ma mb) (grain._proof_3 (q4 i) b le) (fun i_1 => hintCast (val i_1)) (q249 (q4 i) b ma mb) (grain._proof_2 (q4 i) b)) q256 :) :);
                                                                                   (@plot_fun q1 (fun i => Obj.El (fixed ℤ)) (fun i x => (b : Obj.El (fixed ℤ)) → x ≤ b → Scale.Mod G (hintCast x) → Scale.Mod G (hintCast b) → Grain G) q6
                                                                                      (Space.hom q6 q257) (fun i => instLawElInternalSpaceDyn (fixed ℤ)) (fun i x => instLawForallHom) (fun (i : Obj.El q1.obj) => fun (a : Obj.El (fixed ℤ)) =>
                                                                                      fun (b : Obj.El (fixed ℤ)) => fun (le : a ≤ b) => fun (ma : Scale.Mod G (hintCast a)) => fun (mb : Scale.Mod G (hintCast b)) => @Grain.image G (ZSeg a b)
                                                                                      (q193 a b ma mb) (grain._proof_3 a b le) (fun i => hintCast (val i)) (q249 a b ma mb) (grain._proof_2 a b)) q259 :))

theorem mem_grain {G : Scale} {le ma mb} {x : ℝˢ} :
    x ∈ grain G a b le ma mb ↔ ∃ z : ℤˢ, a ≤ z ∧ z ≤ b ∧ (z:ℝˢ) = x := by
  let := small a b ma mb
  let : Nonempty (ZSeg a b) := ⟨mk a le_rfl le⟩
  rw [grain,Grain.mem_image]
  exact ⟨fun ⟨i,h⟩ => ⟨_,lo i,hi i,h⟩, fun ⟨z,l,r,h⟩ => ⟨mk z l r,by simpa⟩⟩
end ZSeg
end NSA

namespace HX.Obj.Flag
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj} {X Y : V.Flag} {a b c d : ℤˢ}

/-- Scores on an integer grid (cuts see only threshold ceilings). -/
def Integral (X : V.Flag) := ∀ t, X.cut (hceil t) = X.cut t

structure ZOn (X : V.Flag) (a b : ℤˢ) : Prop where
  integral : X.Integral
  within : X.Within a b

structure StepCuts (f : ℤˢ → V.Sub) (a b : ℤˢ) : Prop where
  anti : Antitone f
  full : f a = ⊤
  empty : ∀ z, b < z → f z = ⊥

namespace StepCuts
variable {f : ℤˢ → V.Sub} (h : StepCuts f a b)
include h

theorem below {z} (l : z ≤ a) : f z = ⊤ :=
  top_unique (h.full ▸ h.anti l)

theorem grained (l : a ≤ b) (ma : G.Mod a) (mb : G.Mod b) :
    Grained (fun t => f (hceil t)) (ZSeg.grain G a b l ma mb) where
  full k := h.below (hceil_le.mpr (k _ (ZSeg.mem_grain.mpr ⟨_,le_rfl,l,rfl⟩)))
  empty k := h.empty _ (not_le.mp (hceil_le.not.mpr (not_le.mpr
    (k _ (ZSeg.mem_grain.mpr ⟨_,l,le_rfl,rfl⟩)))))
  le {t u} k := by
    rcases le_total (hceil t) a with ha|ha
    · have hu := k _ (ZSeg.mem_grain.mpr ⟨_,le_rfl,l,rfl⟩) (hceil_le.mp ha)
      rw [h.below ha,h.below (hceil_le.mpr hu)]
    · rcases le_or_gt (hceil t) b with hb|hb
      · exact h.anti (hceil_le.mpr
          (k _ (ZSeg.mem_grain.mpr ⟨_,ha,hb,rfl⟩) (le_hceil t)))
      · rw [h.empty _ hb]; exact bot_le

def flag (l : a ≤ b) (ma : G.Mod a) (mb : G.Mod b) (lf : Legal f) : V.Flag :=
  Flag.make (l := by exact fun I => plot_fun fun J r x a => Plot.app (lf J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℤ) (fun ρ => ⌈ρ.2⌉) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
    (legal_auto Transfer.Prog.empty J) a))) _ _ (h.grained l ma mb)

omit h in
set_option maxRecDepth 100000 in
theorem legal_flag : Legal (@flag G κ C) := by unfold flag; (set_option backward.isDefEq.respectTransparency false in
                                                                      let q6 := C.zoneSpace
                                                                      let q11 := internalSpace Dyn
                                                                      let q24 := trivialSpace Unit
                                                                      let q64 := fixed ℝ
                                                                      have q102 := @grained G κ C
                                                                      have q118 := fun {q103 : HX.Obj C} {q104 : NSA.Obj.El (fixed ℤ) → Obj.Sub q103} (q105 : Legal q104) (q106 : Probe) => have q116 := (fun (q107 : Probe) (q108 : NSA.Obj.El
                                                                        (Arr q107.obj q106.obj)) (q109 : NSA.Obj.El q107.obj → NSA.Obj.El q64) (q110 : Plot q109) => have q112 := (fun (q111 : NSA.Obj.El q107.obj) => hceil._proof_1
                                                                        (q109 q111) :); have q113 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q107 :);
                                                                        have q114 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q112 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q113 q110) :); (@Plot.app _ _ _ _ _ _ _ _ (q105 q107) (fun i => hceil
                                                                        (q109 i)) q114 :) :); (@plot_fun q106 (fun i => NSA.Obj.El q64) (fun i x => Obj.Sub q103) q11 q6 (fun i => instLawElInternalSpaceDyn q64) (fun i x =>
                                                                                                 Sub.instLawZoneSpace) (fun i t => q104 (hceil t)) q116 :)
                                                                      let q123 := Space.hom q24 (Space.hom q24 (space C))
                                                                      let q126 := Space.hom q24 q123
                                                                      let q129 := Space.hom q24 q126
                                                                      let q132 := Space.hom q24 q129
                                                                      let q135 := Space.hom (Space.hom q11 q6) q132
                                                                      let q138 := Space.hom q11 q135
                                                                      exact fun (q1 : Probe) => have q140 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) => have q137 := (fun
                                                                        (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El (fixed ℤ)) (q10 : Plot q9) => have q134 := (fun (q12 : Probe) (q13 : NSA.Obj.El
                                                                        (Arr q12.obj q7.obj)) (q14 : NSA.Obj.El q12.obj → NSA.Obj.El (fixed ℤ)) (q15 : Plot q14) => have q131 := (fun (q16 : Probe) (q17 : NSA.Obj.El (Arr q16.obj q12.obj))
                                                                        (q18 : (j : NSA.Obj.El q16.obj) → NSA.Obj.El (fixed ℤ) → Obj.Sub (q4 (ieval q8 (ieval q13 (ieval q17 j))))) (q19 : Plot q18) => have q128 := (fun (q20 : Probe)
                                                                        (q21 : NSA.Obj.El (Arr q20.obj q16.obj)) (q22 : ∀ (j : NSA.Obj.El q20.obj), StepCuts (q18 (ieval q21 j)) (q9 (ieval q13 (ieval q17 (ieval q21 j)))) (q14 (ieval q17
                                                                        (ieval q21 j)))) (q23 : Plot q22) => have q125 := (fun (q25 : Probe) (q26 : NSA.Obj.El (Arr q25.obj q20.obj)) (q27 : ∀ (j : NSA.Obj.El q25.obj), q9 (ieval q13
                                                                        (ieval q17 (ieval q21 (ieval q26 j)))) ≤ q14 (ieval q17 (ieval q21 (ieval q26 j)))) (q28 : Plot q27) => have q122 := (fun (q29 : Probe) (q30 : NSA.Obj.El
                                                                        (Arr q29.obj q25.obj)) (q31 : ∀ (j : NSA.Obj.El q29.obj), Scale.Mod G (hintCast (q9 (ieval q13 (ieval q17 (ieval q21 (ieval q26 (ieval q30 j)))))))) (q32 : Plot q31) =>
                                                                        have q120 := (fun (q33 : Probe) (q34 : NSA.Obj.El (Arr q33.obj q29.obj)) (q35 : ∀ (j : NSA.Obj.El q33.obj), Scale.Mod G (hintCast (q14 (ieval q17 (ieval q21 (ieval q26
                                                                        (ieval q30 (ieval q34 j)))))))) (q36 : Plot q35) => have q101 := (fun (q37 : Probe) (q38 : NSA.Obj.El (Arr q37.obj q33.obj)) (q39 : ∀ (j : NSA.Obj.El q37.obj), Legal
                                                                        (q18 (ieval q21 (ieval q26 (ieval q30 (ieval q34 (ieval q38 j))))))) (q40 : Plot q39) => have q41 := (Plot.app (@legal_ieval_const q37.obj q33.obj q38 q37)
                                                                        (plot_id q37) :); have q42 := (Plot.app (@legal_ieval_const q33.obj q29.obj q34 q37) q41 :); have q43 := (Plot.app (@legal_ieval_const q29.obj q25.obj q30 q37) q42 :);
                                                                        have q44 := (Plot.app (@legal_ieval_const q25.obj q20.obj q26 q37) q43 :); have q45 := (Plot.app (@legal_ieval_const q20.obj q16.obj q21 q37) q44 :);
                                                                        have q46 := (Plot.app (@legal_ieval_const q16.obj q12.obj q17 q37) q45 :); have q47 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q37) q46 :);
                                                                        have q48 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q37) q47 :); have q49 := (Plot.app (@legal_make G κ C q37) (Plot.app (Plot.asLegal q5 q37) q48) :);
                                                                        have q50 := (Plot.app (ZSeg.legal_grain G q37) (Plot.app (Plot.asLegal q10 q37) q47) :); have q51 := (Plot.app q50 (Plot.app (Plot.asLegal q15 q37) q46) :);
                                                                        have q53 := (fun (q52 : NSA.Obj.El q37.obj) => q27 (ieval q30 (ieval q34 (ieval q38 q52))) :); have q54 := (@Plot.app _ _ _ _ _ _ _ _ q51 q53
                                                                        (@plot_proof q37 _ q53) :); have q56 := (fun (q55 : NSA.Obj.El q37.obj) => q31 (ieval q34 (ieval q38 q55)) :); have q57 := (@Plot.app _ _ _ _ _ _ _ _ q54 q56
                                                                        (@plot_proof q37 _ q56) :); have q59 := (fun (q58 : NSA.Obj.El q37.obj) => q35 (ieval q38 q58) :); have q60 := (@Plot.app _ _ _ _ _ _ _ _ q57 q59
                                                                        (@plot_proof q37 _ q59) :); have q77 := (fun (q61 : Probe) (q62 : NSA.Obj.El (Arr q61.obj q37.obj)) (q63 : NSA.Obj.El q61.obj → NSA.Obj.El q64) (q65 : Plot q63) =>
                                                                        have q66 := (Plot.app (@legal_ieval_const q61.obj q37.obj q62 q61) (plot_id q61) :); have q67 := (Plot.app (@legal_ieval_const q37.obj q33.obj q38 q61) q66 :);
                                                                        have q68 := (Plot.app (@legal_ieval_const q33.obj q29.obj q34 q61) q67 :); have q69 := (Plot.app (@legal_ieval_const q29.obj q25.obj q30 q61) q68 :);
                                                                        have q70 := (Plot.app (@legal_ieval_const q25.obj q20.obj q26 q61) q69 :); have q71 := (Plot.app (@legal_ieval_const q20.obj q16.obj q21 q61) q70 :); have q73 := (fun
                                                                        (q72 : NSA.Obj.El q61.obj) => hceil._proof_1 (q63 q72) :); have q74 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q61 :);
                                                                        have q75 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q73 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q74 q65) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                                        (Plot.asLegal q19 q61) q71) (fun i => hceil (q63 i)) q75 :) :); have q78 := (@plot_fun q37 (fun i => NSA.Obj.El q64) (fun i x => Obj.Sub (q4 (ieval q8 (ieval q13
                                                                        (ieval q17 (ieval q21 (ieval q26 (ieval q30 (ieval q34 (ieval q38 i)))))))))) q11 q6 (fun i => instLawElInternalSpaceDyn q64) (fun i x => Sub.instLawZoneSpace)
                                                                        (fun i t => q18 (ieval q21 (ieval q26 (ieval q30 (ieval q34 (ieval q38 i))))) (hceil t)) q77 :); have q82 := (fun (q79 : NSA.Obj.El q37.obj) => have q80 := (q22
                                                                        (ieval q26 (ieval q30 (ieval q34 (ieval q38 q79)))) :); (grained q80 (q27 (ieval q30 (ieval q34 (ieval q38 q79)))) (q31 (ieval q34 (ieval q38 q79))) (q35
                                                                        (ieval q38 q79)) :) :); have q83 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q49 q60) q78) q82 (@plot_proof q37 _ q82) :);
                                                                        have q99 : (∀ (q84 : NSA.Obj.El q37.obj) (q85 : Probe), Plot fun (i : NSA.Obj.El q85.obj) (t : NSA.Obj.El q64) => q18 (ieval q21 (ieval q26 (ieval q30 (ieval q34
                                                                          (ieval q38 q84))))) (hceil t)) := (fun (q84 : NSA.Obj.El q37.obj) => let q96 := (ieval q21 (ieval q26 (ieval q30 (ieval q34 (ieval q38 q84)))) :); (fun
                                                                        (q85 : Probe) => have q95 := (fun (q86 : Probe) (q87 : NSA.Obj.El (Arr q86.obj q85.obj)) (q88 : NSA.Obj.El q86.obj → NSA.Obj.El q64) (q89 : Plot q88) =>
                                                                        have q91 := (fun (q90 : NSA.Obj.El q86.obj) => hceil._proof_1 (q88 q90) :); have q92 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                                        (Option Unit))) Transfer.Prog.empty q86 :); have q93 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q91 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q92 q89) :);
                                                                        (@Plot.app _ _ _ _ _ _ _ _ (q39 q84 q86) (fun i => hceil (q88 i)) q93 :) :); (@plot_fun q85 (fun i => NSA.Obj.El q64) (fun i x => Obj.Sub (q4 (ieval q8 (ieval q13
                                                                        (ieval q17 q96))))) q11 q6 (fun i => instLawElInternalSpaceDyn q64) (fun i x => Sub.instLawZoneSpace) (fun i t => q18 q96 (hceil t)) q95 :) :) :);
                                                                        (@Plot.app _ _ _ _ _ _ _ _ q83 q99 (@plot_proof q37 _ q99) :) :); (@plot_fun q33 (fun i => Legal (q18 (ieval q21 (ieval q26 (ieval q30 (ieval q34 i)))))) (fun i x =>
                                                                        Flag (q4 (ieval q8 (ieval q13 (ieval q17 (ieval q21 (ieval q26 (ieval q30 (ieval q34 i))))))))) q24 (space C) (fun i => instLawTrivialSpaceUnit (Legal (q18 (ieval q21
                                                                        (ieval q26 (ieval q30 (ieval q34 i))))))) (fun i x => instLawSpace) (fun i lf => make (ZSeg.grain G (q9 (ieval q13 (ieval q17 (ieval q21 (ieval q26 (ieval q30
                                                                        (ieval q34 i))))))) (q14 (ieval q17 (ieval q21 (ieval q26 (ieval q30 (ieval q34 i)))))) (q27 (ieval q30 (ieval q34 i))) (q31 (ieval q34 i)) (q35 i)) (fun t => q18
                                                                        (ieval q21 (ieval q26 (ieval q30 (ieval q34 i)))) (hceil t)) (q102 (q22 (ieval q26 (ieval q30 (ieval q34 i)))) (q27 (ieval q30 (ieval q34 i))) (q31 (ieval q34 i))
                                                                        (q35 i)) (q118 lf)) q101 :) :); (@plot_fun q29 (fun i => Scale.Mod G (hintCast (q14 (ieval q17 (ieval q21 (ieval q26 (ieval q30 i))))))) (fun i x => Legal (q18
                                                                        (ieval q21 (ieval q26 (ieval q30 i)))) → Flag (q4 (ieval q8 (ieval q13 (ieval q17 (ieval q21 (ieval q26 (ieval q30 i)))))))) q24 (Space.hom q24 (space C)) (fun i =>
                                                                        instLawTrivialSpaceUnit (Scale.Mod G (hintCast (q14 (ieval q17 (ieval q21 (ieval q26 (ieval q30 i)))))))) (fun i x => instLawForallHom) (fun i mb lf => make
                                                                        (ZSeg.grain G (q9 (ieval q13 (ieval q17 (ieval q21 (ieval q26 (ieval q30 i)))))) (q14 (ieval q17 (ieval q21 (ieval q26 (ieval q30 i))))) (q27 (ieval q30 i)) (q31 i) mb)
                                                                        (fun t => q18 (ieval q21 (ieval q26 (ieval q30 i))) (hceil t)) (q102 (q22 (ieval q26 (ieval q30 i))) (q27 (ieval q30 i)) (q31 i) mb) (q118 lf)) q120 :) :);
                                                                        (@plot_fun q25 (fun i => Scale.Mod G (hintCast (q9 (ieval q13 (ieval q17 (ieval q21 (ieval q26 i))))))) (fun i x => Scale.Mod G (hintCast (q14 (ieval q17 (ieval q21
                                                                        (ieval q26 i))))) → Legal (q18 (ieval q21 (ieval q26 i))) → Flag (q4 (ieval q8 (ieval q13 (ieval q17 (ieval q21 (ieval q26 i))))))) q24 q123 (fun i =>
                                                                        instLawTrivialSpaceUnit (Scale.Mod G (hintCast (q9 (ieval q13 (ieval q17 (ieval q21 (ieval q26 i)))))))) (fun i x => instLawForallHom) (fun i ma mb lf => make
                                                                        (ZSeg.grain G (q9 (ieval q13 (ieval q17 (ieval q21 (ieval q26 i))))) (q14 (ieval q17 (ieval q21 (ieval q26 i)))) (q27 i) ma mb) (fun t => q18 (ieval q21 (ieval q26 i))
                                                                        (hceil t)) (q102 (q22 (ieval q26 i)) (q27 i) ma mb) (q118 lf)) q122 :) :); (@plot_fun q20 (fun i => q9 (ieval q13 (ieval q17 (ieval q21 i))) ≤ q14 (ieval q17
                                                                        (ieval q21 i))) (fun i x => Scale.Mod G (hintCast (q9 (ieval q13 (ieval q17 (ieval q21 i))))) → Scale.Mod G (hintCast (q14 (ieval q17 (ieval q21 i)))) → Legal (q18
                                                                        (ieval q21 i)) → Flag (q4 (ieval q8 (ieval q13 (ieval q17 (ieval q21 i)))))) q24 q126 (fun i => instLawTrivialSpaceUnit (q9 (ieval q13 (ieval q17 (ieval q21 i))) ≤ q14
                                                                        (ieval q17 (ieval q21 i)))) (fun i x => instLawForallHom) (fun i l ma mb lf => make (ZSeg.grain G (q9 (ieval q13 (ieval q17 (ieval q21 i)))) (q14 (ieval q17
                                                                        (ieval q21 i))) l ma mb) (fun t => q18 (ieval q21 i) (hceil t)) (q102 (q22 i) l ma mb) (q118 lf)) q125 :) :); (@plot_fun q16 (fun i => StepCuts (q18 i) (q9 (ieval q13
                                                                        (ieval q17 i))) (q14 (ieval q17 i))) (fun i x => q9 (ieval q13 (ieval q17 i)) ≤ q14 (ieval q17 i) → Scale.Mod G (hintCast (q9 (ieval q13 (ieval q17 i)))) → Scale.Mod G
                                                                        (hintCast (q14 (ieval q17 i))) → Legal (q18 i) → Flag (q4 (ieval q8 (ieval q13 (ieval q17 i))))) q24 q129 (fun i => instLawTrivialSpaceUnit (StepCuts (q18 i) (q9
                                                                        (ieval q13 (ieval q17 i))) (q14 (ieval q17 i)))) (fun i x => instLawForallHom) (fun i h l ma mb lf => make (ZSeg.grain G (q9 (ieval q13 (ieval q17 i))) (q14
                                                                        (ieval q17 i)) l ma mb) (fun t => q18 i (hceil t)) (q102 h l ma mb) (q118 lf)) q128 :) :); (@plot_fun q12 (fun i => NSA.Obj.El (fixed ℤ) → Obj.Sub (q4 (ieval q8
                                                                        (ieval q13 i)))) (fun i x => StepCuts x (q9 (ieval q13 i)) (q14 i) → q9 (ieval q13 i) ≤ q14 i → Scale.Mod G (hintCast (q9 (ieval q13 i))) → Scale.Mod G (hintCast
                                                                        (q14 i)) → Legal x → Flag (q4 (ieval q8 (ieval q13 i)))) (Space.hom q11 q6) q132 (fun i => instLawForallHom) (fun i x => instLawForallHom) (fun i {f} h l ma mb lf =>
                                                                        make (ZSeg.grain G (q9 (ieval q13 i)) (q14 i) l ma mb) (fun t => f (hceil t)) (q102 h l ma mb) (q118 lf)) q131 :) :); (@plot_fun q7 (fun i => NSA.Obj.El (fixed ℤ))
                                                                        (fun i x => {f : NSA.Obj.El (fixed ℤ) → Obj.Sub (q4 (ieval q8 i))} → StepCuts f (q9 i) x → q9 i ≤ x → Scale.Mod G (hintCast (q9 i)) → Scale.Mod G
                                                                        (hintCast x) → Legal f → Flag (q4 (ieval q8 i))) q11 q135 (fun i => instLawElInternalSpaceDyn (fixed ℤ)) (fun i x => instLawForallHom) (fun i {b} {f} h l ma mb lf =>
                                                                        make (ZSeg.grain G (q9 i) b l ma mb) (fun t => f (hceil t)) (q102 h l ma mb) (q118 lf)) q134 :) :); (@plot_fun q2 (fun i => NSA.Obj.El (fixed ℤ)) (fun i x =>
                                                                        {b : NSA.Obj.El (fixed ℤ)} → {f : NSA.Obj.El (fixed ℤ) → Obj.Sub (q4 i)} → StepCuts f x b → x ≤ b → Scale.Mod G (hintCast x) → Scale.Mod G (hintCast b) → Legal f → Flag
                                                                        (q4 i)) q11 q138 (fun i => instLawElInternalSpaceDyn (fixed ℤ)) (fun i x => instLawForallHom) (fun i {a b} {f} h l ma mb lf => make (ZSeg.grain G a b l ma mb) (fun t =>
                                                                        f (hceil t)) (q102 h l ma mb) (q118 lf)) q137 :) :);
                                                                        (@plot_fun q1 (fun i => HX.Obj C) (fun i x => {a b : NSA.Obj.El (fixed ℤ)} → {f : NSA.Obj.El (fixed ℤ) → Obj.Sub x} → StepCuts f a b → a ≤ b → Scale.Mod G
                                                                           (hintCast a) → Scale.Mod G (hintCast b) → Legal f → Flag x) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} q6 q6)) (Space.hom q11 q138) (fun i =>
                                                                           instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i {V} {a b} {f} h l ma mb lf => make (ZSeg.grain G a b l ma mb) (fun t => f (hceil t))
                                                                           (q102 h l ma mb) (q118 lf)) q140 :))

variable {l : a ≤ b} {ma : G.Mod a} {mb : G.Mod b} {lf : Legal f}

theorem cut (t) : (h.flag l ma mb lf).cut t = f (hceil t) := rfl

@[simp] theorem cut_int (z : ℤˢ) : (h.flag l ma mb lf).cut z = f z := by
  rw [h.cut,hceil_coe]

theorem zOn : (h.flag l ma mb lf).ZOn a b where
  integral t := by rw [h.cut_int,h.cut]
  within := {
    low t := h.below (hceil_le.mpr t)
    high t := h.empty _ (not_le.mp (hceil_le.not.mpr (not_le.mpr t))) }

end StepCuts

theorem ZOn.steps (h : X.ZOn a b) : StepCuts (fun z : ℤˢ => X.cut z) a b where
  anti _ _ l := X.antitone (by exact_mod_cast l)
  full := h.within.low le_rfl
  empty _ l := h.within.high (by exact_mod_cast l)

theorem ZOn.on (h : X.ZOn a b) (l : a ≤ b)
    (ma : G.Mod a) (mb : G.Mod b) :
    X.On (ZSeg.grain G a b l ma mb) := by
  have e := h.steps.grained l ma mb
  rwa [show (fun t => X.cut ↑(hceil t)) = X.cut from funext h.integral] at e

theorem ZOn.mono (h : X.ZOn a b) (l : c ≤ a) (r : b ≤ d) :
    X.ZOn c d :=
  ⟨h.integral, h.within.mono (by exact_mod_cast l) (by exact_mod_cast r)⟩

theorem Integral.ext (h : X.Integral) (k : Y.Integral)
    (e : ∀ t : ℤˢ, X.cut t = Y.cut t) : X = Y :=
  Flag.ext fun t => by rw [←h t, ←k t, e]

theorem zOn_const (a : ℤˢ) (m : G.Mod a) : (V.const a m).ZOn a a := by
  refine ⟨fun t => ?_, ⟨?_, ?_⟩⟩
  · simp [cut_const, hceil_le]
  · intro t h; simp [cut_const,h]
  · intro t h; simp [cut_const,not_le.mpr h]

theorem zOn_zero : (0 : V.Flag).ZOn 0 0 := by
  simpa using zOn_const (V := V) 0 (by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                   have q4 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                                   have q6 := fun (q1 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q3 (Scale.v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                                                   exact Classical.byContradiction q6))

theorem Integral.add (h : X.Integral) (k : Y.Integral) : (X+Y).Integral := by
  intro t
  apply le_antisymm ((X+Y).antitone (le_hceil t))
  apply cut_add_le.mpr
  intro u v l
  rw [← h u, ← k v]
  apply le_cut_add
  rw [← hintCast_add]
  exact_mod_cast hceil_le.mpr (show t ≤ (((hceil u + hceil v) : ℤˢ) : ℝˢ) by
    push_cast; exact l.trans (add_le_add (le_hceil u) (le_hceil v)))

theorem ZOn.add (h : X.ZOn a b) (k : Y.ZOn c d) : (X+Y).ZOn (a+c) (b+d) :=
  ⟨h.integral.add k.integral, by push_cast; exact h.within.add k.within⟩

theorem ZOn.add_cut (h : X.ZOn a b) [G.Small (ZSeg a b)] (l : a ≤ b) (Y : V.Flag)
    (t : ℤˢ) :
    (X+Y).cut t = ⋁ₕ i : ZSeg a b, X.cut (ZSeg.val i) ⊓ Y.cut (t - ZSeg.val i : ℤˢ) := by
  apply le_antisymm
  · apply cut_add_le.mpr
    intro u v e
    by_cases high : (b : ℝˢ) < u
    · rw [h.within.high high, bot_inf_eq]
      exact bot_le
    let i := ZSeg.mk (max a (hceil u)) (le_max_left ..)
      (max_le l (hceil_le.mpr (le_of_not_gt high)))
    refine le_trans ?_ (Sub.le_join _ i)
    simp only [i,ZSeg.val_mk]
    apply inf_le_inf
    · rcases le_total a (hceil u) with ha|ha
      · rw [max_eq_right ha,h.integral u]
      · rw [max_eq_left ha,h.within.low le_rfl]; exact le_top
    · apply Y.antitone
      rw [hintCast_sub,sub_le_iff_le_add']
      exact e.trans (add_le_add (hceil_le.mp (le_max_right ..)) le_rfl)
  · exact Sub.join_le (hU := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (legal_cut J) (legal_auto V J)) (legal_auto X J))
                                  (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read
                                  ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto
                                  (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty a) b) J) a_1)))))) (Plot.app (Plot.app (Plot.app (legal_cut J)
      (legal_auto V J)) (legal_auto Y J)) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read
      ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty t) J)
      (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto
      (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty a) b) J) a_1)))))))) (fun i => le_cut_add (by push_cast; apply le_of_eq; ring))


/-- Floor the scores. -/
def zfloor (X : V.Flag) : V.Flag :=
  X.rescore (l := by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J)
    (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℤ) (fun ρ => ⌊ρ.2⌋) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) a)))) (fun t => hfloor t)
    (by unfold Monotone; (suffices q0 : ∀ ⦃x12 : ℝ⦄, ∀ ⦃x13 : ℝ⦄, (@LE.le ℝ Real.instPreorder.toLE x12 x13) → @LE.le ℝ Real.instPreorder.toLE (Int.cast ⌊x12⌋) (Int.cast ⌊x13⌋) from (by
                             set_option backward.isDefEq.respectTransparency false in
                             have q24 := fun (q1 : NSA.Obj.El (fixed ℝ)) (q2 : Reidx ShelfModel.Stage.first) (q3 : ShelfModel.Sample → ℝ) (q4 : NSA.Rep q2.stage q1 q3) => have q12 := (@hintCast._proof_1 ℝ Real.instIntCast (hfloor q1) :);
                               have q22 := (fun (q5 : NSA.Obj.El (fixed ℝ)) (q6 : Reidx q2.stage) (q7 : ShelfModel.Sample → ℝ) (q8 : NSA.Rep q6.stage q5 q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q1 _ (fun i =>
                               q3 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q4 q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q5 _ q7 q9 q8 :); have q11 := (Transfer.Prog.tr_readProp _
                               (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q10 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (hfloor._proof_1 q1) _ q9 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hfloor q1) _ (fun i => ⌊q3
                               (q6.run i)⌋) (@Transfer.Prog.models_empty q6.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (hfloor q1)) _ (fun i => Int.cast ⌊q3 (q6.run i)⌋)
                               (@Transfer.Prog.models_empty q6.stage) (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q14) :); have q16 := (@hintCast._proof_1 ℝ Real.instIntCast (hfloor q5) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                               (fixed ℝ) _ q5 _ q7 (@Transfer.Prog.models_empty q6.stage) q8 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (hfloor._proof_1 q5) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _
                               (hfloor q5) _ (fun i => ⌊q7 i⌋) (@Transfer.Prog.models_empty q6.stage) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (hfloor q5)) _ (fun i => Int.cast ⌊q7 i⌋) q15
                               (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q19) :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q20 :); (Transfer.tr_arrow _ _ _ _ q11 q21 :) :);
                               (Transfer.tr_all _ _ (fun ⦃b : NSA.Obj.El (fixed ℝ)⦄ => q1 ≤ b → LE.le (α := NSA.Obj.El (fixed ℝ)) (hintCast (hfloor q1)) (hintCast (hfloor b))) (fun (i : ShelfModel.Sample) ⦃b : ℝ⦄ => q3 i ≤ b → LE.le
                                  (α := ℝ) (Int.cast ⌊q3 i⌋) (Int.cast ⌊b⌋)) (@Transfer.tr_std q2.stage Type ℝ) q22 :)
                             have q25 := Transfer.tr_all _ _ (fun ⦃a : NSA.Obj.El (fixed ℝ)⦄ => ∀ ⦃b : NSA.Obj.El (fixed ℝ)⦄, a ≤ b → LE.le (α := NSA.Obj.El (fixed ℝ)) (hintCast (hfloor a)) (hintCast (hfloor b))) (fun
                               (i : ShelfModel.Sample) ⦃a : ℝ⦄ => ∀ ⦃b : ℝ⦄, a ≤ b → LE.le (α := ℝ) (Int.cast ⌊a⌋) (Int.cast ⌊b⌋)) (@Transfer.tr_std ShelfModel.Stage.first Type ℝ) q24
                             exact Transfer.finish _ _ q25 (fun (q26 : ShelfModel.Sample) => q0))); intros; gcongr)
    (by
      intro t h
      have : (hfloor t : ℝˢ) ≤ t ∧ t < (hfloor t : ℝˢ) + 1 := by
        (suffices q0 : ∀ ⦃t : ℝ⦄, Int.cast ⌊t⌋ ≤ t ∧ t < Int.cast ⌊t⌋ + 1 from (by
            set_option backward.isDefEq.respectTransparency false in
            have q11 := @instAddHy._proof_1 ℝ Real.instAdd (hintCast (hfloor t)) 1
            have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : NSA.Rep q1 t q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ t _ q2 (@Transfer.Prog.models_empty q1) q3 :);
              have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (hfloor._proof_1 t) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hfloor t) _ (fun i => ⌊q2 i⌋) (@Transfer.Prog.models_empty q1) q5 :);
              have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast (hfloor t)) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (hfloor t)) _ (fun i => Int.cast ⌊q2 i⌋)
              (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ t _ q2 q8 q3 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9 :);
              have q12 := (Transfer.Prog.rep_read _ _ _ _ _ q11 _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q8 (@Transfer.tr_std q1 ℝ _)) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (hfloor t) + 1) _
              (fun i => Int.cast ⌊q2 i⌋ + 1) q4 q12 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q13 :); have q16 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q10 q14) (fun (q15 : ShelfModel.Sample) => @q0
              (q2 q15)) :); (Transfer.doneBase q1 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q17 :)
            exact Transfer.doneClose _ _ q19); clear t h; intro t); exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
      (set_option backward.isDefEq.respectTransparency false in
       let q2 : (Hy ℝ) := hintCast (hfloor t)
       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
       let q6 := Tropic.Step.one q5
       have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
       let q10 := Tropic.Step.two q5
       let q11 := q2 + 1
       let q12 := Tropic.Op.sub q5 q11 t
       let q13 := Tropic.Op.sub q5 q2 t
       let q14 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => q12)) (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h => t) fun h => q13)) }
       have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 1 q2 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 q11 13 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11)
       have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 2 q12 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 t 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 q11 13 rfl rfl) (Tropic.Op.subRow q5 q11 t)
       have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
       have q36 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.radd q5 q14 q13 _ (@Tropic.spot_intro q5 q14 5 q13 13 rfl rfl) t _ (Tropic.spot_intro q5 q14 4 t 13 rfl rfl) q2 _
         (Tropic.spot_intro q5 q14 1 q2 13 rfl rfl) (@Tropic.Op.subRow q5 q2 t)) _ (@Tropic.Lin.rzPlus q5 q14 _ q15 _ (@Tropic.Lin.rzNeg q5 q14 _ q16)))
       have q38 := @Iff.mp _ (Tropic.Good q5 true true q13) (Tropic.Op.leSub q5 q2 t) (@And.left _ _ this)
       have q39 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q5 q14 5 q13 13 rfl rfl) q38
       have q43 := fun (q41 : Tropic.Good q5 true true q12) => Iff.mp (Tropic.Op.ltNot q5 t q11) (@And.right _ _ this) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q11 t) q41)
       have q45 := fun (q35 : ¬Tropic.Cmp q5 q10 q12 q6) => have q37 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q14 0 q6 13 rfl rfl) q35 :); have q40 := (Tropic.Lin.plus q5 q14 true q12 (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 13 0))) q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q39 :);
         (Tropic.Lin.finish q5 q14 true q12 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q5 q14 2 q12 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
            (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.spot (Nat.pow 13 0)))
            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot
            (Nat.pow 13 3))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q40) 0
            (@Tropic.checked q5 q14 _ 13 rfl rfl) q43 :)
       have q49 := fun (q46 : Tropic.Good q5 false false q12) => have q47 := (@Iff.mpr _ (Tropic.Good q5 true true q12) (Tropic.Op.leSub q5 q11 t) (Tropic.Step.of_zero _ _ true q46) :);
         (Iff.mp (Tropic.Op.ltNot q5 t q11) (And.right this) q47 :)
       have q50 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 2 q12 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 q6 13 rfl rfl) (Classical.byContradiction q45) q49 (Tropic.Mag.twoMark q5 (Scale.v G))
       have q51 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
       have q53 := fun (q1 : ¬Scale.Mod G q2) => have q20 := (fun (q18 : Tropic.Cmp q5 q10 q2 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 q14 _ _ q6 _ (Tropic.spot_intro q5 q14 0 q6 13 rfl rfl) q2 _
         (Tropic.spot_intro q5 q14 1 q2 13 rfl rfl) q1 q8 _ (@Tropic.Mag.weak q5 q14 _ q10 q2 _ (Tropic.spot_intro q5 q14 1 q2 13 rfl rfl) q6 _ (Tropic.spot_intro q5 q14 0 q6 13 rfl rfl) q18 (@Tropic.Step.cmp_z q5 _ q2 q6 q1)
         (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 q14 _ 13 rfl rfl)) :); have q21 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q14 0 q6 13 rfl rfl) q20 :); have q22 := (Tropic.Lin.plus _ _ _ _ _
         (Tropic.Lin.ofZero _ _ false q2 _ q17) (Tropic.Pack.spot (Nat.pow 13 0)) q21 :); have q28 := (fun (q23 : Tropic.Cmp q5 q10 q2 t) => have q24 := (Tropic.Step.cmp_link _ _ _ _ q23 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :);
         have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 4 t 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 q6 13 rfl rfl) h q24 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _
         (Tropic.spot_intro q5 q14 1 q2 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 t 13 rfl rfl) q23 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q5 q14 0 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q2 13 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q25 _ q26) (@Tropic.checked q5 q14 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q27 :) :);
         have q29 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q14 4 t 13 rfl rfl) q28 :); have q33 := (fun (q9 : ¬Tropic.Cmp q5 q10 q2 q12) => have q30 := (Tropic.Lin.ofSmall _ _ false _ true _ _
         (Tropic.spot_intro q5 q14 2 q12 13 rfl rfl) q9 :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q30 :);
         (Tropic.Lin.finish q5 q14 false q2 true (Tropic.Pack.spot (Nat.pow 13 1)) (@Tropic.spot_intro q5 _ 1 q2 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 4)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))
         (Tropic.Lin.plus _ _ _ _ _ q22 _ q31) 0 (@Tropic.checked q5 q14 _ 13 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q2 13 rfl rfl) _ _
         (Tropic.spot_intro q5 q14 2 q12 13 rfl rfl) (Classical.byContradiction q33) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q5 q14 0 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q2 13 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q34 _ q50) q51 :); (Tropic.Mag.finish _ _ q52 :)
       exact Classical.byContradiction q53))

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem legal_zfloor : Legal (@zfloor G κ C) := by unfold zfloor; (set_option backward.isDefEq.respectTransparency false in
                                                                            let q15 := fixed ℝ
                                                                            have q51 := fun (q28 : NSA.Obj.El q15) (q29 : Reidx ShelfModel.Stage.first) (q30 : ShelfModel.Sample → ℝ) (q31 : NSA.Rep q29.stage q28 q30) =>
                                                                              have q39 := (@hintCast._proof_1 ℝ Real.instIntCast (hfloor q28) :); have q49 := (fun (q32 : NSA.Obj.El q15) (q33 : Reidx q29.stage) (q34 : ShelfModel.Sample → ℝ)
                                                                              (q35 : NSA.Rep q33.stage q32 q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ q28 _ (fun i => q30 (q33.run i))
                                                                              (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q31 q33) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ q32 _ q34 q36 q35 :);
                                                                              have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q37 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (hfloor._proof_1 q28) _ q36 :);
                                                                              have q41 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hfloor q28) _ (fun i => ⌊(fun i => q30 (q33.run i)) i⌋)
                                                                              (@Transfer.Prog.models_empty q33.stage) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ ((fun t => hintCast (hfloor t)) q28) _ (fun i =>
                                                                              Int.cast ⌊(fun i => q30 (q33.run i)) i⌋) (@Transfer.Prog.models_empty q33.stage) (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q41) :);
                                                                              have q43 := (@hintCast._proof_1 ℝ Real.instIntCast (hfloor q32) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ q32 _ q34
                                                                              (@Transfer.Prog.models_empty q33.stage) q35 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (hfloor._proof_1 q32) _ q44 :);
                                                                              have q46 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hfloor q32) _ (fun i => ⌊q34 i⌋) (@Transfer.Prog.models_empty q33.stage) q45 :);
                                                                              have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ ((fun t => hintCast (hfloor t)) q32) _ (fun i => Int.cast ⌊q34 i⌋) q42
                                                                              (Transfer.Prog.rep_read _ _ _ _ _ q43 _ q46) :); have q48 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q47 :);
                                                                              (Transfer.tr_arrow _ _ _ _ q38 q48 :) :); (Transfer.tr_all _ _ (fun ⦃b : NSA.Obj.El q15⦄ => q28 ≤ b → LE.le (α := NSA.Obj.El q15) ((fun (t : NSA.Obj.El q15) =>
                                                                                                                           (hintCast (hfloor t) : Hy ℝ)) q28) ((fun (t : NSA.Obj.El q15) => (hintCast (hfloor t) : Hy ℝ)) b)) (fun
                                                                                                                           (i : ShelfModel.Sample) ⦃b : ℝ⦄ => q30 i ≤ b → LE.le (α := ℝ) (Int.cast ⌊q30 i⌋) (Int.cast ⌊b⌋))
                                                                                                                           (@Transfer.tr_std q29.stage Type ℝ) q49 :)
                                                                            have q52 := Transfer.tr_all _ _ (fun ⦃a : NSA.Obj.El q15⦄ => ∀ ⦃b : NSA.Obj.El q15⦄, a ≤ b → LE.le (α := NSA.Obj.El q15) ((fun (t : NSA.Obj.El q15) => (hintCast
                                                                              (hfloor t) : Hy ℝ)) a) ((fun (t : NSA.Obj.El q15) => (hintCast (hfloor t) : Hy ℝ)) b)) (fun (i : ShelfModel.Sample) ⦃a : ℝ⦄ => ∀ ⦃b : ℝ⦄, a ≤ b → LE.le (α := ℝ)
                                                                              (Int.cast ⌊a⌋) (Int.cast ⌊b⌋)) (@Transfer.tr_std ShelfModel.Stage.first Type ℝ) q51
                                                                            have q57 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ Real.instIsOrderedAddMonoid
                                                                            have q59 := fun (q53 : ShelfModel.Sample) ⦃q54 : ℝ⦄ ⦃q55 : ℝ⦄ (q56 : q54 ≤ q55) => @Int.cast_mono _ _ _ q57 Real.instZeroLEOneClass _ _
                                                                              (@Int.floor_mono _ _ _ _ _ _ q56)
                                                                            have q60 := @id (Monotone (β := NSA.Obj.El q15) fun (t : NSA.Obj.El q15) => hintCast (hfloor t)) (Transfer.finish _ _ q52 q59)
                                                                            have q69 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                            let q70 : Tropic.Kit := { K := NSA.Obj.El q15, field := instFieldHy, order := instLinearOrderHy, strict := q69 }
                                                                            let q71 := Tropic.Step.one q70
                                                                            have q73 := fun (q68 : Tropic.Good q70 false false q71) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q68)
                                                                            let q75 := Tropic.Step.two q70
                                                                            have q140 : (∀ ⦃q64 : NSA.Obj.El q15⦄, Scale.Mod G q64 → Scale.Mod G (hintCast (hfloor q64))) := fun ⦃q64 : NSA.Obj.El q15⦄ (q65 : Scale.Mod G q64) =>
                                                                              let q67 : (Hy ℝ) := hintCast (hfloor q64); let q76 := (q67 + 1 :); let q77 := (Tropic.Op.sub q70 q76 q64 :); let q78 := (Tropic.Op.sub q70 q67 q64 :);
                                                                              let q79 : (Tropic.Basis q70) := { base := 13, env := Tropic.fork q70 2 (Tropic.fork q70 0 (fun h => q71) (Tropic.fork q70 1 (fun h => q67) fun h => q77))
                                                                                                                  (Tropic.fork q70 3 (fun h => q76) (Tropic.fork q70 4 (fun h => q64) fun h => q78)) }; have q80 := (Tropic.Lin.radd _ _ _ _
                                                                              (Tropic.spot_intro q70 q79 1 q67 13 rfl rfl) _ _ (Tropic.spot_intro q70 q79 0 q71 13 rfl rfl) _ _ (Tropic.spot_intro q70 q79 3 q76 13 rfl rfl) (@Eq.refl
                                                                              (NSA.Obj.El q15) q76) :); have q81 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q70 q79 2 q77 13 rfl rfl) _ _ (Tropic.spot_intro q70 q79 4 q64 13 rfl rfl) _ _
                                                                              (Tropic.spot_intro q70 q79 3 q76 13 rfl rfl) (Tropic.Op.subRow q70 q76 q64) :); have q82 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q80) _ q81 :);
                                                                              have q101 := (Tropic.Lin.ofZero _ _ true q77 _ (@Tropic.Lin.rzPlus q70 q79 _ (@Tropic.Lin.radd q70 q79 q78 _ (@Tropic.spot_intro q70 q79 5 q78 13 rfl rfl) q64 _
                                                                              (Tropic.spot_intro q70 q79 4 q64 13 rfl rfl) q67 _ (Tropic.spot_intro q70 q79 1 q67 13 rfl rfl) (@Tropic.Op.subRow q70 q67 q64)) _
                                                                              (@Tropic.Lin.rzPlus q70 q79 _ q80 _ (@Tropic.Lin.rzNeg q70 q79 _ q81))) :); have q106 := (@hintCast._proof_1 ℝ Real.instIntCast (hfloor q64) :); have q123 := (fun
                                                                              (q103 : ShelfModel.Stage) => have q121 := (fun (q104 : ShelfModel.Sample → ℝ) (q105 : NSA.Rep q103 q64 q104) => have q107 := (Transfer.Prog.models_push _
                                                                              (fun ρ => ℝ) q15 _ q64 _ q104 (@Transfer.Prog.models_empty q103) q105 :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (hfloor._proof_1 q64) _ q107 :);
                                                                              have q109 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hfloor q64) _ (fun i => ⌊q104 i⌋) (@Transfer.Prog.models_empty q103) q108 :);
                                                                              have q110 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ q67 _ (fun i => Int.cast ⌊q104 i⌋) (@Transfer.Prog.models_empty q103)
                                                                              (Transfer.Prog.rep_read _ _ _ _ _ q106 _ q109) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ q64 _ q104 q110 q105 :);
                                                                              have q112 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q111 :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                              (@instAddHy._proof_1 ℝ Real.instAdd q67 1) _ (@Transfer.Prog.models_push q103 _ _ q15 _ _ _ _ q110 (@Transfer.tr_std q103 ℝ _)) :);
                                                                              have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ q76 _ (fun i => Int.cast ⌊q104 i⌋ + 1) q107 q113 :); have q115 := (Transfer.Prog.tr_readProp _
                                                                              (fun ρ => ρ.1.2 < ρ.2) _ _ q114 :); have q119 := (fun (q116 : ShelfModel.Sample) =>
                                                                              have q117 := (@Int.floor_le ℝ Real.instRing Real.linearOrder Real.instFloorRing (q104 q116) :);
                                                                              have q118 := (@Int.lt_floor_add_one ℝ Real.instRing Real.linearOrder Real.instFloorRing (q104 q116) :); (And.intro q117 q118 :) :);
                                                                              have q120 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q112 q115) q119 :); (Transfer.doneBase q103 _ q120 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                              (@Transfer.tr_std q103 Type ℝ) q121 :) :); have q124 := (@Iff.mp _ (Tropic.Good q70 true true q78) (Tropic.Op.leSub q70 q67 q64) (And.left
                                                                              (Transfer.doneClose _ _ q123)) :); have q125 := (Tropic.Lin.ofGood _ _ _ q77 _ _ _ (Tropic.spot_intro q70 q79 5 q78 13 rfl rfl) q124 :); have q129 := (fun
                                                                              (q127 : Tropic.Good q70 true true q77) => Iff.mp (Tropic.Op.ltNot q70 q64 q76) (@And.right _ _ (Transfer.doneClose _ _ q123)) (@Iff.mpr _ _
                                                                              (@Tropic.Op.leSub q70 q76 q64) q127) :); have q131 := (fun (q100 : ¬Tropic.Cmp q70 q75 q77 q71) => have q102 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                              (Tropic.spot_intro q70 q79 0 q71 13 rfl rfl) q100 :); have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q102
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q125 :); (Tropic.Lin.finish q70 q79 true q77 true (Tropic.Pack.spot (Nat.pow 13 2))
                                                                              (Tropic.spot_intro q70 q79 2 q77 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
                                                                              (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                              (Nat.pow 13 1)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Lin.plus _ _ _ _ _ q101 _ q126) 0
                                                                              (@Tropic.checked q70 q79 _ 13 rfl rfl) q129 :) :); have q135 := (fun (q132 : Tropic.Good q70 false false q77) => have q133 := (@Iff.mpr _
                                                                              (Tropic.Good q70 true true q77) (Tropic.Op.leSub q70 q76 q64) (Tropic.Step.of_zero _ _ true q132) :); (Iff.mp (Tropic.Op.ltNot q70 q64 q76) (And.right
                                                                              (Transfer.doneClose _ _ q123)) q133 :) :); have q136 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q70 q79 2 q77 13 rfl rfl) _ _
                                                                              (Tropic.spot_intro q70 q79 0 q71 13 rfl rfl) (Classical.byContradiction q131) q135 (Tropic.Mag.twoMark q70 (Scale.v G)) :); have q137 := (Tropic.checked q70 q79
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl :); have q139 := (fun (q66 : ¬Scale.Mod G q67) => have q85 := (fun (q83 : Tropic.Cmp q70 q75 q67 q71) =>
                                                                              Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q70 q79 _ _ q71 _ (Tropic.spot_intro q70 q79 0 q71 13 rfl rfl) q67 _
                                                                              (Tropic.spot_intro q70 q79 1 q67 13 rfl rfl) q66 q73 _ (@Tropic.Mag.weak q70 q79 _ q75 q67 _ (Tropic.spot_intro q70 q79 1 q67 13 rfl rfl) q71 _
                                                                              (Tropic.spot_intro q70 q79 0 q71 13 rfl rfl) q83 (@Tropic.Step.cmp_z q70 _ q67 q71 q66) (@Tropic.Mag.twoMark q70 _)) (@Tropic.checked q70 q79 _ 13 rfl rfl)) :);
                                                                              have q86 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q70 q79 0 q71 13 rfl rfl) q85 :); have q87 := (Tropic.Lin.plus _ _ _ _ _
                                                                              (Tropic.Lin.ofZero _ _ false q67 _ q82) (Tropic.Pack.spot (Nat.pow 13 0)) q86 :); have q93 := (fun (q88 : Tropic.Cmp q70 q75 q67 q64) =>
                                                                              have q89 := (Tropic.Step.cmp_link _ _ _ _ q88 (Tropic.Step.cmp_z q70 (Scale.v G) q67 q71 q66) :); have q90 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                              (Tropic.spot_intro q70 q79 4 q64 13 rfl rfl) _ _ (Tropic.spot_intro q70 q79 0 q71 13 rfl rfl) q65 q89 (Tropic.Mag.rootMark q70 (Scale.v G)) :);
                                                                              have q91 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q70 q79 1 q67 13 rfl rfl) _ _ (Tropic.spot_intro q70 q79 4 q64 13 rfl rfl) q88 (Tropic.Step.cmp_z q70
                                                                              (Scale.v G) q67 q71 q66) (Tropic.Mag.twoMark q70 (Scale.v G)) :); have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q70 q79 0 q71 13 rfl rfl) _ _
                                                                              (Tropic.spot_intro q70 q79 1 q67 13 rfl rfl) q66 q73 _ (Tropic.Mag.plus _ _ _ _ q90 _ q91) (@Tropic.checked q70 q79 _ 13 rfl rfl) :);
                                                                              (Tropic.Mag.finish _ _ q92 :) :); have q94 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q70 q79 4 q64 13 rfl rfl) q93 :); have q98 := (fun
                                                                              (q74 : ¬Tropic.Cmp q70 q75 q67 q77) => have q95 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q70 q79 2 q77 13 rfl rfl) q74 :);
                                                                              have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q94 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q95 :);
                                                                              (Tropic.Lin.finish q70 q79 false q67 true (Tropic.Pack.spot (Nat.pow 13 1)) (@Tropic.spot_intro q70 _ 1 q67 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Lin.plus _ _ _ _ _ q87 _ q96) 0 (@Tropic.checked q70 q79 _ 13 rfl rfl) (Tropic.Step.cmp_z q70
                                                                              (Scale.v G) q67 q71 q66) :) :); have q99 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q70 q79 1 q67 13 rfl rfl) _ _
                                                                              (Tropic.spot_intro q70 q79 2 q77 13 rfl rfl) (Classical.byContradiction q98) (Tropic.Step.cmp_z q70 (Scale.v G) q67 q71 q66) (Tropic.Mag.twoMark q70
                                                                              (Scale.v G)) :); have q138 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q70 q79 0 q71 13 rfl rfl) _ _
                                                                              (Tropic.spot_intro q70 q79 1 q67 13 rfl rfl) q66 q73 _ (Tropic.Mag.plus _ _ _ _ q99 _ q136) q137 :); (Tropic.Mag.finish _ _ q138 :) :);
                                                                              (Classical.byContradiction q139 :)
                                                                            have q158 := fun (q143 : Probe) => have q156 := (fun (q144 : Probe) (q145 : NSA.Obj.El (Arr q144.obj q143.obj)) (q146 : NSA.Obj.El q144.obj → NSA.Obj.El q15)
                                                                              (q147 : Plot q146) => have q150 := (fun (q148 : NSA.Obj.El q144.obj) => @hintCast._proof_1 ℝ Real.instIntCast (hfloor (q146 q148)) :);
                                                                              have q151 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q144 :); have q153 := (fun (q152 : NSA.Obj.El q144.obj) =>
                                                                              hfloor._proof_1 (q146 q152) :); have q154 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q153 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q151 q147) :);
                                                                              have q155 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => hfloor (q146 i)) q151 q154 :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q150 q155 :) :);
                                                                              (@plot_fun q143 (fun i => NSA.Obj.El q15) (fun i x => Hy ℝ) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn q15) (fun i x =>
                                                                                 instLawElInternalSpaceDyn q15) (fun i t => hintCast (hfloor t)) q156 :)
                                                                            exact fun (q1 : Probe) => have q162 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) =>
                                                                              have q160 := (fun (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : (j : NSA.Obj.El q6.obj) → Flag (q4 (ieval q7 j))) (q9 : Plot q8) =>
                                                                              have q10 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q6) (plot_id q6) :); have q11 := (Plot.app (@legal_rescore G κ C q6) (Plot.app
                                                                              (Plot.asLegal q5 q6) q10) :); have q25 := (fun (q12 : Probe) (q13 : NSA.Obj.El (Arr q12.obj q6.obj)) (q14 : NSA.Obj.El q12.obj → NSA.Obj.El q15)
                                                                              (q16 : Plot q14) => have q19 := (fun (q17 : NSA.Obj.El q12.obj) => @hintCast._proof_1 ℝ Real.instIntCast (hfloor (q14 q17)) :); have q20 := (@legal_auto _ _ _
                                                                              (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q12 :); have q22 := (fun (q21 : NSA.Obj.El q12.obj) => hfloor._proof_1 (q14 q21) :);
                                                                              have q23 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q22 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q20 q16) :); have q24 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                                              ℤ) _ _ (fun i => hfloor (q14 i)) q20 q23 :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q19 q24 :) :); have q26 := (@plot_fun q6 (fun i => NSA.Obj.El q15) (fun i x =>
                                                                              Hy ℝ) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn q15) (fun i x => instLawElInternalSpaceDyn q15) (fun i t => hintCast
                                                                              (hfloor t)) q25 :); have q61 := (plot_proof (fun (q27 : NSA.Obj.El q6.obj) => q60) :); have q62 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q11 q9) q26)
                                                                              (fun (q27 : NSA.Obj.El q6.obj) => q60) q61 :); have q141 := (@Plot.app _ _ _ _ _ _ _ _ q62 (fun (q63 : NSA.Obj.El q6.obj) => q140) (@plot_proof q6 _ (fun
                                                                              (q63 : NSA.Obj.El q6.obj) => q140)) :); (@Plot.app _ _ _ _ _ _ _ _ q141 (fun (q142 : NSA.Obj.El q6.obj) => q158) (@plot_proof q6 _ (fun
                                                                              (q142 : NSA.Obj.El q6.obj) => q158)) :) :); (@plot_fun q2 (fun i => Flag (q4 i)) (fun i x => Flag (q4 i)) (space C) (space C) (fun i => instLawSpace) (fun i x =>
                                                                              instLawSpace) (fun i X => rescore X (fun t => hintCast (hfloor t)) zfloor._proof_1 q140 zfloor._proof_3) q160 :) :);
                                                                              (@plot_fun q1 (fun i => HX.Obj C) (fun i x => Flag x → Flag x) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κ C)
                                                                                 (@zoneSpace G κ C))) (Space.hom (space C) (space C)) (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i {V} X => rescore X
                                                                                 (fun t => hintCast (hfloor t)) zfloor._proof_1 q140 zfloor._proof_3) q162 :))

theorem cut_zfloor (X : V.Flag) (t : ℝˢ) :
    X.zfloor.cut t = X.cut (hceil t) := by
  apply cut_rescore_of
  intro u
  (suffices q0 : ∀ (t u : ℝ), Int.cast ⌈t⌉ ≤ u ↔ t ≤ Int.cast ⌊u⌋ from (by
      set_option backward.isDefEq.respectTransparency false in
      have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : NSA.Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ t _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hceil._proof_1 t) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hceil t) _ (fun i => ⌈q2 i⌉) (@Transfer.Prog.models_empty q1) q7 :);
        have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast (hceil t)) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (hceil t)) _ (fun i => Int.cast ⌈q2 i⌉)
        (@Transfer.Prog.models_empty q1) q9 :); have q22 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : NSA.Rep q1 u q4) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ u _ q4 q10 q5 :);
        have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ u _ q4 (@Transfer.Prog.models_empty q1) q5 :);
        have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (hfloor._proof_1 u) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hfloor u) _ (fun i => ⌊q4 i⌋) (@Transfer.Prog.models_empty q1) q14 :);
        have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast (hfloor u)) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (hfloor u)) _ (fun i =>
        Int.cast ⌊q4 i⌋) q6 q16 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q17 :); have q20 := (fun (q19 : ShelfModel.Sample) => q0 (q2 q19) (q4 q19) :); have q21 := (Transfer.finish _ _
        (Transfer.tr_iff _ _ _ _ q12 q18) q20 :); (Transfer.doneBase q1 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q24 :)
      exact Transfer.doneClose _ _ q26); clear t u; intro t u); rw [← Int.le_floor,Int.ceil_le]

theorem integral_zfloor (X : V.Flag) : X.zfloor.Integral := by
  intro t; rw [cut_zfloor,cut_zfloor,hceil_coe]

theorem zOn_zfloor (h : X.Within a b) : X.zfloor.ZOn a b where
  integral := integral_zfloor X
  within := {
    low {t} l := by rw [cut_zfloor]; exact h.low (by exact_mod_cast hceil_le.mpr l)
    high {t} l := by rw [cut_zfloor]; exact h.high (l.trans_le (le_hceil t)) }

end HX.Obj.Flag
end OAI.NumberTheory.RankCircuits
