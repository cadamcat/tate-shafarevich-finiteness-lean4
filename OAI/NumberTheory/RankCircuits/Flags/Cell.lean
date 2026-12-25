-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Flags.Grain

/-!
# Cells of a grain

A cell is the half-open interval (left,right].
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA.Grain
open Growth
set_option synthInstance.maxSize 4096

variable {G : Scale} (s : Grain G) {x t : ℝˢ}

def cellPred : IPred s.index :=
  Transfer.Prog.read ((_ : PUnit.{1}) × Finset ℝ) (fun ρ => ↥(delta% ρ.2) → Prop) (fun ρ i => low (delta% ρ.2) < (fun x => x.val) i) (Transfer.Prog.push PUnit.{1} (fun ρ => Finset ℝ) (HFinset (fixed ℝ)) Transfer.Prog.empty (delta% s.1))
    (IPred (index s)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q16 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ) :);
         have q14 := (fun (q2 : ShelfModel.Sample → Finset ℝ) (q3 : Rep q1 s.points q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) (HFinset (fixed ℝ)) _ s.points _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q6 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset (fixed ℝ)) _ s.points _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 (fixed ℝ) s.points) _ q6 :);
         have q8 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ)) _ (HFinset.pred s.points) _ (fun i i_1 => i_1 ∈ q2 i) q5 q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q8 :);
         have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (index s) _ (fun i => ↥(q2 i)) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q10 (@Transfer.tr_std q1 Type Prop) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q13 := (@Transfer.Prog.fits q1
         ((_ : PUnit.{1}) × Finset ℝ) (fun ρ => ↥ρ.2 → Prop) (fun ρ i => low ρ.2 < i.val) (Transfer.Prog.push PUnit.{1} (fun ρ => Finset ℝ) (HFinset (fixed ℝ)) Transfer.Prog.empty s.points) (IPred (index s)) (fun i =>
         ⟨PUnit.unit, q2 i⟩) q4 q12 :); (Transfer.doneBase q1 _ q13 :) :); (Transfer.dischargeFixed _ _ (HFinset (fixed ℝ)) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _
                                                                              (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ))) q14 :)
       exact Transfer.doneClose _ _ q16))

def cell := ISub s.cellPred

instance : G.Small s.cell := by unfold cell; infer_instance

def right (i : s.cell) := s.weight (ival i)

def left (i : s.cell) : ℝˢ :=
  Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Finset ℝ) × { i : ↥(delta% ρ.2) // low (delta% ρ.2) < (fun (x : ↥(delta% ρ.2)) => x.val) i }) (fun
    (ρ : (ρ : (_ : PUnit.{1}) × Finset ℝ) × { i : ↥(delta% ρ.2) // low (delta% ρ.2) < (fun (x : ↥(delta% ρ.2)) => x.val) i }) => ℝ) (fun
    (ρ : (ρ : (_ : PUnit.{1}) × Finset ℝ) × { i : ↥(delta% ρ.2) // low (delta% ρ.2) < (fun (x : ↥(delta% ρ.2)) => x.val) i }) => high ({x ∈ (delta% (delta% ρ.1).2) | x < (delta% ρ.2).val.val})) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Finset ℝ) (fun (ρ : (_ : PUnit.{1}) × Finset ℝ) => { i : ↥(delta% ρ.2) // low (delta% ρ.2) < (fun (x : ↥(delta% ρ.2)) => x.val) i }) (cell s) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Finset ℝ) (HFinset
    (fixed ℝ)) Transfer.Prog.empty (delta% s.1)) i) (fixed ℝ) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := fixed ℝ
       have q26 := fun (q11 : ShelfModel.Stage) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q11) (@Transfer.tr_std q11 Type ℝ) :); have q24 := (fun
         (q12 : ShelfModel.Sample → Finset ℝ) (q13 : Rep q11 s.points q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) (HFinset q4) _ s.points _ q12 (@Transfer.Prog.models_empty q11) q13 :);
         have q16 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset q4) _ s.points _ q12 q15 q13 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 q4 s.points) _ q16 :);
         have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred q4) _ (HFinset.pred s.points) _ (fun i i_1 => i_1 ∈ q12 i) q15 q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q18 :);
         have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (index s) _ (fun i => ↥(q12 i)) (@Transfer.Prog.models_empty q11) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q20 (@Transfer.tr_std q11 Type Prop) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q23 := (@Transfer.Prog.fits q11
         ((_ : PUnit.{1}) × Finset ℝ) (fun ρ => ↥ρ.2 → Prop) (fun ρ i => low ρ.2 < i.val) (Transfer.Prog.push PUnit.{1} (fun ρ => Finset ℝ) (HFinset q4) Transfer.Prog.empty s.points) (IPred (index s)) (fun i =>
         ⟨PUnit.unit, q12 i⟩) q14 q22 :); (Transfer.doneBase q11 _ q23 :) :); (Transfer.dischargeFixed _ _ (HFinset q4) _ _ (@Transfer.Prog.rep_readType q11 _ _ _ _ (@Transfer.Prog.models_push q11 (PUnit.{1}) _ _ _ q4 _ _
                                                                                 (@Transfer.Prog.models_empty q11) (@Transfer.tr_std q11 Type ℝ))) q24 :)
       have q40 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ) :); have q38 := (fun
         (q2 : ShelfModel.Sample → Finset ℝ) (q3 : Rep q1 s.points q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset q4) _ s.points _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _
         (@HFinset.pred._proof_1 q4 s.points) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred q4) _ (HFinset.pred s.points) _ (fun i i_1 => i_1 ∈ q2 i) q5 q7 :); have q9 := (Transfer.Prog.rep_readType _
         (fun ρ => Subtype ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (index s) _ (fun i => ↥(q2 i)) (@Transfer.Prog.models_empty q1) q9 :); have q27 := (Transfer.Prog.models_push _
         (fun ρ => Finset ℝ) (HFinset q4) _ s.points _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ q27 :); have q29 := (@Transfer.Prog.models_push q1
         ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (index s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (index s)) (cellPred s) (fun i => ⟨PUnit.unit, ↥(q2 i)⟩) (fun i i_1 => low
         (q2 i) < i_1.val) q10 q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q29 :); have q37 := (fun (q31 : Reidx q1)
         (q32 : (i : ShelfModel.Sample) → { i_1 : ↥(q2 (q31.run i)) // low (q2 (q31.run i)) < i_1.val }) (q33 : Rep q31.stage i q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) (HFinset q4) _ s.points _ (fun i => q2
         (q31.run i)) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx q3 q31) :); have q35 := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × Finset ℝ) => { i : ↥ρ.2 // low ρ.2 < i.val }) (cell s) _ i _ q32 q34 q33 :);
         have q36 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => high ({x ∈ ρ.1.2 | x < ρ.2.val.val})) _ q4 _ q35 (@Transfer.tr_std q31.stage Type ℝ) :); (Transfer.doneBase q31.stage _ q36 :) :); (Transfer.discharge _ _
         (cell s) _ _ q30 q37 :) :); (Transfer.dischargeFixed _ _ (HFinset q4) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
                                        (@Transfer.tr_std q1 Type ℝ))) q38 :)
       exact Transfer.doneClose _ _ q40))

variable (i : s.cell)

@[simp] theorem right_mem : s.right i ∈ s := weight_mem _

theorem lo_lt_right : s.lo < s.right i := by (suffices q0 : ∀ (capture : Finset ℝ) (i : { i : ↥capture // low capture < (fun (x : ↥capture) => x.val) i }), low capture < i.val.val from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 let q4 := fixed ℝ
                                                 let q5 := HFinset q4
                                                 let q9 := HFinset.pred s.points
                                                 have q28 := fun (q13 : ShelfModel.Stage) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q13)
                                                   (@Transfer.tr_std q13 Type ℝ) :); have q26 := (fun (q14 : ShelfModel.Sample → Finset ℝ) (q15 : Rep q13 s.points q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ =>
                                                   Finset ℝ) q5 _ s.points _ q14 (@Transfer.Prog.models_empty q13) q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q5 _ s.points _ q14 q17 q15 :);
                                                   have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 q4 s.points) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred q4) _ q9 _ (fun i i_1 =>
                                                   i_1 ∈ q14 i) q17 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                   (index s) _ (fun i => ↥(q14 i)) (@Transfer.Prog.models_empty q13) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i =>
                                                   Prop) q22 (@Transfer.tr_std q13 Type Prop) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q25 := (@Transfer.Prog.fits q13 ((_ : PUnit.{1}) × Finset ℝ)
                                                   (fun ρ => ↥ρ.2 → Prop) (fun ρ i => low ρ.2 < i.val) (Transfer.Prog.push PUnit.{1} (fun ρ => Finset ℝ) q5 Transfer.Prog.empty s.points) (IPred (index s)) (fun i =>
                                                   ⟨PUnit.unit, q14 i⟩) q16 q24 :); (Transfer.doneBase q13 _ q25 :) :); (Transfer.dischargeFixed _ _ q5 _ _ (@Transfer.Prog.rep_readType q13 _ _ _ _ (@Transfer.Prog.models_push q13
                                                                                                                           (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q13) (@Transfer.tr_std q13 Type ℝ))) q26 :)
                                                 have q56 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q1)
                                                   (@Transfer.tr_std q1 Type ℝ) :); have q54 := (fun (q2 : ShelfModel.Sample → Finset ℝ) (q3 : Rep q1 s.points q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ =>
                                                   Finset ρ.2) q5 _ s.points _ q2 q6 q3 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 q4 s.points) _ q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                                   ρ.2 → Prop) (IPred q4) _ q9 _ (fun i i_1 => i_1 ∈ q2 i) q6 q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _
                                                   (fun ρ => Type) (GermKit.U.standard Type) _ (index s) _ (fun i => ↥(q2 i)) (@Transfer.Prog.models_empty q1) q11 :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
                                                   Finset ℝ) q5 _ s.points _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q29 :);
                                                   have q31 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (index s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                   (GermKit.U.standard Type) Transfer.Prog.empty (index s)) (cellPred s) (fun i => ⟨PUnit.unit, ↥(q2 i)⟩) (fun i i_1 => low (q2 i) < i_1.val) q12 q30 :);
                                                   have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q31 :); have q53 := (fun (q33 : Reidx q1)
                                                   (q34 : (i : ShelfModel.Sample) → { i_1 : ↥(q2 (q33.run i)) // low (q2 (q33.run i)) < i_1.val }) (q35 : Rep q33.stage i q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ =>
                                                   Finset ℝ) q5 _ s.points _ (fun i => q2 (q33.run i)) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q3 q33) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@lo._proof_1 G s) _ q36 :);
                                                   have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (lo s) _ (fun i => low (q2 (q33.run i))) (@Transfer.Prog.models_empty q33.stage) q37 :); have q39 := (Transfer.Prog.models_push _
                                                   (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q33.stage) (@Transfer.tr_std q33.stage Type ℝ) :); have q40 := (Transfer.Prog.models_push _
                                                   (fun ρ => ρ.2 → Prop) (IPred q4) _ q9 _ (fun i i_1 => i_1 ∈ q2 (q33.run i)) q39 (@Transfer.Prog.rep_read _ _ _ _ _ _ (@HFinset.pred._proof_1 q4 s.points) _
                                                   (@Transfer.Prog.models_push _ _ _ q5 _ _ _ _ q39 (Rep.reidx q3 q33))) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (index s) _ (fun i => ↥(q2
                                                   (q33.run i))) (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q40) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q36 :);
                                                   have q43 := (@Transfer.Prog.models_push q33.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (index s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                   (GermKit.U.standard Type) Transfer.Prog.empty (index s)) (cellPred s) (fun i => ⟨PUnit.unit, ↥(q2 (q33.run i))⟩) (fun i i_1 => low (q2 (q33.run i)) < i_1.val) q41 q42 :);
                                                   have q44 := (Transfer.Prog.models_push _ (fun ρ => Subtype ρ.2) (ISub (cellPred s)) _ i _ q34 q43 q35 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 (index s)
                                                   (cellPred s) i) _ q44 :); have q46 := (@Transfer.Prog.models_push q33.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (ISub q9) (Transfer.Prog.push
                                                   ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred q4) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) q9) (ival i) (fun i =>
                                                   ⟨⟨PUnit.unit, ℝ⟩, fun i_1 => i_1 ∈ q2 (q33.run i)⟩) (fun i => (q34 i).val) q40 q45 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 q4 q9 (ival i)) _ q46 :);
                                                   have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (right s i) _ (fun i => (q34 i).val.val) q38 q47 :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q48 :);
                                                   have q51 := (fun (q50 : ShelfModel.Sample) => q0 (q2 (q33.run q50)) (q34 q50) :); (Transfer.doneBase q33.stage _ (Transfer.finish _ _ q49 q51) :) :); (Transfer.discharge _ _
                                                   (cell s) _ _ q32 q53 :) :); (Transfer.dischargeFixed _ _ q5 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _
                                                                                  (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ))) q54 :)
                                                 exact Transfer.doneClose _ _ q56); clear i lo_lt_right; intro capture i); exact i.2

theorem left_spec : s.left i ∈ s ∧ s.left i < s.right i ∧
    ∀ y ∈ s, y < s.right i → y ≤ s.left i := by
  have h := s.lo_mem
  have k := s.lo_lt_right i
  (suffices q0 : ∀ (capture : Finset ℝ), low capture ∈ capture → ∀ (i : { i : ↥capture // low capture < (fun (x : ↥capture) => x.val) i }), low capture < i.val.val → high ({x ∈ capture | x < i.val.val}) ∈ capture ∧ high
     ({x ∈ capture | x < i.val.val}) < i.val.val ∧ ∀ y ∈ capture, y < i.val.val → y ≤ high ({x ∈ capture | x < i.val.val}) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      let q5 := HFinset q4
      let q8 := GermKit.U.standard Type
      let q17 := IPred q4
      let q18 := HFinset.pred s.points
      let q34 := IPred (index s)
      have q38 := fun (q22 : ShelfModel.Stage) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q22) (@Transfer.tr_std q22 Type ℝ) :); have q36 := (fun
        (q23 : ShelfModel.Sample → Finset ℝ) (q24 : Rep q22 s.points q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) q5 _ s.points _ q23 (@Transfer.Prog.models_empty q22) q24 :); have q27 := (Transfer.Prog.models_push _
        (fun ρ => Finset ρ.2) q5 _ s.points _ q23 q26 q24 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 q4 s.points) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) q17 _ q18 _
        (fun i i_1 => i_1 ∈ q23 i) q26 q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (index s) _ (fun i => ↥(q23 i))
        (@Transfer.Prog.models_empty q22) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed Prop) _ (fun i => Prop) q31 (@Transfer.tr_std q22 Type Prop) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q32 :); have q35 := (@Transfer.Prog.fits q22 ((_ : PUnit.{1}) × Finset ℝ) (fun ρ => ↥ρ.2 → Prop) (fun ρ i => low ρ.2 < i.val) (Transfer.Prog.push PUnit.{1} (fun ρ => Finset ℝ) q5 Transfer.Prog.empty s.points) q34
        (fun i => ⟨PUnit.unit, q23 i⟩) q25 q33 :); (Transfer.doneBase q22 _ q35 :) :); (Transfer.dischargeFixed _ _ q5 _ _ (@Transfer.Prog.rep_readType q22 _ _ _ _ (@Transfer.Prog.models_push q22 (PUnit.{1}) _ q8 _ q4 _ _
                                                                                          (@Transfer.Prog.models_empty q22) (@Transfer.tr_std q22 Type ℝ))) q36 :)
      let q41 := cellPred s
      let q56 := ISub q18
      have q85 := fun (q63 : ShelfModel.Stage) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q63) (@Transfer.tr_std q63 Type ℝ) :); have q83 := (fun
        (q64 : ShelfModel.Sample → Finset ℝ) (q65 : Rep q63 s.points q64) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q5 _ s.points _ q64 q66 q65 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.pred._proof_1 q4 s.points) _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) q17 _ q18 _ (fun i i_1 => i_1 ∈ q64 i) q66 q68 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Subtype ρ.2) _ _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (index s) _ (fun i => ↥(q64 i)) (@Transfer.Prog.models_empty q63) q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ =>
        Finset ℝ) q5 _ s.points _ q64 (@Transfer.Prog.models_empty q63) q65 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q72 :); have q74 := (@Transfer.Prog.models_push q63 ((_ : PUnit.{1}) × Type)
        (fun ρ => ρ.2 → Prop) q34 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty (index s)) q41 (fun i => ⟨PUnit.unit, ↥(q64 i)⟩) (fun i i_1 => low (q64 i) < i_1.val) q71 q73 :);
        have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q74 :); have q82 := (fun (q76 : Reidx q63) (q77 : (i : ShelfModel.Sample) → { i_1 : ↥(q64 (q76.run i)) // low (q64 (q76.run i)) < i_1.val })
        (q78 : Rep q76.stage i q77) => have q79 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) q5 _ s.points _ (fun i => q64 (q76.run i)) (@Transfer.Prog.models_empty q76.stage) (Rep.reidx q65 q76) :);
        have q80 := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × Finset ℝ) => { i : ↥ρ.2 // low ρ.2 < i.val }) (cell s) _ i _ q77 q79 q78 :); have q81 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => high
        ({x ∈ ρ.1.2 | x < ρ.2.val.val})) _ q4 _ q80 (@Transfer.tr_std q76.stage Type ℝ) :); (Transfer.doneBase q76.stage _ q81 :) :); (Transfer.discharge _ _ (cell s) _ _ q75 q82 :) :);
        (Transfer.dischargeFixed _ _ q5 _ _ (@Transfer.Prog.rep_readType q63 _ _ _ _ (@Transfer.Prog.models_push q63 (PUnit.{1}) _ q8 _ q4 _ _ (@Transfer.Prog.models_empty q63) (@Transfer.tr_std q63 Type ℝ))) q83 :)
      have q140 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ) :); have q138 := (fun
        (q2 : ShelfModel.Sample → Finset ℝ) (q3 : Rep q1 s.points q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) q5 _ s.points _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _
        (@lo._proof_1 G s) _ q6 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q5 _ s.points _ q2 q9 q3 :); have q11 := (@Transfer.Prog.models_push q1 ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) q4
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q4) s.points) (lo s) (fun i => ⟨⟨PUnit.unit, ℝ⟩, q2 i⟩) (fun i => low (q2 i)) q10 q7 :);
        have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q11 :); have q137 := (fun (q13 : Reidx q1) (q14 : ∀ (i : ShelfModel.Sample), low (q2 (q13.run i)) ∈ q2 (q13.run i)) => have q15 := (Transfer.Prog.models_push _
        (fun ρ => Type) q8 _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage Type ℝ) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 q4 s.points) _
        (@Transfer.Prog.models_push _ _ _ q5 _ _ _ _ q15 (@Rep.reidx q1 q5 _ s.points q2 q3 q13)) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) q17 _ q18 _ (fun i i_1 => i_1 ∈ q2 (q13.run i)) q15 q16 :);
        have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (index s) _ (fun i => ↥(q2 (q13.run i))) (@Transfer.Prog.models_empty q13.stage) q20 :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) q5 _ s.points _ (fun i => q2 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q38) _ q39 :); have q42 := (@Transfer.Prog.models_push q13.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q34 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty (index s)) q41
        (fun i => ⟨PUnit.unit, ↥(q2 (q13.run i))⟩) (fun i i_1 => low (q2 (q13.run i)) < i_1.val) q21 q40 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q42 :); have q136 := (fun (q44 : Reidx q13.stage)
        (q45 : (i : ShelfModel.Sample) → { i_1 : ↥(q2 (q13.run (q44.run i))) // low (q2 (q13.run (q44.run i))) < i_1.val }) (q46 : Rep q44.stage i q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (lo s) _ (fun i => low (q2
        (q13.run (q44.run i)))) (@Transfer.Prog.models_empty q44.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q4 (@lo._proof_1 G s) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q5 _ s.points _ _ (@Transfer.Prog.models_empty q44.stage)
        (@Rep.reidx _ q5 _ s.points _ (Rep.reidx q3 q13) q44))) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q44.stage) (@Transfer.tr_std q44.stage Type ℝ) :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) q17 _ q18 _ (fun i i_1 => i_1 ∈ q2 (q13.run (q44.run i))) q48 (@Transfer.Prog.rep_read _ _ _ _ _ q17 (@HFinset.pred._proof_1 q4 s.points) _
        (@Transfer.Prog.models_push _ _ _ q5 _ _ _ _ q48 (@Rep.reidx _ q5 _ s.points _ (Rep.reidx q3 q13) q44))) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (index s) _ (fun i => ↥(q2 (q13.run (q44.run i))))
        (@Transfer.Prog.models_empty q44.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q49) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) q5 _ s.points _ (fun i => q2 (q13.run (q44.run i)))
        (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx q3 q13) q44) :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q51 :); have q53 := (@Transfer.Prog.models_push q44.stage
        ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q34 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty (index s)) q41 (fun i => ⟨PUnit.unit, ↥(q2 (q13.run (q44.run i)))⟩) (fun i i_1 => low (q2 (q13.run
        (q44.run i))) < i_1.val) q50 q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Subtype ρ.2) (ISub q41) _ i _ q45 q53 q46 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 (index s) q41 i) _ q54 :);
        have q57 := (@Transfer.Prog.models_push q44.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) q56 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q17
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q4) q18) (ival i) (fun i => ⟨⟨PUnit.unit, ℝ⟩, fun i_1 => i_1 ∈ q2 (q13.run (q44.run i))⟩) (fun i => (q45 i).val) q49 q55 :);
        have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 q4 q18 (ival i)) _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (right s i) _ (fun i => (q45 i).val.val) q47 q58 :);
        have q60 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q59 :); have q135 := (fun (q61 : Reidx q44.stage) (q62 : ∀ (i : ShelfModel.Sample), low (q2 (q13.run (q44.run (q61.run i)))) < (q45 (q61.run i)).val.val) =>
        have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q85) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q5 _ s.points _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ q5 _ s.points _ (Rep.reidx (Rep.reidx q3 q13) q44) q61)) (@Rep.reidx _ _ _ i q45 q46 q61)) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q61.stage)
        (@Transfer.tr_std q61.stage Type ℝ) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q5 _ s.points _ (fun i => q2 (q13.run (q44.run (q61.run i)))) q87 (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q44) q61) :);
        have q89 := (@Transfer.Prog.models_push q61.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q5 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q8 Transfer.Prog.empty q4) s.points) (left s i) (fun i => ⟨⟨PUnit.unit, ℝ⟩, q2 (q13.run (q44.run (q61.run i)))⟩) (fun i => high ({x ∈ q2 (q13.run (q44.run (q61.run i))) | x < (q45 (q61.run i)).val.val})) q88 q86 :);
        have q90 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) q17 _ q18 _ (fun i i_1 => i_1 ∈ q2 (q13.run (q44.run (q61.run i)))) q87
        (@Transfer.Prog.rep_read _ _ _ _ _ q17 (@HFinset.pred._proof_1 q4 s.points) _ q88) :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _
        (index s) _ (fun i => ↥(q2 (q13.run (q44.run (q61.run i))))) (@Transfer.Prog.models_empty q61.stage) q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) q5 _ s.points _ (fun i => q2 (q13.run (q44.run (q61.run i))))
        (@Transfer.Prog.models_empty q61.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q44) q61) :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q94 :); have q96 := (@Transfer.Prog.models_push q61.stage
        ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q34 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty (index s)) q41 (fun i => ⟨PUnit.unit, ↥(q2 (q13.run (q44.run (q61.run i))))⟩) (fun i i_1 => low (q2 (q13.run
        (q44.run (q61.run i)))) < i_1.val) q93 q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Subtype ρ.2) (ISub q41) _ i _ (fun i => q45 (q61.run i)) q96 (@Rep.reidx _ _ _ i q45 q46 q61) :);
        have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 (index s) q41 i) _ q97 :); have q99 := (@Transfer.Prog.models_push q61.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) q56 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q4) q18) (ival i) (fun i => ⟨⟨PUnit.unit, ℝ⟩, fun i_1 => i_1 ∈ q2 (q13.run (q44.run (q61.run i)))⟩) (fun i =>
        (q45 (q61.run i)).val) q91 q98 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 q4 q18 (ival i)) _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (left s i) _ (fun i => high
        ({x ∈ q2 (q13.run (q44.run (q61.run i))) | x < (q45 (q61.run i)).val.val})) (@Transfer.Prog.models_empty q61.stage) q86 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (right s i) _ (fun i => (q45
        (q61.run i)).val.val) q101 q100 :); have q103 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q102 :); have q129 := (fun (q104 : Obj.El q4) (q105 : Reidx q61.stage) (q106 : ShelfModel.Sample → ℝ)
        (q107 : Rep q105.stage q104 q106) => have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q105.stage) (@Transfer.tr_std q105.stage Type ℝ) :); have q109 := (Rep.reidx
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q44) q61) q105 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q5 _ s.points _ (fun i => q2 (q13.run (q44.run (q61.run (q105.run i))))) q108 q109 :);
        have q111 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q4 _ q104 _ q106 q110 q107 :); have q112 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q4 _ q104 _ q106 (@Transfer.Prog.models_empty q105.stage) q107 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) q17 _ q18 _ (fun i i_1 => i_1 ∈ q2 (q13.run (q44.run (q61.run (q105.run i))))) q108
        (@Transfer.Prog.rep_read _ _ _ _ _ q17 (@HFinset.pred._proof_1 q4 s.points) _ q110) :); have q115 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _
        (index s) _ (fun i => ↥(q2 (q13.run (q44.run (q61.run (q105.run i)))))) (@Transfer.Prog.models_empty q105.stage) q115 :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q5 _ s.points _ _ (@Transfer.Prog.models_empty q105.stage) q109) :); have q118 := (@Transfer.Prog.models_push q105.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q34 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q8 Transfer.Prog.empty (index s)) q41 (fun i => ⟨PUnit.unit, ↥(q2 (q13.run (q44.run (q61.run (q105.run i)))))⟩) (fun i i_1 => low (q2 (q13.run (q44.run (q61.run (q105.run i))))) < i_1.val) q116 q117 :);
        have q119 := (Transfer.Prog.models_push _ (fun ρ => Subtype ρ.2) (ISub q41) _ i _ (fun i => q45 (q61.run (q105.run i))) q118 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q45 q46 q61) q105) :);
        have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 (index s) q41 i) _ q119 :); have q121 := (@Transfer.Prog.models_push q105.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) q56
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q4) q18) (ival i) (fun i => ⟨⟨PUnit.unit, ℝ⟩, fun i_1 => i_1 ∈ q2 (q13.run (q44.run (q61.run
        (q105.run i))))⟩) (fun i => (q45 (q61.run (q105.run i))).val) q114 q120 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 q4 q18 (ival i)) _ q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _
        (right s i) _ (fun i => (q45 (q61.run (q105.run i))).val.val) q113 q122 :); have q124 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q123 :); have q125 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q85) _
        (@Transfer.Prog.models_push _ _ _ _ _ i _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q5 _ s.points _ _ (@Transfer.Prog.models_empty q105.stage) q109) (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q45 q46 q61) q105)) :);
        have q126 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (left s i) _ (fun i => high ({x ∈ q2 (q13.run (q44.run (q61.run (q105.run i)))) | x < (q45 (q61.run (q105.run i))).val.val})) q113 q125 :);
        have q127 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q126 :); (Transfer.tr_arrow _ _ _ _ q112 (Transfer.tr_arrow _ _ _ _ q124 q127) :) :); have q130 := (Transfer.tr_all _ _ (fun y =>
        y ∈ s → y < right s i → y ≤ left s i) (fun i y => y ∈ q2 (q13.run (q44.run (q61.run i))) → y < (q45 (q61.run i)).val.val → y ≤ high ({x ∈ q2 (q13.run (q44.run (q61.run i))) | x < (q45 (q61.run i)).val.val}))
        (@Transfer.tr_std q61.stage Type ℝ) q129 :); have q131 := (Transfer.tr_and _ _ _ _ q90 (Transfer.tr_and _ _ _ _ q103 q130) :); have q133 := (fun (q132 : ShelfModel.Sample) => q0 _ (q14 (q44.run (q61.run q132))) _ (q62 q132) :);
        (Transfer.doneBase q61.stage _ (Transfer.finish _ _ q131 q133) :) :); (Transfer.dischargeProof _ _ _ k _ q60 q135 :) :); (Transfer.discharge _ _ (cell s) _ _ q43 q136 :) :); (Transfer.dischargeProof _ _ _ h _ q12 q137 :) :);
        (Transfer.dischargeFixed _ _ q5 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ))) q138 :)
      exact Transfer.doneClose _ _ q140); clear i left_spec h k; intro capture h i k)
  rw [high,dif_pos ⟨_,Finset.mem_filter.mpr ⟨h,k⟩⟩, ← and_assoc]
  exact ⟨Finset.mem_filter.mp (Finset.max'_mem ..),
    fun _ hy c => Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hy,c⟩)⟩

@[simp] theorem left_mem : s.left i ∈ s := (s.left_spec i).1

theorem left_lt_right : s.left i < s.right i := (s.left_spec i).2.1

theorem lo_le_left : s.lo ≤ s.left i := lo_le (s.left_mem i)
theorem right_le_hi : s.right i ≤ s.hi := le_hi (s.right_mem i)

theorem left_mod : G.Mod (s.left i) := s.mod (s.left_mem i)
theorem right_mod : G.Mod (s.right i) := s.mod (s.right_mem i)

theorem cell_bounds :
    s.lo ≤ s.left i ∧ s.left i < s.right i ∧ s.right i ≤ s.hi :=
  ⟨s.lo_le_left i,s.left_lt_right i,s.right_le_hi i⟩

theorem right_injective : Function.Injective s.right := by
  intro a b h
  (suffices q0 : ∀ (capture : Finset ℝ) ⦃a b : { i : ↥capture // low capture < (fun (x : ↥capture) => x.val) i }⦄, a.val.val = b.val.val → a = b from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      let q5 := HFinset q4
      let q6 := GermKit.U.standard Type
      let q10 := HFinset.pred s.points
      let q13 := index s
      have q30 := fun (q15 : ShelfModel.Stage) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q15) (@Transfer.tr_std q15 Type ℝ) :); have q28 := (fun
        (q16 : ShelfModel.Sample → Finset ℝ) (q17 : Rep q15 s.points q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) q5 _ s.points _ q16 (@Transfer.Prog.models_empty q15) q17 :); have q20 := (Transfer.Prog.models_push _
        (fun ρ => Finset ρ.2) q5 _ s.points _ q16 q19 q17 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 q4 s.points) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred q4) _ q10 _
        (fun i i_1 => i_1 ∈ q16 i) q19 q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q13 _ (fun i => ↥(q16 i))
        (@Transfer.Prog.models_empty q15) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed Prop) _ (fun i => Prop) q24 (@Transfer.tr_std q15 Type Prop) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q25 :); have q27 := (@Transfer.Prog.fits q15 ((_ : PUnit.{1}) × Finset ℝ) (fun ρ => ↥ρ.2 → Prop) (fun ρ i => low ρ.2 < i.val) (Transfer.Prog.push PUnit.{1} (fun ρ => Finset ℝ) q5 Transfer.Prog.empty s.points)
        (IPred q13) (fun i => ⟨PUnit.unit, q16 i⟩) q18 q26 :); (Transfer.doneBase q15 _ q27 :) :);
        (Transfer.dischargeFixed _ _ q5 _ _ (@Transfer.Prog.rep_readType q15 _ _ _ _ (@Transfer.Prog.models_push q15 (PUnit.{1}) _ q6 _ q4 _ _ (@Transfer.Prog.models_empty q15) (@Transfer.tr_std q15 Type ℝ))) q28 :)
      let q33 := cellPred s
      have q74 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ) :); have q72 := (fun
        (q2 : ShelfModel.Sample → Finset ℝ) (q3 : Rep q1 s.points q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q5 _ s.points _ q2 q7 q3 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.pred._proof_1 q4 s.points) _ q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred q4) _ q10 _ (fun i i_1 => i_1 ∈ q2 i) q7 q9 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Subtype ρ.2) _ _ q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q13 _ (fun i => ↥(q2 i)) (@Transfer.Prog.models_empty q1) q12 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) q5 _ s.points _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q30) _ q31 :); have q34 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred q13)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q13) q33 (fun i => ⟨PUnit.unit, ↥(q2 i)⟩) (fun i i_1 => low (q2 i) < i_1.val) q14 q32 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Subtype ρ.2) _ _ q34 :); have q71 := (fun (q36 : Reidx q1) (q37 : (i : ShelfModel.Sample) → { i_1 : ↥(q2 (q36.run i)) // low (q2 (q36.run i)) < i_1.val }) (q38 : Rep q36.stage a q37) => have q39 := (Transfer.Prog.models_push _
        (fun ρ => Type) q6 _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q36.stage) (@Transfer.tr_std q36.stage Type ℝ) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred q4) _ q10 _ (fun i i_1 => i_1 ∈ q2
        (q36.run i)) q39 (@Transfer.Prog.rep_read _ _ _ _ _ _ (@HFinset.pred._proof_1 q4 s.points) _ (@Transfer.Prog.models_push _ _ _ q5 _ _ _ _ q39 (@Rep.reidx q1 q5 _ s.points q2 q3 q36))) :); have q41 := (Transfer.Prog.rep_readType _
        (fun ρ => Subtype ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q13 _ (fun i => ↥(q2 (q36.run i))) (@Transfer.Prog.models_empty q36.stage) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
        Finset ℝ) q5 _ s.points _ (fun i => q2 (q36.run i)) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx q3 q36) :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q30) _ q43 :);
        have q45 := (@Transfer.Prog.models_push q36.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred q13) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q13) q33 (fun i => ⟨PUnit.unit, ↥(q2 (q36.run i))⟩)
        (fun i i_1 => low (q2 (q36.run i)) < i_1.val) q42 q44 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q45 :); have q70 := (fun (q47 : Reidx q36.stage)
        (q48 : (i : ShelfModel.Sample) → { i_1 : ↥(q2 (q36.run (q47.run i))) // low (q2 (q36.run (q47.run i))) < i_1.val }) (q49 : Rep q47.stage b q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q4 _ (fun i => ℝ)
        (@Transfer.Prog.models_empty q47.stage) (@Transfer.tr_std q47.stage Type ℝ) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred q4) _ q10 _ (fun i i_1 => i_1 ∈ q2 (q36.run (q47.run i))) q50
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (@HFinset.pred._proof_1 q4 s.points) _ (@Transfer.Prog.models_push _ _ _ q5 _ _ _ _ q50 (@Rep.reidx _ q5 _ s.points _ (Rep.reidx q3 q36) q47))) :); have q52 := (Transfer.Prog.models_push _
        (fun ρ => Type) q6 _ q13 _ (fun i => ↥(q2 (q36.run (q47.run i)))) (@Transfer.Prog.models_empty q47.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q51) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) q5 _ s.points _
        (fun i => q2 (q36.run (q47.run i))) (@Transfer.Prog.models_empty q47.stage) (Rep.reidx (Rep.reidx q3 q36) q47) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q30) _ q53 :);
        have q55 := (@Transfer.Prog.models_push q47.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred q13) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q13) q33 (fun i => ⟨PUnit.unit, ↥(q2 (q36.run
        (q47.run i)))⟩) (fun i i_1 => low (q2 (q36.run (q47.run i))) < i_1.val) q52 q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Subtype ρ.2) (ISub q33) _ a _ (fun i => q37 (q47.run i)) q55 (@Rep.reidx _ _ _ a q37 q38 q47) :);
        have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 q13 q33 a) _ q56 :); have q58 := (@Transfer.Prog.models_push q47.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (ISub q10) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred q4) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q4) q10) (ival a) (fun i => ⟨⟨PUnit.unit, ℝ⟩, fun i_1 => i_1 ∈ q2 (q36.run (q47.run i))⟩) (fun i => (q37
        (q47.run i)).val) q51 q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 q4 q10 (ival a)) _ q58 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 q13 q33 b) _
        (@Transfer.Prog.models_push _ _ _ _ _ b _ q48 q55 q49) :); have q61 := (@Transfer.Prog.models_push q47.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (ISub q10) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred q4) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q4) q10) (ival b) (fun i => ⟨⟨PUnit.unit, ℝ⟩, fun i_1 => i_1 ∈ q2 (q36.run (q47.run i))⟩) (fun i =>
        (q48 i).val) q51 q60 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 q4 q10 (ival b)) _ q61 :); have q63 := (Transfer.tr_eq _ _ (right s a) (right s b) _ _ q59 q62 :); have q69 := (fun (q64 : Reidx q47.stage)
        (q65 : ∀ (i : ShelfModel.Sample), (q37 (q47.run (q64.run i))).val.val = (q48 (q64.run i)).val.val) => have q67 := (fun (q66 : ShelfModel.Sample) => @q0 _ _ _ (q65 q66) :); have q68 := (Transfer.finish _ _
        (@Transfer.tr_eq _ _ _ a b _ _ (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a q37 q38 q47) q64) (@Rep.reidx _ _ _ b q48 q49 q64)) q67 :); (Transfer.doneBase q64.stage _ q68 :) :); (Transfer.dischargeProof _ _ _ h _ q63 q69 :) :);
        (Transfer.discharge _ _ (cell s) _ _ q46 q70 :) :); (Transfer.discharge _ _ (cell s) _ _ q35 q71 :) :);
        (Transfer.dischargeFixed _ _ q5 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ))) q72 :)
      exact Transfer.doneClose _ _ q74); clear a b h; intro capture a b h)
  exact Subtype.ext (Subtype.ext h)

def width := s.right i - s.left i

def mass : G.R := G.res (s.right i) - G.res (s.left i)

set_option maxHeartbeats 4000000 in
theorem mass_nonneg : 0 ≤ s.mass i := by unfold mass; (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 := right s i
                                                       let q3 := left s i
                                                       let q4 := Scale.res G q2 - Scale.res G q3
                                                       have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                       let q8 := Tropic.Step.one q7
                                                       let q10 := Scale.R.val (Scale.res G q3)
                                                       let q11 := q3 - q10
                                                       let q13 := Scale.R.val (Scale.res G q2)
                                                       let q14 := q13 - q10
                                                       let q16 := q2 - q13
                                                       let q17 := Scale.R.val q4
                                                       let q18 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q17
                                                       let q19 : (Tropic.Basis q7) := { base := 19, env := Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => q3) fun h => lo s)) (Tropic.fork q7 4
                                                                                          (Tropic.fork q7 3 (fun h => q11) fun h => q18) (Tropic.fork q7 5 (fun h => q14) fun h => q10))) (Tropic.fork q7 10 (Tropic.fork q7 8 (Tropic.fork q7 7
                                                         (fun h => q13) fun h => Tropic.Op.sub q7 q2 q3) (Tropic.fork q7 9 (fun h => q2) fun h => Tropic.Op.sub q7 q2 (hi s))) (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => hi s) fun h =>
                                                         Tropic.Step.zero q7) (Tropic.fork q7 13 (fun h => q16) fun h => Tropic.Op.sub q7 (lo s) q3))) }
                                                       have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q19 3 q11 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 6 q10 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q3 19 rfl rfl)
                                                         (Tropic.Op.subRow q7 q3 q10)
                                                       have q21 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 8 _ 19 rfl rfl) q3 _ (Tropic.spot_intro q7 q19 1 q3 19 rfl rfl) q2 _
                                                         (@Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) (@Tropic.Op.subRow q7 q2 q3))
                                                       have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ q21
                                                       have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 _ _ (@Tropic.Lin.radd q7 _ q14 _ (@Tropic.spot_intro q7 _ 5 q14 19 rfl rfl) q10 _
                                                         (@Tropic.spot_intro q7 _ 6 q10 19 rfl rfl) q13 _ (@Tropic.spot_intro q7 _ 7 q13 19 rfl rfl) (@Tropic.Op.subRow q7 q13 q10)) _ (@Tropic.Lin.radd q7 _ q16 _
                                                         (@Tropic.spot_intro q7 _ 13 q16 19 rfl rfl) q13 _ (@Tropic.spot_intro q7 _ 7 q13 19 rfl rfl) q2 _ (@Tropic.spot_intro q7 _ 9 q2 19 rfl rfl) (@Tropic.Op.subRow q7 q2 q13))) _ q22
                                                       have q29 := fun (q27 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q2 q3)) => Iff.mp (Tropic.Op.ltNot q7 q3 q2) (And.left (@And.right _ _ (@cell_bounds G s i))) (@Iff.mpr _ _
                                                         (@Tropic.Op.leSub q7 q2 q3) (@Tropic.Step.sign_cover q7 _ q27))
                                                       have q30 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q7 q19 8 _ 19 rfl rfl) (Classical.byContradiction q29)
                                                       have q37 := Tropic.spot_intro q7 q19 10 (Tropic.Op.sub q7 q2 (hi s)) 19 rfl rfl
                                                       have q38 := Tropic.Lin.radd _ _ _ _ q37 _ _ (Tropic.spot_intro q7 q19 11 (hi s) 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) (Tropic.Op.subRow q7 q2 (hi s))
                                                       have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q16 _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) q13 _
                                                         (@Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q2 _ (@Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) (@Tropic.Op.subRow q7 q2 q13))) _ q38
                                                       have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q14 _ (@Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q10 _
                                                         (Tropic.spot_intro q7 q19 6 q10 19 rfl rfl) q13 _ (@Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) (@Tropic.Op.subRow q7 q13 q10))) _ q39
                                                       let q42 := Tropic.Step.two q7
                                                       have q61 := Tropic.Lin.ofZero _ _ false q18 _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q18 _ (Tropic.spot_intro q7 q19 4 q18 19 rfl rfl) q14 _
                                                         (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 12 _ 19 rfl rfl) (@Tropic.Op.subRow q7 _ q14)))
                                                       have q62 := Tropic.spot_intro q7 q19 12 (Tropic.Step.zero q7) 19 rfl rfl
                                                       have q79 := Tropic.spot_intro q7 q19 14 (Tropic.Op.sub q7 (lo s) q3) 19 rfl rfl
                                                       have q80 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (lo s) q3)) (Tropic.Op.leSub q7 (lo s) q3) (@And.left _ _ (@cell_bounds G s i))
                                                       have q126 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q2 (hi s))) (Tropic.Op.leSub q7 q2 (hi s)) (And.right (@And.right _ _ (@cell_bounds G s i)))
                                                       have q167 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ q79 q3 _ (Tropic.spot_intro q7 q19 1 q3 19 rfl rfl) _ _
                                                         (Tropic.spot_intro q7 q19 2 (lo s) 19 rfl rfl) (@Tropic.Op.subRow q7 _ q3)) _ q21)
                                                       have q170 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q79 q80) (Tropic.Pack.spot (Nat.pow 19 8))
                                                         (@Tropic.Lin.ofGood q7 q19 _ q2 _ _ _ (@Tropic.spot_intro q7 q19 8 _ 19 rfl rfl) (Classical.byContradiction q29))
                                                       have q197 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzPlus q7 q19 _ (@Tropic.Lin.radd q7 q19 q16 _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) q13 _
                                                         (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q2 _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) (@Tropic.Op.subRow q7 q2 q13)) _ q21)
                                                       have q379 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q14 _ (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q10 _
                                                         (Tropic.spot_intro q7 q19 6 q10 19 rfl rfl) q13 _ (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) (@Tropic.Op.subRow q7 q13 q10))) _ (@Tropic.Lin.rzPlus q7 q19 _ q20 _
                                                         (@Tropic.Lin.radd q7 q19 _ _ q79 q3 _ (Tropic.spot_intro q7 q19 1 q3 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 2 (lo s) 19 rfl rfl) (@Tropic.Op.subRow q7 _ q3)))
                                                       have q385 := Tropic.Lin.ofZero _ _ false q3 _ (@Tropic.Lin.rzPlus q7 q19 _ (@Tropic.Lin.radd q7 q19 q14 _ (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q10 _
                                                         (Tropic.spot_intro q7 q19 6 q10 19 rfl rfl) q13 _ (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) (@Tropic.Op.subRow q7 q13 q10)) _ (Tropic.Lin.rzNeg _ _ _ q20))
                                                       have q439 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q19 _ (@Tropic.Lin.radd q7 q19 q14 _ (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q10 _
                                                         (Tropic.spot_intro q7 q19 6 q10 19 rfl rfl) q13 _ (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) (@Tropic.Op.subRow q7 q13 q10)) _ (Tropic.Lin.rzNeg _ _ _ q20)) _
                                                         (@Tropic.Lin.rzPlus q7 q19 _ q21 _ q38)
                                                       have q502 := fun (q1 : ¬0 ≤ q4) => have q33 := (fun (q32 : Tropic.Good q7 true false q14) => q1 (@Iff.mpr _ _ (@RTrop.le G _ q4) q32) :); have q48 := (fun
                                                         (q46 : Tropic.Good q7 false false q14) => have q47 := (@Iff.mpr _ (Tropic.Good q7 true false q14) (@RTrop.le G 0 q4) (Tropic.Step.of_zero q7 q14 false q46) :); (q1 q47 :) :);
                                                         have q53 := (fun (q50 : @Eq (Obj.El (fixed ℝ)) (@Scale.R.val G 0) q17) => have q51 := (Tropic.Step.of_zero q7 q14 false (@Iff.mp _ _ (@Tropic.Op.eqZero q7 q14) q50) :);
                                                         have q52 := (@Iff.mpr _ (Tropic.Good q7 true false q14) (@RTrop.le G 0 q4) q51 :); (q1 q52 :) :); have q54 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q4) (Iff.mpr
                                                         (@Iff.refl _) q53) :); have q56 := (fun (q49 : ¬Tropic.Cmp q7 (Scale.v G) q8 q18) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q18) (@Iff.refl _) q54 (@Iff.mpr _ _ (@Iff.refl _) q49) :);
                                                         have q57 := (Tropic.Step.cmp_link q7 (Scale.v G) q14 q8 (@Scale.R.mod G q4) q48 :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) _ _
                                                         (Tropic.spot_intro q7 q19 4 q18 19 rfl rfl) (Classical.byContradiction q56) q57 (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q65 := (Tropic.Step.cmp_link _ _ _ _
                                                         (Classical.byContradiction q56) q57 :); have q67 := (fun (q60 : ¬Tropic.Cmp q7 q42 q18 q14) => have q63 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                         (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q60 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12)))
                                                         (Tropic.Lin.ofGood _ _ false q18 true _ _ q62 rfl) (Tropic.Pack.spot (Nat.pow 19 5)) q63 :); (Tropic.Lin.finish q7 q19 false q18 true (Tropic.Pack.spot (Nat.pow 19 4))
                                                         (Tropic.spot_intro q7 q19 4 q18 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot
                                                         (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.spot (Nat.pow 19 5))))
                                                         (Tropic.Lin.plus _ _ _ _ _ q61 _ q64) 0 (@Tropic.checked q7 q19 _ 19 rfl rfl) q65 :) :); have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 4 q18 19 rfl rfl) _ _
                                                         (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) (Classical.byContradiction q67) q65 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q248 := (Tropic.Mag.weak _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) (@Scale.R.mod G q4) q48 (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q312 := (fun
                                                         (q75 : Tropic.Promo q7 false q14 q13) => have q92 := (Tropic.Step.cmp_link _ q42 _ _ (Tropic.Step.promo_cmp _ _ _ _ q75) q48 :); have q149 := (fun
                                                         (q89 : Tropic.Promo q7 true q13 q16) => have q93 := (Tropic.Step.cmp_link _ q42 _ _ (Tropic.Step.promo_cmp _ _ _ _ q89) q92 :); have q95 := (fun (q91 : ¬Tropic.Cmp q7
                                                         (Scale.v G) q8 q16) => have q94 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) q91 q93 _
                                                         (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.plus q7 q19 _ _ q58 _ (@Tropic.Mag.weak q7 q19 _ q42 q14 _ (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q13 _
                                                         (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q75) q48 (Tropic.Mag.twoMark q7 (Scale.v G)))) _ (@Tropic.Mag.plus q7 q19 _ _ q68 _
                                                         (@Tropic.Mag.weak q7 q19 _ q42 q13 _ (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q16 _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q89) q92
                                                         (Tropic.Mag.twoMark q7 (Scale.v G))))) (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q94 :) :); have q97 := (fun (q90 : Tropic.Cmp q7 (Scale.v G) q2 q8) =>
                                                         @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q16) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) q90) (Classical.byContradiction q95) :); have q107 := (fun
                                                         (q105 : Tropic.Cmp q7 q42 q2 q13) => have q106 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) q97 q57 _
                                                         (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.weak q7 q19 _ _ q13 _ (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q8 _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) (@Scale.R.mod G _) q92
                                                         (Tropic.Mag.rootMark q7 (Scale.v G))) _ (@Tropic.Mag.weak q7 q19 _ q42 q2 _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) q13 _ (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q105
                                                         (@Tropic.Step.cmp_z q7 _ q2 q8 q97) (Tropic.Mag.twoMark q7 (Scale.v G)))) (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q106 :) :);
                                                         have q108 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q107 :); have q113 := (fun (q104 : ¬Tropic.Cmp q7 q42 q2 q16) =>
                                                         have q109 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) q104 :); have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 19 7))) q108 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) q109 :); have q111 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q19 _ q2 _
                                                         (@Tropic.Lin.radd q7 q19 q16 _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) q13 _ (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q2 _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl)
                                                         (@Tropic.Op.subRow q7 q2 q13))) _ q110 :); (Tropic.Lin.finish q7 q19 false q2 true (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))) q111 0 (@Tropic.checked q7 q19 _ 19 rfl rfl)
                                                         (Tropic.Step.cmp_z _ _ _ _ q97) :) :); have q114 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl)
                                                         (Classical.byContradiction q113) (Tropic.Step.cmp_z _ _ _ _ q97) (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q123 := (fun (q121 : Tropic.Cmp q7 q42 q16 q14) =>
                                                         have q122 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) q97 q57 _ (@Tropic.Mag.plus q7 q19 _ _
                                                         (@Tropic.Mag.weak q7 q19 _ _ q14 _ (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q8 _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) (@Scale.R.mod G q4) q48 (Tropic.Mag.rootMark q7
                                                         (Scale.v G))) _ (@Tropic.Mag.plus q7 q19 _ _ q114 _ (@Tropic.Mag.weak q7 q19 _ q42 q16 _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) q14 _
                                                         (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q121 q93 (Tropic.Mag.twoMark q7 (Scale.v G))))) (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q122 :) :);
                                                         have q124 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q123 :); have q135 := (fun (q100 : ¬Tropic.Good q7 false false q10) =>
                                                         have q103 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 6 q10 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) (@Scale.R.mod G (Scale.res G q3)) q100
                                                         (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q118 := (fun (q102 : Tropic.Cmp q7 q42 q16 q10) => have q115 := (Tropic.Mag.weak _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 6 q10 19 rfl rfl) q102 q93 (Tropic.Mag.twoMark q7 (Scale.v G)) :);
                                                         have q116 := (Tropic.Mag.plus _ _ _ _ q103 _ (Tropic.Mag.plus _ _ _ _ q114 _ q115) :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) _ _
                                                         (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) q97 q57 _ q116 (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q117 :) :);
                                                         have q119 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q19 6 q10 19 rfl rfl) q118 :); have q120 := (Tropic.Lin.plus _ _ _ _ _
                                                         (Tropic.Lin.ofZero _ _ true q16 _ q40) (Tropic.Pack.spot (Nat.pow 19 6)) q119 :); have q130 := (fun (q101 : ¬Tropic.Promo q7 true q16 (hi s)) =>
                                                         have q125 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 11 (hi s) 19 rfl rfl) q101 :); have q127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 19 11))) q125 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q37 q126) :); have q128 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                         (Nat.pow 19 5)) q124 _ q127 :); (Tropic.Lin.finish q7 q19 true q16 true (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 7)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 19 9)))))) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))))) (Tropic.Lin.plus _ _ _ _ _ q120 _ q128) 0 (@Tropic.checked q7 q19 _ 19 rfl rfl)
                                                         (Tropic.Step.promo_sign _ _ _ _ q89) :) :); have q131 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q130) :); have q132 := (Tropic.Mag.weak _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 11 (hi s) 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) (@hi_mod G s) (Tropic.Step.cmp_link _ q42 _ _ q131 q93) (Tropic.Mag.rootMark q7
                                                         (Scale.v G)) :); have q133 := (Tropic.Mag.plus _ _ _ _ q132 _ (@Tropic.Mag.plus q7 q19 _ _ q114 _ (@Tropic.Mag.weak q7 q19 _ q42 q16 _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) _ _
                                                         (Tropic.spot_intro q7 q19 11 (hi s) 19 rfl rfl) q131 q93 (Tropic.Mag.twoMark q7 (Scale.v G)))) :); have q134 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) q97 q57 _ q133 (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q134 :) :);
                                                         have q137 := (fun (q99 : Tropic.Cmp q7 q42 q16 q10) => Tropic.Step.cmp_link _ _ _ _ q99 q93 (Classical.byContradiction q135) :); have q138 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                                                         (Tropic.spot_intro q7 q19 6 q10 19 rfl rfl) q137 :); have q139 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q40) (Tropic.Pack.spot (Nat.pow 19 6)) q138 :);
                                                         have q144 := (fun (q98 : ¬Tropic.Promo q7 true q16 (hi s)) => have q140 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 11 (hi s) 19 rfl rfl) q98 :);
                                                         have q141 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) q140 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))
                                                         (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q37 q126) :); have q142 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 5)) q124 _ q141 :); (Tropic.Lin.finish q7 q19 true q16 true
                                                         (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))))) (Tropic.Pack.spot (Nat.pow 19 6)))
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))))
                                                         (Tropic.Lin.plus _ _ _ _ _ q139 _ q142) 0 (@Tropic.checked q7 q19 _ 19 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q89) :) :); have q145 := (Tropic.Step.promo_cmp _ _ _ _
                                                         (Classical.byContradiction q144) :); have q146 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 11 (hi s) 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl)
                                                         (@hi_mod G s) (Tropic.Step.cmp_link _ q42 _ _ q145 q93) (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q147 := (Tropic.Mag.plus _ _ _ _ q146 _ (@Tropic.Mag.plus q7 q19 _ _ q114 _
                                                         (@Tropic.Mag.weak q7 q19 _ q42 q16 _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 11 (hi s) 19 rfl rfl) q145 q93 (Tropic.Mag.twoMark q7
                                                         (Scale.v G)))) :); have q148 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) q97 q57 _ q147
                                                         (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q148 :) :); have q150 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) q149 :);
                                                         have q154 := (fun (q87 : ¬Tropic.Promo q7 false q13 q2) => have q88 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) q87 :);
                                                         have q151 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 9)) q88 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) q150 :); have q152 := (Tropic.Lin.plus _ _ _ _ _
                                                         (@Tropic.Lin.ofZero q7 q19 _ q13 _ (@Tropic.Lin.radd q7 q19 q16 _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) q13 _ (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q2 _
                                                         (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) (@Tropic.Op.subRow q7 q2 q13))) _ q151 :); (Tropic.Lin.finish q7 q19 true q13 false (Tropic.Pack.spot (Nat.pow 19 7))
                                                         (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 7)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))) q152 0
                                                         (@Tropic.checked q7 q19 _ 19 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q75) :) :); have q155 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q154) :); have q157 := (fun
                                                         (q83 : ¬Tropic.Promo q7 false q2 q3) => have q84 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q3 19 rfl rfl) q83 :); have q85 := (Tropic.Lin.plus _ _ _ _
                                                         (Tropic.Pack.spot (Nat.pow 19 1)) q84 (Tropic.Pack.spot (Nat.pow 19 8)) (@Tropic.Lin.ofGood q7 q19 _ q2 _ _ _ (@Tropic.spot_intro q7 q19 8 _ 19 rfl rfl)
                                                         (Classical.byContradiction q29)) :); have q86 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q19 _ q2 _ q21) _ q85 :); (Tropic.Lin.finish q7 q19 true q2 false (Tropic.Pack.spot
                                                         (Nat.pow 19 9)) (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot
                                                         (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 8)))) q86 0
                                                         (@Tropic.checked q7 q19 _ 19 rfl rfl) q155 :) :); have q158 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q157) :); have q160 := (fun (q77 : ¬Tropic.Cmp q7 q42 q3
                                                         (lo s)) => have q78 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q19 2 (lo s) 19 rfl rfl) q77 :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                         (Nat.pow 19 2)) q78 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q79 q80) :); have q82 := (Tropic.Lin.plus _ _ _ _ _
                                                         (@Tropic.Lin.ofZero q7 q19 _ q3 _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 14 _ 19 rfl rfl) q3 _ (Tropic.spot_intro q7 q19 1 q3 19 rfl rfl) _ _
                                                         (Tropic.spot_intro q7 q19 2 (lo s) 19 rfl rfl) (@Tropic.Op.subRow q7 _ q3))) _ q81 :); (Tropic.Lin.finish q7 q19 true q3 false (Tropic.Pack.spot (Nat.pow 19 1))
                                                         (Tropic.spot_intro q7 q19 1 q3 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 1)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))))) q82 0
                                                         (@Tropic.checked q7 q19 _ 19 rfl rfl) q158 :) :); have q161 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q157) :); have q162 := (Tropic.Step.promo_cmp _ _ _ _
                                                         (Classical.byContradiction q154) :); have q163 := (Tropic.Step.cmp_link _ q42 _ _ q161 (Tropic.Step.cmp_link _ q42 _ _ q162 q92) :); have q164 := (Tropic.Step.cmp_link _ _ _ _
                                                         (Classical.byContradiction q160) q163 :); have q165 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 2 (lo s) 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl)
                                                         (@lo_mod G s) q164 (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q172 := (fun (q166 : ¬Tropic.Promo q7 false q2 (lo s)) => have q168 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 2 (lo s) 19 rfl rfl) q166 :); have q169 := (Tropic.Lin.plus _ _ _ _ _ q167 (Tropic.Pack.spot (Nat.pow 19 2)) q168 :); (Tropic.Lin.finish q7 q19 true q2 false
                                                         (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))))) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.plus
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Lin.plus _ _ _ _ _ q169 _ q170) 0 (@Tropic.checked q7 q19 _ 19 rfl rfl) q155 :) :);
                                                         have q173 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q172) :); have q174 := (Tropic.Mag.weak _ _ _ q42 _ _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) _ _
                                                         (Tropic.spot_intro q7 q19 2 (lo s) 19 rfl rfl) q173 (Tropic.Step.cmp_link _ q42 _ _ q162 q92) (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q176 := (fun (q76 : ¬Tropic.Cmp q7
                                                         (Scale.v G) q2 q8) => have q175 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) q76 q57 _
                                                         (Tropic.Mag.plus _ _ _ _ q165 _ q174) (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q175 :) :); have q177 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2)
                                                         (Classical.byContradiction q176) :); have q178 := (@Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q16) (@Iff.refl _) q177 :); have q184 := (fun (q182 : ¬Tropic.Cmp q7 (Scale.v G) q2 q8) =>
                                                         have q183 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) q182 q57 _ (@Tropic.Mag.plus q7 q19 _ _
                                                         (@Tropic.Mag.weak q7 q19 _ _ _ _ (Tropic.spot_intro q7 q19 2 (lo s) 19 rfl rfl) q8 _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) (@lo_mod G s) (@Tropic.Step.cmp_link q7 q42 q2 _ q173
                                                         (Tropic.Step.cmp_link _ q42 _ _ q162 q92)) (Tropic.Mag.rootMark q7 (Scale.v G))) _ q174) (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q183 :) :);
                                                         have q185 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q184) :); have q186 := (@Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q16) (@Iff.refl _) q185 :);
                                                         have q190 := (Tropic.Step.cmp_link _ q42 _ _ q173 (Tropic.Step.cmp_link _ q42 _ _ q162 q92) :); have q191 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 2
                                                         (lo s) 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) (@lo_mod G s) q190 (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q274 := (fun
                                                         (q198 : Tropic.Promo q7 true q13 q16) => have q201 := (Tropic.Step.cmp_link _ q42 _ _ (Tropic.Step.promo_cmp _ _ _ _ q198) q92 :); have q203 := (fun (q200 : ¬Tropic.Cmp q7
                                                         (Scale.v G) q8 q16) => have q202 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) q200 q201 _
                                                         (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.plus q7 q19 _ _ q58 _ (@Tropic.Mag.weak q7 q19 _ q42 q14 _ (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q13 _
                                                         (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q75) q48 (Tropic.Mag.twoMark q7 (Scale.v G)))) _ (@Tropic.Mag.plus q7 q19 _ _ q68 _
                                                         (@Tropic.Mag.weak q7 q19 _ q42 q13 _ (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q16 _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q198) q92
                                                         (Tropic.Mag.twoMark q7 (Scale.v G))))) (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q202 :) :); have q205 := (fun (q199 : Tropic.Cmp q7 (Scale.v G) q2 q8) =>
                                                         @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q16) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) q199) (Classical.byContradiction q203) :); have q215 := (fun
                                                         (q213 : Tropic.Cmp q7 q42 q2 q13) => have q214 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) q205 q57 _
                                                         (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.weak q7 q19 _ _ q13 _ (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q8 _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) (@Scale.R.mod G _) q92
                                                         (Tropic.Mag.rootMark q7 (Scale.v G))) _ (@Tropic.Mag.weak q7 q19 _ q42 q2 _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) q13 _ (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q213
                                                         (@Tropic.Step.cmp_z q7 _ q2 q8 q205) (Tropic.Mag.twoMark q7 (Scale.v G)))) (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q214 :) :);
                                                         have q216 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q215 :); have q221 := (fun (q212 : ¬Tropic.Cmp q7 q42 q2 q16) =>
                                                         have q217 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) q212 :); have q218 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 19 7))) q216 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) q217 :); have q219 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q19 _ q2 _
                                                         (@Tropic.Lin.radd q7 q19 q16 _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) q13 _ (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q2 _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl)
                                                         (@Tropic.Op.subRow q7 q2 q13))) _ q218 :); (Tropic.Lin.finish q7 q19 false q2 true (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))) q219 0 (@Tropic.checked q7 q19 _ 19 rfl rfl)
                                                         (Tropic.Step.cmp_z _ _ _ _ q205) :) :); have q222 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl)
                                                         (Classical.byContradiction q221) (Tropic.Step.cmp_z _ _ _ _ q205) (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q231 := (fun (q229 : Tropic.Cmp q7 q42 q16 q14) =>
                                                         have q230 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) q205 q57 _ (@Tropic.Mag.plus q7 q19 _ _
                                                         (@Tropic.Mag.weak q7 q19 _ _ q14 _ (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q8 _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) (@Scale.R.mod G q4) q48 (Tropic.Mag.rootMark q7
                                                         (Scale.v G))) _ (@Tropic.Mag.plus q7 q19 _ _ q222 _ (@Tropic.Mag.weak q7 q19 _ q42 q16 _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) q14 _
                                                         (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q229 q201 (Tropic.Mag.twoMark q7 (Scale.v G))))) (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q230 :) :);
                                                         have q232 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q231 :); have q242 := (fun (q208 : ¬Tropic.Good q7 false false q10) =>
                                                         have q211 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 6 q10 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) (@Scale.R.mod G (Scale.res G q3)) q208
                                                         (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q226 := (fun (q210 : Tropic.Cmp q7 q42 q16 q10) => have q223 := (Tropic.Mag.weak _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 6 q10 19 rfl rfl) q210 q201 (Tropic.Mag.twoMark q7 (Scale.v G)) :);
                                                         have q224 := (Tropic.Mag.plus _ _ _ _ q211 _ (Tropic.Mag.plus _ _ _ _ q222 _ q223) :); have q225 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) _ _
                                                         (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) q205 q57 _ q224 (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q225 :) :);
                                                         have q227 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q19 6 q10 19 rfl rfl) q226 :); have q228 := (Tropic.Lin.plus _ _ _ _ _
                                                         (Tropic.Lin.ofZero _ _ true q16 _ q40) (Tropic.Pack.spot (Nat.pow 19 6)) q227 :); have q237 := (fun (q209 : ¬Tropic.Promo q7 true q16 (hi s)) =>
                                                         have q233 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 11 (hi s) 19 rfl rfl) q209 :); have q234 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 19 11))) q233 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q37 q126) :); have q235 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                         (Nat.pow 19 5)) q232 _ q234 :); (Tropic.Lin.finish q7 q19 true q16 true (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 7)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 19 9)))))) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))))) (Tropic.Lin.plus _ _ _ _ _ q228 _ q235) 0 (@Tropic.checked q7 q19 _ 19 rfl rfl)
                                                         (Tropic.Step.promo_sign _ _ _ _ q198) :) :); have q238 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q237) :); have q239 := (Tropic.Mag.weak _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 11 (hi s) 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) (@hi_mod G s) (Tropic.Step.cmp_link _ q42 _ _ q238 q201) (Tropic.Mag.rootMark q7
                                                         (Scale.v G)) :); have q240 := (Tropic.Mag.plus _ _ _ _ q239 _ (@Tropic.Mag.plus q7 q19 _ _ q222 _ (@Tropic.Mag.weak q7 q19 _ q42 q16 _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) _ _
                                                         (Tropic.spot_intro q7 q19 11 (hi s) 19 rfl rfl) q238 q201 (Tropic.Mag.twoMark q7 (Scale.v G)))) :); have q241 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) q205 q57 _ q240 (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q241 :) :);
                                                         have q244 := (fun (q207 : Tropic.Cmp q7 q42 q16 q10) => Tropic.Step.cmp_link _ _ _ _ q207 q201 (Classical.byContradiction q242) :);
                                                         have q245 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q19 6 q10 19 rfl rfl) q244 :); have q246 := (Tropic.Lin.plus _ _ _ _ _
                                                         (Tropic.Lin.ofZero _ _ true q16 _ q40) (Tropic.Pack.spot (Nat.pow 19 6)) q245 :); have q252 := (fun (q250 : Tropic.Cmp q7 q42 q2 q13) => have q251 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) q205 q57 _ (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.weak q7 q19 _ _ q13 _
                                                         (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q8 _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) (@Scale.R.mod G _) q92 (Tropic.Mag.rootMark q7 (Scale.v G))) _
                                                         (@Tropic.Mag.weak q7 q19 _ q42 q2 _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) q13 _ (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q250 (Tropic.Step.cmp_link _ q42 _ _ q162 q92)
                                                         (Tropic.Mag.twoMark q7 (Scale.v G)))) (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q251 :) :); have q253 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                         (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q252 :); have q258 := (fun (q249 : ¬Tropic.Cmp q7 q42 q2 q16) => have q254 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                         (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) q249 :); have q255 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q253 (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 19 13))) q254 :); have q256 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q19 _ q2 _ (@Tropic.Lin.radd q7 q19 q16 _
                                                         (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) q13 _ (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q2 _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl)
                                                         (@Tropic.Op.subRow q7 q2 q13))) _ q255 :); (Tropic.Lin.finish q7 q19 false q2 true (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))) q256 0 (@Tropic.checked q7 q19 _ 19 rfl rfl)
                                                         (Tropic.Step.cmp_link _ q42 _ _ q162 q92) :) :); have q259 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl)
                                                         (Classical.byContradiction q258) (Tropic.Step.cmp_link _ q42 _ _ q162 q92) (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q263 := (fun (q247 : Tropic.Cmp q7 q42 q16 q14) =>
                                                         have q260 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q247 q201 (Tropic.Mag.twoMark q7
                                                         (Scale.v G)) :); have q261 := (Tropic.Mag.plus _ _ _ _ q248 _ (Tropic.Mag.plus _ _ _ _ q259 _ q260) :); have q262 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) q205 q57 _ q261 (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q262 :) :);
                                                         have q264 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q263 :); have q269 := (fun (q206 : ¬Tropic.Promo q7 true q16 (hi s)) =>
                                                         have q265 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 11 (hi s) 19 rfl rfl) q206 :); have q266 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 19 11))) q265 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q37 q126) :); have q267 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                         (Nat.pow 19 5)) q264 _ q266 :); (Tropic.Lin.finish q7 q19 true q16 true (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 7)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 19 9)))))) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))))) (Tropic.Lin.plus _ _ _ _ _ q246 _ q267) 0 (@Tropic.checked q7 q19 _ 19 rfl rfl)
                                                         (Tropic.Step.promo_sign _ _ _ _ q198) :) :); have q270 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q269) :); have q271 := (Tropic.Mag.weak _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 11 (hi s) 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) (@hi_mod G s) (Tropic.Step.cmp_link _ q42 _ _ q270 q201) (Tropic.Mag.rootMark q7
                                                         (Scale.v G)) :); have q272 := (Tropic.Mag.plus _ _ _ _ q271 _ (@Tropic.Mag.plus q7 q19 _ _ q259 _ (@Tropic.Mag.weak q7 q19 _ q42 q16 _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) _ _
                                                         (Tropic.spot_intro q7 q19 11 (hi s) 19 rfl rfl) q270 q201 (Tropic.Mag.twoMark q7 (Scale.v G)))) :); have q273 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) q205 q57 _ q272 (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q273 :) :);
                                                         have q275 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) q274 :); have q276 := (Tropic.Lin.plus _ _ _ _ _ q197 (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 19 13))) q275 :); have q280 := (fun (q196 : ¬Tropic.Promo q7 false q13 q3) => have q277 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 1 q3 19 rfl rfl) q196 :); have q278 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 1)) q277 (Tropic.Pack.spot (Nat.pow 19 8))
                                                         (@Tropic.Lin.ofGood q7 q19 _ q13 _ _ _ (@Tropic.spot_intro q7 q19 8 _ 19 rfl rfl) (Classical.byContradiction q29)) :); (Tropic.Lin.finish q7 q19 true q13 false (Tropic.Pack.spot
                                                         (Nat.pow 19 7)) (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Lin.plus _ _ _ _ _ q276 _ q278) 0 (@Tropic.checked q7 q19 _ 19 rfl rfl)
                                                         (Tropic.Step.promo_sign _ _ _ _ q75) :) :); have q281 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q280) :); have q283 := (fun (q192 : ¬Tropic.Cmp q7 q42 q3
                                                         (lo s)) => have q193 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q19 2 (lo s) 19 rfl rfl) q192 :); have q194 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                         (Nat.pow 19 2)) q193 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q79 q80) :); have q195 := (Tropic.Lin.plus _ _ _ _ _
                                                         (@Tropic.Lin.ofZero q7 q19 _ q3 _ (@Tropic.Lin.radd q7 q19 _ _ q79 q3 _ (Tropic.spot_intro q7 q19 1 q3 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 2 (lo s) 19 rfl rfl)
                                                         (@Tropic.Op.subRow q7 _ q3))) _ q194 :); (Tropic.Lin.finish q7 q19 true q3 false (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q7 q19 1 q3 19 rfl rfl) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))))) q195 0 (@Tropic.checked q7 q19 _ 19 rfl rfl) q281 :) :);
                                                         have q284 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q280) :); have q285 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q3 19 rfl rfl) _ _
                                                         (Tropic.spot_intro q7 q19 2 (lo s) 19 rfl rfl) (Classical.byContradiction q283) (Tropic.Step.cmp_link _ q42 _ _ q284 q92) (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q287 := (fun
                                                         (q189 : ¬Tropic.Cmp q7 (Scale.v G) q3 q8) => have q286 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) _ _
                                                         (Tropic.spot_intro q7 q19 1 q3 19 rfl rfl) q189 q57 _ (Tropic.Mag.plus _ _ _ _ q191 _ q285) (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q286 :) :);
                                                         have q288 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q287) :); have q289 := (@Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q11) (@Iff.refl _) q288 :);
                                                         have q301 := (fun (q181 : ¬Tropic.Good q7 false false q11) => have q292 := (fun (q188 : Tropic.Promo q7 false q14 q11) => have q290 := (Tropic.Mag.plus _ _ _ _ q58 _
                                                         (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.weak q7 q19 _ q42 q14 _ (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q11 _ (Tropic.spot_intro q7 q19 3 q11 19 rfl rfl)
                                                         (@Tropic.Step.promo_cmp q7 q14 q11 _ q188) q48 (Tropic.Mag.twoMark q7 (Scale.v G))) _ q68) :); have q291 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 3 q11 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) q289 q181 _ q290 (@Tropic.checked q7 q19 _ 19 rfl rfl) :);
                                                         (Tropic.Mag.finish _ _ q291 :) :); have q293 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 3 q11 19 rfl rfl) q292 :); have q294 := (Tropic.Lin.plus _ _ _ _
                                                         (Tropic.Pack.spot (Nat.pow 19 3)) q293 (Tropic.Pack.spot (Nat.pow 19 8)) q30 :); have q298 := (fun (q187 : ¬Tropic.Promo q7 true q14 q16) =>
                                                         have q295 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) q187 :); have q296 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q23)
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) q295 :); (Tropic.Lin.finish q7 q19 true q14 false (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl)
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 6)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 1)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot
                                                         (Nat.pow 19 8)))) (Tropic.Lin.plus _ _ _ _ _ q296 _ q294) 0 (@Tropic.checked q7 q19 _ 19 rfl rfl) q33 :) :); have q299 := (Tropic.Step.promo_cmp _ _ _ _
                                                         (Classical.byContradiction q298) :); have q300 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) q186
                                                         (Tropic.Step.cmp_link _ q42 _ _ q299 q48) _ (@Tropic.Mag.plus q7 q19 _ _ q58 _ (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.weak q7 q19 _ q42 q14 _
                                                         (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q16 _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) q299 q48 (Tropic.Mag.twoMark q7 (Scale.v G))) _ q68))
                                                         (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q300 :) :); have q302 := (Tropic.Step.of_zero q7 q11 false (Classical.byContradiction q301) :); have q303 := (fun
                                                         (q180 : Tropic.Promo q7 false q14 q11) => Tropic.Step.promo_sign _ _ _ _ q180 q302 :); have q304 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 3 q11 19 rfl rfl) q303 :); have q305 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 3)) q304 (Tropic.Pack.spot (Nat.pow 19 8)) q30 :);
                                                         have q309 := (fun (q179 : ¬Tropic.Promo q7 true q14 q16) => have q306 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) q179 :);
                                                         have q307 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) q306 :); (Tropic.Lin.finish q7 q19 true q14 false
                                                         (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 19 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Lin.plus _ _ _ _ _ q307 _ q305) 0
                                                         (@Tropic.checked q7 q19 _ 19 rfl rfl) q33 :) :); have q310 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q309) :); have q311 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) q178 (Tropic.Step.cmp_link _ q42 _ _ q310 q48) _ (@Tropic.Mag.plus q7 q19 _ _ q58 _
                                                         (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.weak q7 q19 _ q42 q14 _ (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q16 _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) q310 q48
                                                         (Tropic.Mag.twoMark q7 (Scale.v G))) _ q68)) (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q311 :) :); have q313 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q312 :); have q318 := (fun (q74 : ¬Tropic.Promo q7 true q14 q10) => have q314 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 6 q10 19 rfl rfl) q74 :); have q315 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 7)) q313 (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 19 6))) q314 :); have q316 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q19 _ q14 _ (@Tropic.Lin.radd q7 q19 q14 _ (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q10 _
                                                         (Tropic.spot_intro q7 q19 6 q10 19 rfl rfl) q13 _ (@Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) (@Tropic.Op.subRow q7 q13 q10))) _ q315 :); (Tropic.Lin.finish q7 q19 true q14 false
                                                         (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot
                                                         (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 19 6))))) q316 0 (@Tropic.checked q7 q19 _ 19 rfl rfl) q33 :) :); have q319 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q318) :);
                                                         have q320 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 6 q10 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) (@Scale.R.mod G (Scale.res G q3))
                                                         (Tropic.Step.cmp_link _ q42 _ _ q319 q48) (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q417 := (fun (q323 : ¬Tropic.Good q7 false false q13) => have q366 := (fun
                                                         (q327 : Tropic.Promo q7 true q14 q16) => have q342 := (Tropic.Step.cmp_link _ q42 _ _ (Tropic.Step.promo_cmp _ _ _ _ q327) q48 :); have q362 := (fun (q328 : ¬Tropic.Cmp q7
                                                         (Scale.v G) q2 q8) => have q334 := (fun (q332 : Tropic.Cmp q7 q42 q2 q13) => have q333 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) _ _
                                                         (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) q328 q57 _ (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.weak q7 q19 _ _ q13 _ (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q8 _
                                                         (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) (@Scale.R.mod G _) q323 (Tropic.Mag.rootMark q7 (Scale.v G))) _ (@Tropic.Mag.weak q7 q19 _ q42 q2 _
                                                         (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) q13 _ (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q332 (@Tropic.Step.cmp_z q7 _ q2 q8 q328) (Tropic.Mag.twoMark q7 (Scale.v G))))
                                                         (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q333 :) :); have q335 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q334 :);
                                                         have q340 := (fun (q331 : ¬Tropic.Cmp q7 q42 q2 q16) => have q336 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) q331 :);
                                                         have q337 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q335 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) q336 :);
                                                         have q338 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q19 _ q2 _ (@Tropic.Lin.radd q7 q19 q16 _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) q13 _
                                                         (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q2 _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) (@Tropic.Op.subRow q7 q2 q13))) _ q337 :); (Tropic.Lin.finish q7 q19 false q2 true
                                                         (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot
                                                         (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 19 13))))) q338 0 (@Tropic.checked q7 q19 _ 19 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q328) :) :); have q341 := (Tropic.Mag.weak _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) (Classical.byContradiction q340) (Tropic.Step.cmp_z _ _ _ _ q328) (Tropic.Mag.twoMark q7
                                                         (Scale.v G)) :); have q346 := (fun (q330 : Tropic.Cmp q7 q42 q16 q10) => have q343 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) _ _
                                                         (Tropic.spot_intro q7 q19 6 q10 19 rfl rfl) q330 q342 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q344 := (Tropic.Mag.plus _ _ _ _ q320 _ (Tropic.Mag.plus _ _ _ _ q341 _ q343) :);
                                                         have q345 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) q328 q57 _ q344
                                                         (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q345 :) :); have q347 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q19 6 q10 19 rfl rfl) q346 :);
                                                         have q348 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q40) (Tropic.Pack.spot (Nat.pow 19 6)) q347 :); have q351 := (fun (q349 : Tropic.Cmp q7 q42 q16 q14) =>
                                                         have q350 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) q328 q57 _ (@Tropic.Mag.plus q7 q19 _ _ q248 _
                                                         (@Tropic.Mag.plus q7 q19 _ _ q341 _ (@Tropic.Mag.weak q7 q19 _ q42 q16 _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) q14 _ (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q349 q342
                                                         (Tropic.Mag.twoMark q7 (Scale.v G))))) (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q350 :) :); have q352 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                                                         (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q351 :); have q357 := (fun (q329 : ¬Tropic.Promo q7 true q16 (hi s)) => have q353 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 11 (hi s) 19 rfl rfl) q329 :); have q354 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) q353 (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q37 q126) :); have q355 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 5)) q352 _ q354 :);
                                                         (Tropic.Lin.finish q7 q19 true q16 true (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))
                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))))
                                                         (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 19 10)))))) (Tropic.Lin.plus _ _ _ _ _ q348 _ q355) 0 (@Tropic.checked q7 q19 _ 19 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q327) :) :);
                                                         have q358 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q357) :); have q359 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 11 (hi s) 19 rfl rfl) _ _
                                                         (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) (@hi_mod G s) (Tropic.Step.cmp_link _ q42 _ _ q358 q342) (Tropic.Mag.rootMark q7 (Scale.v G)) :);
                                                         have q360 := (Tropic.Mag.plus _ _ _ _ q359 _ (@Tropic.Mag.plus q7 q19 _ _ q341 _ (@Tropic.Mag.weak q7 q19 _ q42 q16 _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) _ _
                                                         (Tropic.spot_intro q7 q19 11 (hi s) 19 rfl rfl) q358 q342 (Tropic.Mag.twoMark q7 (Scale.v G)))) :); have q361 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) q328 q57 _ q360 (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q361 :) :);
                                                         have q363 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q362) :); have q364 := (@Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q16) (@Iff.refl _) q363 :);
                                                         have q365 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) q364 q342 _
                                                         (@Tropic.Mag.plus q7 q19 _ _ q58 _ (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.weak q7 q19 _ q42 q14 _ (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q16 _
                                                         (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q327) q48 (Tropic.Mag.twoMark q7 (Scale.v G))) _ q68)) (@Tropic.checked q7 q19 _ 19 rfl rfl) :);
                                                         (Tropic.Mag.finish _ _ q365 :) :); have q367 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) q366 :); have q368 := (Tropic.Lin.plus _ _ _ _ _
                                                         (Tropic.Lin.ofZero _ _ true q14 _ q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) q367 :); have q372 := (fun (q326 : ¬Tropic.Promo q7 false q14 q11) =>
                                                         have q369 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 3 q11 19 rfl rfl) q326 :); have q370 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 3)) q369
                                                         (Tropic.Pack.spot (Nat.pow 19 8)) q30 :); (Tropic.Lin.finish q7 q19 true q14 false (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 19 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 8))))
                                                         (Tropic.Lin.plus _ _ _ _ _ q368 _ q370) 0 (@Tropic.checked q7 q19 _ 19 rfl rfl) q33 :) :); have q373 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q372) :);
                                                         have q375 := (fun (q325 : ¬Tropic.Cmp q7 (Scale.v G) q8 q11) => have q374 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 3 q11 19 rfl rfl) _ _
                                                         (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) q325 (Tropic.Step.cmp_link _ q42 _ _ q373 q48) _ (@Tropic.Mag.plus q7 q19 _ _ q58 _ (@Tropic.Mag.plus q7 q19 _ _
                                                         (@Tropic.Mag.weak q7 q19 _ q42 q14 _ (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q11 _ (Tropic.spot_intro q7 q19 3 q11 19 rfl rfl) q373 q48 (Tropic.Mag.twoMark q7
                                                         (Scale.v G))) _ q68)) (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q374 :) :); have q377 := (fun (q324 : Tropic.Cmp q7 (Scale.v G) q3 q8) => @Iff.mp _
                                                         (¬Tropic.Cmp q7 (Scale.v G) q8 q11) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q3) q324) (Classical.byContradiction q375) :); have q383 := (fun
                                                         (q381 : Tropic.Cmp q7 q42 q3 q13) => have q382 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q3 19 rfl rfl) q377 q57 _
                                                         (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.weak q7 q19 _ _ q13 _ (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q8 _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) (@Scale.R.mod G _) q323
                                                         (Tropic.Mag.rootMark q7 (Scale.v G))) _ (@Tropic.Mag.weak q7 q19 _ q42 q3 _ (Tropic.spot_intro q7 q19 1 q3 19 rfl rfl) q13 _ (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q381
                                                         (@Tropic.Step.cmp_z q7 _ q3 q8 q377) (Tropic.Mag.twoMark q7 (Scale.v G)))) (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q382 :) :);
                                                         have q386 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q383 :); have q387 := (Tropic.Lin.plus _ _ _ _ _ q385 (Tropic.Pack.spot
                                                         (Nat.pow 19 7)) q386 :); have q390 := (fun (q388 : Tropic.Cmp q7 q42 q3 q14) => have q389 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) _ _
                                                         (Tropic.spot_intro q7 q19 1 q3 19 rfl rfl) q377 q57 _ (@Tropic.Mag.plus q7 q19 _ _ q248 _ (@Tropic.Mag.weak q7 q19 _ q42 q3 _ (Tropic.spot_intro q7 q19 1 q3 19 rfl rfl) q14 _
                                                         (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q388 (@Tropic.Step.cmp_z q7 _ q3 q8 q377) (Tropic.Mag.twoMark q7 (Scale.v G)))) (@Tropic.checked q7 q19 _ 19 rfl rfl) :);
                                                         (Tropic.Mag.finish _ _ q389 :) :); have q391 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q390 :); have q395 := (fun
                                                         (q384 : ¬Tropic.Cmp q7 q42 q3 q11) => have q392 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q19 3 q11 19 rfl rfl) q384 :); have q393 := (Tropic.Lin.plus _ _ _ _
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q391 (Tropic.Pack.spot (Nat.pow 19 3)) q392 :); (Tropic.Lin.finish q7 q19 false q3 false (Tropic.Pack.spot (Nat.pow 19 1))
                                                         (Tropic.spot_intro q7 q19 1 q3 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5))
                                                         (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3))
                                                         (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 19 5))) (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Lin.plus _ _ _ _ _ q387 _ q393) 0 (@Tropic.checked q7 q19 _ 19 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q377) :) :);
                                                         have q396 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q3 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 3 q11 19 rfl rfl) (Classical.byContradiction q395)
                                                         (Tropic.Step.cmp_z _ _ _ _ q377) (Tropic.Mag.rootMark q7 q42) :); have q399 := (fun (q380 : Tropic.Cmp q7 q42 q11 q13) => have q397 := (Tropic.Mag.weak _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 3 q11 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q380 (Tropic.Step.cmp_link _ q42 _ _ q373 q48) (Tropic.Mag.rootMark q7 q42) :);
                                                         have q398 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q3 19 rfl rfl) q383 q323 _
                                                         (Tropic.Mag.plus _ _ _ _ q396 _ q397) (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q398 :) :); have q400 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                         (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q399 :); have q401 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q379) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 19 7))) q400 :); have q404 := (fun (q402 : Tropic.Cmp q7 q42 q11 q14) => have q403 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) _ _
                                                         (Tropic.spot_intro q7 q19 1 q3 19 rfl rfl) q377 q57 _ (@Tropic.Mag.plus q7 q19 _ _ q248 _ (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.weak q7 q19 _ q42 q3 _
                                                         (Tropic.spot_intro q7 q19 1 q3 19 rfl rfl) q11 _ (Tropic.spot_intro q7 q19 3 q11 19 rfl rfl) (Classical.byContradiction q395) (Tropic.Step.cmp_z _ _ _ _ q377) (Tropic.Mag.twoMark q7
                                                         (Scale.v G))) _ (@Tropic.Mag.weak q7 q19 _ q42 q11 _ (Tropic.spot_intro q7 q19 3 q11 19 rfl rfl) q14 _ (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q402
                                                         (Tropic.Step.cmp_link _ q42 _ _ q373 q48) (Tropic.Mag.twoMark q7 (Scale.v G))))) (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q403 :) :);
                                                         have q405 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q404 :); have q409 := (Tropic.Step.promo_sign _ _ _ _
                                                         (Classical.byContradiction q372) :); have q411 := (fun (q378 : ¬Tropic.Promo q7 false q11 (lo s)) => have q406 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 2
                                                         (lo s) 19 rfl rfl) q378 :); have q407 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 2)) q406 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14)))
                                                         (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q79 q80) :); have q408 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 5)) q405 _ q407 :); (Tropic.Lin.finish q7 q19 true q11 false
                                                         (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q7 q19 3 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))))))
                                                         (Tropic.Lin.plus _ _ _ _ _ q401 _ q408) 0 (@Tropic.checked q7 q19 _ 19 rfl rfl) q409 :) :); have q412 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q411) :);
                                                         have q413 := (Tropic.Step.cmp_link _ q42 _ _ q412 (Tropic.Step.cmp_link _ q42 _ _ q373 q48) :); have q414 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 2
                                                         (lo s) 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) (@lo_mod G s) q413 (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q415 := (Tropic.Mag.plus _ _ _ _ q414 _
                                                         (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.weak q7 q19 _ q42 q3 _ (Tropic.spot_intro q7 q19 1 q3 19 rfl rfl) q11 _ (Tropic.spot_intro q7 q19 3 q11 19 rfl rfl)
                                                         (Classical.byContradiction q395) (Tropic.Step.cmp_z _ _ _ _ q377) (Tropic.Mag.twoMark q7 (Scale.v G))) _ (@Tropic.Mag.weak q7 q19 _ q42 q11 _
                                                         (Tropic.spot_intro q7 q19 3 q11 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 2 (lo s) 19 rfl rfl) q412 (Tropic.Step.cmp_link _ q42 _ _ q373 q48) (Tropic.Mag.twoMark q7 (Scale.v G)))) :);
                                                         have q416 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q3 19 rfl rfl) q377 q57 _ q415
                                                         (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q416 :) :); have q458 := (fun (q12 : ¬Tropic.Promo q7 false q14 q11) => have q26 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 3 q11 19 rfl rfl) q12 :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 3)) q26 (Tropic.Pack.spot (Nat.pow 19 8)) q30 :);
                                                         have q35 := (fun (q15 : ¬Tropic.Promo q7 true q14 q16) => have q24 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) q15 :);
                                                         have q25 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) q24 :); (Tropic.Lin.finish q7 q19 true q14 false
                                                         (Tropic.Pack.spot (Nat.pow 19 5)) (@Tropic.spot_intro q7 _ 5 q14 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 19 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q31) 0
                                                         (@Tropic.checked q7 q19 _ 19 rfl rfl) q33 :) :); have q45 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q35) :); have q59 := (Tropic.Mag.weak _ _ _ q42 _ _
                                                         (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) q45 q48 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q69 := (Tropic.Mag.plus _ _ _ _ q58 _
                                                         (Tropic.Mag.plus _ _ _ _ q59 _ q68) :); have q71 := (fun (q44 : ¬Tropic.Cmp q7 (Scale.v G) q8 q16) => have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) q44 (Tropic.Step.cmp_link _ q42 _ _ q45 q48) _ q69
                                                         (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q70 :) :); have q73 := (fun (q43 : Tropic.Cmp q7 (Scale.v G) q2 q8) => @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q16)
                                                         (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) q43) (Classical.byContradiction q71) :); have q419 := (fun (q322 : Tropic.Cmp q7 q42 q2 q13) =>
                                                         Tropic.Step.cmp_link _ _ _ _ q322 (Tropic.Step.cmp_z _ _ _ _ q73) (Classical.byContradiction q417) :); have q420 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                         (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q419 :); have q425 := (fun (q321 : ¬Tropic.Cmp q7 q42 q2 q16) => have q421 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                         (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) q321 :); have q422 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q420 (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 19 13))) q421 :); have q423 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q19 _ q2 _ (@Tropic.Lin.radd q7 q19 q16 _
                                                         (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) q13 _ (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q2 _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl)
                                                         (@Tropic.Op.subRow q7 q2 q13))) _ q422 :); (Tropic.Lin.finish q7 q19 false q2 true (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))) q423 0 (@Tropic.checked q7 q19 _ 19 rfl rfl)
                                                         (Tropic.Step.cmp_z _ _ _ _ q73) :) :); have q426 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl)
                                                         (Classical.byContradiction q425) (Tropic.Step.cmp_z _ _ _ _ q73) (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q430 := (fun (q41 : Tropic.Cmp q7 q42 q16 q10) =>
                                                         have q427 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 6 q10 19 rfl rfl) q41 (Tropic.Step.cmp_link _ q42 _ _ q45 q48)
                                                         (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q428 := (Tropic.Mag.plus _ _ _ _ q320 _ (Tropic.Mag.plus _ _ _ _ q426 _ q427) :); have q429 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) q73 q57 _ q428 (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q429 :) :);
                                                         have q431 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q19 6 q10 19 rfl rfl) q430 :); have q432 := (Tropic.Lin.plus _ _ _ _ _
                                                         (Tropic.Lin.ofZero _ _ true q16 _ q40) (Tropic.Pack.spot (Nat.pow 19 6)) q431 :); have q435 := (fun (q433 : Tropic.Cmp q7 q42 q16 q14) => have q434 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) q73 q57 _ (@Tropic.Mag.plus q7 q19 _ _ q248 _ (@Tropic.Mag.plus q7 q19 _ _ q426 _
                                                         (@Tropic.Mag.weak q7 q19 _ q42 q16 _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) q14 _ (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q433 (Tropic.Step.cmp_link _ q42 _ _ q45 q48)
                                                         (Tropic.Mag.twoMark q7 (Scale.v G))))) (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q434 :) :); have q436 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                                                         (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q435 :); have q440 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 7)) q313 (Tropic.Pack.spot (Nat.pow 19 3)) q26 :);
                                                         have q441 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q439) _ q440 :); have q446 := (fun (q438 : ¬Tropic.Promo q7 true q14 (hi s)) =>
                                                         have q442 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 11 (hi s) 19 rfl rfl) q438 :); have q443 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 19 11))) q442 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q37 q126) :); have q444 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                         (Nat.pow 19 8)) q30 _ q443 :); (Tropic.Lin.finish q7 q19 true q14 false (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 1)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 19 9)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8))
                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))))) (Tropic.Lin.plus _ _ _ _ _ q441 _ q444) 0
                                                         (@Tropic.checked q7 q19 _ 19 rfl rfl) q33 :) :); have q447 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q446) :); have q448 := (Tropic.Mag.weak _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 11 (hi s) 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) (@hi_mod G s) (Tropic.Step.cmp_link _ q42 _ _ q447 q48) (Tropic.Mag.rootMark q7
                                                         (Scale.v G)) :); have q451 := (fun (q437 : Tropic.Promo q7 true q16 (hi s)) => have q449 := (Tropic.Mag.plus _ _ _ _ q448 _ (@Tropic.Mag.plus q7 q19 _ _ q426 _
                                                         (@Tropic.Mag.weak q7 q19 _ q42 q16 _ (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 11 (hi s) 19 rfl rfl) (@Tropic.Step.promo_cmp q7 q16 _ _ q437)
                                                         (Tropic.Step.cmp_link _ q42 _ _ q45 q48) (Tropic.Mag.twoMark q7 (Scale.v G)))) :); have q450 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) _ _
                                                         (Tropic.spot_intro q7 q19 9 q2 19 rfl rfl) q73 q57 _ q449 (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q450 :) :); have q452 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 11 (hi s) 19 rfl rfl) q451 :); have q453 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) q452 (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q37 q126) :); have q454 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 5)) q436 _ q453 :);
                                                         have q456 := (fun (q36 : ¬Tropic.Good q7 true true q16) => Tropic.Lin.finish q7 q19 true q16 true (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.spot_intro q7 q19 13 q16 19 rfl rfl)
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot
                                                         (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 11)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))))) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))))) (Tropic.Lin.plus _ _ _ _ _ q432 _ q454) 0 (@Tropic.checked q7 q19 _ 19 rfl rfl) q36 :);
                                                         (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q35) (Classical.byContradiction q456) :) :); have q459 := (Tropic.Step.promo_cmp _ _ _ _
                                                         (Classical.byContradiction q458) :); have q461 := (fun (q9 : ¬Tropic.Cmp q7 (Scale.v G) q8 q11) => have q460 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                         (@Tropic.spot_intro q7 _ 3 q11 19 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 0 q8 19 rfl rfl) q9 (Tropic.Step.cmp_link _ q42 _ _ q459 q48) _ (@Tropic.Mag.plus q7 q19 _ _ q58 _
                                                         (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.weak q7 q19 _ q42 q14 _ (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q11 _ (Tropic.spot_intro q7 q19 3 q11 19 rfl rfl) q459 q48
                                                         (Tropic.Mag.twoMark q7 (Scale.v G))) _ q68)) (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q460 :) :); have q463 := (fun (q5 : Tropic.Cmp q7 (Scale.v G) q3 q8) =>
                                                         @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q11) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q3) q5) (Classical.byContradiction q461) :); have q467 := (fun
                                                         (q465 : Tropic.Cmp q7 q42 q11 q13) => Tropic.Step.cmp_link _ _ _ _ q465 (Tropic.Step.cmp_link _ q42 _ _ q459 q48) (Classical.byContradiction q417) :);
                                                         have q468 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q467 :); have q469 := (Tropic.Lin.plus _ _ _ _ _
                                                         (Tropic.Lin.ofZero _ _ true q11 _ q379) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q468 :); have q474 := (fun (q472 : Tropic.Cmp q7 q42 q3 q13) =>
                                                         Tropic.Step.cmp_link _ _ _ _ q472 (Tropic.Step.cmp_z _ _ _ _ q463) (Classical.byContradiction q417) :); have q475 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                         (Tropic.spot_intro q7 q19 7 q13 19 rfl rfl) q474 :); have q476 := (Tropic.Lin.plus _ _ _ _ _ q385 (Tropic.Pack.spot (Nat.pow 19 7)) q475 :); have q479 := (fun
                                                         (q477 : Tropic.Cmp q7 q42 q3 q14) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q7 q19 _ _ q8 _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) q3 _
                                                         (Tropic.spot_intro q7 q19 1 q3 19 rfl rfl) q463 q57 _ (@Tropic.Mag.plus q7 q19 _ _ q248 _ (@Tropic.Mag.weak q7 q19 _ q42 q3 _ (Tropic.spot_intro q7 q19 1 q3 19 rfl rfl) q14 _
                                                         (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q477 (Tropic.Step.cmp_z _ _ _ _ q463) (Tropic.Mag.twoMark q7 (Scale.v G)))) (@Tropic.checked q7 q19 _ 19 rfl rfl)) :);
                                                         have q480 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q479 :); have q484 := (fun (q471 : ¬Tropic.Cmp q7 q42 q3 q11) =>
                                                         have q481 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q19 3 q11 19 rfl rfl) q471 :); have q482 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 19 5))) q480 (Tropic.Pack.spot (Nat.pow 19 3)) q481 :); (Tropic.Lin.finish q7 q19 false q3 false (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q7 q19 1 q3 19 rfl rfl)
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.spot (Nat.pow 19 3))))
                                                         (Tropic.Lin.plus _ _ _ _ _ q476 _ q482) 0 (@Tropic.checked q7 q19 _ 19 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q463) :) :); have q485 := (Tropic.Mag.weak _ _ _ _ _ _
                                                         (Tropic.spot_intro q7 q19 1 q3 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 3 q11 19 rfl rfl) (Classical.byContradiction q484) (Tropic.Step.cmp_z _ _ _ _ q463) (Tropic.Mag.twoMark q7
                                                         (Scale.v G)) :); have q489 := (fun (q470 : Tropic.Cmp q7 q42 q11 q14) => have q486 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 3 q11 19 rfl rfl) _ _
                                                         (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q470 (Tropic.Step.cmp_link _ q42 _ _ q459 q48) (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q487 := (Tropic.Mag.plus _ _ _ _ q248 _
                                                         (Tropic.Mag.plus _ _ _ _ q485 _ q486) :); have q488 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) _ _
                                                         (Tropic.spot_intro q7 q19 1 q3 19 rfl rfl) q463 q57 _ q487 (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q488 :) :);
                                                         have q490 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q489 :); have q494 := (Tropic.Step.promo_sign _ _ _ _
                                                         (Classical.byContradiction q458) :); have q496 := (fun (q464 : ¬Tropic.Promo q7 false q11 (lo s)) => have q491 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 2
                                                         (lo s) 19 rfl rfl) q464 :); have q492 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 2)) q491 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14)))
                                                         (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q79 q80) :); have q493 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 5)) q490 _ q492 :); (Tropic.Lin.finish q7 q19 true q11 false
                                                         (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q7 q19 3 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))))))
                                                         (Tropic.Lin.plus _ _ _ _ _ q469 _ q493) 0 (@Tropic.checked q7 q19 _ 19 rfl rfl) q494 :) :); have q497 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q496) :);
                                                         have q498 := (Tropic.Step.cmp_link _ q42 _ _ q497 (Tropic.Step.cmp_link _ q42 _ _ q459 q48) :); have q499 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 2
                                                         (lo s) 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q8 19 rfl rfl) (@lo_mod G s) q498 (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q500 := (Tropic.Mag.plus _ _ _ _ q499 _
                                                         (@Tropic.Mag.plus q7 q19 _ _ q485 _ (@Tropic.Mag.weak q7 q19 _ q42 q11 _ (Tropic.spot_intro q7 q19 3 q11 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 2 (lo s) 19 rfl rfl) q497
                                                         (Tropic.Step.cmp_link _ q42 _ _ q459 q48) (Tropic.Mag.twoMark q7 (Scale.v G)))) :); have q501 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _
                                                         (@Tropic.spot_intro _ _ 1 q3 19 rfl rfl) q463 q57 _ q500 (@Tropic.checked q7 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q501 :)
                                                       exact Classical.byContradiction q502)

set_option maxHeartbeats 4000000 in
theorem mass_eq : s.mass i = G.res (s.width i) := by unfold mass; (exact (Scale.res_sub (s.right_mod i) (s.left_mod i)).symm)

set_option maxHeartbeats 4000000 in
theorem legal_mass : Legal (@mass G) := by
  change Legal (fun (r : Grain G) (j : r.cell) =>
    G.res' _ (r.right_mod j) - G.res' _ (r.left_mod j))
  exact fun (I : Probe) =>
          plot_fun fun (J : Probe) (r : Obj.El (↑J ⟶ᵢ ↑I)) (x : Obj.El ↑J → Grain G) (a : Plot x) =>
            plot_fun
              fun (J_1 : Probe) (r : Obj.El (↑J_1 ⟶ᵢ ↑J))
                (x_1 : (j : Obj.El ↑J_1) → Obj.El (cell (x (ieval r j)))) (a : Plot x_1) =>
              Plot.app
                (Plot.app (Scale.legal_sub J_1)
                  (Plot.app
                    (Plot.app (Scale.legal_res' J_1)
                      (Transfer.Prog.plot_read
                        ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2)
                        (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) =>
                          ρ.1.1.2)
                        (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) => ↑ρ.2)
                        (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop))
                          (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) => Subtype ρ.2)
                          (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type)
                            (fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → Prop)
                            (legal_auto
                              (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
                                (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ))
                              J_1)
                            (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2)
                              (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) => ρ.1.2 → Prop)
                              (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (i : ρ.1.2) => i ∈ ρ.2)
                              (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type)
                                (fun (ρ : (_ : PUnit.{1}) × Type) => Finset ρ.2)
                                (legal_auto
                                  (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
                                    (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ))
                                  J_1)
                                (Plot.app (legal_points J_1)
                                  (Plot.app (Plot.asLegal ‹Plot x› J_1)
                                    (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))))
                          (Transfer.Prog.plot_read
                            ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2)
                            (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) =>
                              ρ.1.1.2)
                            (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) =>
                              ↑ρ.2)
                            (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop))
                              (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) => Subtype ρ.2)
                              (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type)
                                (fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → Prop)
                                (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
                                  (legal_auto Transfer.Prog.empty J_1)
                                  (Transfer.Prog.plot_readType ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop))
                                    (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) => Subtype ρ.2)
                                    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type)
                                      (fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → Prop)
                                      (legal_auto
                                        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
                                          (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ))
                                        J_1)
                                      (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2)
                                        (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) =>
                                          ρ.1.2 → Prop)
                                        (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (i : ρ.1.2) =>
                                          i ∈ ρ.2)
                                        (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type)
                                          (fun (ρ : (_ : PUnit.{1}) × Type) => Finset ρ.2)
                                          (legal_auto
                                            (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
                                              (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ))
                                            J_1)
                                          (Plot.app (legal_points J_1)
                                            (Plot.app (Plot.asLegal ‹Plot x› J_1)
                                              (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))))))
                                (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Finset ℝ)
                                  (fun (ρ : (_ : PUnit.{1}) × Finset ℝ) => ↥ρ.2 → Prop)
                                  (fun (ρ : (_ : PUnit.{1}) × Finset ℝ) (i : ↥ρ.2) =>
                                    low ρ.2 < (fun (x : ↥ρ.2) => ↑x) i)
                                  (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Finset ℝ)
                                    (legal_auto Transfer.Prog.empty J_1)
                                    (Plot.app (legal_points J_1)
                                      (Plot.app (Plot.asLegal ‹Plot x› J_1)
                                        (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))))
                              ‹Plot x_1›)))))
                    (plot_proof fun (i : Obj.El ↑J_1) => right_mod (x (ieval r i)) (x_1 i))))
                (Plot.app
                  (Plot.app (Scale.legal_res' J_1)
                    (Transfer.Prog.plot_read
                      ((ρ : (_ : PUnit.{1}) × Finset ℝ) ×
                        { i : ↥ρ.2 // low ρ.2 < (fun (x : ↥ρ.2) => ↑x) i })
                      (fun
                          (ρ :
                            (ρ : (_ : PUnit.{1}) × Finset ℝ) ×
                              { i : ↥ρ.2 // low ρ.2 < (fun (x : ↥ρ.2) => ↑x) i }) =>
                        ℝ)
                      (fun
                          (ρ :
                            (ρ : (_ : PUnit.{1}) × Finset ℝ) ×
                              { i : ↥ρ.2 // low ρ.2 < (fun (x : ↥ρ.2) => ↑x) i }) =>
                        high ({x ∈ ρ.1.2 | x < ↑↑ρ.2}))
                      (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Finset ℝ)
                        (fun (ρ : (_ : PUnit.{1}) × Finset ℝ) =>
                          { i : ↥ρ.2 // low ρ.2 < (fun (x : ↥ρ.2) => ↑x) i })
                        (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Finset ℝ)
                          (legal_auto Transfer.Prog.empty J_1)
                          (Plot.app (legal_points J_1)
                            (Plot.app (Plot.asLegal ‹Plot x› J_1)
                              (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))
                        ‹Plot x_1›)))
                  (plot_proof fun (i : Obj.El ↑J_1) => left_mod (x (ieval r i)) (x_1 i)))

def Has (t : ℝˢ) := s.left i < t ∧ t ≤ s.right i

def Inside (t : ℝˢ) := s.lo < t ∧ t ≤ s.hi

@[simp] theorem has_right : s.Has i (s.right i) := ⟨s.left_lt_right i,le_rfl⟩

variable {s i}

theorem le_left (hx : x ∈ s) (h : x < s.right i) : x ≤ s.left i :=
  (s.left_spec i).2.2 _ hx h

theorem right_le (hx : x ∈ s) (h : s.left i < x) : s.right i ≤ x :=
  le_of_not_gt fun k => not_le.mpr h (le_left hx k)

theorem Has.inside (h : s.Has i t) : s.Inside t := by (set_option backward.isDefEq.respectTransparency false in
                                                       have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                       let q4 := Tropic.Op.sub q3 t (lo s)
                                                       let q5 := Tropic.Op.sub q3 t (left s i)
                                                       let q6 := Tropic.Op.sub q3 t (hi s)
                                                       let q7 : (Tropic.Basis q3) := { base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => lo s) (Tropic.fork q3 2 (fun h => t) (Tropic.fork q3 3
                                                                                         (fun h => q5) fun h => left s i))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 (lo s) (left s i)) (Tropic.fork q3 6 (fun h => q6)
                                                         fun h => hi s)) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 t (right s i)) (Tropic.fork q3 9 (fun h => right s i) fun h => Tropic.Op.sub q3 (right s i) (hi s)))) }
                                                       have q8 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q7 3 q5 13 rfl rfl) _ _ (Tropic.spot_intro q3 q7 4 (left s i) 13 rfl rfl) _ _ (Tropic.spot_intro q3 q7 2 t 13 rfl rfl)
                                                         (Tropic.Op.subRow q3 t (left s i))
                                                       have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 q7 5 _ 13 rfl rfl) _ _ (Tropic.spot_intro q3 q7 4 (left s i) 13 rfl rfl) _ _ (Tropic.spot_intro q3 q7 1 (lo s) 13 rfl rfl)
                                                         (Tropic.Op.subRow q3 (lo s) (left s i))
                                                       have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                                                       have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q7 0 q4 13 rfl rfl) _ _ (Tropic.spot_intro q3 q7 1 (lo s) 13 rfl rfl) _ _ (Tropic.spot_intro q3 q7 2 t 13 rfl rfl)
                                                         (Tropic.Op.subRow q3 t (lo s))
                                                       have q12 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q10)
                                                       have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q7 _ (@Tropic.Lin.radd q3 q7 q6 _ (Tropic.spot_intro q3 q7 6 q6 13 rfl rfl) _ _ (@Tropic.spot_intro q3 q7 7 _ 13 rfl rfl) t _
                                                         (Tropic.spot_intro q3 q7 2 t 13 rfl rfl) (@Tropic.Op.subRow q3 t _))) _ (@Tropic.Lin.rzPlus q3 q7 _ (@Tropic.Lin.radd q3 q7 _ _ (@Tropic.spot_intro q3 q7 8 _ 13 rfl rfl) _ _
                                                         (@Tropic.spot_intro q3 q7 9 _ 13 rfl rfl) t _ (Tropic.spot_intro q3 q7 2 t 13 rfl rfl) (@Tropic.Op.subRow q3 t _)) _ (@Tropic.Lin.radd q3 q7 _ _
                                                         (@Tropic.spot_intro q3 q7 10 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q3 q7 7 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q3 q7 9 _ 13 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
                                                       have q17 := Tropic.spot_intro q3 q7 8 (Tropic.Op.sub q3 t (right s i)) 13 rfl rfl
                                                       have q18 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 t (right s i))) (Tropic.Op.leSub q3 t (right s i)) (And.right h)
                                                       have q19 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (right s i) (hi s))) (Tropic.Op.leSub q3 (right s i) (hi s)) (And.right (@And.right _ _ (@cell_bounds G s i)))
                                                       have q20 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro q3 q7 10 _ 13 rfl rfl) q19
                                                       have q21 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q17 q18) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 13 10))) q20
                                                       have q22 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q16) _ q21
                                                       have q24 := fun (q15 : ¬Tropic.Good q3 true true q6) => Tropic.Lin.finish q3 q7 true q6 true (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.spot_intro q3 q7 6 q6 13 rfl rfl)
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 9))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 13 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))))) q22 0
                                                         (@Tropic.checked q3 q7 _ 13 rfl rfl) q15
                                                       have q25 := @Iff.mpr _ (Tropic.Good q3 true true q6) (Tropic.Op.leSub q3 t (hi s)) (Classical.byContradiction q24)
                                                       have q31 := Tropic.spot_intro q3 q7 5 (Tropic.Op.sub q3 (lo s) (left s i)) 13 rfl rfl
                                                       have q32 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (lo s) (left s i))) (Tropic.Op.leSub q3 (lo s) (left s i)) (@And.left _ _ (@cell_bounds G s i))
                                                       have q36 := fun (q34 : Tropic.Good q3 true true q5) => Iff.mp (Tropic.Op.ltNot q3 (left s i) t) (And.left h) (@Iff.mpr _ _ (@Tropic.Op.leSub q3 t _) q34)
                                                       have q38 := fun (q1 : ¬Inside s t) => have q27 := (fun (q14 : ¬Tropic.Op.le q3 t (lo s)) => have q26 := (And.intro (Iff.mpr (Tropic.Op.ltNot q3 (lo s) t) q14) q25 :); (q1 q26 :) :);
                                                         have q28 := (@Iff.mp _ (Tropic.Good q3 true true q4) (Tropic.Op.leSub q3 t (lo s)) (Classical.byContradiction q27) :); have q29 := (fun (q13 : Tropic.Promo q3 true q5 q4) =>
                                                         Tropic.Step.promo_sign _ _ _ _ q13 q28 :); have q30 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q7 0 q4 13 rfl rfl) q29 :); have q33 := (Tropic.Lin.plus _ _ _ _
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q31 q32) :);
                                                         (Tropic.Lin.finish q3 q7 true q5 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q33) 0 (@Tropic.checked q3 q7 _ 13 rfl rfl) q36 :)
                                                       exact Classical.byContradiction q38)

theorem Has.ceil (h : s.Has i t) : s.ceil t = s.right i :=
  le_antisymm (ceil_le (s.right_mem _) h.2)
    (right_le (ceil_mem h.inside.2) (h.1.trans_le (le_ceil h.inside.2)))

theorem Has.lt (h : s.Has i t) {j : s.cell} (k : s.Has j x)
    (l : s.right i < s.right j) : t < x :=
  (h.2.trans (le_left (s.right_mem i) l)).trans_lt k.1

theorem Has.mono (h : s.Has i t) {j : s.cell} (k : s.Has j x) (l : t ≤ x) :
    s.right i ≤ s.right j := le_of_not_gt fun r => not_le.mpr (k.lt h r) l

theorem Has.unique (h : s.Has i t) {j : s.cell} (k : s.Has j t) :
    i = j := s.right_injective (h.ceil.symm.trans k.ceil)

def cellAt (s : Grain G) (t) (h : s.Inside t) : s.cell :=
  have w := ceil_mem h.2
  have r := h.1.trans_le (le_ceil h.2)
  (@Transfer.Prog.read (@Subtype ({ ρ : (_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ // low ({x ∈ (delta% (delta% ρ.1).2) | (delta% ρ.2) ≤ x}) ∈ (delta% (delta% ρ.1).2) }) (fun
     (ρ : { ρ : (_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ // low ({x ∈ (delta% (delta% ρ.1).2) | (delta% ρ.2) ≤ x}) ∈ (delta% (delta% ρ.1).2) }) => @LT.lt ℝ Real.instPreorder.toLT (low (delta% (delta% (delta% ρ.1).1).2)) (low
     ({x ∈ (delta% (delta% (delta% ρ.1).1).2) | (delta% (delta% ρ.1).2) ≤ x})))) (fun (ρ : @Subtype ({ ρ : (_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ // low ({x ∈ (delta% (delta% ρ.1).2) | (delta% ρ.2) ≤ x}) ∈ (delta% (delta% ρ.1).2) }) (fun
     (ρ : { ρ : (_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ // low ({x ∈ (delta% (delta% ρ.1).2) | (delta% ρ.2) ≤ x}) ∈ (delta% (delta% ρ.1).2) }) => @LT.lt ℝ Real.instPreorder.toLT (low (delta% (delta% (delta% ρ.1).1).2)) (low
     ({x ∈ (delta% (delta% (delta% ρ.1).1).2) | (delta% (delta% ρ.1).2) ≤ x})))) =>
     { i : ↥(delta% (delta% (delta% (delta% ρ.1).1).1).2) // low (delta% (delta% (delta% (delta% ρ.1).1).1).2) < (fun (x : ↥(delta% (delta% (delta% (delta% ρ.1).1).1).2)) => x.val) i }) (fun ρ => ⟨⟨low
    ({x ∈ (delta% (delta% (delta% (delta% ρ.1).1).1).2) | (delta% (delta% (delta% ρ.1).1).2) ≤ x}), ((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property ((_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ) (fun ρ => low
         ({x ∈ ρ.1.2 | ρ.2 ≤ x}) ∈ ρ.1.2) hpb0.val))) : ∀ (ρ : @Subtype ({ ρ : (_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ // low ({x ∈ (delta% (delta% ρ.1).2) | (delta% ρ.2) ≤ x}) ∈ (delta% (delta% ρ.1).2) }) (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ // low ({x ∈ (delta% (delta% ρ.1).2) | (delta% ρ.2) ≤ x}) ∈ (delta% (delta% ρ.1).2) }) => @LT.lt ℝ Real.instPreorder.toLT (low (delta% (delta% (delta% ρ.1).1).2)) (low ({x ∈ (delta% (delta% (delta% ρ.1).1).2) | (delta% (delta% ρ.1).2) ≤ x})))), low ({x ∈ (delta% (delta% (delta% (delta% ρ.1).1).1).2) | (delta% (delta% (delta% ρ.1).1).2) ≤ x}) ∈ (delta% (delta% (delta% (delta% ρ.1).1).1).2)) ρ⟩, ((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property ({ ρ : (_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ // low ({x ∈ ρ.1.2 | ρ.2 ≤ x}) ∈ ρ.1.2 }) (fun ρ => low ρ.1.1.2 < low
         ({x ∈ ρ.1.1.2 | ρ.1.2 ≤ x})) hpb0))) : ∀ (ρ : @Subtype ({ ρ : (_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ // low ({x ∈ (delta% (delta% ρ.1).2) | (delta% ρ.2) ≤ x}) ∈ (delta% (delta% ρ.1).2) }) (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ // low ({x ∈ (delta% (delta% ρ.1).2) | (delta% ρ.2) ≤ x}) ∈ (delta% (delta% ρ.1).2) }) => @LT.lt ℝ Real.instPreorder.toLT (low (delta% (delta% (delta% ρ.1).1).2)) (low ({x ∈ (delta% (delta% (delta% ρ.1).1).2) | (delta% (delta% ρ.1).2) ≤ x})))), @LT.lt ℝ Real.instPreorder.toLT (low (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (low ({x ∈ (delta% (delta% (delta% (delta% ρ.1).1).1).2) | (delta% (delta% (delta% ρ.1).1).2) ≤ x}))) ρ⟩) (@Transfer.Prog.assumeProof ({ ρ : (_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ // low ({x ∈ (delta% (delta% ρ.1).2) | (delta% ρ.2) ≤ x}) ∈ (delta% (delta% ρ.1).2) }) (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ // low ({x ∈ (delta% (delta% ρ.1).2) | (delta% ρ.2) ≤ x}) ∈ (delta% (delta% ρ.1).2) }) => @LT.lt ℝ Real.instPreorder.toLT (low (delta% (delta% (delta% ρ.1).1).2)) (low ({x ∈ (delta% (delta% (delta% ρ.1).1).2) | (delta% (delta% ρ.1).2) ≤ x}))) (@LT.lt (Obj.El (fixed ℝ)) instPreorderHy.toLT (lo s) (ceil s t)) (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ) (fun ρ => low ({x ∈ (delta% (delta% ρ.1).2) | (delta% ρ.2) ≤ x}) ∈ (delta% (delta% ρ.1).2)) (ceil s t ∈ s) (Transfer.Prog.push ((_ : PUnit.{1}) × Finset ℝ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Finset ℝ) (HFinset (fixed ℝ)) Transfer.Prog.empty (delta% s.1)) t) w) r) (cell s) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := fixed ℝ
       let q7 := HFinset q4
       let q29 := Transfer.Prog.push ((_ : PUnit.{1}) × Finset ℝ) (fun ρ => ℝ) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Finset ℝ) q7 Transfer.Prog.empty s.points) t
       have q52 := fun (q37 : ShelfModel.Stage) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q37) (@Transfer.tr_std q37 Type ℝ) :); have q50 := (fun
         (q38 : ShelfModel.Sample → Finset ℝ) (q39 : Rep q37 s.points q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) q7 _ s.points _ q38 (@Transfer.Prog.models_empty q37) q39 :);
         have q42 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q7 _ s.points _ q38 q41 q39 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 q4 s.points) _ q42 :); have q44 := (Transfer.Prog.models_push _
         (fun ρ => ρ.2 → Prop) (IPred q4) _ (HFinset.pred s.points) _ (fun i i_1 => i_1 ∈ q38 i) q41 q43 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) (GermKit.U.standard Type) _ (index s) _ (fun i => ↥(q38 i)) (@Transfer.Prog.models_empty q37) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q46
         (@Transfer.tr_std q37 Type Prop) :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q47 :); have q49 := (@Transfer.Prog.fits q37 ((_ : PUnit.{1}) × Finset ℝ) (fun ρ => ↥ρ.2 → Prop) (fun ρ i => low ρ.2 < i.val)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Finset ℝ) q7 Transfer.Prog.empty s.points) (IPred (index s)) (fun i => ⟨PUnit.unit, q38 i⟩) q40 q48 :); (Transfer.doneBase q37 _ q49 :) :);
         (Transfer.dischargeFixed _ _ q7 _ _ (@Transfer.Prog.rep_readType q37 _ _ _ _ (@Transfer.Prog.models_push q37 (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q37) (@Transfer.tr_std q37 Type ℝ))) q50 :)
       have q64 := fun (q1 : ShelfModel.Stage) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ) :); have q62 := (fun
         (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 t q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q60 := (fun (q5 : ShelfModel.Sample → Finset ℝ)
         (q6 : Rep q1 s.points q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) q7 _ s.points _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@ceil._proof_1 G s t) _ q9 :);
         have q12 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q7 _ s.points _ q5 q11 q6 :); have q13 := (@Transfer.Prog.models_push q1 ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) q4 (Transfer.Prog.push
         ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) s.points) (ceil s t) (fun i => ⟨⟨PUnit.unit, ℝ⟩, q5 i⟩) (fun i => low
         ({x ∈ q5 i | q2 i ≤ x})) q12 q10 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q13 :); have q59 := (fun (q15 : Reidx q1) (q16 : ∀ (i : ShelfModel.Sample), low
         ({x ∈ q5 (q15.run i) | q2 (q15.run i) ≤ x}) ∈ q5 (q15.run i)) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) q7 _ s.points _ (fun i => q5 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q6 q15) :);
         have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@lo._proof_1 G s) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (lo s) _ (fun i => low (q5 (q15.run i))) (@Transfer.Prog.models_empty q15.stage) q18 :);
         have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) q7 _ s.points _
         (fun i => q5 (q15.run i)) q20 (Rep.reidx q6 q15) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@ceil._proof_1 G s t) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (ceil s t) _ (fun i => low
         ({x ∈ q5 (q15.run i) | q2 (q15.run i) ≤ x})) q19 q22 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q23 :); have q58 := (fun (q25 : Reidx q15.stage) (q26 : ∀ (i : ShelfModel.Sample), low (q5 (q15.run
         (q25.run i))) < low ({x ∈ q5 (q15.run (q25.run i)) | q2 (q15.run (q25.run i)) ≤ x})) => have q28 := (fun (q27 : ShelfModel.Sample) => q16 (q25.run q27) :); have q30 := (@Transfer.Prog.models_assumeProof q25.stage
         ((_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ) (fun ρ => low ({x ∈ ρ.1.2 | ρ.2 ≤ x}) ∈ ρ.1.2) (ceil s t ∈ s) q29 w (fun i => ⟨⟨PUnit.unit, q5 (q15.run (q25.run i))⟩, q2 (q15.run (q25.run i))⟩) q28
         (@Transfer.Prog.models_push _ _ _ q4 _ t _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q7 _ s.points _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q7 _ s.points _ (Rep.reidx q6 q15) q25)) (@Rep.reidx _ q4 _ t _
         (Rep.reidx q3 q15) q25)) :); have q31 := (@Transfer.Prog.models_assumeProof q25.stage ({ ρ : (_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ // low ({x ∈ ρ.1.2 | ρ.2 ≤ x}) ∈ ρ.1.2 }) (fun ρ => low ρ.1.1.2 < low ({x ∈ ρ.1.1.2 | ρ.1.2 ≤ x}))
         (lo s < ceil s t) (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ) (fun ρ => low ({x ∈ ρ.1.2 | ρ.2 ≤ x}) ∈ ρ.1.2) (ceil s t ∈ s) q29 w) r (fun i => ⟨⟨⟨PUnit.unit, q5 (q15.run (q25.run i))⟩, q2 (q15.run
         (q25.run i))⟩, q16 (q25.run i)⟩) q26 q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std q25.stage Type ℝ) :);
         have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 q4 s.points) _ (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _ q32 (@Rep.reidx _ q7 _ s.points _ (Rep.reidx q6 q15) q25)) :);
         have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred q4) _ (HFinset.pred s.points) _ (fun i i_1 => i_1 ∈ q5 (q15.run (q25.run i))) q32 q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Subtype ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (index s) _ (fun i => ↥(q5 (q15.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) q35 :);
         have q53 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) q7 _ s.points _ (fun i => q5 (q15.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q6 q15) q25) :);
         have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q52) _ q53 :); have q55 := (@Transfer.Prog.models_push q25.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (index s))
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (index s)) (cellPred s) (fun i => ⟨PUnit.unit, ↥(q5 (q15.run (q25.run i)))⟩) (fun i i_1 => low (q5 (q15.run
         (q25.run i))) < i_1.val) q36 q54 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q55 :); have q57 := (Transfer.Prog.fits _ (fun
         (ρ : { ρ : { ρ : (_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ // low ({x ∈ ρ.1.2 | ρ.2 ≤ x}) ∈ ρ.1.2 } // low ρ.1.1.2 < low ({x ∈ ρ.1.1.2 | ρ.1.2 ≤ x}) }) => { i : ↥ρ.1.1.1.2 // low ρ.1.1.1.2 < i.val }) (fun ρ => ⟨⟨low
         ({x ∈ ρ.1.1.1.2 | ρ.1.1.2 ≤ x}), ρ.1.2⟩, ρ.2⟩) _ (cell s) _ q31 q56 :); (Transfer.doneBase q25.stage _ q57 :) :); (Transfer.dischargeProof _ _ _ r _ q24 q58 :) :); (Transfer.dischargeProof _ _ _ w _ q14 q59 :) :);
         (Transfer.dischargeFixed _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ))) q60 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q62 :)
       exact Transfer.doneClose _ _ q64)))

theorem legal_cellAt : Legal (@cellAt G) := by unfold cellAt; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : Obj.El (↑J ⟶ᵢ ↑I)) (x : Obj.El ↑J → Grain G) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : Obj.El (↑J_1 ⟶ᵢ ↑J))
                                                 (x_1 : Obj.El ↑J_1 → Obj.El (fixed ℝ)) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : ∀ (j : Obj.El ↑J_2), Inside (x (ieval r (ieval r_1 j))) (x_1
                                                 (ieval r_1 j))) (a : Plot x_2) => Transfer.Prog.plot_read { ρ : { ρ : (_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ // low ({x ∈ ρ.1.2 | ρ.2 ≤ x}) ∈ ρ.1.2 } // low ρ.1.1.2 < low
                                                                                                               ({x ∈ ρ.1.1.2 | ρ.1.2 ≤ x}) } (fun
                                                 (ρ : { ρ : { ρ : (_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ // low ({x ∈ ρ.1.2 | ρ.2 ≤ x}) ∈ ρ.1.2 } // low ρ.1.1.2 < low ({x ∈ ρ.1.1.2 | ρ.1.2 ≤ x}) }) =>
                                                 { i : ↥ρ.1.1.1.2 // low ρ.1.1.1.2 < (fun (x : ↥ρ.1.1.1.2) => ↑x) i }) (fun
                                                 (ρ : { ρ : { ρ : (_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ // low ({x ∈ ρ.1.2 | ρ.2 ≤ x}) ∈ ρ.1.2 } // low ρ.1.1.2 < low ({x ∈ ρ.1.1.2 | ρ.1.2 ≤ x}) }) => ⟨⟨low
                                                 ({x ∈ ρ.1.1.1.2 | ρ.1.1.2 ≤ x}), (fun (ρ : { ρ : { ρ : (_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ // low ({x ∈ ρ.1.2 | ρ.2 ≤ x}) ∈ ρ.1.2 } // low ρ.1.1.2 < low ({x ∈ ρ.1.1.2 | ρ.1.2 ≤ x}) }) =>
                                                 ρ.1.2) ρ⟩, (fun (ρ : { ρ : { ρ : (_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ // low ({x ∈ ρ.1.2 | ρ.2 ≤ x}) ∈ ρ.1.2 } // low ρ.1.1.2 < low ({x ∈ ρ.1.1.2 | ρ.1.2 ≤ x}) }) => ρ.2) ρ⟩)
                                                 (Transfer.Prog.plot_assumeProof { ρ : (_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ // low ({x ∈ ρ.1.2 | ρ.2 ≤ x}) ∈ ρ.1.2 } (fun
  (ρ : { ρ : (_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ // low ({x ∈ ρ.1.2 | ρ.2 ≤ x}) ∈ ρ.1.2 }) => low ρ.1.1.2 < low ({x ∈ ρ.1.1.2 | ρ.1.2 ≤ x})) (Transfer.Prog.plot_assumeProof ((_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ) (fun
  (ρ : (_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ) => low ({x ∈ ρ.1.2 | ρ.2 ≤ x}) ∈ ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Finset ℝ) (fun (ρ : (_ : PUnit.{1}) × Finset ℝ) => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun
  (ρ : PUnit.{1}) => Finset ℝ) (legal_auto Transfer.Prog.empty J_2) (Plot.app (legal_points J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app
  (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))

theorem right_cellAt (h : s.Inside t) : s.right (s.cellAt t h) = s.ceil t := by
  (suffices q0 : ∀ (capture : Finset ℝ), ∀ {x6 : ℝ}, ∀ (x7 : low ({x ∈ capture | x6 ≤ x}) ∈ capture), ∀ (x8 : @LT.lt ℝ Real.instPreorder.toLT (low capture) (low ({x ∈ capture | x6 ≤ x}))), @Eq ℝ (@Subtype.val ℝ (fun i => i ∈ capture)
     (@Subtype.val ↥capture (fun i => low capture < (fun x => x.val) i) (⟨⟨low ({x ∈ capture | x6 ≤ x}), cellAt._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, x6⟩, x7⟩, x8⟩⟩, cellAt._proof_2 ⟨⟨⟨⟨PUnit.unit, capture⟩, x6⟩, x7⟩, x8⟩⟩))) (low
     ({x ∈ capture | x6 ≤ x})) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      let q5 := HFinset q4
      let q11 := ceil s t
      have q18 := LT.lt.trans_le (And.left h) (le_ceil (And.right h))
      let q29 := HFinset.pred s.points
      let q30 := cellAt s t h
      have q49 := fun (q34 : ShelfModel.Stage) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q34) (@Transfer.tr_std q34 Type ℝ) :); have q47 := (fun
        (q35 : ShelfModel.Sample → Finset ℝ) (q36 : Rep q34 s.points q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) q5 _ s.points _ q35 (@Transfer.Prog.models_empty q34) q36 :); have q39 := (Transfer.Prog.models_push _
        (fun ρ => Finset ρ.2) q5 _ s.points _ q35 q38 q36 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 q4 s.points) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred q4) _ q29 _
        (fun i i_1 => i_1 ∈ q35 i) q38 q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (index s) _ (fun i => ↥(q35 i))
        (@Transfer.Prog.models_empty q34) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q43 (@Transfer.tr_std q34 Type Prop) :);
        have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q44 :); have q46 := (@Transfer.Prog.fits q34 ((_ : PUnit.{1}) × Finset ℝ) (fun ρ => ↥ρ.2 → Prop) (fun ρ i => low ρ.2 < i.val)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Finset ℝ) q5 Transfer.Prog.empty s.points) (IPred (index s)) (fun i => ⟨PUnit.unit, q35 i⟩) q37 q45 :); (Transfer.doneBase q34 _ q46 :) :);
        (Transfer.dischargeFixed _ _ q5 _ _ (@Transfer.Prog.rep_readType q34 _ _ _ _ (@Transfer.Prog.models_push q34 (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q34) (@Transfer.tr_std q34 Type ℝ))) q47 :)
      let q78 := Transfer.Prog.push ((_ : PUnit.{1}) × Finset ℝ) (fun ρ => ℝ) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Finset ℝ) q5 Transfer.Prog.empty s.points) t
      have q80 := ceil_mem (And.right h)
      let q81 := Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ) (fun ρ => low ({x ∈ ρ.1.2 | ρ.2 ≤ x}) ∈ ρ.1.2) (q11 ∈ s) q78 q80
      have q99 := fun (q54 : ShelfModel.Stage) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q54) (@Transfer.tr_std q54 Type ℝ) :); have q97 := (fun
        (q55 : ShelfModel.Sample → ℝ) (q56 : Rep q54 t q55) => have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ q55 (@Transfer.Prog.models_empty q54) q56 :); have q95 := (fun (q57 : ShelfModel.Sample → Finset ℝ)
        (q58 : Rep q54 s.points q57) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) q5 _ s.points _ q57 q59 q58 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@ceil._proof_1 G s t) _ q60 :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q5 _ s.points _ q57 q62 q58 :); have q64 := (@Transfer.Prog.models_push q54 ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) q4 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) s.points) q11 (fun i => ⟨⟨PUnit.unit, ℝ⟩, q57 i⟩) (fun i => low
        ({x ∈ q57 i | q55 i ≤ x})) q63 q61 :); have q65 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q64 :); have q93 := (fun (q66 : Reidx q54) (q67 : ∀ (i : ShelfModel.Sample), low
        ({x ∈ q57 (q66.run i) | q55 (q66.run i) ≤ x}) ∈ q57 (q66.run i)) => have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (lo s) _ (fun i => low (q57 (q66.run i))) (@Transfer.Prog.models_empty q66.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q4 (@lo._proof_1 G s) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q5 _ s.points _ _ (@Transfer.Prog.models_empty q66.stage) (@Rep.reidx q54 q5 _ s.points q57 q58 q66))) :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ (fun i => q55 (q66.run i)) (@Transfer.Prog.models_empty q66.stage) (Rep.reidx q56 q66) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) q5 _ s.points _
        (fun i => q57 (q66.run i)) q69 (Rep.reidx q58 q66) :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@ceil._proof_1 G s t) _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q11 _ (fun i => low
        ({x ∈ q57 (q66.run i) | q55 (q66.run i) ≤ x})) q68 q71 :); have q73 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q72 :); have q92 := (fun (q74 : Reidx q66.stage) (q75 : ∀ (i : ShelfModel.Sample), low (q57 (q66.run
        (q74.run i))) < low ({x ∈ q57 (q66.run (q74.run i)) | q55 (q66.run (q74.run i)) ≤ x})) => have q77 := (fun (q76 : ShelfModel.Sample) => q67 (q74.run q76) :); have q79 := (@Transfer.Prog.models_assumeProof q74.stage
        ((_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ) (fun ρ => low ({x ∈ ρ.1.2 | ρ.2 ≤ x}) ∈ ρ.1.2) (q11 ∈ s) q78 (ceil_mem (And.right h)) (fun i => ⟨⟨PUnit.unit, q57 (q66.run (q74.run i))⟩, q55 (q66.run (q74.run i))⟩) q77
        (@Transfer.Prog.models_push _ _ _ q4 _ t _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q5 _ s.points _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q5 _ s.points _ (Rep.reidx q58 q66) q74)) (@Rep.reidx _ q4 _ t _
        (Rep.reidx q56 q66) q74)) :); have q82 := (@Transfer.Prog.models_assumeProof q74.stage ({ ρ : (_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ // low ({x ∈ ρ.1.2 | ρ.2 ≤ x}) ∈ ρ.1.2 }) (fun ρ => low ρ.1.1.2 < low ({x ∈ ρ.1.1.2 | ρ.1.2 ≤ x}))
        (lo s < q11) q81 q18 (fun i => ⟨⟨⟨PUnit.unit, q57 (q66.run (q74.run i))⟩, q55 (q66.run (q74.run i))⟩, q67 (q74.run i)⟩) q75 q79 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i =>
        ℝ) (@Transfer.Prog.models_empty q74.stage) (@Transfer.tr_std q74.stage Type ℝ) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred q4) _ q29 _ (fun i i_1 => i_1 ∈ q57 (q66.run (q74.run i))) q83
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (@HFinset.pred._proof_1 q4 s.points) _ (@Transfer.Prog.models_push _ _ _ q5 _ _ _ _ q83 (@Rep.reidx _ q5 _ s.points _ (Rep.reidx q58 q66) q74))) :); have q85 := (Transfer.Prog.rep_readType _
        (fun ρ => Subtype ρ.2) _ _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (index s) _ (fun i => ↥(q57 (q66.run (q74.run i)))) (@Transfer.Prog.models_empty q74.stage) q85 :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) q5 _ s.points _ (fun i => q57 (q66.run (q74.run i))) (@Transfer.Prog.models_empty q74.stage) (Rep.reidx (Rep.reidx q58 q66) q74) :);
        have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _ q87 :); have q89 := (@Transfer.Prog.models_push q74.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (index s))
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (index s)) (cellPred s) (fun i => ⟨PUnit.unit, ↥(q57 (q66.run (q74.run i)))⟩) (fun i i_1 => low (q57 (q66.run
        (q74.run i))) < i_1.val) q86 q88 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q89 :); have q91 := (Transfer.Prog.fits _ (fun
        (ρ : { ρ : { ρ : (_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ // low ({x ∈ ρ.1.2 | ρ.2 ≤ x}) ∈ ρ.1.2 } // low ρ.1.1.2 < low ({x ∈ ρ.1.1.2 | ρ.1.2 ≤ x}) }) => { i : ↥ρ.1.1.1.2 // low ρ.1.1.1.2 < i.val }) (fun ρ => ⟨⟨low
        ({x ∈ ρ.1.1.1.2 | ρ.1.1.2 ≤ x}), ρ.1.2⟩, ρ.2⟩) _ (cell s) _ q82 q90 :); (Transfer.doneBase q74.stage _ q91 :) :); (Transfer.dischargeProof _ _ _ q18 _ q73 q92 :) :); (Transfer.dischargeProof _ _ _ (ceil_mem
        (And.right h)) _ q65 q93 :) :); (Transfer.dischargeFixed _ _ q5 _ _ (@Transfer.Prog.rep_readType q54 _ _ _ _ (@Transfer.Prog.models_push q54 (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q54)
        (@Transfer.tr_std q54 Type ℝ))) q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q54 Type ℝ) q97 :)
      have q122 := fun (q1 : ShelfModel.Stage) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ) :); have q120 := (fun
        (q2 : ShelfModel.Sample → Finset ℝ) (q3 : Rep q1 s.points q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q5 _ s.points _ q2 q12 q3 :); have q118 := (fun (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q1 t q6) =>
        have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) q5 _ s.points _ q2 q8 q3 :);
        have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@ceil._proof_1 G s t) _ q9 :); have q14 := (@Transfer.Prog.models_push q1 ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Finset ρ.2) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) s.points) q11 (fun i => ⟨⟨PUnit.unit, ℝ⟩, q2 i⟩) (fun i => low ({x ∈ q2 i | q6 i ≤ x})) q13 q10 :);
        have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q14 :); have q116 := (fun (q16 : Reidx q1) (q17 : ∀ (i : ShelfModel.Sample), low ({x ∈ q2 (q16.run i) | q6 (q16.run i) ≤ x}) ∈ q2 (q16.run i)) =>
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) q5 _ s.points _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
        (@lo._proof_1 G s) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (lo s) _ (fun i => low (q2 (q16.run i))) (@Transfer.Prog.models_empty q16.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q4 _ t _ (fun i => q6 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q7 q16) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) q5 _ s.points _ (fun i => q2 (q16.run i)) q22 (Rep.reidx q3 q16) :);
        have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@ceil._proof_1 G s t) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q11 _ (fun i => low ({x ∈ q2 (q16.run i) | q6 (q16.run i) ≤ x})) q21 q24 :);
        have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q25 :); have q114 := (fun (q27 : Reidx q16.stage) (q28 : ∀ (i : ShelfModel.Sample), low (q2 (q16.run (q27.run i))) < low
        ({x ∈ q2 (q16.run (q27.run i)) | q6 (q16.run (q27.run i)) ≤ x})) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q27.stage)
        (@Transfer.tr_std q27.stage Type ℝ) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 q4 s.points) _ (@Transfer.Prog.models_push _ _ _ q5 _ _ _ _ q31 (@Rep.reidx _ q5 _ s.points _ (Rep.reidx q3 q16) q27)) :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred q4) _ q29 _ (fun i i_1 => i_1 ∈ q2 (q16.run (q27.run i))) q31 q32 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) q5 _ s.points _ (fun i => q2
        (q16.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q3 q16) q27) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _ q50 :); have q52 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ (index s) _ (fun i => ↥(q2 (q16.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q33) :); have q53 := (@Transfer.Prog.models_push q27.stage
        ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (index s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (index s)) (cellPred s) (fun i => ⟨PUnit.unit, ↥(q2 (q16.run
        (q27.run i)))⟩) (fun i i_1 => low (q2 (q16.run (q27.run i))) < i_1.val) q52 q51 :); have q101 := (fun (q100 : ShelfModel.Sample) => q17 (q27.run q100) :); have q102 := (@Transfer.Prog.models_assumeProof q27.stage
        ((_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ) (fun ρ => low ({x ∈ ρ.1.2 | ρ.2 ≤ x}) ∈ ρ.1.2) (q11 ∈ s) q78 q80 (fun i => ⟨⟨PUnit.unit, q2 (q16.run (q27.run i))⟩, q6 (q16.run (q27.run i))⟩) q101
        (@Transfer.Prog.models_push _ _ _ q4 _ t _ _ q50 (@Rep.reidx _ q4 _ t _ (Rep.reidx q7 q16) q27)) :); have q103 := (@Transfer.Prog.models_assumeProof q27.stage
        ({ ρ : (_ : (_ : PUnit.{1}) × Finset ℝ) × ℝ // low ({x ∈ ρ.1.2 | ρ.2 ≤ x}) ∈ ρ.1.2 }) (fun ρ => low ρ.1.1.2 < low ({x ∈ ρ.1.1.2 | ρ.1.2 ≤ x})) (lo s < q11) q81 q18 (fun i => ⟨⟨⟨PUnit.unit, q2 (q16.run (q27.run i))⟩, q6 (q16.run
        (q27.run i))⟩, q17 (q27.run i)⟩) q28 q102 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q99) _ q103 :); have q105 := (@Transfer.Prog.models_push q27.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop))
        (fun ρ => Subtype ρ.2) (ISub (cellPred s)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (index s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (index s))
        (cellPred s)) q30 (fun i => ⟨⟨PUnit.unit, ↥(q2 (q16.run (q27.run i)))⟩, fun i_1 => low (q2 (q16.run (q27.run i))) < i_1.val⟩) (fun (i : ShelfModel.Sample) => @Subtype.mk (↥(q2 (q16.run (q27.run i)))) (fun i_1 => low (q2 (q16.run
        (q27.run i))) < i_1.val) (@Subtype.mk ℝ (fun i_1 => i_1 ∈ q2 (q16.run (q27.run i))) (low ({x ∈ q2 (q16.run (q27.run i)) | q6 (q16.run (q27.run i)) ≤ x})) ((@Subtype.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Finset Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) => Real) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) => Real) =>
        @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) ρ.1.2 (low ({x ∈ ρ.1.2 | @LE.le Real Real.instLE ρ.2 x}))) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Finset Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) => Real) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Finset Real) => Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) ρ.1.2 (low ({x ∈ ρ.1.2 | @LE.le Real Real.instLE ρ.2 x}))) => @LT.lt Real
        (@Preorder.toLT Real Real.instPreorder) (low ρ.1.1.2) (low ({x ∈ ρ.1.1.2 | @LE.le Real Real.instLE ρ.1.2 x}))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Finset Real) => Real) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) => Real) => @Membership.mem Real (Finset Real)
        (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) ρ.1.2 (low ({x ∈ ρ.1.2 | @LE.le Real Real.instLE ρ.2 x}))) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Finset Real) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Finset Real) PUnit.unit (q2 (@Reidx.run q1 q16 (@Reidx.run (@Reidx.stage q1 q16) q27 i)))) (q6 (@Reidx.run q1 q16 (@Reidx.run
        (@Reidx.stage q1 q16) q27 i)))) (q17 (@Reidx.run (@Reidx.stage q1 q16) q27 i))) (q28 i)).1.2)) ((@Subtype.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Finset Real) => Real) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) => Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership
        (Finset Real) Real (@Finset.instSetLike Real)) ρ.1.2 (low ({x ∈ ρ.1.2 | @LE.le Real Real.instLE ρ.2 x}))) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Finset Real) => Real) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) => Real) => @Membership.mem Real (Finset Real)
        (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) ρ.1.2 (low ({x ∈ ρ.1.2 | @LE.le Real Real.instLE ρ.2 x}))) => @LT.lt Real (@Preorder.toLT Real Real.instPreorder) (low ρ.1.1.2) (low
        ({x ∈ ρ.1.1.2 | @LE.le Real Real.instLE ρ.1.2 x}))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) => Real) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) => Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real
        (@Finset.instSetLike Real)) ρ.1.2 (low ({x ∈ ρ.1.2 | @LE.le Real Real.instLE ρ.2 x}))) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) => Real)
        (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Finset Real) PUnit.unit (q2 (@Reidx.run q1 q16 (@Reidx.run (@Reidx.stage q1 q16) q27 i)))) (q6 (@Reidx.run q1 q16 (@Reidx.run (@Reidx.stage q1 q16) q27 i)))) (q17 (@Reidx.run
        (@Reidx.stage q1 q16) q27 i))) (q28 i)).2)) q53 q104 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 (index s) (cellPred s) q30) _ q105 :); have q107 := (@Transfer.Prog.models_push q27.stage
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (ISub q29) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred q4) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q4) q29) (ival q30) (fun i => ⟨⟨PUnit.unit, ℝ⟩, fun i_1 => i_1 ∈ q2 (q16.run (q27.run i))⟩) (fun (i : ShelfModel.Sample) => @Subtype.val (↥(q2 (q16.run (q27.run i)))) (fun i_1 => low (q2
        (q16.run (q27.run i))) < i_1.val) (@Subtype.mk (↥(q2 (q16.run (q27.run i)))) (fun i_1 => low (q2 (q16.run (q27.run i))) < i_1.val) (@Subtype.mk ℝ (fun i_1 => i_1 ∈ q2 (q16.run (q27.run i))) (low
        ({x ∈ q2 (q16.run (q27.run i)) | q6 (q16.run (q27.run i)) ≤ x})) ((@Subtype.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) => Real) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) => Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real
        (@Finset.instSetLike Real)) ρ.1.2 (low ({x ∈ ρ.1.2 | @LE.le Real Real.instLE ρ.2 x}))) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) =>
        Real) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) => Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real
        (@Finset.instSetLike Real)) ρ.1.2 (low ({x ∈ ρ.1.2 | @LE.le Real Real.instLE ρ.2 x}))) => @LT.lt Real (@Preorder.toLT Real Real.instPreorder) (low ρ.1.1.2) (low ({x ∈ ρ.1.1.2 | @LE.le Real Real.instLE ρ.1.2 x}))) (@Subtype.mk
        (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) => Real) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) => Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) ρ.1.2 (low
        ({x ∈ ρ.1.2 | @LE.le Real Real.instLE ρ.2 x}))) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Finset Real) PUnit.unit (q2 (@Reidx.run q1 q16 (@Reidx.run (@Reidx.stage q1 q16) q27 i)))) (q6 (@Reidx.run q1 q16 (@Reidx.run (@Reidx.stage q1 q16) q27 i)))) (q17 (@Reidx.run (@Reidx.stage q1 q16) q27 i))) (q28 i)).1.2))
        ((@Subtype.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) => Real) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) => Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) ρ.1.2 (low
        ({x ∈ ρ.1.2 | @LE.le Real Real.instLE ρ.2 x}))) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) => Real) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) => Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real
        (@Finset.instSetLike Real)) ρ.1.2 (low ({x ∈ ρ.1.2 | @LE.le Real Real.instLE ρ.2 x}))) => @LT.lt Real (@Preorder.toLT Real Real.instPreorder) (low ρ.1.1.2) (low ({x ∈ ρ.1.1.2 | @LE.le Real Real.instLE ρ.1.2 x}))) (@Subtype.mk
        (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) => Real) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) => Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) ρ.1.2 (low
        ({x ∈ ρ.1.2 | @LE.le Real Real.instLE ρ.2 x}))) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Finset Real) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Finset Real) PUnit.unit (q2 (@Reidx.run q1 q16 (@Reidx.run (@Reidx.stage q1 q16) q27 i)))) (q6 (@Reidx.run q1 q16 (@Reidx.run (@Reidx.stage q1 q16) q27 i)))) (q17 (@Reidx.run (@Reidx.stage q1 q16) q27 i))) (q28 i)).2))) q33 q106 :);
        have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 q4 q29 (ival q30)) _ q107 :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (@ceil._proof_1 G s t) _ (@Transfer.Prog.models_push _ _ _ q5 _ s.points _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ t _ _ (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx _ q4 _ t _ (Rep.reidx q7 q16) q27)) (Rep.reidx (Rep.reidx q3 q16) q27)) :); have q110 := (Transfer.tr_eq _ _
        (right s q30) q11 _ _ q108 q109 :); have q112 := (fun (q111 : ShelfModel.Sample) => q0 _ (q17 (q27.run q111)) (q28 q111) :); (Transfer.doneBase q27.stage _ (Transfer.finish _ _ q110 q112) :) :); (Transfer.dischargeProof _ _ _
        (id q18) _ q26 q114 :) :); (Transfer.dischargeProof _ _ _ (id (ceil_mem (And.right h))) _ q15 q116 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q118 :) :);
        (Transfer.dischargeFixed _ _ q5 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ))) q120 :)
      exact Transfer.doneClose _ _ q122); clear t right_cellAt h; intro capture t capture capture); rfl

theorem has_of_right (e : s.right i = s.ceil t) (h : s.Inside t) : s.Has i t :=
  ⟨lt_of_not_ge fun r =>
    not_le.mpr (s.left_lt_right i) (e.trans_le (ceil_le (s.left_mem i) r)),
   (le_ceil h.2).trans e.ge⟩

@[simp] theorem has_cellAt (h : s.Inside t) : s.Has (s.cellAt t h) t :=
  has_of_right (right_cellAt h) h

theorem Has.cellAt (h : s.Has i t) : s.cellAt t h.inside = i :=
  (has_cellAt _).unique h

theorem Inside.exists_has (h : s.Inside t) : ∃ i, s.Has i t := ⟨_,has_cellAt h⟩

/-- Cases according to range, with cell index in the inside case. -/
theorem cases (s : Grain G) (t : ℝˢ) :
    t ≤ s.lo ∨ s.hi < t ∨ ∃ i, s.Has i t :=
  or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr fun k =>
    Inside.exists_has ⟨not_le.mp h,not_lt.mp k⟩

end OAI.NumberTheory.RankCircuits.NSA.Grain
