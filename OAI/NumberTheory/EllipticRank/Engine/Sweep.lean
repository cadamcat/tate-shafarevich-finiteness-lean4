-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Engine.Splice
public import OAI.NumberTheory.RankCircuits.NSA.IPredTelescope
public import OAI.NumberTheory.RankCircuits.HX.Obs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX IPred Classical

variable {I : NSA.Obj} {G : Scale}

def portion (t : HFinset I) (p : IPred (ISub (HFinset.pred t))) : HFinset I :=
  Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type _) × Finset (delta% ρ.2)) × (↥(delta% ρ.2) → Prop)) (fun ρ => Finset (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
    {i ∈ (delta% (delta% ρ.1).2) | ∃ (h : i ∈ (delta% (delta% ρ.1).2)), (delta% ρ.2) ⟨i, h⟩}) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type _) × Finset (delta% ρ.2)) (fun ρ => ↥(delta% ρ.2) → Prop) (IPred (ISub (HFinset.pred t)))
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Finset (delta% ρ.2)) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) t) p) (HFinset I) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q25 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage t q5) =>
         have q7 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ =>
         Finset ρ.2) (HFinset I) _ t _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I t) _ q8 :); have q10 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Type _) (fun ρ => ρ.2 → Prop)
         (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) (HFinset.pred t) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i i_1 => i_1 ∈ q5 i) q7 q9 :);
         have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (ISub (HFinset.pred t)) _ (fun i => ↥(q5 i))
         (@Transfer.Prog.models_empty q4.stage) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q12 (@Transfer.tr_std q4.stage Type Prop) :);
         have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q23 := (fun (q15 : Reidx q4.stage) (q16 : (i : ShelfModel.Sample) → ↥(q5 (q15.run i)) → Prop) (q17 : Rep q15.stage p q16) =>
         have q18 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q4.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q4) q15) :);
         have q19 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ t _ (fun i => q5 (q15.run i)) q18 (Rep.reidx q6 q15) :); have q20 := (@Transfer.Prog.models_push q15.stage ((ρ : (_ : PUnit.{1}) × Type _) × Finset ρ.2)
         (fun ρ => ↥ρ.2 → Prop) (IPred (ISub (HFinset.pred t))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard
         (Type _)) Transfer.Prog.empty I) t) p (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q15.run i))⟩, q5 (q15.run i)⟩) q16 q19 q17 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q18 :);
         have q22 := (@Transfer.Prog.fits q15.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type _) × Finset ρ.2) × (↥ρ.2 → Prop)) (fun ρ => Finset ρ.1.1.2) (fun ρ => {i ∈ ρ.1.2 | ∃ (h : i ∈ ρ.1.2), ρ.2 ⟨i, h⟩}) (Transfer.Prog.push
         ((ρ : (_ : PUnit.{1}) × Type _) × Finset ρ.2) (fun ρ => ↥ρ.2 → Prop) (IPred (ISub (HFinset.pred t))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _)
         (GermKit.U.standard (Type _)) Transfer.Prog.empty I) t) p) (HFinset I) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q15.run i))⟩, q5 (q15.run i)⟩, q16 i⟩) q20 q21 :); (Transfer.doneBase q15.stage _ q22 :) :); (Transfer.discharge _ _ (IPred
         (ISub (HFinset.pred t))) _ _ q14 q23 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q25 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q27 :)
       exact Transfer.doneClose _ _ q29))

theorem portion_le (t : HFinset I) (p) : portion t p ≤ t := by
  (suffices q0 : ∀ {I : Type u_1} (t : Finset I) (p : ↥t → Prop) ⦃i : I⦄, i ∈ {i ∈ t | ∃ (h : i ∈ t), p ⟨i, h⟩} → i ∈ t from (by
      set_option backward.isDefEq.respectTransparency false in
      let q18 := IPred (ISub (HFinset.pred t))
      have q51 := fun (q24 : ShelfModel.Stage) => have q49 := (fun (q25 : ShelfModel.Sample → Type u_1) (q26 : Rep q24 I q25) => have q47 := (fun (q27 : Reidx q24) (q28 : (i : ShelfModel.Sample) → Finset (q25 (q27.run i)))
        (q29 : Rep q27.stage t q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q25 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q26 q27) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ t _ q28 q30 q29 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I t) _ q31 :); have q33 := (@Transfer.Prog.models_push q27.stage
        ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (HFinset.pred t) (fun i => ⟨PUnit.unit, q25 (q27.run i)⟩)
        (fun i i_1 => i_1 ∈ q28 i) q30 q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ (ISub
        (HFinset.pred t)) _ (fun i => ↥(q28 i)) (@Transfer.Prog.models_empty q27.stage) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q35
        (@Transfer.tr_std q27.stage Type Prop) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q46 := (fun (q38 : Reidx q27.stage) (q39 : (i : ShelfModel.Sample) → ↥(q28 (q38.run i)) → Prop)
        (q40 : Rep q38.stage p q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q25 (q27.run (q38.run i))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx
        (Rep.reidx q26 q27) q38) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ t _ (fun i => q28 (q38.run i)) q41 (Rep.reidx q29 q38) :); have q43 := (@Transfer.Prog.models_push q38.stage
        ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ↥ρ.2 → Prop) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) Transfer.Prog.empty I) t) p (fun i => ⟨⟨PUnit.unit, q25 (q27.run (q38.run i))⟩, q28 (q38.run i)⟩) q39 q42 q40 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q41 :);
        have q45 := (@Transfer.Prog.fits q38.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) × (↥ρ.2 → Prop)) (fun ρ => Finset ρ.1.1.2) (fun ρ => {i ∈ ρ.1.2 | ∃ (h : i ∈ ρ.1.2), ρ.2 ⟨i, h⟩}) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ↥ρ.2 → Prop) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) Transfer.Prog.empty I) t) p) (HFinset I) (fun i => ⟨⟨⟨PUnit.unit, q25 (q27.run (q38.run i))⟩, q28 (q38.run i)⟩, q39 i⟩) q43 q44 :); (Transfer.doneBase q38.stage _ q45 :) :); (Transfer.discharge _ _ q18 _ _ q37 q46 :) :);
        (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q24 _ _ _ _ (@Transfer.Prog.models_push q24 (PUnit.{1}) _ _ _ I _ q25 (@Transfer.Prog.models_empty q24) q26)) q47 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type (u_1 + 1)) (Type u_1)) q49 :)
      have q71 := fun (q1 : ShelfModel.Stage) => have q69 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q67 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage t q5) =>
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _
        (fun ρ => Finset ρ.2) (HFinset I) _ t _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I t) _ q8 :); have q10 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ =>
        ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (HFinset.pred t) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i i_1 => i_1 ∈ q5 i) q7 q9 :);
        have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ (ISub (HFinset.pred t)) _ (fun i => ↥(q5 i))
        (@Transfer.Prog.models_empty q4.stage) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q12 (@Transfer.tr_std q4.stage Type Prop) :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q66 := (fun (q15 : Reidx q4.stage) (q16 : (i : ShelfModel.Sample) → ↥(q5 (q15.run i)) → Prop) (q17 : Rep q15.stage p q16) => have q60 := (fun
        (q19 : Obj.El I) (q20 : Reidx q15.stage) (q21 : (i : ShelfModel.Sample) → q2 (q4.run (q15.run (q20.run i)))) (q22 : Rep q20.stage q19 q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) _ I _ (fun i => q2 (q4.run (q15.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q15) q20) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
        (HFinset I) _ t _ (fun i => q5 (q15.run (q20.run i))) q23 (Rep.reidx (Rep.reidx q6 q15) q20) :); have q53 := (@Transfer.Prog.models_push q20.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ↥ρ.2 → Prop) q18
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) t) p (fun i => ⟨⟨PUnit.unit, q2 (q4.run
        (q15.run (q20.run i)))⟩, q5 (q15.run (q20.run i))⟩) (fun i => q16 (q20.run i)) q52 (Rep.reidx q17 q20) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q51) _ q53 :);
        have q55 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (portion t p)
        (fun i => ⟨PUnit.unit, q2 (q4.run (q15.run (q20.run i)))⟩) (fun i => {i_1 ∈ q5 (q15.run (q20.run i)) | ∃ (h : i_1 ∈ q5 (q15.run (q20.run i))), q16 (q20.run i) ⟨i_1, h⟩}) q23 q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) I _ q19 _ q21 q55 q22 :); have q57 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q19 _ q21 q52 q22 :);
        have q59 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q58 :); (Transfer.tr_arrow _ _ _ _ q57 q59 :) :); have q61 := (Transfer.tr_all _ _ (fun ⦃i⦄ => i ∈ portion t p → i ∈ t) (fun i ⦃i_1⦄ =>
        i_1 ∈ {i_2 ∈ q5 (q15.run i) | ∃ (h : i_2 ∈ q5 (q15.run i)), q16 i ⟨i_2, h⟩} → i_1 ∈ q5 (q15.run i)) (Rep.reidx (Rep.reidx q3 q4) q15) q60 :); have q64 := (fun (q62 : ShelfModel.Sample) => @q0 (q2 (q4.run (q15.run q62))) (q5
        (q15.run q62)) (q16 q62) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q61 q64) :) :); (Transfer.discharge _ _ q18 _ _ q14 q66 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q69 :)
      exact Transfer.doneClose _ _ q71); clear I portion_le t p; intro I t p); exact Finset.filter_subset ..

/-- Telescope by adding indices in increasing level order. -/
theorem sweep (o : Obs G) (t : HFinset I) (ht : o.q.Light t)
    (lvl : I ⟶ᵢ ℕˢ)
    (μ : (r : HFinset I) → r ≤ t → G.R)
    (step : ∀ r (l : r ≤ t) i (mi : i ∈ t) (_ : i ∉ r)
      (_ : ∀ j ∈ t, lvl j < lvl i → j ∈ r)
      (_ : ∀ j ∈ r, lvl j ≤ lvl i),
      o.Vanish (μ (r ⊔ {i}) (sup_le l (only_iff.mpr mi)) - μ r l))
    (law : Legal μ) : o.Vanish (μ t le_rfl - μ ⊥ bot_le) := by
  let J := ISub (HFinset.pred t)
  have : G.Small J := o.small J
  obtain ⟨p,ir,tr,tot,lo⟩ : ∃ p : J ⟶ᵢ IPred J, (∀ i, i ∉ p i) ∧
      (∀ i j k, i ∈ p j → j ∈ p k → i ∈ p k) ∧
      (∀ i j, i ∉ p j → j ∉ p i → i = j) ∧
      (∀ i j, lvl (ival i) < lvl (ival j) → i ∈ p j) := by
    unfold J
    (suffices q0 : ∀ {I : Type u_1} (t : Finset I)
       (lvl : I → ℕ), ∃ (p : ↥t → ↥t → Prop), (∀ (i : ↥t), ¬p i i) ∧ (∀ (i j k : ↥t), p j i → p k j → p k i) ∧ (∀ (i j : ↥t), ¬p j i → ¬p i j → i = j) ∧ ∀ (i j : ↥t), lvl i.val < lvl j.val → p j i from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard (Type u_1)
        let q8 := HFinset I
        let q17 := HFinset.pred t
        let q20 := ISub q17
        let q22 := IPred q20
        let q26 := Arr q20 q22
        let q38 := fixed Prop
        let q51 := Arr q20 q38
        have q216 := fun (q1 : ShelfModel.Stage) => have q214 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q212 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Finset (q2 (q5.run i)))
          (q7 : Rep q5.stage t q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q9 (@Transfer.tr_std q5.stage Type ℕ) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q210 := (fun (q12 : Reidx q5.stage)
          (q13 : (i : ShelfModel.Sample) → q2 (q5.run (q12.run i)) → ℕ) (q14 : Rep q12.stage lvl q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q5.run (q12.run i)))
          (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I t) _ (@Transfer.Prog.models_push _ _ _ q8 _ t _ _ q15
          (@Rep.reidx _ q8 _ t q6 q7 q12)) :); have q18 := (@Transfer.Prog.models_push q12.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q17
          (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run i))⟩) (fun i i_1 => i_1 ∈ q6 (q12.run i)) q15 q16 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
          Type u_1) q4 _ q20 _ (fun i => ↥(q6 (q12.run i))) (@Transfer.Prog.models_empty q12.stage) q19 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ q22 _ (fun i => ↥(q6 (q12.run i)) → Prop) q21
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q21 (@Transfer.tr_std _ Type Prop))) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q204 := (fun
          (q25 : Obj.El q26) (q27 : Reidx q12.stage) (q28 : (i : ShelfModel.Sample) → ↥(q6 (q12.run (q27.run i))) → ↥(q6 (q12.run (q27.run i))) → Prop) (q29 : Rep q27.stage q25 q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ =>
          Type u_1) q4 _ I _ (fun i => q2 (q5.run (q12.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q27) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HFinset.pred._proof_1 I t) _ (@Transfer.Prog.models_push _ _ _ q8 _ t _ _ q30 (@Rep.reidx _ q8 _ t _ (@Rep.reidx _ q8 _ t q6 q7 q12) q27)) :); have q32 := (@Transfer.Prog.models_push q27.stage ((_ : PUnit.{1}) × Type u_1)
          (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q17 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q27.run i)))⟩) (fun i i_1 => i_1 ∈ q6 (q12.run (q27.run i))) q30 q31 :);
          have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q32 :); have q57 := (fun (q34 : Obj.El q20) (q35 : Reidx q27.stage) (q36 : (i : ShelfModel.Sample) → ↥(q6 (q12.run (q27.run (q35.run i)))))
          (q37 : Rep q35.stage q34 q36) => have q39 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q27) q35 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q5.run (q12.run (q27.run
          (q35.run i))))) (@Transfer.Prog.models_empty q35.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q8 _ t _ (fun i => q6 (q12.run (q27.run (q35.run i)))) q40 (Rep.reidx (Rep.reidx
          (Rep.reidx q7 q12) q27) q35) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I t) _ q41 :); have q43 := (@Transfer.Prog.models_push q35.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q17 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q27.run (q35.run i))))⟩) (fun i i_1 => i_1 ∈ q6 (q12.run (q27.run (q35.run i)))) q40 q42 :);
          have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ q20 _ (fun i => ↥(q6 (q12.run (q27.run (q35.run i)))))
          (@Transfer.Prog.models_empty q35.stage) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q38 _ (fun i => Prop) q45 (@Transfer.tr_std q35.stage Type Prop) :);
          have q47 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ q22 _ (fun i => ↥(q6 (q12.run (q27.run (q35.run i)))) → Prop) q45 (@Transfer.Prog.rep_readType _ _ _ _ _ q46) :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) q26 _ q25 _ (fun i => q28 (q35.run i)) q47 (Rep.reidx q29 q35) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q20 _ q34 _ q36 q48 q37 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 q20 q22 q25 q34) _ q49 :); have q52 := (@Transfer.Prog.models_push q35.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) q51 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type)
          (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty q20) q38) (ieval q25 q34) (fun i => ⟨⟨PUnit.unit, ↥(q6 (q12.run (q27.run (q35.run i))))⟩, Prop⟩) (fun i => q28 (q35.run i)
          (q36 i)) q46 q50 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q20 _ q34 _ q36 q52 q37 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 q38 (ieval q25 q34) q34) _ q53 :);
          have q55 := (Transfer.Prog.models_push _ (fun ρ => Prop) q38 _ (ieval (ieval q25 q34) q34) _ (fun i => q28 (q35.run i) (q36 i) (q36 i)) (@Transfer.Prog.models_empty q35.stage) q54 :); have q56 := (Transfer.Prog.tr_readProp _
          (fun ρ => ρ.2) _ _ q55 :); (Transfer.tr_not (q34 ∈ ieval q25 q34) _ q56 :) :); have q58 := (@Transfer.tr_all q27.stage q20 (fun i => ↥(q6 (q12.run (q27.run i)))) (fun i => i ∉ ieval q25 i) (fun i i_1 => ¬q28 i i_1 i_1) q33 q57 :);
          have q114 := (fun (q59 : Obj.El q20) (q60 : Reidx q27.stage) (q61 : (i : ShelfModel.Sample) → ↥(q6 (q12.run (q27.run (q60.run i))))) (q62 : Rep q60.stage q59 q61) => have q63 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HFinset.pred._proof_1 I t) _ (@Transfer.Prog.models_push _ _ _ q8 _ t _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ I _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q5) q12) q27) q60)) (@Rep.reidx _ q8 _ t _ (Rep.reidx (Rep.reidx q7 q12) q27) q60)) :); have q64 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q27) q60 :); have q65 := (Transfer.Prog.models_push _
          (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q5.run (q12.run (q27.run (q60.run i))))) (@Transfer.Prog.models_empty q60.stage) q64 :); have q66 := (@Transfer.Prog.models_push q60.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ =>
          ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q17 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q27.run (q60.run i))))⟩) (fun i i_1 => i_1 ∈ q6 (q12.run (q27.run
          (q60.run i)))) q65 q63 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q66 :); have q112 := (fun (q68 : Obj.El q20) (q69 : Reidx q60.stage) (q70 : (i : ShelfModel.Sample) → ↥(q6 (q12.run (q27.run (q60.run
          (q69.run i)))))) (q71 : Rep q69.stage q68 q70) => have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I t) _ (@Transfer.Prog.models_push _ _ _ q8 _ t _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ I _ q64 q69)) (@Rep.reidx _ q8 _ t _ (@Rep.reidx _ q8 _ t _ (Rep.reidx (Rep.reidx q7 q12) q27) q60) q69)) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _
          (fun i => q2 (q5.run (q12.run (q27.run (q60.run (q69.run i)))))) (@Transfer.Prog.models_empty q69.stage) (@Rep.reidx _ q4 _ I _ q64 q69) :); have q74 := (@Transfer.Prog.models_push q69.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ =>
          ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q17 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q27.run (q60.run (q69.run i)))))⟩) (fun i i_1 => i_1 ∈ q6 (q12.run (q27.run (q60.run
          (q69.run i))))) q73 q72 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q74 :);
          have q110 : (∀ (q76 : Obj.El q20) (q77 : Reidx q69.stage) (q78 : (i : ShelfModel.Sample) → ↥(q6 (q12.run (q27.run (q60.run (q69.run (q77.run i))))))), Rep q77.stage (α := fun (i : ShelfModel.Sample) => ↥(q6 (q12.run (q27.run
            (q60.run (q69.run (q77.run i))))))) q76 q78 → Transfer.Tr q77.stage (q59 ∈ ieval q25 q68 → q68 ∈ ieval q25 q76 → q59 ∈ ieval q25 q76) fun (i : ShelfModel.Sample) => Sigma.snd (β := fun (ρ : Unit) => Prop) (Sigma.mk (β := fun
            (ρ : Unit) => Prop) () (q28 (q60.run (q69.run (q77.run i))) (q70 (q77.run i)) (q61 (q69.run (q77.run i))))) → Sigma.snd (β := fun (ρ : Unit) => Prop) (Sigma.mk (β := fun (ρ : Unit) => Prop) () (q28 (q60.run (q69.run
            (q77.run i))) (q78 i) (q70 (q77.run i)))) → Sigma.snd (β := fun (ρ : Unit) => Prop) (Sigma.mk (β := fun (ρ : Unit) => Prop) () (q28 (q60.run (q69.run (q77.run i))) (q78 i) (q61 (q69.run (q77.run i)))))) := (fun
          (q76 : Obj.El q20) (q77 : Reidx q69.stage) (q78 : (i : ShelfModel.Sample) → ↥(q6 (q12.run (q27.run (q60.run (q69.run (q77.run i))))))) (q79 : Rep q77.stage q76 q78) => have q80 := (Transfer.Prog.models_push _ (fun ρ =>
          Type u_1) q4 _ I _ (fun i => q2 (q5.run (q12.run (q27.run (q60.run (q69.run (q77.run i))))))) (@Transfer.Prog.models_empty q77.stage) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q64 q69) q77) :); have q81 := (Rep.reidx
          (@Rep.reidx _ q8 _ t _ (@Rep.reidx _ q8 _ t _ (Rep.reidx (Rep.reidx q7 q12) q27) q60) q69) q77 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q8 _ t _ (fun i => q6 (q12.run (q27.run (q60.run (q69.run
          (q77.run i)))))) q80 q81 :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I t) _ q82 :); have q84 := (@Transfer.Prog.models_push q77.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q17 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q27.run (q60.run (q69.run (q77.run i))))))⟩) (fun i i_1 => i_1 ∈ q6 (q12.run (q27.run (q60.run (q69.run
          (q77.run i)))))) q80 q83 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ q20 _ (fun i => ↥(q6 (q12.run (q27.run (q60.run (q69.run
          (q77.run i))))))) (@Transfer.Prog.models_empty q77.stage) q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q38 _ (fun i => Prop) q86 (@Transfer.tr_std q77.stage Type Prop) :);
          have q88 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ q22 _ (fun i => ↥(q6 (q12.run (q27.run (q60.run (q69.run (q77.run i)))))) → Prop) q86 (@Transfer.Prog.rep_readType _ _ _ _ _ q87) :); have q89 := (Rep.reidx
          (@Rep.reidx _ q26 _ q25 _ (@Rep.reidx _ q26 _ q25 q28 q29 q60) q69) q77 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q26 _ q25 _ (fun i => q28 (q60.run (q69.run (q77.run i)))) q88 q89 :);
          have q91 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q20 _ q68 _ (fun i => q70 (q77.run i)) q90 (@Rep.reidx _ q20 _ q68 q70 q71 q77) :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 q20 q22 q25 q68) _ q91 :); have q93 := (@Transfer.Prog.models_push q77.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) q51 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type)
          (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty q20) q38) (ieval q25 q68) (fun i => ⟨⟨PUnit.unit, ↥(q6 (q12.run (q27.run (q60.run (q69.run (q77.run i))))))⟩, Prop⟩) (fun i => q28
          (q60.run (q69.run (q77.run i))) (q70 (q77.run i))) q87 q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q20 _ q59 _ (fun i => q61 (q69.run (q77.run i))) q93 (@Rep.reidx _ q20 _ q59 _
          (@Rep.reidx _ q20 _ q59 q61 q62 q69) q77) :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 q38 (ieval q25 q68) q59) _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Prop) q38 _ (ieval
          (ieval q25 q68) q59) _ (fun i => q28 (q60.run (q69.run (q77.run i))) (q70 (q77.run i)) (q61 (q69.run (q77.run i)))) (@Transfer.Prog.models_empty q77.stage) q95 :); have q97 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.2) _ _ q96 :); let q98 := (ieval q25 q76 :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 q22 q25 q76) _ (@Transfer.Prog.models_push _ _ _ q20 _ q76 _ q78 q90 q79) :);
          have q100 := (@Transfer.Prog.models_push q77.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) q51 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty q20) q38) q98 (fun i => ⟨⟨PUnit.unit, ↥(q6 (q12.run (q27.run (q60.run (q69.run (q77.run i))))))⟩, Prop⟩) (fun i => q28 (q60.run (q69.run (q77.run i)))
          (q78 i)) q87 q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q20 _ q68 _ (fun i => q70 (q77.run i)) q100 (@Rep.reidx _ q20 _ q68 q70 q71 q77) :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 q20 q38 q98 q68) _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Prop) q38 _ (ieval q98 q68) _ (fun i => q28 (q60.run (q69.run (q77.run i))) (q78 i) (q70 (q77.run i)))
          (@Transfer.Prog.models_empty q77.stage) q102 :); have q104 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q103 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 q38 q98 q59) _
          (@Transfer.Prog.models_push _ _ _ q20 _ q59 _ _ q100 (@Rep.reidx _ q20 _ q59 _ (@Rep.reidx _ q20 _ q59 q61 q62 q69) q77)) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Prop) q38 _ (ieval q98 q59) _ (fun i => q28 (q60.run
          (q69.run (q77.run i))) (q78 i) (q61 (q69.run (q77.run i)))) (@Transfer.Prog.models_empty q77.stage) q105 :); have q107 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q106 :); have q108 := (Transfer.tr_arrow (q68 ∈ q98)
          (q59 ∈ q98) _ _ q104 q107 :); (Transfer.tr_arrow (q59 ∈ ieval q25 q68) _ _ _ q97 q108 :) :); (Transfer.tr_all q20 _ (fun k => q59 ∈ ieval q25 q68 → q68 ∈ ieval q25 k → q59 ∈ ieval q25 k) (fun i k => q28 (q60.run (q69.run i))
          (q70 i) (q61 (q69.run i)) → q28 (q60.run (q69.run i)) k (q70 i) → q28 (q60.run (q69.run i)) k (q61 (q69.run i))) q75 q110 :) :); (Transfer.tr_all q20 _ (fun j =>
          ∀ (k : Obj.El q20), q59 ∈ ieval q25 j → j ∈ ieval q25 k → q59 ∈ ieval q25 k) (fun i j => ∀ (k : ↥(q6 (q12.run (q27.run (q60.run i))))), q28 (q60.run i) j (q61 i) → q28 (q60.run i) k j → q28 (q60.run i) k (q61 i)) q67 q112 :) :);
          have q115 := (Transfer.tr_all q20 _ (fun i => ∀ (j k : Obj.El q20), i ∈ ieval q25 j → j ∈ ieval q25 k → i ∈ ieval q25 k) (fun i i_1 => ∀ (j k : ↥(q6 (q12.run (q27.run i)))), q28 i j i_1 → q28 i k j → q28 i k i_1) q33 q114 :);
          have q155 := (fun (q116 : Obj.El q20) (q117 : Reidx q27.stage) (q118 : (i : ShelfModel.Sample) → ↥(q6 (q12.run (q27.run (q117.run i))))) (q119 : Rep q117.stage q116 q118) => have q120 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HFinset.pred._proof_1 I t) _ (@Transfer.Prog.models_push _ _ _ q8 _ t _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ I _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q5) q12) q27) q117)) (@Rep.reidx _ q8 _ t _ (Rep.reidx (Rep.reidx q7 q12) q27) q117)) :); have q121 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q27) q117 :); have q122 := (Transfer.Prog.models_push _
          (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q5.run (q12.run (q27.run (q117.run i))))) (@Transfer.Prog.models_empty q117.stage) q121 :); have q123 := (@Transfer.Prog.models_push q117.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ =>
          ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q17 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q27.run (q117.run i))))⟩) (fun i i_1 => i_1 ∈ q6 (q12.run (q27.run
          (q117.run i)))) q122 q120 :); have q124 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q123 :); have q153 := (fun (q125 : Obj.El q20) (q126 : Reidx q117.stage) (q127 : (i : ShelfModel.Sample) → ↥(q6 (q12.run (q27.run
          (q117.run (q126.run i)))))) (q128 : Rep q126.stage q125 q127) => have q129 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I t) _ (@Transfer.Prog.models_push _ _ _ q8 _ t _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty q126.stage) (@Rep.reidx _ q4 _ I _ q121 q126)) (@Rep.reidx _ q8 _ t _ (@Rep.reidx _ q8 _ t _ (Rep.reidx (Rep.reidx q7 q12) q27) q117) q126)) :);
          have q130 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q5.run (q12.run (q27.run (q117.run (q126.run i)))))) (@Transfer.Prog.models_empty q126.stage) (@Rep.reidx _ q4 _ I _ q121 q126) :);
          have q131 := (@Transfer.Prog.models_push q126.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q17 (fun i => ⟨PUnit.unit, q2 (q5.run
          (q12.run (q27.run (q117.run (q126.run i)))))⟩) (fun i i_1 => i_1 ∈ q6 (q12.run (q27.run (q117.run (q126.run i))))) q130 q129 :); have q132 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q131 :);
          have q133 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ q20 _ (fun i => ↥(q6 (q12.run (q27.run (q117.run (q126.run i)))))) (@Transfer.Prog.models_empty q126.stage) q132 :); have q134 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ q38 _ (fun i => Prop) q133 (@Transfer.tr_std q126.stage Type Prop) :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ q22 _ (fun i => ↥(q6 (q12.run (q27.run (q117.run
          (q126.run i))))) → Prop) q133 (@Transfer.Prog.rep_readType _ _ _ _ _ q134) :); have q136 := (Rep.reidx (@Rep.reidx _ q26 _ q25 q28 q29 q117) q126 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q26 _ q25 _
          (fun i => q28 (q117.run (q126.run i))) q135 q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q20 _ q125 _ q127 q137 q128 :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 q20 q22 q25 q125) _ q138 :); have q140 := (@Transfer.Prog.models_push q126.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) q51 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ =>
          Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty q20) q38) (ieval q25 q125) (fun i => ⟨⟨PUnit.unit, ↥(q6 (q12.run (q27.run (q117.run (q126.run i)))))⟩, Prop⟩) (fun i => q28
          (q117.run (q126.run i)) (q127 i)) q134 q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q20 _ q116 _ (fun i => q118 (q126.run i)) q140 (@Rep.reidx _ q20 _ q116 q118 q119 q126) :);
          have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 q38 (ieval q25 q125) q116) _ q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Prop) q38 _ (ieval (ieval q25 q125) q116) _ (fun i => q28 (q117.run
          (q126.run i)) (q127 i) (q118 (q126.run i))) (@Transfer.Prog.models_empty q126.stage) q142 :); have q144 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q143 :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 q20 q22 q25 q116) _ (@Transfer.Prog.models_push _ _ _ q20 _ q116 _ _ q137 (@Rep.reidx _ q20 _ q116 q118 q119 q126)) :); have q146 := (@Transfer.Prog.models_push q126.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type)
          (fun ρ => ρ.1.2 → ρ.2) q51 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty q20) q38) (ieval q25 q116) (fun i =>
          ⟨⟨PUnit.unit, ↥(q6 (q12.run (q27.run (q117.run (q126.run i)))))⟩, Prop⟩) (fun i => q28 (q117.run (q126.run i)) (q118 (q126.run i))) q134 q145 :); have q147 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) q20 _ q125 _ q127 q146 q128 :); have q148 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 q38 (ieval q25 q116) q125) _ q147 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Prop) q38 _ (ieval
          (ieval q25 q116) q125) _ (fun i => q28 (q117.run (q126.run i)) (q118 (q126.run i)) (q127 i)) (@Transfer.Prog.models_empty q126.stage) q148 :); have q150 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q149 :);
          have q151 := (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not (q125 ∈ ieval q25 q116) _ q150) (@Transfer.tr_eq _ q20 _ q116 q125 _ q127 (@Rep.reidx _ q20 _ q116 q118 q119 q126) q128) :); (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not
          (q116 ∈ ieval q25 q125) _ q144) q151 :) :); (Transfer.tr_all q20 _ (fun j => q116 ∉ ieval q25 j → j ∉ ieval q25 q116 → q116 = j) (fun i j => ¬q28 (q117.run i) j (q118 i) → ¬q28 (q117.run i)
          (q118 i) j → q118 i = j) q124 q153 :) :); have q156 := (Transfer.tr_all q20 _ (fun i => ∀ (j : Obj.El q20), i ∉ ieval q25 j → j ∉ ieval q25 i → i = j) (fun i i_1 => ∀ (j : ↥(q6 (q12.run
          (q27.run i)))), ¬q28 i j i_1 → ¬q28 i i_1 j → i_1 = j) q33 q155 :); have q201 := (fun (q157 : Obj.El q20) (q158 : Reidx q27.stage) (q159 : (i : ShelfModel.Sample) → ↥(q6 (q12.run (q27.run (q158.run i)))))
          (q160 : Rep q158.stage q157 q159) => have q161 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I t) _ (@Transfer.Prog.models_push _ _ _ q8 _ t _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q27) q158)) (@Rep.reidx _ q8 _ t _ (Rep.reidx (Rep.reidx q7 q12) q27) q158)) :); have q162 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q5) q12) q27) q158 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q5.run (q12.run (q27.run (q158.run i))))) (@Transfer.Prog.models_empty q158.stage) q162 :);
          have q164 := (@Transfer.Prog.models_push q158.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q17 (fun i => ⟨PUnit.unit, q2 (q5.run
          (q12.run (q27.run (q158.run i))))⟩) (fun i i_1 => i_1 ∈ q6 (q12.run (q27.run (q158.run i)))) q163 q161 :); have q165 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q164 :); have q199 := (fun (q166 : Obj.El q20)
          (q167 : Reidx q158.stage) (q168 : (i : ShelfModel.Sample) → ↥(q6 (q12.run (q27.run (q158.run (q167.run i)))))) (q169 : Rep q167.stage q166 q168) => have q170 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i =>
          q2 (q5.run (q12.run (q27.run (q158.run (q167.run i)))))) (@Transfer.Prog.models_empty q167.stage) (@Rep.reidx _ q4 _ I _ q162 q167) :); have q171 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
          (fixed ℕ) _ (fun i => ℕ) q170 (@Transfer.tr_std q167.stage Type ℕ) :); have q172 := (Rep.reidx (@Rep.reidx _ _ _ lvl _ (@Rep.reidx _ _ _ lvl q13 q14 q27) q158) q167 :); have q173 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) (Arr I (fixed ℕ)) _ lvl _ (fun i => q13 (q27.run (q158.run (q167.run i)))) q171 q172 :); have q174 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I t) _ (@Transfer.Prog.models_push _ _ _ q8 _ t _ _ q170
          (@Rep.reidx _ q8 _ t _ (@Rep.reidx _ q8 _ t _ (Rep.reidx (Rep.reidx q7 q12) q27) q158) q167)) :); have q175 := (@Transfer.Prog.models_push q167.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q17 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q27.run (q158.run (q167.run i)))))⟩) (fun i i_1 => i_1 ∈ q6 (q12.run (q27.run (q158.run
          (q167.run i))))) q170 q174 :); have q176 := (Transfer.Prog.models_push _ (fun ρ => Subtype ρ.2) q20 _ q157 _ (fun i => q159 (q167.run i)) q175 (@Rep.reidx _ q20 _ q157 q159 q160 q167) :);
          have q177 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I q17 q157) _ q176 :); have q178 := (@Transfer.Prog.models_push q167.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) (fixed ℕ)) lvl) (ival q157) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q27.run (q158.run (q167.run i)))))⟩, ℕ⟩, q13 (q27.run (q158.run (q167.run i)))⟩)
          (fun i => (q159 (q167.run i)).val) q173 q177 :); have q179 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℕ) lvl (ival q157)) _ q178 :); have q180 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval lvl
          (ival q157)) _ (fun i => q13 (q27.run (q158.run (q167.run i))) (q159 (q167.run i)).val) (@Transfer.Prog.models_empty q167.stage) q179 :); have q181 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I q17 q166) _
          (@Transfer.Prog.models_push _ _ _ q20 _ q166 _ q168 q175 q169) :); have q182 := (@Transfer.Prog.models_push q167.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type u_1) q4 Transfer.Prog.empty I) (fixed ℕ)) lvl) (ival q166) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q27.run (q158.run (q167.run i)))))⟩, ℕ⟩, q13 (q27.run (q158.run (q167.run i)))⟩) (fun i => (q168 i).val) q173 q181 :);
          have q183 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℕ) lvl (ival q166)) _ q182 :); have q184 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval lvl (ival q166)) _ (fun i => q13 (q27.run (q158.run
          (q167.run i))) (q168 i).val) q180 q183 :); have q185 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q184 :); have q186 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ q20 _ (fun i => ↥(q6 (q12.run (q27.run
          (q158.run (q167.run i)))))) (@Transfer.Prog.models_empty q167.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q175) :); have q187 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q38 _ (fun i => Prop) q186
          (@Transfer.tr_std q167.stage Type Prop) :); have q188 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q187 :); have q189 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ q22 _ (fun i => ↥(q6 (q12.run (q27.run
          (q158.run (q167.run i))))) → Prop) q186 q188 :); have q190 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q26 _ q25 _ (fun i => q28 (q158.run (q167.run i))) q189 (@Rep.reidx _ q26 _ q25 _
          (@Rep.reidx _ q26 _ q25 q28 q29 q158) q167) :); have q191 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q20 _ q166 _ q168 q190 q169 :); have q192 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 q20 q22 q25 q166) _ q191 :); have q193 := (@Transfer.Prog.models_push q167.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) q51 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ =>
          Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty q20) q38) (ieval q25 q166) (fun i => ⟨⟨PUnit.unit, ↥(q6 (q12.run (q27.run (q158.run (q167.run i)))))⟩, Prop⟩) (fun i => q28
          (q158.run (q167.run i)) (q168 i)) q187 q192 :); have q194 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q20 _ q157 _ (fun i => q159 (q167.run i)) q193 (@Rep.reidx _ q20 _ q157 q159 q160 q167) :);
          have q195 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 q38 (ieval q25 q166) q157) _ q194 :); have q196 := (Transfer.Prog.models_push _ (fun ρ => Prop) q38 _ (ieval (ieval q25 q166) q157) _ (fun i => q28 (q158.run
          (q167.run i)) (q168 i) (q159 (q167.run i))) (@Transfer.Prog.models_empty q167.stage) q195 :); have q197 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q196 :); (Transfer.tr_arrow _ (q157 ∈ ieval q25 q166) _ _ q185 q197 :) :);
          (@Transfer.tr_all q158.stage q20 (fun i => ↥(q6 (q12.run (q27.run (q158.run i))))) (fun j => ieval lvl (ival q157) < ieval lvl (ival j) → q157 ∈ ieval q25 j) (fun i j => q13 (q27.run (q158.run i)) (q159 i).val < q13 (q27.run
          (q158.run i)) j.val → q28 (q158.run i) j (q159 i)) q165 q199 :) :); have q202 := (@Transfer.tr_all q27.stage q20 (fun i => ↥(q6 (q12.run (q27.run i)))) (fun i => ∀ (j : Obj.El q20), ieval lvl (ival i) < ieval lvl
          (ival j) → i ∈ ieval q25 j) (fun i i_1 => ∀ (j : ↥(q6 (q12.run (q27.run i)))), q13 (q27.run i) i_1.val < q13 (q27.run i) j.val → q28 i j i_1) q33 q201 :); have q203 := (Transfer.tr_and _ _ _ _ q115
          (Transfer.tr_and _ _ _ _ q156 q202) :); (Transfer.tr_and _ _ _ _ q58 q203 :) :); have q205 := (@Transfer.tr_ex q12.stage q26 (fun i => ↥(q6 (q12.run i)) → ↥(q6 (q12.run i)) → Prop) (fun p =>
          (∀ (i : Obj.El q20), i ∉ ieval p i) ∧ (∀ (i j k : Obj.El q20), i ∈ ieval p j → j ∈ ieval p k → i ∈ ieval p k) ∧ (∀ (i j : Obj.El q20), i ∉ ieval p j → j ∉ ieval p i → i = j) ∧ ∀ (i j : Obj.El q20), ieval lvl (ival i) < ieval lvl
          (ival j) → i ∈ ieval p j) (fun i p => (∀ (i : ↥(q6 (q12.run i))), ¬p i i) ∧ (∀ (i_1 j k : ↥(q6 (q12.run i))), p j i_1 → p k j → p k i_1) ∧ (∀ (i_1 j : ↥(q6 (q12.run i))), ¬p j i_1 → ¬p i_1 j → i_1 = j) ∧ ∀ (i_1 j : ↥(q6
          (q12.run i))), q13 i i_1.val < q13 i j.val → p j i_1) q24 q204 :); have q208 := (fun (q206 : ShelfModel.Sample) => @q0 (q2 (q5.run (q12.run q206))) (q6 (q12.run q206)) (q13 q206) :); (Transfer.doneBase q12.stage _
          (Transfer.finish _ _ q205 q208) :) :); (Transfer.discharge _ _ (Arr I (fixed ℕ)) _ _ q11 q210 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ I _ q2
          (@Transfer.Prog.models_empty q1) q3)) q212 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q214 :)
        exact Transfer.doneClose _ _ q216); clear I sweep t ht lvl μ step law J this; intro I t lvl)
    let J := {i // i ∈ t}
    let : LinearOrder J := WellOrderingRel.isWellOrder.linearOrder
    let f (x : J) := toLex (lvl x.1,x)
    exact ⟨fun y x => f x < f y, fun _ => lt_irrefl _, fun _ _ _ => lt_trans,
      fun x y a b => congrArg (fun z => (ofLex z).2)
        (le_antisymm (le_of_not_gt b) (le_of_not_gt a)),
      fun _ _ h => Prod.Lex.left _ _ h⟩
  have emp : portion t emptyP = ⊥ := by (suffices q0 : ∀ {x17 : Type u_1}, ∀ (x18 : Finset x17), @Eq (Finset x17) (@Finset.filter x17 (fun (i : x17) => ∃ (h : i ∈ x18), (fun (x : ↥x18) => False) ⟨i, h⟩) (fun (a : x17) =>
                                           @exists_prop_decidable (a ∈ x18) (fun (h : a ∈ x18) => (fun (x : ↥x18) => False) ⟨a, h⟩) _ (fun (h : a ∈ x18) => propDecidable ((fun (x : ↥x18) => False) ⟨a, h⟩))) x18) ∅ from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            let q18 := ISub (HFinset.pred t)
                                            have q35 := fun (q7 : ShelfModel.Stage) => have q33 := (fun (q8 : ShelfModel.Sample → Type u_1) (q9 : Rep q7 I q8) => have q31 := (fun (q10 : Reidx q7) (q11 : (i : ShelfModel.Sample) → Finset (q8
                                              (q10.run i))) (q12 : Rep q10.stage t q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q8 (q10.run i))
                                              (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q9 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ t _ q11 q13 q12 :);
                                              have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I t) _ q14 :); have q16 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop)
                                              (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (HFinset.pred t) (fun i => ⟨PUnit.unit, q8 (q10.run i)⟩) (fun i i_1 =>
                                              i_1 ∈ q11 i) q13 q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                                              (Type u_1)) _ q18 _ (fun i => ↥(q11 i)) (@Transfer.Prog.models_empty q10.stage) q17 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
                                              (fun i => Prop) q19 (@Transfer.tr_std q10.stage Type Prop) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q30 := (fun (q22 : Reidx q10.stage)
                                              (q23 : (i : ShelfModel.Sample) → ↥(q11 (q22.run i)) → Prop) (q24 : Rep q22.stage (I := IPred q18) (α := fun (i : ShelfModel.Sample) => ↥(q11 (q22.run i)) → Prop) emptyP q23) =>
                                              have q25 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q8 (q10.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx
                                              (Rep.reidx q9 q10) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ t _ (fun i => q11 (q22.run i)) q25 (Rep.reidx q12 q22) :);
                                              have q27 := (@Transfer.Prog.models_push q22.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ↥ρ.2 → Prop) (IPred q18) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ =>
                                              Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) t) emptyP (fun i => ⟨⟨PUnit.unit, q8 (q10.run (q22.run i))⟩, q11
                                              (q22.run i)⟩) q23 q26 q24 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q25 :); have q29 := (@Transfer.Prog.fits q22.stage
                                              ((ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) × (↥ρ.2 → Prop)) (fun ρ => Finset ρ.1.1.2) (fun ρ => {i ∈ ρ.1.2 | ∃ (h : i ∈ ρ.1.2), ρ.2 ⟨i, h⟩}) (Transfer.Prog.push
                                              ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ↥ρ.2 → Prop) (IPred q18) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset I)
                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) t) emptyP) (HFinset I) (fun i => ⟨⟨⟨PUnit.unit, q8 (q10.run (q22.run i))⟩, q11
                                              (q22.run i)⟩, q23 i⟩) q27 q28 :); (Transfer.doneBase q22.stage _ q29 :) :); (Transfer.discharge _ _ (IPred q18) _ _ q21 q30 :) :); (Transfer.discharge _ _ (HFinset I) _ _
                                              (@Transfer.Prog.rep_readType q7 _ _ _ _ (@Transfer.Prog.models_push q7 (PUnit.{1}) _ _ _ I _ q8 (@Transfer.Prog.models_empty q7) q9)) q31 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type (u_1 + 1)) (Type u_1)) q33 :)
                                            have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q50 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2
                                              (q4.run i))) (q6 : Rep q4.stage t q5) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run i))
                                              (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ t _ q5 q36 q6 :);
                                              have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I t) _ q37 :); have q39 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I)
                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (HFinset.pred t) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i i_1 =>
                                              i_1 ∈ q5 i) q36 q38 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                                              (Type u_1)) _ q18 _ (fun i => ↥(q5 i)) (@Transfer.Prog.models_empty q4.stage) q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@emptyP._proof_1 q18) _ q41 :);
                                              have q43 := (@Transfer.Prog.models_push q4.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ↥ρ.2 → Prop) (IPred q18) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ =>
                                              Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) t) emptyP (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩)
                                              (fun i x => False) q37 q42 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ q43 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _
                                              (@HFinset.instEmptyCollectionEl._proof_1 I) _ q36 :); have q46 := (Transfer.tr_eq _ _ (portion t emptyP) _ _ _ q44 q45 :); have q48 := (fun (q47 : ShelfModel.Sample) => @q0 (q2 (q4.run q47))
                                              (q5 q47) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q46 q48) :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                              (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q52 :)
                                            exact Transfer.doneClose _ _ q54); clear I sweep t ht lvl μ step law J this p ir tr tot lo; intro I t); ext; simp
  have full : portion t fullP = t := by (suffices q0 : ∀ {x18 : Type u_1}, ∀ (x19 : Finset x18), @Eq (Finset x18) (@Finset.filter x18 (fun (i : x18) => ∃ (h : i ∈ x19), (fun (x : ↥x19) => True) ⟨i, h⟩) (fun (a : x18) =>
                                           @exists_prop_decidable (a ∈ x19) (fun (h : a ∈ x19) => (fun (x : ↥x19) => True) ⟨a, h⟩) _ (fun (h : a ∈ x19) => propDecidable ((fun (x : ↥x19) => True) ⟨a, h⟩))) x19) x19 from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            let q18 := ISub (HFinset.pred t)
                                            have q35 := fun (q7 : ShelfModel.Stage) => have q33 := (fun (q8 : ShelfModel.Sample → Type u_1) (q9 : Rep q7 I q8) => have q31 := (fun (q10 : Reidx q7) (q11 : (i : ShelfModel.Sample) → Finset (q8
                                              (q10.run i))) (q12 : Rep q10.stage t q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q8 (q10.run i))
                                              (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q9 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ t _ q11 q13 q12 :);
                                              have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I t) _ q14 :); have q16 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop)
                                              (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (HFinset.pred t) (fun i => ⟨PUnit.unit, q8 (q10.run i)⟩) (fun i i_1 =>
                                              i_1 ∈ q11 i) q13 q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                                              (Type u_1)) _ q18 _ (fun i => ↥(q11 i)) (@Transfer.Prog.models_empty q10.stage) q17 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
                                              (fun i => Prop) q19 (@Transfer.tr_std q10.stage Type Prop) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q30 := (fun (q22 : Reidx q10.stage)
                                              (q23 : (i : ShelfModel.Sample) → ↥(q11 (q22.run i)) → Prop) (q24 : Rep q22.stage (I := IPred q18) (α := fun (i : ShelfModel.Sample) => ↥(q11 (q22.run i)) → Prop) fullP q23) =>
                                              have q25 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q8 (q10.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx
                                              (Rep.reidx q9 q10) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ t _ (fun i => q11 (q22.run i)) q25 (Rep.reidx q12 q22) :);
                                              have q27 := (@Transfer.Prog.models_push q22.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ↥ρ.2 → Prop) (IPred q18) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ =>
                                              Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) t) fullP (fun i => ⟨⟨PUnit.unit, q8 (q10.run (q22.run i))⟩, q11
                                              (q22.run i)⟩) q23 q26 q24 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q25 :); have q29 := (@Transfer.Prog.fits q22.stage
                                              ((ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) × (↥ρ.2 → Prop)) (fun ρ => Finset ρ.1.1.2) (fun ρ => {i ∈ ρ.1.2 | ∃ (h : i ∈ ρ.1.2), ρ.2 ⟨i, h⟩}) (Transfer.Prog.push
                                              ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ↥ρ.2 → Prop) (IPred q18) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset I)
                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) t) fullP) (HFinset I) (fun i => ⟨⟨⟨PUnit.unit, q8 (q10.run (q22.run i))⟩, q11
                                              (q22.run i)⟩, q23 i⟩) q27 q28 :); (Transfer.doneBase q22.stage _ q29 :) :); (Transfer.discharge _ _ (IPred q18) _ _ q21 q30 :) :); (Transfer.discharge _ _ (HFinset I) _ _
                                              (@Transfer.Prog.rep_readType q7 _ _ _ _ (@Transfer.Prog.models_push q7 (PUnit.{1}) _ _ _ I _ q8 (@Transfer.Prog.models_empty q7) q9)) q31 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type (u_1 + 1)) (Type u_1)) q33 :)
                                            have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q49 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2
                                              (q4.run i))) (q6 : Rep q4.stage t q5) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run i))
                                              (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ t _ q5 q36 q6 :);
                                              have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I t) _ q37 :); have q39 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I)
                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (HFinset.pred t) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i i_1 =>
                                              i_1 ∈ q5 i) q36 q38 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                                              (Type u_1)) _ q18 _ (fun i => ↥(q5 i)) (@Transfer.Prog.models_empty q4.stage) q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@fullP._proof_1 q18) _ q41 :);
                                              have q43 := (@Transfer.Prog.models_push q4.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ↥ρ.2 → Prop) (IPred q18) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ =>
                                              Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) t) fullP (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩)
                                              (fun i x => True) q37 q42 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ q43 :); have q45 := (Transfer.tr_eq _ _ (portion t fullP) _ _ _ q44 q6 :);
                                              have q47 := (fun (q46 : ShelfModel.Sample) => @q0 (q2 (q4.run q46)) (q5 q46) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q45 q47) :) :); (Transfer.discharge _ _ (HFinset I) _ _
                                              (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q49 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q51 :)
                                            exact Transfer.doneClose _ _ q53); clear I sweep t ht lvl μ step law J this p ir tr tot lo emp; intro I t); ext; simp
  let f (q : IPred J) := μ (portion t q) (portion_le ..)
  have : Legal f := by unfold f; exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (law J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) × (↥ρ.2 → Prop)) (fun ρ => Finset ρ.1.1.2) (fun ρ =>
                         {i ∈ ρ.1.2 | ∃ (h : i ∈ ρ.1.2), ρ.2 ⟨i, h⟩}) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ↥ρ.2 → Prop) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ =>
                         Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) t) J_1) ‹Plot x›))) (plot_proof fun i => portion_le t (x i))
  have bills (i : J) : o.Vanish (f (plus i (p i)) - f (p i)) := by
    let r := portion t (p i)
    have E : ival i ∈ t ∧ ival i ∉ r ∧
        (∀ j ∈ t, lvl j < lvl (ival i) → j ∈ r) ∧
        (∀ j ∈ r, lvl j ≤ lvl (ival i)) ∧
        portion t (plus i (p i)) = r ⊔ {ival i} := by
      unfold r
      unfold J at *
      (suffices q0 : ∀ {x23 : Type u_1}, ∀ (x24 : Finset x23), ∀ (x25 : x23 → ℕ), ∀ (x26 : ↥x24 → ↥x24 → Prop), (∀ (i j : ↥x24), x25 i.val < x25 j.val → x26 j i) → (∀ (i : ↥x24), ¬x26 i i) → (∀ (i j k : ↥x24), x26 j i → x26 k j → x26 k i) → ∀ (x30 : ↥x24), @And
         (x30.val ∈ x24) (@And (x30.val ∉ {i ∈ x24 | ∃ (h : i ∈ x24), x26 x30 ⟨i, h⟩}) (@And (∀ j ∈ x24, x25 j < x25 x30.val → j ∈ {i ∈ x24 | ∃ (h : i ∈ x24), x26 x30 ⟨i, h⟩}) (@And
         (∀ j ∈ {i ∈ x24 | ∃ (h : i ∈ x24), x26 x30 ⟨i, h⟩}, x25 j ≤ x25 x30.val) (@Eq (Finset x23) (@Finset.filter x23 (fun i => ∃ (h : i ∈ x24), (fun j => j = x30 ∨ x26 x30 j) ⟨i, h⟩) (fun (a : x23) => @exists_prop_decidable (a ∈ x24)
         (fun h => (fun j => j = x30 ∨ x26 x30 j) ⟨a, h⟩) _ (fun h => propDecidable ((fun j => j = x30 ∨ x26 x30 j) ⟨a, h⟩))) x24) ({i ∈ x24 | ∃ (h : i ∈ x24), x26 x30 ⟨i, h⟩} ∪ {x30.val}))))) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := GermKit.U.standard (Type u_1)
          let q8 := HFinset I
          let q17 := HFinset.pred t
          let q20 := ISub q17
          let q22 := IPred q20
          let q28 := Arr q20 q22
          let q63 := fixed Prop
          let q71 := Arr q20 q63
          let q207 := ieval p i
          have q217 := fun (q189 : ShelfModel.Stage) => have q190 := (@Transfer.tr_std q189 (Type (u_1 + 1)) (Type u_1) :); have q216 := (fun (q191 : ShelfModel.Sample → Type u_1) (q192 : Rep q189 I q191) => have q214 := (fun
            (q193 : Reidx q189) (q194 : (i : ShelfModel.Sample) → Finset (q191 (q193.run i))) (q195 : Rep q193.stage t q194) => have q196 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q191 (q193.run i))
            (@Transfer.Prog.models_empty q193.stage) (Rep.reidx q192 q193) :); have q197 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q8 _ t _ q194 q196 q195 :); have q198 := (Transfer.Prog.rep_read _ _ _ _ _
            (@HFinset.pred._proof_1 I t) _ q197 :); have q199 := (@Transfer.Prog.models_push q193.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ =>
            Type u_1) q4 Transfer.Prog.empty I) q17 (fun i => ⟨PUnit.unit, q191 (q193.run i)⟩) (fun i i_1 => i_1 ∈ q194 i) q196 q198 :); have q200 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q199 :);
            have q201 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ q20 _ (fun i => ↥(q194 i)) (@Transfer.Prog.models_empty q193.stage) q200 :); have q202 := (Transfer.Prog.models_push _ (fun ρ => Type)
            (GermKit.U.standard Type) _ q63 _ (fun i => Prop) q201 (@Transfer.tr_std q193.stage Type Prop) :); have q203 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q202 :); have q213 := (fun (q204 : Reidx q193.stage)
            (q205 : (i : ShelfModel.Sample) → ↥(q194 (q204.run i)) → Prop) (q206 : Rep q204.stage q207 q205) => have q208 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q191 (q193.run (q204.run i)))
            (@Transfer.Prog.models_empty q204.stage) (Rep.reidx (Rep.reidx q192 q193) q204) :); have q209 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q8 _ t _ (fun i => q194 (q204.run i)) q208 (Rep.reidx q195 q204) :);
            have q210 := (@Transfer.Prog.models_push q204.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ↥ρ.2 → Prop) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) q8
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) t) q207 (fun i => ⟨⟨PUnit.unit, q191 (q193.run (q204.run i))⟩, q194 (q204.run i)⟩) q205 q209 q206 :); have q211 := (Transfer.Prog.rep_readType _
            (fun ρ => Finset ρ.2) _ _ q208 :); have q212 := (@Transfer.Prog.fits q204.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) × (↥ρ.2 → Prop)) (fun ρ => Finset ρ.1.1.2) (fun ρ =>
            {i ∈ ρ.1.2 | ∃ (h : i ∈ ρ.1.2), ρ.2 ⟨i, h⟩}) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ↥ρ.2 → Prop) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) q8
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) t) q207) q8 (fun i => ⟨⟨⟨PUnit.unit, q191 (q193.run (q204.run i))⟩, q194 (q204.run i)⟩, q205 i⟩) q210 q211 :);
            (Transfer.doneBase q204.stage _ q212 :) :); (Transfer.discharge _ _ q22 _ _ q203 q213 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q189 _ _ _ _ (@Transfer.Prog.models_push q189 (PUnit.{1}) _ q4 _ I _ q191
            (@Transfer.Prog.models_empty q189) q192)) q214 :) :); (Transfer.dischargeFixed _ _ _ _ _ q190 q216 :)
          let q229 := portion t q207
          let q319 := plus i q207
          have q329 := fun (q301 : ShelfModel.Stage) => have q302 := (@Transfer.tr_std q301 (Type (u_1 + 1)) (Type u_1) :); have q328 := (fun (q303 : ShelfModel.Sample → Type u_1) (q304 : Rep q301 I q303) => have q326 := (fun
            (q305 : Reidx q301) (q306 : (i : ShelfModel.Sample) → Finset (q303 (q305.run i))) (q307 : Rep q305.stage t q306) => have q308 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q303 (q305.run i))
            (@Transfer.Prog.models_empty q305.stage) (Rep.reidx q304 q305) :); have q309 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q8 _ t _ q306 q308 q307 :); have q310 := (Transfer.Prog.rep_read _ _ _ _ _
            (@HFinset.pred._proof_1 I t) _ q309 :); have q311 := (@Transfer.Prog.models_push q305.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ =>
            Type u_1) q4 Transfer.Prog.empty I) q17 (fun i => ⟨PUnit.unit, q303 (q305.run i)⟩) (fun i i_1 => i_1 ∈ q306 i) q308 q310 :); have q312 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q311 :);
            have q313 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ q20 _ (fun i => ↥(q306 i)) (@Transfer.Prog.models_empty q305.stage) q312 :); have q314 := (Transfer.Prog.models_push _ (fun ρ => Type)
            (GermKit.U.standard Type) _ q63 _ (fun i => Prop) q313 (@Transfer.tr_std q305.stage Type Prop) :); have q315 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q314 :); have q325 := (fun (q316 : Reidx q305.stage)
            (q317 : (i : ShelfModel.Sample) → ↥(q306 (q316.run i)) → Prop) (q318 : Rep q316.stage q319 q317) => have q320 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q303 (q305.run (q316.run i)))
            (@Transfer.Prog.models_empty q316.stage) (Rep.reidx (Rep.reidx q304 q305) q316) :); have q321 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q8 _ t _ (fun i => q306 (q316.run i)) q320 (Rep.reidx q307 q316) :);
            have q322 := (@Transfer.Prog.models_push q316.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ↥ρ.2 → Prop) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) q8
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) t) q319 (fun i => ⟨⟨PUnit.unit, q303 (q305.run (q316.run i))⟩, q306 (q316.run i)⟩) q317 q321 q318 :); have q323 := (Transfer.Prog.rep_readType _
            (fun ρ => Finset ρ.2) _ _ q320 :); have q324 := (@Transfer.Prog.fits q316.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) × (↥ρ.2 → Prop)) (fun ρ => Finset ρ.1.1.2) (fun ρ =>
            {i ∈ ρ.1.2 | ∃ (h : i ∈ ρ.1.2), ρ.2 ⟨i, h⟩}) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ↥ρ.2 → Prop) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) q8
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) t) q319) q8 (fun i => ⟨⟨⟨PUnit.unit, q303 (q305.run (q316.run i))⟩, q306 (q316.run i)⟩, q317 i⟩) q322 q323 :);
            (Transfer.doneBase q316.stage _ q324 :) :); (Transfer.discharge _ _ q22 _ _ q315 q325 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q301 _ _ _ _ (@Transfer.Prog.models_push q301 (PUnit.{1}) _ q4 _ I _ q303
            (@Transfer.Prog.models_empty q301) q304)) q326 :) :); (Transfer.dischargeFixed _ _ _ _ _ q302 q328 :)
          have q354 := fun (q1 : ShelfModel.Stage) => have q352 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q350 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Finset (q2 (q5.run i)))
            (q7 : Rep q5.stage t q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.models_push _
            (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q9 (@Transfer.tr_std q5.stage Type ℕ) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q348 := (fun (q12 : Reidx q5.stage)
            (q13 : (i : ShelfModel.Sample) → q2 (q5.run (q12.run i)) → ℕ) (q14 : Rep q12.stage lvl q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q5.run (q12.run i)))
            (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I t) _ (@Transfer.Prog.models_push _ _ _ q8 _ t _ _ q15
            (@Rep.reidx _ q8 _ t q6 q7 q12)) :); have q18 := (@Transfer.Prog.models_push q12.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q17
            (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run i))⟩) (fun i i_1 => i_1 ∈ q6 (q12.run i)) q15 q16 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
            Type u_1) q4 _ q20 _ (fun i => ↥(q6 (q12.run i))) (@Transfer.Prog.models_empty q12.stage) q19 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ q22 _ (fun i => ↥(q6 (q12.run i)) → Prop) q21
            (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q21 (@Transfer.tr_std _ Type Prop))) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q347 := (fun
            (q25 : Reidx q12.stage) (q26 : (i : ShelfModel.Sample) → ↥(q6 (q12.run (q25.run i))) → ↥(q6 (q12.run (q25.run i))) → Prop) (q27 : Rep q25.stage p q26) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _
            (fun i => q2 (q5.run (q12.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q25) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I t) _
            (@Transfer.Prog.models_push _ _ _ q8 _ t _ _ q29 (@Rep.reidx _ q8 _ t _ (@Rep.reidx _ q8 _ t q6 q7 q12) q25)) :); have q31 := (@Transfer.Prog.models_push q25.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q17 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q25.run i)))⟩) (fun i i_1 => i_1 ∈ q6 (q12.run (q25.run i))) q29 q30 :);
            have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q31 :); have q80 := (fun (q33 : Obj.El q20) (q34 : Reidx q25.stage) (q35 : (i : ShelfModel.Sample) → ↥(q6 (q12.run (q25.run (q34.run i)))))
            (q36 : Rep q34.stage q33 q35) => have q37 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q25) q34 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q5.run (q12.run (q25.run
            (q34.run i))))) (@Transfer.Prog.models_empty q34.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q8 _ t _ (fun i => q6 (q12.run (q25.run (q34.run i)))) q38 (Rep.reidx (Rep.reidx
            (Rep.reidx q7 q12) q25) q34) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I t) _ q39 :); have q41 := (@Transfer.Prog.models_push q34.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q17 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q25.run (q34.run i))))⟩) (fun i i_1 => i_1 ∈ q6 (q12.run (q25.run (q34.run i)))) q38 q40 :);
            have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q41 :); have q78 := (fun (q43 : Obj.El q20) (q44 : Reidx q34.stage) (q45 : (i : ShelfModel.Sample) → ↥(q6 (q12.run (q25.run (q34.run (q44.run i))))))
            (q46 : Rep q44.stage q43 q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q5.run (q12.run (q25.run (q34.run (q44.run i)))))) (@Transfer.Prog.models_empty q44.stage)
            (@Rep.reidx _ q4 _ I _ q37 q44) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q47 (@Transfer.tr_std q44.stage Type ℕ) :); have q49 := (Rep.reidx
            (@Rep.reidx _ _ _ lvl _ (@Rep.reidx _ _ _ lvl q13 q14 q25) q34) q44 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℕ)) _ lvl _ (fun i => q13 (q25.run (q34.run (q44.run i)))) q48 q49 :);
            have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I t) _ (@Transfer.Prog.models_push _ _ _ q8 _ t _ _ q47 (@Rep.reidx _ q8 _ t _ (Rep.reidx (Rep.reidx (Rep.reidx q7 q12) q25) q34) q44)) :);
            have q52 := (@Transfer.Prog.models_push q44.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q17 (fun i => ⟨PUnit.unit, q2 (q5.run
            (q12.run (q25.run (q34.run (q44.run i)))))⟩) (fun i i_1 => i_1 ∈ q6 (q12.run (q25.run (q34.run (q44.run i))))) q47 q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Subtype ρ.2) q20 _ q33 _ (fun i => q35
            (q44.run i)) q52 (@Rep.reidx _ q20 _ q33 q35 q36 q44) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I q17 q33) _ q53 :); have q55 := (@Transfer.Prog.models_push q44.stage
            ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℕ)) (Transfer.Prog.push
            ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) (fixed ℕ)) lvl) (ival q33) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q25.run
            (q34.run (q44.run i)))))⟩, ℕ⟩, q13 (q25.run (q34.run (q44.run i)))⟩) (fun i => (q35 (q44.run i)).val) q50 q54 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℕ) lvl (ival q33)) _ q55 :);
            have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval lvl (ival q33)) _ (fun i => q13 (q25.run (q34.run (q44.run i))) (q35 (q44.run i)).val) (@Transfer.Prog.models_empty q44.stage) q56 :);
            have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I q17 q43) _ (@Transfer.Prog.models_push _ _ _ q20 _ q43 _ q45 q52 q46) :); have q59 := (@Transfer.Prog.models_push q44.stage
            ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℕ)) (Transfer.Prog.push
            ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) (fixed ℕ)) lvl) (ival q43) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q25.run
            (q34.run (q44.run i)))))⟩, ℕ⟩, q13 (q25.run (q34.run (q44.run i)))⟩) (fun i => (q45 i).val) q50 q58 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℕ) lvl (ival q43)) _ q59 :);
            have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval lvl (ival q43)) _ (fun i => q13 (q25.run (q34.run (q44.run i))) (q45 i).val) q57 q60 :); have q62 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            ρ.1.2 < ρ.2) _ _ q61 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ q20 _ (fun i => ↥(q6 (q12.run (q25.run (q34.run (q44.run i)))))) (@Transfer.Prog.models_empty q44.stage)
            (@Transfer.Prog.rep_readType _ _ _ _ _ q52) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q63 _ (fun i => Prop) q64 (@Transfer.tr_std q44.stage Type Prop) :);
            have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ q22 _ (fun i => ↥(q6 (q12.run (q25.run (q34.run (q44.run i))))) → Prop) q64 q66 :);
            have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q28 _ p _ (fun i => q26 (q34.run (q44.run i))) q67 (@Rep.reidx _ q28 _ p _ (@Rep.reidx _ q28 _ p q26 q27 q34) q44) :); have q69 := (Transfer.Prog.models_push _
            (fun ρ => ρ.1.1.2) q20 _ q43 _ q45 q68 q46 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 q22 p q43) _ q69 :); have q72 := (@Transfer.Prog.models_push q44.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type)
            (fun ρ => ρ.1.2 → ρ.2) q71 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty q20) q63) (ieval p q43) (fun i =>
            ⟨⟨PUnit.unit, ↥(q6 (q12.run (q25.run (q34.run (q44.run i)))))⟩, Prop⟩) (fun i => q26 (q34.run (q44.run i)) (q45 i)) q65 q70 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q20 _ q33 _ (fun i => q35
            (q44.run i)) q72 (@Rep.reidx _ q20 _ q33 q35 q36 q44) :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 q63 (ieval p q43) q33) _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Prop) q63 _ (ieval
            (ieval p q43) q33) _ (fun i => q26 (q34.run (q44.run i)) (q45 i) (q35 (q44.run i))) (@Transfer.Prog.models_empty q44.stage) q74 :); have q76 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q75 :); (Transfer.tr_arrow _
            (q33 ∈ ieval p q43) _ _ q62 q76 :) :); (@Transfer.tr_all q34.stage q20 (fun i => ↥(q6 (q12.run (q25.run (q34.run i))))) (fun j => ieval lvl (ival q33) < ieval lvl (ival j) → q33 ∈ ieval p j) (fun i j => q13 (q25.run (q34.run i))
            (q35 i).val < q13 (q25.run (q34.run i)) j.val → q26 (q34.run i) j (q35 i)) q42 q78 :) :); have q81 := (@Transfer.tr_all q25.stage q20 (fun i => ↥(q6 (q12.run (q25.run i)))) (fun i => ∀ (j : Obj.El q20), ieval lvl
            (ival i) < ieval lvl (ival j) → i ∈ ieval p j) (fun i i_1 => ∀ (j : ↥(q6 (q12.run (q25.run i)))), q13 (q25.run i) i_1.val < q13 (q25.run i) j.val → q26 i j i_1) q32 q80 :); have q346 := (fun (q82 : Reidx q25.stage)
            (q83 : ∀ (i : ShelfModel.Sample) (i_1 j : ↥(q6 (q12.run (q25.run (q82.run i))))), q13 (q25.run (q82.run i)) i_1.val < q13 (q25.run (q82.run i)) j.val → q26 (q82.run i) j i_1) => have q84 := (Transfer.Prog.rep_read _ _ _ _ _
            (@HFinset.pred._proof_1 I t) _ (@Transfer.Prog.models_push _ _ _ q8 _ t _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ I _ (Rep.reidx (Rep.reidx
            (Rep.reidx q3 q5) q12) q25) q82)) (@Rep.reidx _ q8 _ t _ (Rep.reidx (Rep.reidx q7 q12) q25) q82)) :); have q85 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q25) q82 :); have q86 := (Transfer.Prog.models_push _
            (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q5.run (q12.run (q25.run (q82.run i))))) (@Transfer.Prog.models_empty q82.stage) q85 :); have q87 := (@Transfer.Prog.models_push q82.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ =>
            ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q17 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q25.run (q82.run i))))⟩) (fun i i_1 => i_1 ∈ q6 (q12.run (q25.run
            (q82.run i)))) q86 q84 :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q87 :); have q108 := (fun (q89 : Obj.El q20) (q90 : Reidx q82.stage) (q91 : (i : ShelfModel.Sample) → ↥(q6 (q12.run (q25.run
            (q82.run (q90.run i)))))) (q92 : Rep q90.stage q89 q91) => have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I t) _ (@Transfer.Prog.models_push _ _ _ q8 _ t _ _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty q90.stage) (@Rep.reidx _ q4 _ I _ q85 q90)) (@Rep.reidx _ q8 _ t _ (@Rep.reidx _ q8 _ t _ (Rep.reidx (Rep.reidx q7 q12) q25) q82) q90)) :);
            have q94 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q5.run (q12.run (q25.run (q82.run (q90.run i)))))) (@Transfer.Prog.models_empty q90.stage) (@Rep.reidx _ q4 _ I _ q85 q90) :);
            have q95 := (@Transfer.Prog.models_push q90.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q17 (fun i => ⟨PUnit.unit, q2 (q5.run
            (q12.run (q25.run (q82.run (q90.run i)))))⟩) (fun i i_1 => i_1 ∈ q6 (q12.run (q25.run (q82.run (q90.run i))))) q94 q93 :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q95 :);
            have q97 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ q20 _ (fun i => ↥(q6 (q12.run (q25.run (q82.run (q90.run i)))))) (@Transfer.Prog.models_empty q90.stage) q96 :); have q98 := (Transfer.Prog.models_push _
            (fun ρ => Type) (GermKit.U.standard Type) _ q63 _ (fun i => Prop) q97 (@Transfer.tr_std q90.stage Type Prop) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ q22 _ (fun i => ↥(q6 (q12.run (q25.run (q82.run
            (q90.run i))))) → Prop) q97 (@Transfer.Prog.rep_readType _ _ _ _ _ q98) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q28 _ p _ (fun i => q26 (q82.run (q90.run i))) q99 (Rep.reidx
            (@Rep.reidx _ q28 _ p q26 q27 q82) q90) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q20 _ q89 _ q91 q100 q92 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 q22 p q89) _ q101 :);
            have q103 := (@Transfer.Prog.models_push q90.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) q71 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) (GermKit.U.standard Type)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty q20) q63) (ieval p q89) (fun i => ⟨⟨PUnit.unit, ↥(q6 (q12.run (q25.run (q82.run (q90.run i)))))⟩, Prop⟩) (fun i => q26 (q82.run (q90.run i))
            (q91 i)) q98 q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q20 _ q89 _ q91 q103 q92 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 q63 (ieval p q89) q89) _ q104 :);
            have q106 := (Transfer.Prog.models_push _ (fun ρ => Prop) q63 _ (ieval (ieval p q89) q89) _ (fun i => q26 (q82.run (q90.run i)) (q91 i) (q91 i)) (@Transfer.Prog.models_empty q90.stage) q105 :);
            have q107 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q106 :); (Transfer.tr_not (q89 ∈ ieval p q89) _ q107 :) :); have q109 := (@Transfer.tr_all q82.stage q20 (fun i => ↥(q6 (q12.run (q25.run (q82.run i))))) (fun i =>
            i ∉ ieval p i) (fun i i_1 => ¬q26 (q82.run i) i_1 i_1) q88 q108 :); have q345 := (fun (q110 : Reidx q82.stage) (q111 : ∀ (i : ShelfModel.Sample) (i_1 : ↥(q6 (q12.run (q25.run (q82.run (q110.run i)))))), ¬q26 (q82.run
            (q110.run i)) i_1 i_1) => have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I t) _ (@Transfer.Prog.models_push _ _ _ q8 _ t _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _
            (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ I _ q85 q110)) (@Rep.reidx _ q8 _ t _ (@Rep.reidx _ q8 _ t _ (Rep.reidx (Rep.reidx q7 q12) q25) q82) q110)) :); have q113 := (Transfer.Prog.models_push _ (fun ρ =>
            Type u_1) q4 _ I _ (fun i => q2 (q5.run (q12.run (q25.run (q82.run (q110.run i)))))) (@Transfer.Prog.models_empty q110.stage) (@Rep.reidx _ q4 _ I _ q85 q110) :); have q114 := (@Transfer.Prog.models_push q110.stage
            ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q17 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q25.run (q82.run (q110.run i)))))⟩)
            (fun i i_1 => i_1 ∈ q6 (q12.run (q25.run (q82.run (q110.run i))))) q113 q112 :); have q115 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q114 :); have q171 := (fun (q116 : Obj.El q20) (q117 : Reidx q110.stage)
            (q118 : (i : ShelfModel.Sample) → ↥(q6 (q12.run (q25.run (q82.run (q110.run (q117.run i))))))) (q119 : Rep q117.stage q116 q118) => have q120 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q5.run
            (q12.run (q25.run (q82.run (q110.run (q117.run i))))))) (@Transfer.Prog.models_empty q117.stage) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q85 q110) q117) :); have q121 := (Rep.reidx (@Rep.reidx _ q8 _ t _
            (@Rep.reidx _ q8 _ t _ (Rep.reidx (Rep.reidx q7 q12) q25) q82) q110) q117 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q8 _ t _ (fun i => q6 (q12.run (q25.run (q82.run (q110.run
            (q117.run i)))))) q120 q121 :); have q123 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I t) _ q122 :); have q124 := (@Transfer.Prog.models_push q117.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop)
            (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q17 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q25.run (q82.run (q110.run (q117.run i))))))⟩) (fun i i_1 => i_1 ∈ q6 (q12.run (q25.run
            (q82.run (q110.run (q117.run i)))))) q120 q123 :); have q125 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q124 :); have q169 := (fun (q126 : Obj.El q20) (q127 : Reidx q117.stage)
            (q128 : (i : ShelfModel.Sample) → ↥(q6 (q12.run (q25.run (q82.run (q110.run (q117.run (q127.run i)))))))) (q129 : Rep q127.stage q126 q128) => have q130 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2
            (q5.run (q12.run (q25.run (q82.run (q110.run (q117.run (q127.run i)))))))) (@Transfer.Prog.models_empty q127.stage) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q85 q110) q117) q127) :);
            have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I t) _ (@Transfer.Prog.models_push _ _ _ q8 _ t _ _ q130 (@Rep.reidx _ q8 _ t _ q121 q127)) :); have q132 := (@Transfer.Prog.models_push q127.stage
            ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q17 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q25.run (q82.run (q110.run (q117.run
            (q127.run i)))))))⟩) (fun i i_1 => i_1 ∈ q6 (q12.run (q25.run (q82.run (q110.run (q117.run (q127.run i))))))) q130 q131 :); have q133 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q132 :); have q145 := (Rep.reidx
            (@Rep.reidx _ q28 _ p _ (@Rep.reidx _ q28 _ p _ (@Rep.reidx _ q28 _ p q26 q27 q82) q110) q117) q127 :);
            have q167 : (∀ (q134 : Obj.El q20) (q135 : Reidx q127.stage) (q136 : (i : ShelfModel.Sample) → ↥(q6 (q12.run (q25.run (q82.run (q110.run (q117.run (q127.run (q135.run i))))))))), Rep q135.stage (α := fun
              (i : ShelfModel.Sample) => ↥(q6 (q12.run (q25.run (q82.run (q110.run (q117.run (q127.run (q135.run i))))))))) q134 q136 → Transfer.Tr q135.stage (q116 ∈ ieval p q126 → q126 ∈ ieval p q134 → q116 ∈ ieval p q134) fun
              (i : ShelfModel.Sample) => Sigma.snd (β := fun (ρ : Unit) => Prop) (Sigma.mk (β := fun (ρ : Unit) => Prop) () (q26 (q82.run (q110.run (q117.run (q127.run (q135.run i))))) (q128 (q135.run i)) (q118 (q127.run
              (q135.run i))))) → Sigma.snd (β := fun (ρ : Unit) => Prop) (Sigma.mk (β := fun (ρ : Unit) => Prop) () (q26 (q82.run (q110.run (q117.run (q127.run (q135.run i))))) (q136 i) (q128 (q135.run i)))) → Sigma.snd (β := fun
              (ρ : Unit) => Prop) (Sigma.mk (β := fun (ρ : Unit) => Prop) () (q26 (q82.run (q110.run (q117.run (q127.run (q135.run i))))) (q136 i) (q118 (q127.run (q135.run i)))))) := (fun (q134 : Obj.El q20) (q135 : Reidx q127.stage)
            (q136 : (i : ShelfModel.Sample) → ↥(q6 (q12.run (q25.run (q82.run (q110.run (q117.run (q127.run (q135.run i))))))))) (q137 : Rep q135.stage q134 q136) => have q138 := (Rep.reidx (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _
            (@Rep.reidx _ q4 _ I _ q85 q110) q117) q127) q135 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q5.run (q12.run (q25.run (q82.run (q110.run (q117.run (q127.run (q135.run i)))))))))
            (@Transfer.Prog.models_empty q135.stage) q138 :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I t) _ (@Transfer.Prog.models_push _ _ _ q8 _ t _ _ q139 (@Rep.reidx _ q8 _ t _
            (@Rep.reidx _ q8 _ t _ q121 q127) q135)) :); have q141 := (@Transfer.Prog.models_push q135.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ =>
            Type u_1) q4 Transfer.Prog.empty I) q17 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q25.run (q82.run (q110.run (q117.run (q127.run (q135.run i))))))))⟩) (fun i i_1 => i_1 ∈ q6 (q12.run (q25.run (q82.run (q110.run (q117.run
            (q127.run (q135.run i)))))))) q139 q140 :); have q142 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ q20 _ (fun i => ↥(q6 (q12.run (q25.run
            (q82.run (q110.run (q117.run (q127.run (q135.run i))))))))) (@Transfer.Prog.models_empty q135.stage) q142 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q63 _ (fun i => Prop) q143
            (@Transfer.tr_std q135.stage Type Prop) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ q22 _ (fun i => ↥(q6 (q12.run (q25.run (q82.run (q110.run (q117.run (q127.run (q135.run i)))))))) → Prop) q143
            (@Transfer.Prog.rep_readType _ _ _ _ _ q144) :); have q147 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q28 _ p _ (fun i => q26 (q82.run (q110.run (q117.run (q127.run (q135.run i)))))) q146 (Rep.reidx q145 q135) :);
            have q148 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q20 _ q126 _ (fun i => q128 (q135.run i)) q147 (@Rep.reidx _ q20 _ q126 q128 q129 q135) :); have q149 := (Transfer.Prog.rep_read _ _ _ _ _
            (@ieval._proof_1 q20 q22 p q126) _ q148 :); have q150 := (@Transfer.Prog.models_push q135.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) q71 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ =>
            Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty q20) q63) (ieval p q126) (fun i => ⟨⟨PUnit.unit, ↥(q6 (q12.run (q25.run (q82.run (q110.run (q117.run (q127.run
            (q135.run i))))))))⟩, Prop⟩) (fun i => q26 (q82.run (q110.run (q117.run (q127.run (q135.run i))))) (q128 (q135.run i))) q144 q149 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q20 _ q116 _ (fun i => q118
            (q127.run (q135.run i))) q150 (@Rep.reidx _ q20 _ q116 _ (@Rep.reidx _ q20 _ q116 q118 q119 q127) q135) :); have q152 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 q63 (ieval p q126) q116) _ q151 :);
            have q153 := (Transfer.Prog.models_push _ (fun ρ => Prop) q63 _ (ieval (ieval p q126) q116) _ (fun i => q26 (q82.run (q110.run (q117.run (q127.run (q135.run i))))) (q128 (q135.run i)) (q118 (q127.run (q135.run i))))
            (@Transfer.Prog.models_empty q135.stage) q152 :); have q154 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q153 :); let q155 := (ieval p q134 :); have q156 := (Transfer.Prog.rep_read _ _ _ _ _
            (@ieval._proof_1 q20 q22 p q134) _ (@Transfer.Prog.models_push _ _ _ q20 _ q134 _ q136 q147 q137) :); have q157 := (@Transfer.Prog.models_push q135.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) q71
            (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty q20) q63) q155 (fun i => ⟨⟨PUnit.unit, ↥(q6 (q12.run (q25.run
            (q82.run (q110.run (q117.run (q127.run (q135.run i))))))))⟩, Prop⟩) (fun i => q26 (q82.run (q110.run (q117.run (q127.run (q135.run i))))) (q136 i)) q144 q156 :); have q158 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.1.1.2) q20 _ q126 _ (fun i => q128 (q135.run i)) q157 (@Rep.reidx _ q20 _ q126 q128 q129 q135) :); have q159 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 q63 q155 q126) _ q158 :);
            have q160 := (Transfer.Prog.models_push _ (fun ρ => Prop) q63 _ (ieval q155 q126) _ (fun i => q26 (q82.run (q110.run (q117.run (q127.run (q135.run i))))) (q136 i) (q128 (q135.run i)))
            (@Transfer.Prog.models_empty q135.stage) q159 :); have q161 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q160 :); have q162 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 q63 q155 q116) _
            (@Transfer.Prog.models_push _ _ _ q20 _ q116 _ _ q157 (@Rep.reidx _ q20 _ q116 _ (@Rep.reidx _ q20 _ q116 q118 q119 q127) q135)) :); have q163 := (Transfer.Prog.models_push _ (fun ρ => Prop) q63 _ (ieval q155 q116) _ (fun i =>
            q26 (q82.run (q110.run (q117.run (q127.run (q135.run i))))) (q136 i) (q118 (q127.run (q135.run i)))) (@Transfer.Prog.models_empty q135.stage) q162 :); have q164 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q163 :);
            have q165 := (Transfer.tr_arrow (q126 ∈ q155) (q116 ∈ q155) _ _ q161 q164 :); (Transfer.tr_arrow (q116 ∈ ieval p q126) _ _ _ q154 q165 :) :); (Transfer.tr_all q20 _ (fun k =>
            q116 ∈ ieval p q126 → q126 ∈ ieval p k → q116 ∈ ieval p k) (fun i k => q26 (q82.run (q110.run (q117.run (q127.run i)))) (q128 i) (q118 (q127.run i)) → q26 (q82.run (q110.run (q117.run (q127.run i)))) k (q128 i) → q26 (q82.run
            (q110.run (q117.run (q127.run i)))) k (q118 (q127.run i))) q133 q167 :) :); (Transfer.tr_all q20 _ (fun j => ∀ (k : Obj.El q20), q116 ∈ ieval p j → j ∈ ieval p k → q116 ∈ ieval p k) (fun i j => ∀ (k : ↥(q6 (q12.run (q25.run
            (q82.run (q110.run (q117.run i))))))), q26 (q82.run (q110.run (q117.run i))) j (q118 i) → q26 (q82.run (q110.run (q117.run i))) k j → q26 (q82.run (q110.run (q117.run i))) k (q118 i)) q125 q169 :) :);
            have q172 := (Transfer.tr_all q20 _ (fun i => ∀ (j k : Obj.El q20), i ∈ ieval p j → j ∈ ieval p k → i ∈ ieval p k) (fun i i_1 => ∀ (j k : ↥(q6 (q12.run (q25.run (q82.run (q110.run i)))))), q26 (q82.run (q110.run i)) j i_1 → q26
            (q82.run (q110.run i)) k j → q26 (q82.run (q110.run i)) k i_1) q115 q171 :); have q344 := (fun (q173 : Reidx q110.stage) (q174 : ∀ (i : ShelfModel.Sample) (i_1 j k : ↥(q6 (q12.run (q25.run (q82.run (q110.run
            (q173.run i))))))), q26 (q82.run (q110.run (q173.run i))) j i_1 → q26 (q82.run (q110.run (q173.run i))) k j → q26 (q82.run (q110.run (q173.run i))) k i_1) => have q175 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _
            (fun i => q2 (q5.run (q12.run (q25.run (q82.run (q110.run (q173.run i))))))) (@Transfer.Prog.models_empty q173.stage) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q85 q110) q173) :); have q176 := (Rep.reidx
            (@Rep.reidx _ q8 _ t _ (@Rep.reidx _ q8 _ t _ (Rep.reidx (Rep.reidx q7 q12) q25) q82) q110) q173 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q8 _ t _ (fun i => q6 (q12.run (q25.run (q82.run (q110.run
            (q173.run i)))))) q175 q176 :); have q178 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I t) _ q177 :); have q179 := (@Transfer.Prog.models_push q173.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop)
            (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q17 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q25.run (q82.run (q110.run (q173.run i))))))⟩) (fun i i_1 => i_1 ∈ q6 (q12.run (q25.run
            (q82.run (q110.run (q173.run i)))))) q175 q178 :); have q180 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q179 :); have q242 := (Rep.reidx (@Rep.reidx _ _ _ lvl _ (@Rep.reidx _ _ _ lvl _
            (@Rep.reidx _ _ _ lvl q13 q14 q25) q82) q110) q173 :); have q343 := (fun (q181 : Reidx q173.stage) (q182 : (i : ShelfModel.Sample) → ↥(q6 (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run i))))))))
            (q183 : Rep q181.stage i q182) => have q184 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q5.run (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run i))))))))
            (@Transfer.Prog.models_empty q181.stage) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q85 q110) q173) q181) :); have q185 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q8 _ t _ (fun i => q6
            (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run i))))))) q184 (@Rep.reidx _ q8 _ t _ q176 q181) :); have q186 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I q17 i) _
            (@Transfer.Prog.models_push _ _ _ q20 _ i _ q182 (@Transfer.Prog.models_push _ _ _ _ _ q17 _ _ q184 (@Transfer.Prog.rep_read _ _ _ _ _ _ (@HFinset.pred._proof_1 I t) _ q185)) q183) :);
            have q187 := (@Transfer.Prog.models_push q181.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) q8
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) t) (ival i) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run i)))))))⟩, q6 (q12.run (q25.run (q82.run
            (q110.run (q173.run (q181.run i))))))⟩) (fun i => (q182 i).val) q185 q186 :); have q188 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q187 :); have q218 := (Transfer.Prog.rep_read _ _ _ _ _
            (@HFinset.pred._proof_1 I t) _ q185 :); have q219 := (@Transfer.Prog.models_push q181.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ =>
            Type u_1) q4 Transfer.Prog.empty I) q17 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run i)))))))⟩) (fun i i_1 => i_1 ∈ q6 (q12.run (q25.run (q82.run (q110.run (q173.run
            (q181.run i))))))) q184 q218 :); have q220 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q219 :); have q221 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ q20 _ (fun i => ↥(q6 (q12.run (q25.run (q82.run
            (q110.run (q173.run (q181.run i)))))))) (@Transfer.Prog.models_empty q181.stage) q220 :); have q222 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ q22 _ (fun i => ↥(q6 (q12.run (q25.run (q82.run (q110.run (q173.run
            (q181.run i))))))) → Prop) q221 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ q63 _ _ q221 (@Transfer.tr_std _ Type Prop))) :); have q223 := (Rep.reidx (@Rep.reidx _ q28 _ p _
            (@Rep.reidx _ q28 _ p _ (@Rep.reidx _ q28 _ p q26 q27 q82) q110) q173) q181 :); have q224 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q28 _ p _ (fun i => q26 (q82.run (q110.run (q173.run (q181.run i))))) q222 q223 :);
            have q225 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q20 _ i _ q182 q224 q183 :); have q226 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 q22 p i) _ q225 :);
            have q227 := (@Transfer.Prog.models_push q181.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ↥ρ.2 → Prop) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) q8
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) t) q207 (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run i)))))))⟩, q6 (q12.run (q25.run (q82.run (q110.run
            (q173.run (q181.run i))))))⟩) (fun i => q26 (q82.run (q110.run (q173.run (q181.run i)))) (q182 i)) q185 q226 :); have q228 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q217) _ q227 :);
            have q230 := (@Transfer.Prog.models_push q181.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q229 (fun i => ⟨PUnit.unit, q2 (q5.run
            (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run i)))))))⟩) (fun i => {i_1 ∈ q6 (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run i)))))) | ∃ (h : i_1 ∈ q6 (q12.run (q25.run (q82.run (q110.run (q173.run
                                                                                             (q181.run i))))))), q26 (q82.run (q110.run (q173.run (q181.run i)))) (q182 i) ⟨i_1, h⟩}) q184 q228 :);
            have q231 := (@Transfer.Prog.models_push q181.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) q8
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q229) (ival i) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run (q25.run (q82.run (q110.run (q173.run
            (q181.run i)))))))⟩, {i_1 ∈ q6 (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run i)))))) | ∃ (h : i_1 ∈ q6 (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run i))))))), q26 (q82.run (q110.run (q173.run
                                    (q181.run i)))) (q182 i) ⟨i_1, h⟩}⟩) (fun i => (q182 i).val) q230 q186 :); have q232 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q231 :); have q267 := (fun (q233 : Obj.El I)
            (q234 : Reidx q181.stage) (q235 : (i : ShelfModel.Sample) → q2 (q5.run (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run (q234.run i))))))))) (q236 : Rep q234.stage q233 q235) => have q237 := (Rep.reidx
            (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q85 q110) q173) q181) q234 :); have q238 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q5.run (q12.run (q25.run (q82.run (q110.run
            (q173.run (q181.run (q234.run i))))))))) (@Transfer.Prog.models_empty q234.stage) q237 :); have q239 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q8 _ t _ (fun i => q6 (q12.run (q25.run (q82.run (q110.run (q173.run
            (q181.run (q234.run i)))))))) q238 (@Rep.reidx _ q8 _ t _ (@Rep.reidx _ q8 _ t _ q176 q181) q234) :); have q240 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q233 _ q235 q239 q236 :);
            have q241 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q240 :); have q243 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q238
            (@Transfer.tr_std q234.stage Type ℕ) :); have q244 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℕ)) _ lvl _ (fun i => q13 (q25.run (q82.run (q110.run (q173.run (q181.run (q234.run i))))))) q243 (Rep.reidx
            (Rep.reidx q242 q181) q234) :); have q245 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q233 _ q235 q244 q236 :); have q246 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℕ) lvl q233) _ q245 :);
            have q247 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval lvl q233) _ (fun i => q13 (q25.run (q82.run (q110.run (q173.run (q181.run (q234.run i)))))) (q235 i)) (@Transfer.Prog.models_empty q234.stage) q246 :);
            have q248 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I q17 i) _ (@Transfer.Prog.models_push _ _ _ q20 _ i _ _ (@Transfer.Prog.models_push _ _ _ _ _ q17 _ _ q238 (@Transfer.Prog.rep_read _ _ _ _ _ _
            (@HFinset.pred._proof_1 I t) _ q239)) (@Rep.reidx _ q20 _ i q182 q183 q234)) :); have q249 := (@Transfer.Prog.models_push q234.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I
            (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) (GermKit.U.standard Type)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) (fixed ℕ)) lvl) (ival i) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run (q234.run i))))))))⟩, ℕ⟩, q13
            (q25.run (q82.run (q110.run (q173.run (q181.run (q234.run i))))))⟩) (fun i => (q182 (q234.run i)).val) q244 q248 :); have q250 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℕ) lvl (ival i)) _ q249 :);
            have q251 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval lvl (ival i)) _ (fun i => q13 (q25.run (q82.run (q110.run (q173.run (q181.run (q234.run i)))))) (q182 (q234.run i)).val) q247 q250 :);
            have q252 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q251 :); have q253 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I t) _ q239 :); have q254 := (@Transfer.Prog.models_push q234.stage
            ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q17 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q25.run (q82.run (q110.run (q173.run
            (q181.run (q234.run i))))))))⟩) (fun i i_1 => i_1 ∈ q6 (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run (q234.run i)))))))) q238 q253 :); have q255 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q254 :);
            have q256 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ q20 _ (fun i => ↥(q6 (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run (q234.run i))))))))) (@Transfer.Prog.models_empty q234.stage) q255 :);
            have q257 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ q22 _ (fun i => ↥(q6 (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run (q234.run i)))))))) → Prop) q256 (@Transfer.Prog.rep_readType _ _ _ _ _
            (@Transfer.Prog.models_push _ _ _ _ _ q63 _ _ q256 (@Transfer.tr_std _ Type Prop))) :); have q258 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q28 _ p _ (fun i => q26 (q82.run (q110.run (q173.run (q181.run
            (q234.run i)))))) q257 (@Rep.reidx _ q28 _ p _ q223 q234) :); have q259 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q20 _ i _ (fun i => q182 (q234.run i)) q258 (@Rep.reidx _ q20 _ i q182 q183 q234) :);
            have q260 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 q22 p i) _ q259 :); have q261 := (@Transfer.Prog.models_push q234.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ↥ρ.2 → Prop) q22
            (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) t) q207 (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run (q25.run (q82.run
            (q110.run (q173.run (q181.run (q234.run i))))))))⟩, q6 (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run (q234.run i)))))))⟩) (fun i => q26 (q82.run (q110.run (q173.run (q181.run (q234.run i))))) (q182
            (q234.run i))) q239 q260 :); have q262 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q217) _ q261 :); have q263 := (@Transfer.Prog.models_push q234.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) q8
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q229 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run (q234.run i))))))))⟩) (fun i =>
            {i_1 ∈ q6 (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run (q234.run i))))))) | ∃ (h : i_1 ∈ q6 (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run (q234.run i)))))))), q26 (q82.run (q110.run (q173.run (q181.run
               (q234.run i))))) (q182 (q234.run i)) ⟨i_1, h⟩}) q238 q262 :); have q264 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q233 _ q235 q263 q236 :); have q265 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            ρ.2 ∈ ρ.1.2) _ _ q264 :); (Transfer.tr_arrow _ _ _ _ q241 (Transfer.tr_arrow _ _ _ _ q252 q265) :) :); have q268 := (Transfer.tr_all _ _ (fun j => j ∈ t → ieval lvl j < ieval lvl (ival i) → j ∈ q229) (fun i j => j ∈ q6 (q12.run
            (q25.run (q82.run (q110.run (q173.run (q181.run i)))))) → q13 (q25.run (q82.run (q110.run (q173.run (q181.run i))))) j < q13 (q25.run (q82.run (q110.run (q173.run (q181.run i)))))
            (q182 i).val → j ∈ {i_1 ∈ q6 (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run i)))))) | ∃ (h : i_1 ∈ q6 (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run i))))))), q26 (q82.run (q110.run (q173.run (q181.run i))))
                                  (q182 i) ⟨i_1, h⟩}) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q85 q110) q173) q181) q267 :); have q299 := (fun (q269 : Obj.El I) (q270 : Reidx q181.stage)
            (q271 : (i : ShelfModel.Sample) → q2 (q5.run (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run (q270.run i))))))))) (q272 : Rep q270.stage q269 q271) => have q273 := (Rep.reidx (@Rep.reidx _ q4 _ I _
            (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q85 q110) q173) q181) q270 :); have q274 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q5.run (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run
            (q270.run i))))))))) (@Transfer.Prog.models_empty q270.stage) q273 :); have q275 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I t) _ (@Transfer.Prog.models_push _ _ _ q8 _ t _ _ q274 (@Rep.reidx _ q8 _ t _
            (@Rep.reidx _ q8 _ t _ q176 q181) q270)) :); have q276 := (@Transfer.Prog.models_push q270.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ =>
            Type u_1) q4 Transfer.Prog.empty I) q17 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run (q270.run i))))))))⟩) (fun i i_1 => i_1 ∈ q6 (q12.run (q25.run (q82.run (q110.run (q173.run
            (q181.run (q270.run i)))))))) q274 q275 :); have q277 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q276 :); have q278 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ q20 _ (fun i => ↥(q6 (q12.run (q25.run
            (q82.run (q110.run (q173.run (q181.run (q270.run i))))))))) (@Transfer.Prog.models_empty q270.stage) q277 :); have q279 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ q22 _ (fun i => ↥(q6 (q12.run (q25.run (q82.run
            (q110.run (q173.run (q181.run (q270.run i)))))))) → Prop) q278 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ q63 _ _ q278 (@Transfer.tr_std _ Type Prop))) :);
            have q280 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q28 _ p _ (fun i => q26 (q82.run (q110.run (q173.run (q181.run (q270.run i)))))) q279 (@Rep.reidx _ q28 _ p _ q223 q270) :);
            have q281 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q20 _ i _ (fun i => q182 (q270.run i)) q280 (@Rep.reidx _ q20 _ i q182 q183 q270) :); have q282 := (Transfer.Prog.rep_read _ _ _ _ _
            (@ieval._proof_1 q20 q22 p i) _ q281 :); have q283 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q8 _ t _ (fun i => q6 (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run (q270.run i)))))))) q274
            (@Rep.reidx _ q8 _ t _ (@Rep.reidx _ q8 _ t _ q176 q181) q270) :); have q284 := (@Transfer.Prog.models_push q270.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ↥ρ.2 → Prop) q22 (Transfer.Prog.push
            ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) t) q207 (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run (q25.run (q82.run (q110.run (q173.run
            (q181.run (q270.run i))))))))⟩, q6 (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run (q270.run i)))))))⟩) (fun i => q26 (q82.run (q110.run (q173.run (q181.run (q270.run i))))) (q182 (q270.run i))) q283 q282 :);
            have q285 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q217) _ q284 :); have q286 := (@Transfer.Prog.models_push q270.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) q8
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q229 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run (q270.run i))))))))⟩) (fun i =>
            {i_1 ∈ q6 (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run (q270.run i))))))) | ∃ (h : i_1 ∈ q6 (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run (q270.run i)))))))), q26 (q82.run (q110.run (q173.run (q181.run
               (q270.run i))))) (q182 (q270.run i)) ⟨i_1, h⟩}) q274 q285 :); have q287 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q269 _ q271 q286 q272 :); have q288 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            ρ.2 ∈ ρ.1.2) _ _ q287 :); have q289 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q274 (@Transfer.tr_std q270.stage Type ℕ) :); have q290 := (Transfer.Prog.models_push _
            (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℕ)) _ lvl _ (fun i => q13 (q25.run (q82.run (q110.run (q173.run (q181.run (q270.run i))))))) q289 (Rep.reidx (Rep.reidx q242 q181) q270) :); have q291 := (Transfer.Prog.models_push _
            (fun ρ => ρ.1.1.2) I _ q269 _ q271 q290 q272 :); have q292 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℕ) lvl q269) _ q291 :); have q293 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
            (ieval lvl q269) _ (fun i => q13 (q25.run (q82.run (q110.run (q173.run (q181.run (q270.run i)))))) (q271 i)) (@Transfer.Prog.models_empty q270.stage) q292 :); have q294 := (Transfer.Prog.rep_read _ _ _ _ _
            (@ival._proof_1 I q17 i) _ (@Transfer.Prog.models_push _ _ _ q20 _ i _ _ q276 (@Rep.reidx _ q20 _ i q182 q183 q270)) :); have q295 := (@Transfer.Prog.models_push q270.stage
            ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℕ)) (Transfer.Prog.push
            ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) (fixed ℕ)) lvl) (ival i) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q25.run
            (q82.run (q110.run (q173.run (q181.run (q270.run i))))))))⟩, ℕ⟩, q13 (q25.run (q82.run (q110.run (q173.run (q181.run (q270.run i))))))⟩) (fun i => (q182 (q270.run i)).val) q290 q294 :);
            have q296 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℕ) lvl (ival i)) _ q295 :); have q297 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval lvl (ival i)) _ (fun i => q13 (q25.run (q82.run
            (q110.run (q173.run (q181.run (q270.run i)))))) (q182 (q270.run i)).val) q293 q296 :); have q298 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q297 :); (Transfer.tr_arrow _ _ _ _ q288 q298 :) :);
            have q300 := (Transfer.tr_all _ _ (fun j => j ∈ q229 → ieval lvl j ≤ ieval lvl (ival i)) (fun i j =>
            j ∈ {i_1 ∈ q6 (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run i)))))) | ∃ (h : i_1 ∈ q6 (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run i))))))), q26 (q82.run (q110.run (q173.run (q181.run i)))) (q182 i)
                   ⟨i_1, h⟩} → q13 (q25.run (q82.run (q110.run (q173.run (q181.run i))))) j ≤ q13 (q25.run (q82.run (q110.run (q173.run (q181.run i))))) (q182 i).val) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _
            (@Rep.reidx _ q4 _ I _ q85 q110) q173) q181) q299 :); have q330 := (Transfer.Prog.rep_read _ _ _ _ _ (@plus._proof_1 q20 i q207) _ (@Transfer.Prog.models_push _ _ _ q22 _ q207 _ _
            (@Transfer.Prog.models_push _ _ _ q20 _ i _ q182 q221 q183) q226) :); have q331 := (@Transfer.Prog.models_push q181.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ↥ρ.2 → Prop) q22 (Transfer.Prog.push
            ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) t) q319 (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run (q25.run (q82.run (q110.run (q173.run
            (q181.run i)))))))⟩, q6 (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run i))))))⟩) (fun i j => j = q182 i ∨ q26 (q82.run (q110.run (q173.run (q181.run i)))) (q182 i) j) q185 q330 :);
            have q332 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q329) _ q331 :); have q333 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 I (ival i)) _
            (@Transfer.Prog.models_push _ _ _ I _ _ _ _ q184 q186) :); have q334 := (@Transfer.Prog.models_push q181.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => Finset ρ.1.2) q8 (Transfer.Prog.push
            ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q229) ({ival i}) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run (q25.run (q82.run (q110.run (q173.run
            (q181.run i)))))))⟩, {i_1 ∈ q6 (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run i)))))) | ∃ (h : i_1 ∈ q6 (q12.run (q25.run (q82.run (q110.run (q173.run (q181.run i))))))), q26 (q82.run (q110.run (q173.run
                                    (q181.run i)))) (q182 i) ⟨i_1, h⟩}⟩) (fun i => {(q182 i).val}) q230 q333 :); have q335 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instUnionEl._proof_1 I q229 ({ival i})) _ q334 :);
            have q336 := (Transfer.tr_eq _ _ (portion t q319) _ _ _ q332 q335 :); have q337 := (Transfer.tr_and _ _ _ _ q268 (Transfer.tr_and _ _ _ _ q300 q336) :); have q338 := (Transfer.tr_and _ _ _ _ (Transfer.tr_not _ _ q232) q337 :);
            have q341 := (fun (q339 : ShelfModel.Sample) => q0 _ _ _ (q83 (q110.run (q173.run (q181.run q339)))) (q111 (q173.run (q181.run q339))) (q174 (q181.run q339)) (q182 q339) :); have q342 := (Transfer.finish _ _
            (Transfer.tr_and _ _ _ _ q188 q338) q341 :); (Transfer.doneBase q181.stage _ q342 :) :); (Transfer.discharge _ _ q20 _ _ q180 q343 :) :); (Transfer.dischargeProof _ _ _ tr _ q172 q344 :) :);
            (Transfer.dischargeProof _ _ _ ir _ q109 q345 :) :); (Transfer.dischargeProof _ _ _ lo _ q81 q346 :) :); (Transfer.discharge _ _ q28 _ _ q24 q347 :) :); (Transfer.discharge _ _ (Arr I (fixed ℕ)) _ _ q11 q348 :) :);
            (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q350 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q352 :)
          exact Transfer.doneClose _ _ q354); rename_i qc0; clear I sweep t ht lvl μ step law J qc0 p ir tr tot lo emp full f this i r; intro I t lvl p lo ir tr i)
      refine ⟨i.2, by simpa [i.2] using ir i, ?_, ?_, ?_⟩
      · intro j m h; exact Finset.mem_filter.mpr ⟨m,m,lo ⟨j,m⟩ i h⟩
      · intro j m
        obtain ⟨_,k,n⟩ := Finset.mem_filter.mp m
        exact le_of_not_gt fun h => ir i (tr i ⟨j,k⟩ i (lo _ _ h) n)
      · ext j
        by_cases m : j = i.val
        · simp [m,i.2]
        · simp [Subtype.ext_iff,m]
    obtain ⟨mi,n,b,a,e⟩ := E
    simpa only [f,e] using step r (portion_le ..) (ival i) mi n b a
  have aux (v : IPred J → G.R) (lv : Legal v)
      (h : ∀ i : J, (v (plus i (p i)) - v (p i) : G.R) ≤ₐ[o.q.v] 0) :
      (v fullP - v emptyP : G.R) ≤ₐ[o.q.v] 0 := by
    rw [← sum_chain (lp := by exact fun I => legal_ieval_const p I) (lf := by exact fun I => lv I) p ir tr tot v]
    exact Scale.sum_nonpos_thru o.le _ (by exact fun I => plot_fun fun J_1 r x a => Plot.app (Plot.app (Scale.legal_sub J_1) (Plot.app (lv J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × ρ.2) × (ρ.1.2 → Prop))
                                             (fun ρ => ρ.1.1.2 → Prop) (fun ρ j => j = ρ.1.2 ∨ ρ.2 j) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type u_1) × ρ.2) (fun ρ => ρ.1.2 → Prop) (Transfer.Prog.plot_push
                                             ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty J) J_1) ‹Plot x›) (Plot.app
                                             (legal_ieval_const p J_1) ‹Plot x›))))) (Plot.app (lv J_1) (Plot.app (legal_ieval_const p J_1) ‹Plot x›))) h
  have a := aux (fun j => f j / o.unit) (by exact fun I => plot_fun fun J_1 r x a => Plot.app (Scale.legal_div_const o.unit J_1) (Plot.app (this J_1) ‹Plot x›)) (
                                                    fun i => by rw [← sub_div]; (set_option backward.isDefEq.respectTransparency false in
                                                                                 let q2 := f (plus i (ieval p i)) - f (ieval p i)
                                                                                 let q3 := Scale.R.val (q2 / o.unit)
                                                                                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                 let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                 let q6 := Scale.R.val o.unit
                                                                                 let q7 := Scale.R.val (f (plus i (ieval p i))) - Scale.R.val (f (ieval p i))
                                                                                 have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v o.q) q6 q7) (@Iff.refl _) (bills i)
                                                                                 let q11 := q3 - 0
                                                                                 let q12 := max q11 0
                                                                                 let q13 := Tropic.Step.zero q5
                                                                                 let q14 := Tropic.Op.sub q5 q12 q13
                                                                                 let q15 := Tropic.Step.one q5
                                                                                 let q16 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q6) (Tropic.fork q5 2 (fun h =>
                                                                                                                    q15) (Tropic.fork q5 3 (fun h => Tropic.Op.inv q5 q6) fun h => Scale.R.val q2 / q6))) (Tropic.fork q5 6 (Tropic.fork q5 5
                                                                                   (fun h => q12) fun h => q14) (Tropic.fork q5 7 (fun h => q11) (Tropic.fork q5 8 (fun h => q13) fun h => Tropic.Op.sub q5 q12 q11))) }
                                                                                 have q17 := Tropic.spot_intro q5 q16 9 (Tropic.Op.sub q5 q12 q11) 15 rfl rfl
                                                                                 have q18 := Tropic.Lin.radd _ _ _ _ q17 _ _ (Tropic.spot_intro q5 q16 7 q11 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 5 q12 15 rfl rfl)
                                                                                   (Tropic.Op.subRow q5 q12 q11)
                                                                                 have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q16 6 q14 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 8 q13 15 rfl rfl) _ _
                                                                                   (Tropic.spot_intro q5 q16 5 q12 15 rfl rfl) (Tropic.Op.subRow q5 q12 q13)
                                                                                 have q20 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzNeg _ _ _ q19)
                                                                                 have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q11 _ (@Tropic.spot_intro q5 _ 7 q11 15 rfl rfl) q13 _
                                                                                   (@Tropic.spot_intro q5 _ 8 q13 15 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q13))) _ q20
                                                                                 have q22 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q13)
                                                                                 have q23 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q5 q16 8 q13 15 rfl rfl) q22
                                                                                 have q24 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 8)) q23 2
                                                                                 have q25 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q21) _ q24
                                                                                 let q28 := Tropic.Step.two q5
                                                                                 have q32 := Tropic.Step.inv_good q5 q6 (Tropic.Op.inv q5 q6) rfl true true
                                                                                 have q33 := Tropic.Step.inv_good q5 q6 (Tropic.Op.inv q5 q6) rfl false false
                                                                                 have q36 := fun (q31 : Tropic.Good q5 false false q6) => have q34 := (Iff.mp q32 (Tropic.Step.of_zero _ _ true (Iff.mpr q33 q31)) :);
                                                                                   (@Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q13 q6) (Iff.mp (@RTrop.lt G 0 o.unit)
                                                                                      (@Obs.pos G o)) q34 :)
                                                                                 have q37 := Tropic.Step.cmp_link q5 (Scale.v G) q6 q15 (@Scale.R.mod G o.unit) q36
                                                                                 have q39 := Tropic.Lin.ofGood _ _ false q12 false _ _ (Tropic.spot_intro q5 q16 8 q13 15 rfl rfl) rfl
                                                                                 have q43 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6))
                                                                                   (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8))
                                                                                   (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 1))) 15 rfl rfl
                                                                                 have q60 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q16 2 q15 15 rfl rfl)
                                                                                 have q61 := Tropic.spot_intro q5 q16 3 (Tropic.Op.inv q5 q6) 15 rfl rfl
                                                                                 have q62 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) _ _ q61 rfl q36
                                                                                 have q63 := Tropic.Mag.ofUnit _ _ (Scale.v o.q) _ (Tropic.Mag.negUnit _ _ _ q62)
                                                                                 have q65 := Tropic.Mag.ofUnit _ _ (Scale.v o.q) _ q60
                                                                                 have q69 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
                                                                                   (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3)))
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap
                                                                                   (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))))) 15 rfl rfl
                                                                                 have q71 := fun (q1 : ¬AlmostLE (Scale.v o.q) q3 0) => have q30 := (fun (q29 : ¬Tropic.Cmp q5 (Scale.v o.q) q15 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :);
                                                                                   have q38 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q30) q37 :); have q45 := (fun (q27 : ¬Tropic.Cmp q5 q28 q12 q14) =>
                                                                                   have q40 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q16 6 q14 15 rfl rfl) q27 :); have q41 := (Tropic.Lin.plus _ _ _ _
                                                                                   (Tropic.Pack.spot (Nat.pow 15 8)) q39 (Tropic.Pack.spot (Nat.pow 15 6)) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q16 _ q12 _
                                                                                   (Tropic.Lin.rzNeg _ _ _ q19)) _ q41 :); (Tropic.Lin.finish q5 q16 false q12 false (Tropic.Pack.spot (Nat.pow 15 5))
                                                                                   (Tropic.spot_intro q5 q16 5 q12 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6))
                                                                                   (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8))
                                                                                   (Tropic.Pack.spot (Nat.pow 15 6)))) q42 0 q43 q38 :) :); have q47 := (fun (q26 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q12 q11)) =>
                                                                                   Tropic.Step.cmp_link _ _ _ _ (byContradiction q45) q38 (Tropic.Op.maxComp q5 q11 q13 q26) :); have q48 := (Tropic.Step.of_zero _ _ true
                                                                                   (byContradiction q47) :); have q53 := (fun (q50 : Tropic.Good q5 true true q14) => have q51 := (Tropic.Step.sign_zero _ q14
                                                                                   (Tropic.Op.maxY q5 q11 q13) q50 :); (Tropic.Step.cmp_link _ _ _ _ (byContradiction q45) q38 q51 :) :); have q55 := (fun (q10 : ¬Tropic.Promo q5 true q14
                                                                                   (Scale.R.val q2 / q6)) => have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (@Tropic.Lin.ofNotPromo q5 q16 q14 _ _ _
                                                                                   (@Tropic.spot_intro q5 q16 4 _ 15 rfl rfl) q10) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q17 q48) :);
                                                                                   (Tropic.Lin.finish q5 q16 true q14 true (Tropic.Pack.spot (Nat.pow 15 6)) (@Tropic.spot_intro q5 _ 6 q14 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 8)))
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9))
                                                                                   (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))) (Tropic.Pack.times
                                                                                   (Tropic.Pack.spot (Nat.pow 15 8)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 15 9))))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q49) 0 (@Tropic.checked q5 q16 _ 15 rfl rfl) q53 :) :); have q56 := (Tropic.Step.promo_cmp _ _ _ _
                                                                                   (byContradiction q55) :); have q57 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q45) q38 :); have q59 := (fun (q9 : Tropic.Good q5 false false q7) =>
                                                                                   Tropic.Step.cmp_link _ q28 _ _ q56 q57 (@Tropic.Step.prod_left q5 q7 _ _ (@Tropic.Op.divRow q5 q7 q6) q9) :); have q64 := (Tropic.Mag.plus _ _ _ _ q63 _
                                                                                   (@Tropic.Mag.ofUnit q5 q16 _ _ (@Tropic.Mag.ofMul q5 q16 q7 _ (@Tropic.spot_intro q5 q16 0 q7 15 rfl rfl) _ _ q61 _ _
                                                                                   (@Tropic.spot_intro q5 q16 4 _ 15 rfl rfl) (@Tropic.Op.divRow q5 q7 q6) (@Tropic.Step.cmp_link q5 q28 q14 _ q56 q57))) :);
                                                                                   have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q15 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 5 q12 15 rfl rfl)
                                                                                   (byContradiction q30) q37 (Tropic.Mag.rootMark q5 (Scale.v o.q)) :); have q67 := (Tropic.Mag.plus _ _ _ _ q66 _ (@Tropic.Mag.plus q5 q16 _ _
                                                                                   (@Tropic.Mag.weak q5 q16 _ q28 q12 _ (Tropic.spot_intro q5 q16 5 q12 15 rfl rfl) q14 _ (Tropic.spot_intro q5 q16 6 q14 15 rfl rfl) (byContradiction q45) q38
                                                                                   (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q16 _ q28 q14 _ (Tropic.spot_intro q5 q16 6 q14 15 rfl rfl) _ _
                                                                                   (@Tropic.spot_intro q5 q16 4 _ 15 rfl rfl) q56 q57 (@Tropic.Mag.twoMark q5 _))) :); have q68 := (Tropic.Mag.plus _ _ _ _
                                                                                   (Tropic.Mag.plus _ _ _ _ q65 _ q64) _ q67 :); have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q7 15 rfl rfl) _ _
                                                                                   (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) q8 q59 _ q68 q69 :); (Tropic.Mag.finish _ _ q70 :)
                                                                                 exact byContradiction q71))
  have b := aux (fun j => - (f j / o.unit)) (by exact fun I => plot_fun fun J_1 r x a => Plot.app (Scale.legal_neg J_1) (Plot.app (Scale.legal_div_const o.unit J_1) (Plot.app (this J_1) ‹Plot x›)))
    (fun i => by rw [← neg_sub', ← sub_div]; (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := f (plus i (ieval p i)) - f (ieval p i)
                                              let q3 := Scale.R.val (-(q2 / o.unit))
                                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                              let q6 := Scale.R.val o.unit
                                              let q7 := Scale.R.val (f (plus i (ieval p i))) - Scale.R.val (f (ieval p i))
                                              have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v o.q) q6 q7) (@Iff.refl _) (bills i)
                                              let q11 := q3 - 0
                                              let q12 := max q11 0
                                              let q13 := Tropic.Step.zero q5
                                              let q14 := Tropic.Op.sub q5 q12 q13
                                              let q15 := Tropic.Step.one q5
                                              let q16 : (Tropic.Basis q5) := { base := 17, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q6) (Tropic.fork q5 2 (fun h => q15) (Tropic.fork q5 3 (fun h =>
                                                                                 Tropic.Op.inv q5 q6) fun h => Scale.R.val q2 / q6))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q12) (Tropic.fork q5 6 (fun h => q14) fun h => -Scale.R.val
                                                (q2 / o.unit))) (Tropic.fork q5 8 (fun h => q13) (Tropic.fork q5 9 (fun h => q11) fun h => Tropic.Op.sub q5 q12 q11))) }
                                              have q17 := Tropic.spot_intro q5 q16 7 (-Scale.R.val (q2 / o.unit)) 17 rfl rfl
                                              have q18 := Tropic.spot_intro q5 q16 4 (Scale.R.val q2 / q6) 17 rfl rfl
                                              have q19 := Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ (Tropic.spot_intro q5 q16 8 q13 17 rfl rfl) (Tropic.Op.negRow q5 (Scale.R.val q2 / q6))
                                              have q20 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q16 q11 _ (@Tropic.spot_intro q5 q16 9 q11 17 rfl rfl) q13 _ (Tropic.spot_intro q5 q16 8 q13 17 rfl rfl) _ _ q17
                                                (@Tropic.Op.subRow q5 _ q13))
                                              have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q20
                                              have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 10 _ 17 rfl rfl) q11 _ (@Tropic.spot_intro q5 q16 9 q11 17 rfl rfl) q12 _
                                                (@Tropic.spot_intro q5 q16 5 q12 17 rfl rfl) (@Tropic.Op.subRow q5 q12 q11)) _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q14 _ (@Tropic.spot_intro q5 q16 6 q14 17 rfl rfl) q13 _
                                                (Tropic.spot_intro q5 q16 8 q13 17 rfl rfl) q12 _ (@Tropic.spot_intro q5 q16 5 q12 17 rfl rfl) (@Tropic.Op.subRow q5 q12 q13)))
                                              have q23 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22)
                                              have q24 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q13)
                                              have q25 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q5 q16 8 q13 17 rfl rfl) q24
                                              have q26 := Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.spot (Nat.pow 17 8)) q25
                                              let q29 := Tropic.Step.two q5
                                              have q30 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q14 _ (@Tropic.spot_intro q5 q16 6 q14 17 rfl rfl) q13 _
                                                (Tropic.spot_intro q5 q16 8 q13 17 rfl rfl) q12 _ (Tropic.spot_intro q5 q16 5 q12 17 rfl rfl) (@Tropic.Op.subRow q5 q12 q13)))
                                              have q31 := Tropic.Lin.ofGood _ _ false q12 false _ _ (Tropic.spot_intro q5 q16 8 q13 17 rfl rfl) rfl
                                              have q37 := Tropic.Step.inv_good q5 q6 (Tropic.Op.inv q5 q6) rfl true true
                                              have q38 := Tropic.Step.inv_good q5 q6 (Tropic.Op.inv q5 q6) rfl false false
                                              have q41 := fun (q36 : Tropic.Good q5 false false q6) => have q39 := (Iff.mp q37 (Tropic.Step.of_zero _ _ true (Iff.mpr q38 q36)) :);
                                                (@Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q13 q6) (Iff.mp (@RTrop.lt G 0 o.unit) (@Obs.pos G o)) q39 :)
                                              have q42 := Tropic.Step.cmp_link q5 (Scale.v G) q6 q15 (@Scale.R.mod G o.unit) q41
                                              have q61 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q16 2 q15 17 rfl rfl)
                                              have q62 := Tropic.spot_intro q5 q16 3 (Tropic.Op.inv q5 q6) 17 rfl rfl
                                              have q63 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 17 rfl rfl) _ _ q62 rfl q41
                                              have q64 := Tropic.Mag.ofUnit _ _ (Scale.v o.q) _ (Tropic.Mag.negUnit _ _ _ q63)
                                              have q66 := Tropic.Mag.ofUnit _ _ (Scale.v o.q) _ q61
                                              have q70 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))))) 17 rfl rfl
                                              have q72 := fun (q1 : ¬AlmostLE (Scale.v o.q) q3 0) => have q35 := (fun (q34 : ¬Tropic.Cmp q5 (Scale.v o.q) q15 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q34) :);
                                                have q43 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q35) q42 :); have q45 := (fun (q28 : ¬Tropic.Cmp q5 q29 q12 q14) => have q32 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                (Tropic.spot_intro q5 q16 6 q14 17 rfl rfl) q28 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 8)) q31 (Tropic.Pack.spot (Nat.pow 17 6)) q32 :);
                                                (Tropic.Lin.finish q5 q16 false q12 false (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q5 q16 5 q12 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8))
                                                (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q33) 0 (@Tropic.checked q5 q16 _ 17 rfl rfl) q43 :) :); have q47 := (fun (q27 : ¬Tropic.Good q5 false false
                                                (Tropic.Op.sub q5 q12 q11)) => Tropic.Step.cmp_link _ _ _ _ (byContradiction q45) q43 (Tropic.Op.maxComp q5 q11 q13 q27) :); have q48 := (Tropic.Step.of_zero _ _ true (byContradiction q47) :);
                                                have q49 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q5 q16 10 _ 17 rfl rfl) q48 :); have q54 := (fun (q51 : Tropic.Good q5 true true q14) =>
                                                have q52 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxY q5 q11 q13) q51 :); (Tropic.Step.cmp_link _ _ _ _ (byContradiction q45) q43 q52 :) :); have q56 := (fun
                                                (q10 : ¬Tropic.Promo q5 false q14 (Scale.R.val q2 / q6)) => have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 4)) (@Tropic.Lin.ofNotPromo q5 q16 q14 _ _ _ q18 q10)
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))) q49 :); (Tropic.Lin.finish q5 q16 true q14 true (Tropic.Pack.spot (Nat.pow 17 6)) (@Tropic.spot_intro q5 _ 6 q14 17 rfl rfl)
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot
                                                (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.spot
                                                (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot
                                                (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot
                                                (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))))) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 17 10))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q50) 0 (@Tropic.checked q5 q16 _ 17 rfl rfl) q54 :) :); have q57 := (Tropic.Step.promo_cmp _ _ _ _
                                                (byContradiction q56) :); have q58 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q45) q43 :); have q60 := (fun (q9 : Tropic.Good q5 false false q7) =>
                                                Tropic.Step.cmp_link _ q29 _ _ q57 q58 (@Tropic.Step.prod_left q5 q7 _ _ (@Tropic.Op.divRow q5 q7 q6) q9) :); have q65 := (Tropic.Mag.plus _ _ _ _ q64 _ (@Tropic.Mag.ofUnit q5 q16 _ _
                                                (@Tropic.Mag.ofMul q5 q16 q7 _ (@Tropic.spot_intro q5 q16 0 q7 17 rfl rfl) _ _ q62 _ _ q18 (@Tropic.Op.divRow q5 q7 q6) (@Tropic.Step.cmp_link q5 q29 q14 _ q57 q58))) :);
                                                have q67 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q15 17 rfl rfl) _ _ (Tropic.spot_intro q5 q16 5 q12 17 rfl rfl) (byContradiction q35) q42 (Tropic.Mag.rootMark q5
                                                (Scale.v o.q)) :); have q68 := (Tropic.Mag.plus _ _ _ _ q67 _ (@Tropic.Mag.plus q5 q16 _ _ (@Tropic.Mag.weak q5 q16 _ q29 q12 _ (Tropic.spot_intro q5 q16 5 q12 17 rfl rfl) q14 _
                                                (Tropic.spot_intro q5 q16 6 q14 17 rfl rfl) (byContradiction q45) q43 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q16 _ q29 q14 _
                                                (Tropic.spot_intro q5 q16 6 q14 17 rfl rfl) _ _ q18 q57 q58 (@Tropic.Mag.twoMark q5 _))) :); have q69 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q66 _ q65) _ q68 :);
                                                have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q7 17 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q6 17 rfl rfl) q8 q60 _ q69 q70 :); (Tropic.Mag.finish _ _ q71 :)
                                              exact byContradiction q72))
  rw [← sub_div] at a
  rw [← neg_sub', ← sub_div] at b
  simp only [f,full,emp] at a b
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @le_rfl (Obj.El (HFinset I)) instSemilatticeSupElHFinset.toPreorder t
   have q3 := @bot_le (Obj.El (HFinset I)) instSemilatticeSupElHFinset.toLE instOrderBotElHFinset t
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   have q7 := @Eq.ndrec _ (portion t fullP) (fun r => r ≤ t) (@portion_le I t fullP) t full
   have q8 := @Eq.ndrec _ (portion t emptyP) (fun r => r ≤ t) (@portion_le I t emptyP) ⊥ emp
   let q9 := μ t q7 - μ ⊥ q8
   let q10 := q9 / o.unit
   let q11 := Scale.R.val q10 - 0
   let q12 := max q11 0
   let q13 := Tropic.Op.sub q6 q12 q11
   let q14 := Scale.R.val o.unit
   let q15 := Scale.R.val (μ t q2) - Scale.R.val (μ ⊥ q3)
   let q16 := Tropic.Op.inv q6 q14
   let q17 := Scale.R.val q9 / q14
   let q18 := Tropic.Step.zero q6
   let q19 : (Tropic.Basis q6) := { base := 25, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => max (Scale.R.val (-q10) - 0) 0) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q14)) (Tropic.fork q6 4
                                      (Tropic.fork q6 3 (fun h => q15) fun h => q16) (Tropic.fork q6 5 (fun h => q17) fun h => q13))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q11) (Tropic.fork q6 8 (fun h => q18) fun h => q12))
     (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Op.sub q6 q12 q18) fun h => -Scale.R.val q10) (Tropic.fork q6 12 (fun h => Scale.R.val (-q10) - 0) fun h => Tropic.Op.sub q6 (max (Scale.R.val (-q10) - 0) 0) (Scale.R.val
     (-q10) - 0)))) }
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q19 6 q13 25 rfl rfl) _ _ (Tropic.spot_intro q6 q19 7 q11 25 rfl rfl) _ _ (Tropic.spot_intro q6 q19 9 q12 25 rfl rfl) (Tropic.Op.subRow q6 q12 q11)
   have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q19 10 _ 25 rfl rfl) _ _ (Tropic.spot_intro q6 q19 8 q18 25 rfl rfl) _ _ (Tropic.spot_intro q6 q19 9 q12 25 rfl rfl) (Tropic.Op.subRow q6 q12 q18)
   have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ q21
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 _ q11 _ (@Tropic.spot_intro q6 _ 7 q11 25 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 8 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 5 _ 25 rfl rfl) (@Tropic.Op.subRow q6 _ _)) _ q22
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 12 _ 25 rfl rfl) q18 _ (Tropic.spot_intro q6 q19 8 q18 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 11 _ 25 rfl rfl)
     (@Tropic.Op.subRow q6 _ q18)) _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 13 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 12 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 0 _ 25 rfl rfl)
     (@Tropic.Op.subRow q6 _ _)))
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 11 _ 25 rfl rfl) q17 _ (@Tropic.spot_intro q6 q19 5 q17 25 rfl rfl) q18 _ (Tropic.spot_intro q6 q19 8 q18 25 rfl rfl)
     (@Tropic.Op.negRow q6 q17)) _ q24
   have q26 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25)
   have q27 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q18)
   have q28 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q6 q19 8 q18 25 rfl rfl) q27
   have q29 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) q28 2
   let q31 := Tropic.Step.two q6
   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 q11 _ (Tropic.spot_intro q6 q19 7 q11 25 rfl rfl) q18 _ (Tropic.spot_intro q6 q19 8 q18 25 rfl rfl) q17 _
     (Tropic.spot_intro q6 q19 5 q17 25 rfl rfl) (@Tropic.Op.subRow q6 q17 q18))) _ q20
   have q33 := Tropic.Lin.ofGood _ _ false q17 false _ _ (Tropic.spot_intro q6 q19 8 q18 25 rfl rfl) rfl
   have q34 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q17 _ q32) (Tropic.Pack.spot (Nat.pow 25 8)) q33
   have q36 := Tropic.spot_intro q6 q19 1 (Tropic.Step.one q6) 25 rfl rfl
   have q43 := fun (q39 : Tropic.Good q6 false false q14) => have q40 := (Iff.mpr (Tropic.Step.inv_good q6 q14 q16 rfl false false) q39 :); have q41 := (Iff.mp (Tropic.Step.inv_good q6 q14 q16 rfl true true)
     (Tropic.Step.of_zero _ _ true q40) :); (@Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q14) (¬Tropic.Good q6 true true q14) (Tropic.Op.ltNot q6 q18 q14) (Iff.mp (@RTrop.lt G 0 o.unit) (@Obs.pos G o)) q41 :)
   have q47 := fun (q45 : Tropic.Good q6 false false q16) => @Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q14) (¬Tropic.Good q6 true true q14) (Tropic.Op.ltNot q6 q18 q14) (Iff.mp (@RTrop.lt G 0 o.unit) (@Obs.pos G o))
     (@Iff.mp _ _ (Tropic.Step.inv_good q6 q14 q16 rfl true true) (@Tropic.Step.of_zero q6 q16 _ q45))
   have q49 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q36)
   have q51 := Tropic.Mag.ofUnit _ _ (Scale.v o.q) _ q49
   have q52 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q19 2 q14 25 rfl rfl) _ _ (Tropic.spot_intro q6 q19 4 q16 25 rfl rfl) rfl q43
   have q55 := Tropic.Mag.ofUnit _ _ (Scale.v o.q) _ q52
   have q68 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q6 q19 13 _ 25 rfl rfl) (@Tropic.Op.maxX q6 _ q18)
   have q81 := Tropic.spot_intro q6 q19 0 (max (Scale.R.val (-q10) - 0) 0) 25 rfl rfl
   have q82 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v o.q) (Tropic.Step.one q6) (max (Scale.R.val (-q10) - 0) 0)) (@Iff.refl _) b
   have q83 := Tropic.checked q6 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 4)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))))))) 25 rfl rfl
   have q85 := fun (q1 : ¬Obs.Vanish o (μ t q2 - μ ⊥ q3)) => have q38 := (fun (q37 : ¬Tropic.Cmp q6 (Scale.v o.q) q14 q15) => q1 (@Iff.mpr _ _ (@Iff.refl _) q37) :); have q44 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q38) q43 :);
     have q48 := (Tropic.Step.prod_nz _ q15 _ q17 (Tropic.Op.divRow q6 q15 q14) q44 q47 :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 2 q14 25 rfl rfl) _ _ (Tropic.spot_intro q6 q19 3 q15 25 rfl rfl)
     (byContradiction q38) q43 (Tropic.Mag.rootMark q6 (Scale.v o.q)) :); have q58 := (fun (q35 : Tropic.Cmp q6 q31 q17 q12) => have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 5 q17 25 rfl rfl) _ _
     (Tropic.spot_intro q6 q19 9 q12 25 rfl rfl) q35 q48 (Tropic.Mag.twoMark q6 (Scale.v o.q)) :); have q54 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q19 _ _ (@Tropic.Mag.negUnit q6 q19 _ (@Tropic.Mag.ofMul q6 q19 q15 _
     (Tropic.spot_intro q6 q19 3 q15 25 rfl rfl) q16 _ (Tropic.spot_intro q6 q19 4 q16 25 rfl rfl) q17 _ (Tropic.spot_intro q6 q19 5 q17 25 rfl rfl) (Tropic.Op.divRow q6 q15 q14) q48))) _ q53 :); have q56 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q51 _ q50) _ (Tropic.Mag.plus _ _ _ _ q55 _ q54) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 9 q12 25 rfl rfl) _ _ q36 (@Iff.mp _ _ (@Iff.refl _) a)
     (Tropic.Step.cmp_link _ _ _ _ q35 q48) _ q56 (@Tropic.checked q6 q19 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q57 :) :); have q59 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q19 9 q12 25 rfl rfl) q58 :);
     have q63 := (fun (q30 : ¬Tropic.Cmp q6 q31 q17 q13) => have q60 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q19 6 q13 25 rfl rfl) q30 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 9)) q59
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) q60 :); (Tropic.Lin.finish q6 q19 false q17 false (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.spot_intro q6 q19 5 q17 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 6))))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q61) 0 (@Tropic.checked q6 q19 _ 25 rfl rfl) q48 :) :); have q64 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q63) q48 :); have q65 := (Tropic.Step.of_zero _
     (Tropic.Op.sub q6 q12 q18) true (Tropic.Op.maxComp q6 q11 q18 q64) :); have q66 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q6 q19 10 _ 25 rfl rfl) q65 :); have q75 := (fun (q72 : Tropic.Good q6 true true q13) =>
     have q73 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxX q6 q11 q18) q72 :); (Tropic.Step.cmp_link _ _ _ _ (byContradiction q63) q48 q73 :) :); have q77 := (fun (q4 : ¬Tropic.Promo q6 true q13 (max (Scale.R.val (-q10) - 0) 0)) =>
     have q67 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q19 0 _ 25 rfl rfl) q4 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q67 (Tropic.Pack.spot (Nat.pow 25 13)) q68 :);
     have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) q66 _ q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q26 _ q29) _ q70 :); (Tropic.Lin.finish q6 q19 true q13 true
     (Tropic.Pack.spot (Nat.pow 25 6)) (@Tropic.spot_intro q6 _ 6 q13 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7))
     (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.spot (Nat.pow 25 13))))) q71 0 (@Tropic.checked q6 q19 _ 25 rfl rfl) q75 :) :); have q78 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q77) :);
     have q79 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q19 _ _ (@Tropic.Mag.negUnit q6 q19 _ (@Tropic.Mag.ofMul q6 q19 q15 _ (Tropic.spot_intro q6 q19 3 q15 25 rfl rfl) q16 _ (Tropic.spot_intro q6 q19 4 q16 25 rfl rfl) q17 _
     (Tropic.spot_intro q6 q19 5 q17 25 rfl rfl) (Tropic.Op.divRow q6 q15 q14) q48))) _ (@Tropic.Mag.plus q6 q19 _ _ (@Tropic.Mag.weak q6 q19 _ q31 q17 _ (Tropic.spot_intro q6 q19 5 q17 25 rfl rfl) q13 _
     (Tropic.spot_intro q6 q19 6 q13 25 rfl rfl) (byContradiction q63) q48 (Tropic.Mag.twoMark q6 (Scale.v o.q))) _ (@Tropic.Mag.weak q6 q19 _ q31 q13 _ (Tropic.spot_intro q6 q19 6 q13 25 rfl rfl) _ _
     (@Tropic.spot_intro q6 q19 0 _ 25 rfl rfl) q78 q64 (Tropic.Mag.twoMark q6 (Scale.v o.q)))) :); have q80 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q19 _ _ q51 _ (@Tropic.Mag.plus q6 q19 _ _ q50 _ q55)) _ q79 :);
     have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ q81 _ _ q36 q82 (Tropic.Step.cmp_link _ q31 _ _ q78 q64) _ q80 q83 :); (Tropic.Mag.finish _ _ q84 :)
   exact byContradiction q85)

theorem sweepAny (o : Obs G) (t : HFinset I) (ht : o.q.Light t)
    (μ : (r : HFinset I) → r ≤ t → G.R)
    (step : ∀ r (l : r ≤ t) i (mi : i ∈ t) (_ : i ∉ r),
      o.Vanish (μ (r ⊔ {i}) (sup_le l (only_iff.mpr mi)) - μ r l))
    (law : Legal μ) : o.Vanish (μ t le_rfl - μ ⊥ bot_le) :=
  sweep o t ht (Transfer.Prog.read ((_ : PUnit.{1}) × Type _) (fun ρ => (delta% ρ.2) → ℕ) (fun ρ x => 0) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) (Arr I (fixed ℕ)) (by
                   (set_option backward.isDefEq.respectTransparency false in
                    have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q2
                      (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q4 (@Transfer.tr_std q1 Type ℕ) :);
                      have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q7 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Type _) (fun ρ => ρ.2 → ℕ) (fun ρ x => 0) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _)
                      (GermKit.U.standard (Type _)) Transfer.Prog.empty I) (Arr I (fixed ℕ)) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q6 :); (Transfer.doneBase q1 _ q7 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q8 :)
                    exact Transfer.doneClose _ _ q10))) μ (fun r l i m n _ _ => step r l i m n) law
