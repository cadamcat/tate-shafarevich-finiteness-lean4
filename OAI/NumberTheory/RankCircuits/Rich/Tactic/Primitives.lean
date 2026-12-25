-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Small

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

namespace RichMeta
universe u v w

open GermKit
open Transfer.Prog

variable {I : Obj}
variable {α : Type u} {β : Type v} {γ : Type w}

theorem internal_map (f : α → β) {x : I → Hy α} (h : IsInternal x) :
    IsInternal (fun i => Lift.map f (x i)) := by
  obtain ⟨x,rfl⟩ := h
  simp only [Lift.map_eq]
  (set_option backward.isDefEq.respectTransparency false in
   have q50 := fun (q1 : ShelfModel.Stage) => have q48 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (models_push _ (fun ρ => Type u_1) (U.standard (Type u_1)) _ I _ q2 (@models_empty q1) q3 :);
     have q5 := (models_push _ (fun ρ => Type u) (U.standard (Type u)) _ (fixed α) _ (fun i => α) q4 (@Transfer.tr_std q1 (Type u) α) :); have q46 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → q2 (q6.run i) → α)
     (q8 : Rep q6.stage x q7) => have q9 := (models_push _ (fun ρ => Type u_1) (U.standard (Type u_1)) _ I _ (fun i => q2 (q6.run i)) (@models_empty q6.stage) (Rep.reidx q3 q6) :); have q10 := (models_push _ (fun ρ => Type v) (U.standard
     (Type v)) _ (fixed β) _ (fun i => β) q9 (@Transfer.tr_std q6.stage (Type v) β) :); have q40 := (fun (q11 : Obj.El (Arr I (fixed β))) (q12 : Reidx q6.stage) (q13 : (i : ShelfModel.Sample) → q2 (q6.run (q12.run i)) → β)
     (q14 : Rep q12.stage q11 q13) => have q38 := (fun (q15 : Obj.El I) (q16 : Reidx q12.stage) (q17 : (i : ShelfModel.Sample) → q2 (q6.run (q12.run (q16.run i)))) (q18 : Rep q16.stage q15 q17) => have q26 := (fun
     (q19 : ShelfModel.Stage) => have q24 := (fun (q20 : ShelfModel.Sample → α) (q21 : Rep q19 (ieval x q15) q20) => have q22 := (models_push _ (fun ρ => α) (fixed α) _ (ieval x q15) _ q20 (@models_empty q19) q21 :); have q23 := (fits _
     (fun ρ => β) (fun ρ => f ρ.2) _ (fixed β) _ q22 (@Transfer.tr_std q19 (Type v) β) :); (Transfer.doneBase q19 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type u) α) q24 :) :); have q27 := (models_push _
     (fun ρ => Type u_1) (U.standard (Type u_1)) _ I _ (fun i => q2 (q6.run (q12.run (q16.run i)))) (@models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q12) q16) :); have q28 := (models_push _ (fun ρ => Type u) (U.standard
     (Type u)) _ (fixed α) _ (fun i => α) q27 (@Transfer.tr_std q16.stage (Type u) α) :); have q29 := (models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed α)) _ x _ (fun i => q7 (q12.run (q16.run i))) q28 (Rep.reidx
     (Rep.reidx q8 q12) q16) :); have q30 := (models_push _ (fun ρ => ρ.1.1.2) I _ q15 _ q17 q29 q18 :); have q31 := (rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed α) x q15) _ q30 :); have q32 := (models_push _ (fun ρ => α) (fixed α) _
     (ieval x q15) _ (fun i => q7 (q12.run (q16.run i)) (q17 i)) (@models_empty q16.stage) q31 :); have q33 := (rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ q32 :); have q34 := (models_push _ (fun ρ => Type v) (U.standard (Type v)) _
     (fixed β) _ (fun i => β) q27 (@Transfer.tr_std q16.stage (Type v) β) :); have q35 := (models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed β)) _ q11 _ (fun i => q13 (q16.run i)) q34 (Rep.reidx q14 q16) :); have q36 := (models_push _
     (fun ρ => ρ.1.1.2) I _ q15 _ q17 q35 q18 :); have q37 := (rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed β) q11 q15) _ q36 :); (Transfer.tr_eq _ _ _ (ieval q11 q15) _ _ q33 q37 :) :); (Transfer.tr_all _ _ (fun i => Transfer.Prog.read
     ((_ : PUnit.{1}) × α) (fun ρ => β) (fun ρ => f ρ.2) (push PUnit.{1} (fun ρ => α) (fixed α) empty (ieval x i)) (fixed β) (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first (fixed α) (ieval x i)) (Fits ((_ : PUnit.{1}) × α)
     (fun ρ => β) (fun ρ => f ρ.2) (push PUnit.{1} (fun ρ => α) (fixed α) empty (ieval x i)) (fixed β)) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Fits ((_ : PUnit.{1}) × α) (fun ρ => β) (fun ρ => f ρ.2)
     (push PUnit.{1} (fun ρ => α) (fixed α) empty (ieval x i)) (fixed β)) (fixed α) (ieval x i) α (Transfer.tr_std (Type u) α) fun y h => Transfer.doneBase j (Fits ((_ : PUnit.{1}) × α) (fun ρ => β) (fun ρ => f ρ.2)
     (push PUnit.{1} (fun ρ => α) (fixed α) empty (ieval x i)) (fixed β)) (fits ((_ : PUnit.{1}) × α) (fun ρ => β) (fun ρ => f ρ.2) (push PUnit.{1} (fun ρ => α) (fixed α) empty (ieval x i)) (fixed β) (fun i => ⟨PUnit.unit, y i⟩)
     (models_push PUnit.{1} (fun ρ => α) (fixed α) empty (ieval x i) (fun i => PUnit.unit) y models_empty h) (Transfer.tr_std (Type v) β))) = ieval q11 i) (fun i i_1 => f (q7 (q12.run i) i_1) = q13 i i_1) (Rep.reidx
     (Rep.reidx q3 q6) q12) q38 :) :); have q41 := (Transfer.tr_ex (Arr I (fixed β)) _ (fun g => ∀ (i : Obj.El I), Transfer.Prog.read ((_ : PUnit.{1}) × α) (fun ρ => β) (fun ρ => f ρ.2) (push PUnit.{1} (fun ρ => α) (fixed α) empty
     (ieval x i)) (fixed β) (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first (fixed α) (ieval x i)) (Fits ((_ : PUnit.{1}) × α) (fun ρ => β) (fun ρ => f ρ.2) (push PUnit.{1} (fun ρ => α) (fixed α) empty (ieval x i)) (fixed β))
     fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Fits ((_ : PUnit.{1}) × α) (fun ρ => β) (fun ρ => f ρ.2) (push PUnit.{1} (fun ρ => α) (fixed α) empty (ieval x i)) (fixed β)) (fixed α) (ieval x i) α (Transfer.tr_std (Type u) α)
     fun y h => Transfer.doneBase j (Fits ((_ : PUnit.{1}) × α) (fun ρ => β) (fun ρ => f ρ.2) (push PUnit.{1} (fun ρ => α) (fixed α) empty (ieval x i)) (fixed β)) (fits ((_ : PUnit.{1}) × α) (fun ρ => β) (fun ρ => f ρ.2)
     (push PUnit.{1} (fun ρ => α) (fixed α) empty (ieval x i)) (fixed β) (fun i => ⟨PUnit.unit, y i⟩) (models_push PUnit.{1} (fun ρ => α) (fixed α) empty (ieval x i) (fun i => PUnit.unit) y models_empty h) (Transfer.tr_std
     (Type v) β))) = ieval g i) (fun i g => ∀ (i_1 : q2 (q6.run i)), f (q7 i i_1) = g i_1) (rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10) q40 :); have q44 := (fun (q42 : ShelfModel.Sample) => @AutoInt.solve (q2 (q6.run q42)) β (fun i => f
     (q7 q42 i)) :); (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q41 q44) :) :); (Transfer.discharge _ _ (Arr I (fixed α)) _ _ (rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5) q46 :) :);
     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q48 :)
   exact AutoInt.of_spec (Transfer.doneClose _ _ q50))

theorem internal_map₂ (f : α → β → γ) {x : I → Hy α} {y : I → Hy β}
    (hx : IsInternal x) (hy : IsInternal y) :
    IsInternal (fun i => Lift.map₂ f (x i) (y i)) := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  simp only [Lift.map₂_eq]
  (set_option backward.isDefEq.respectTransparency false in
   have q68 := fun (q1 : ShelfModel.Stage) => have q66 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (models_push _ (fun ρ => Type u_1) (U.standard (Type u_1)) _ I _ q2 (@models_empty q1) q3 :);
     have q5 := (models_push _ (fun ρ => Type u) (U.standard (Type u)) _ (fixed α) _ (fun i => α) q4 (@Transfer.tr_std q1 (Type u) α) :); have q64 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → q2 (q6.run i) → α)
     (q8 : Rep q6.stage x q7) => have q9 := (models_push _ (fun ρ => Type u_1) (U.standard (Type u_1)) _ I _ (fun i => q2 (q6.run i)) (@models_empty q6.stage) (Rep.reidx q3 q6) :); have q10 := (models_push _ (fun ρ => Type v) (U.standard
     (Type v)) _ (fixed β) _ (fun i => β) q9 (@Transfer.tr_std q6.stage (Type v) β) :); have q62 := (fun (q11 : Reidx q6.stage) (q12 : (i : ShelfModel.Sample) → q2 (q6.run (q11.run i)) → β) (q13 : Rep q11.stage y q12) =>
     have q14 := (models_push _ (fun ρ => Type u_1) (U.standard (Type u_1)) _ I _ (fun i => q2 (q6.run (q11.run i))) (@models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q6) q11) :); have q15 := (models_push _ (fun ρ => Type w) (U.standard
     (Type w)) _ (fixed γ) _ (fun i => γ) q14 (@Transfer.tr_std q11.stage (Type w) γ) :); have q56 := (fun (q16 : Obj.El (Arr I (fixed γ))) (q17 : Reidx q11.stage) (q18 : (i : ShelfModel.Sample) → q2 (q6.run (q11.run (q17.run i))) → γ)
     (q19 : Rep q17.stage q16 q18) => have q54 := (fun (q20 : Obj.El I) (q21 : Reidx q17.stage) (q22 : (i : ShelfModel.Sample) → q2 (q6.run (q11.run (q17.run (q21.run i))))) (q23 : Rep q21.stage q20 q22) => have q36 := (fun
     (q24 : ShelfModel.Stage) => have q34 := (fun (q25 : ShelfModel.Sample → α) (q26 : Rep q24 (ieval x q20) q25) => have q29 := (models_push _ (fun ρ => α) (fixed α) _ (ieval x q20) _ q25 (@models_empty q24) q26 :); have q32 := (fun
     (q27 : ShelfModel.Sample → β) (q28 : Rep q24 (ieval y q20) q27) => have q30 := (models_push _ (fun ρ => β) (fixed β) _ (ieval y q20) _ q27 q29 q28 :); have q31 := (fits _ (fun ρ => γ) (fun ρ => f ρ.1.2 ρ.2) _ (fixed γ) _ q30
     (@Transfer.tr_std q24 (Type w) γ) :); (Transfer.doneBase q24 _ q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type v) β) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type u) α) q34 :) :);
     have q37 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q17) q21 :); have q38 := (models_push _ (fun ρ => Type u_1) (U.standard (Type u_1)) _ I _ (fun i => q2 (q6.run (q11.run (q17.run (q21.run i)))))
     (@models_empty q21.stage) q37 :); have q39 := (models_push _ (fun ρ => Type u) (U.standard (Type u)) _ (fixed α) _ (fun i => α) q38 (@Transfer.tr_std q21.stage (Type u) α) :); have q40 := (models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I
     (fixed α)) _ x _ (fun i => q7 (q11.run (q17.run (q21.run i)))) q39 (Rep.reidx (Rep.reidx (Rep.reidx q8 q11) q17) q21) :); have q41 := (models_push _ (fun ρ => ρ.1.1.2) I _ q20 _ q22 q40 q23 :); have q42 := (rep_read _ _ _ _ _
     (@ieval._proof_1 I (fixed α) x q20) _ q41 :); have q43 := (models_push _ (fun ρ => α) (fixed α) _ (ieval x q20) _ (fun i => q7 (q11.run (q17.run (q21.run i))) (q22 i)) (@models_empty q21.stage) q42 :); have q44 := (models_push _
     (fun ρ => Type v) (U.standard (Type v)) _ (fixed β) _ (fun i => β) q38 (@Transfer.tr_std q21.stage (Type v) β) :); have q45 := (models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed β)) _ y _ (fun i => q12 (q17.run (q21.run i))) q44
     (Rep.reidx (Rep.reidx q13 q17) q21) :); have q46 := (models_push _ (fun ρ => ρ.1.1.2) I _ q20 _ q22 q45 q23 :); have q47 := (rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed β) y q20) _ q46 :); have q48 := (models_push _ (fun ρ => β)
     (fixed β) _ (ieval y q20) _ (fun i => q12 (q17.run (q21.run i)) (q22 i)) q43 q47 :); have q49 := (rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q48 :); have q50 := (models_push _ (fun ρ => Type w) (U.standard (Type w)) _
     (fixed γ) _ (fun i => γ) q38 (@Transfer.tr_std q21.stage (Type w) γ) :); have q51 := (models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed γ)) _ q16 _ (fun i => q18 (q21.run i)) q50 (Rep.reidx q19 q21) :); have q52 := (models_push _
     (fun ρ => ρ.1.1.2) I _ q20 _ q22 q51 q23 :); have q53 := (rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed γ) q16 q20) _ q52 :); (Transfer.tr_eq _ _ _ (ieval q16 q20) _ _ q49 q53 :) :); (Transfer.tr_all _ _ (fun i => Transfer.Prog.read
     ((_ : (_ : PUnit.{1}) × α) × β) (fun ρ => γ) (fun ρ => f ρ.1.2 ρ.2) (push ((_ : PUnit.{1}) × α) (fun ρ => β) (fixed β) (push PUnit.{1} (fun ρ => α) (fixed α) empty (ieval x i)) (ieval y i)) (fixed γ) (Transfer.doneClose
     (Transfer.charge (Transfer.charge ShelfModel.Stage.first (fixed β) (ieval y i)) (fixed α) (ieval x i)) (Fits ((_ : (_ : PUnit.{1}) × α) × β) (fun ρ => γ) (fun ρ => f ρ.1.2 ρ.2) (push ((_ : PUnit.{1}) × α) (fun ρ => β) (fixed β)
     (push PUnit.{1} (fun ρ => α) (fixed α) empty (ieval x i)) (ieval y i)) (fixed γ)) fun j => Transfer.dischargeFixed (Transfer.charge ShelfModel.Stage.first (fixed β) (ieval y i)) (Fits ((_ : (_ : PUnit.{1}) × α) × β) (fun ρ => γ)
     (fun ρ => f ρ.1.2 ρ.2) (push ((_ : PUnit.{1}) × α) (fun ρ => β) (fixed β) (push PUnit.{1} (fun ρ => α) (fixed α) empty (ieval x i)) (ieval y i)) (fixed γ)) (fixed α) (ieval x i) α (Transfer.tr_std (Type u) α) fun y_1 h =>
     Transfer.dischargeFixed ShelfModel.Stage.first (Fits ((_ : (_ : PUnit.{1}) × α) × β) (fun ρ => γ) (fun ρ => f ρ.1.2 ρ.2) (push ((_ : PUnit.{1}) × α) (fun ρ => β) (fixed β) (push PUnit.{1} (fun ρ => α) (fixed α) empty (ieval x i))
     (ieval y i)) (fixed γ)) (fixed β) (ieval y i) β (Transfer.tr_std (Type v) β) fun y_2 h_1 => Transfer.doneBase j (Fits ((_ : (_ : PUnit.{1}) × α) × β) (fun ρ => γ) (fun ρ => f ρ.1.2 ρ.2) (push ((_ : PUnit.{1}) × α) (fun ρ => β)
     (fixed β) (push PUnit.{1} (fun ρ => α) (fixed α) empty (ieval x i)) (ieval y i)) (fixed γ)) (fits ((_ : (_ : PUnit.{1}) × α) × β) (fun ρ => γ) (fun ρ => f ρ.1.2 ρ.2) (push ((_ : PUnit.{1}) × α) (fun ρ => β) (fixed β)
     (push PUnit.{1} (fun ρ => α) (fixed α) empty (ieval x i)) (ieval y i)) (fixed γ) (fun i => ⟨⟨PUnit.unit, y_1 i⟩, y_2 i⟩) (models_push ((_ : PUnit.{1}) × α) (fun ρ => β) (fixed β) (push PUnit.{1} (fun ρ => α) (fixed α) empty
     (ieval x i)) (ieval y i) (fun i => ⟨PUnit.unit, y_1 i⟩) y_2 (models_push PUnit.{1} (fun ρ => α) (fixed α) empty (ieval x i) (fun i => PUnit.unit) y_1 models_empty h) h_1) (Transfer.tr_std (Type w) γ))) = ieval q16 i) (fun i i_1 => f
     (q7 (q11.run (q17.run i)) i_1) (q12 (q17.run i) i_1) = q18 i i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q17) q54 :) :); have q57 := (Transfer.tr_ex (Arr I (fixed γ)) _ (fun g => ∀ (i : Obj.El I), Transfer.Prog.read
     ((_ : (_ : PUnit.{1}) × α) × β) (fun ρ => γ) (fun ρ => f ρ.1.2 ρ.2) (push ((_ : PUnit.{1}) × α) (fun ρ => β) (fixed β) (push PUnit.{1} (fun ρ => α) (fixed α) empty (ieval x i)) (ieval y i)) (fixed γ) (Transfer.doneClose
     (Transfer.charge (Transfer.charge ShelfModel.Stage.first (fixed β) (ieval y i)) (fixed α) (ieval x i)) (Fits ((_ : (_ : PUnit.{1}) × α) × β) (fun ρ => γ) (fun ρ => f ρ.1.2 ρ.2) (push ((_ : PUnit.{1}) × α) (fun ρ => β) (fixed β)
     (push PUnit.{1} (fun ρ => α) (fixed α) empty (ieval x i)) (ieval y i)) (fixed γ)) fun j => Transfer.dischargeFixed (Transfer.charge ShelfModel.Stage.first (fixed β) (ieval y i)) (Fits ((_ : (_ : PUnit.{1}) × α) × β) (fun ρ => γ)
     (fun ρ => f ρ.1.2 ρ.2) (push ((_ : PUnit.{1}) × α) (fun ρ => β) (fixed β) (push PUnit.{1} (fun ρ => α) (fixed α) empty (ieval x i)) (ieval y i)) (fixed γ)) (fixed α) (ieval x i) α (Transfer.tr_std (Type u) α) fun y_1 h =>
     Transfer.dischargeFixed ShelfModel.Stage.first (Fits ((_ : (_ : PUnit.{1}) × α) × β) (fun ρ => γ) (fun ρ => f ρ.1.2 ρ.2) (push ((_ : PUnit.{1}) × α) (fun ρ => β) (fixed β) (push PUnit.{1} (fun ρ => α) (fixed α) empty (ieval x i))
     (ieval y i)) (fixed γ)) (fixed β) (ieval y i) β (Transfer.tr_std (Type v) β) fun y_2 h_1 => Transfer.doneBase j (Fits ((_ : (_ : PUnit.{1}) × α) × β) (fun ρ => γ) (fun ρ => f ρ.1.2 ρ.2) (push ((_ : PUnit.{1}) × α) (fun ρ => β)
     (fixed β) (push PUnit.{1} (fun ρ => α) (fixed α) empty (ieval x i)) (ieval y i)) (fixed γ)) (fits ((_ : (_ : PUnit.{1}) × α) × β) (fun ρ => γ) (fun ρ => f ρ.1.2 ρ.2) (push ((_ : PUnit.{1}) × α) (fun ρ => β) (fixed β)
     (push PUnit.{1} (fun ρ => α) (fixed α) empty (ieval x i)) (ieval y i)) (fixed γ) (fun i => ⟨⟨PUnit.unit, y_1 i⟩, y_2 i⟩) (models_push ((_ : PUnit.{1}) × α) (fun ρ => β) (fixed β) (push PUnit.{1} (fun ρ => α) (fixed α) empty
     (ieval x i)) (ieval y i) (fun i => ⟨PUnit.unit, y_1 i⟩) y_2 (models_push PUnit.{1} (fun ρ => α) (fixed α) empty (ieval x i) (fun i => PUnit.unit) y_1 models_empty h) h_1) (Transfer.tr_std (Type w) γ))) = ieval g i) (fun i g =>
     ∀ (i_1 : q2 (q6.run (q11.run i))), f (q7 (q11.run i) i_1) (q12 i i_1) = g i_1) (rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15) q56 :); have q60 := (fun (q58 : ShelfModel.Sample) => @AutoInt.solve (q2 (q6.run (q11.run q58))) γ (fun i =>
     f (q7 (q11.run q58) i) (q12 q58 i)) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q57 q60) :) :); (Transfer.discharge _ _ (Arr I (fixed β)) _ _ (rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10) q62 :) :);
     (Transfer.discharge _ _ (Arr I (fixed α)) _ _ (rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q66 :)
   exact AutoInt.of_spec (Transfer.doneClose _ _ q68))

theorem internal_push (Γ : Type u) (A : Γ → Type v)
    {D : I → Obj} {e : I → Env Γ} {x : ∀ i, D i}
    (he : IsInternal e) (hx : Boxed x) :
    IsInternal (fun i => push Γ A (D i) (e i) (x i)) := by
  rw [push_impl]
  simpa only [pushImpl, Lift.map₂, germEquiv_ibox] using internal_map₂ (pushDyn A) he hx

theorem internal_assumeProof (Γ : Type u) (P : Γ → Prop)
    {p : I → Prop} {e : I → Env Γ} {x : ∀ i, p i} (he : IsInternal e) :
    IsInternal (fun i => assumeProof Γ P (p i) (e i) (x i)) := by
  rw [assumeProof_impl]
  exact internal_map (assertDyn P) he

theorem internal_readType (Γ : Type u) (F : Γ → Type v)
    {e : I → Env Γ} (he : IsInternal e) :
    IsInternal (fun i => readType Γ F (e i)) := by
  rw [readType_impl]
  exact internal_map (fun γ => Option.elim γ PEmpty F) he

theorem predicate_truth {x : I → Hy Prop} (hx : IsInternal x) :
    IsPredicate (fun i => Truth (x i)) := by
  obtain ⟨x,rfl⟩ := hx
  exact ⟨x,fun _ => .rfl⟩

theorem predicate_readProp (Γ : Type u) (F : Γ → Prop)
    {e : I → Env Γ} (he : IsInternal e) :
    IsPredicate (fun i => readProp Γ F (e i)) := by
  rw [readProp_impl]
  simp only [readPropImpl,Lift.liftPred_eq]
  exact predicate_truth (internal_map _ he)

theorem boxed_read (Γ : Type u) (A : Γ → Type v) (f : ∀ g, A g)
    {e : I → Env Γ} {D : I → Obj} {h : ∀ i, Fits Γ A f (e i) (D i)}
    (he : IsInternal e) :
    Boxed (fun i => read Γ A f (e i) (D i) (h i)) := by
  let g (o : Option Γ) : GermKit.D := o.elim ⟨PUnit,PUnit.unit⟩ (fun x => ⟨_,f x⟩)
  unfold Boxed
  convert internal_map g he using 1
  ext i
  apply (germEquiv _).injective
  rw [germEquiv_ibox, read_impl]
  unfold Transfer.Prog.readImpl
  rw [payload_fromPayload,
    Lift.map, Equiv.apply_symm_apply]
  rfl
