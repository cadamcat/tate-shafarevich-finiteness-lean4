-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: bounded-history NSA model. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Sequences
public import OAI.NumberTheory.RankCircuits.NSA.LegalTactic

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

/-!
# Basic legality rules

Including all the primitives used for the internal language.
-/

open GermKit

theorem germEquiv_ibox {A : Obj.{u}} (x : A) :
    germEquiv _ (ibox x) = payload x := by
  obtain ⟨j,a,h⟩ := exists_rep_hy A
  obtain ⟨r,y,hy⟩ := h.exists_rep x
  clear h
  have ht : Rep r.stage A (fun i => a (r i)) := hy.type
  rw [hy]
  have : Rep r.stage (ibox x) (fun i => D.mk _ (y i)) := by (set_option backward.isDefEq.respectTransparency false in
                                                             have q1 := Transfer.Prog.models_push _ (fun ρ => Type u) (U.standard (Type u)) _ A _ (fun i => a (r.run i)) (@Transfer.Prog.models_empty r.stage) ht
                                                             have q2 := Transfer.Prog.models_push _ (fun ρ => ρ.2) A _ x _ y q1 hy
                                                             exact Transfer.Prog.rep_read _ _ _ _ _ (@ibox._proof_1 A x) _ q2)
  exact rep_hy.mp this

namespace Lift

variable {α : Type u} {β : Type v} {γ : Type w}

def map (f : α → β) (x : Hy α) : Hy β :=
  (germEquiv _).symm (G.map f (germEquiv _ x))

def map₂ (f : α → β → γ) (x : Hy α) (y : Hy β) : Hy γ :=
  (germEquiv _).symm (G.map₂ f (germEquiv _ x) (germEquiv _ y))


theorem map_eq (f : α → β) (x : Hy α) :
    map f x = (Transfer.Prog.read ((_ : PUnit.{1}) × α) (fun ρ => β) (fun ρ => f (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) (fixed β) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                     have q5 := (Transfer.Prog.fits _ (fun ρ => β) (fun ρ => f ρ.2) _ (fixed β) _ q4 (@Transfer.tr_std q1 (Type v) β) :); (Transfer.doneBase q1 _ q5 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q6 :)
                   exact Transfer.doneClose _ _ q8))) := by
  obtain ⟨j,a,h⟩ := exists_rep_hy x
  apply (germEquiv _).injective
  have r : Rep j (Transfer.Prog.read ((_ : PUnit.{1}) × α) (fun ρ => β) (fun ρ => f (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) (fixed β) (by
                     (set_option backward.isDefEq.respectTransparency false in
                      have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q2
                        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => β) (fun ρ => f ρ.2) _ (fixed β) _ q4 (@Transfer.tr_std q1 (Type v) β) :); (Transfer.doneBase q1 _ q5 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q6 :)
                      exact Transfer.doneClose _ _ q8))) (fun i => f (a i)) := by (set_option backward.isDefEq.respectTransparency false in
                                                                                   have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _
                                                                                     (fun ρ => α) (fixed α) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => β) (fun ρ => f ρ.2) _ (fixed β) _ q4
                                                                                     (@Transfer.tr_std q1 (Type v) β) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q6 :)
                                                                                   have q9 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ a (@Transfer.Prog.models_empty j) h
                                                                                   exact Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q8) _ q9)
  rw [rep_hy.mp r, map, Equiv.apply_symm_apply, rep_hy.mp h]
  rfl

theorem map₂_eq (f : α → β → γ) (x : Hy α) (y : Hy β) :
    map₂ f x y = (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × α) × β) (fun ρ => γ) (fun ρ => f (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × α) (fun ρ => β) (fixed β) (Transfer.Prog.push PUnit.{1} (fun ρ => α)
      (fixed α) Transfer.Prog.empty x) y) (fixed γ) (by
                     (set_option backward.isDefEq.respectTransparency false in
                      have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q2
                        (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → β) (q5 : Rep q1 y q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => β) (fixed β) _ y _ q4 q6 q5 :);
                        have q8 := (Transfer.Prog.fits _ (fun ρ => γ) (fun ρ => f ρ.1.2 ρ.2) _ (fixed γ) _ q7 (@Transfer.tr_std q1 (Type w) γ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                        (Type v) β) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q11 :)
                      exact Transfer.doneClose _ _ q13))) := by
  obtain ⟨j,a,b,h,h'⟩ := pair_rep_hy x y
  apply (germEquiv _).injective
  have r : Rep j (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × α) × β) (fun ρ => γ) (fun ρ => f (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × α) (fun ρ => β) (fixed β) (Transfer.Prog.push PUnit.{1} (fun ρ => α)
    (fixed α) Transfer.Prog.empty x) y) (fixed γ) (by
                     (set_option backward.isDefEq.respectTransparency false in
                      have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q2
                        (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → β) (q5 : Rep q1 y q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => β) (fixed β) _ y _ q4 q6 q5 :);
                        have q8 := (Transfer.Prog.fits _ (fun ρ => γ) (fun ρ => f ρ.1.2 ρ.2) _ (fixed γ) _ q7 (@Transfer.tr_std q1 (Type w) γ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                        (Type v) β) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q11 :)
                      exact Transfer.doneClose _ _ q13))) (fun i => f (a i) (b i)) := by (set_option backward.isDefEq.respectTransparency false in
                                                                                          have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _
                                                                                            (fun ρ => α) (fixed α) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → β) (q5 : Rep q1 y q4) =>
                                                                                            have q7 := (Transfer.Prog.models_push _ (fun ρ => β) (fixed β) _ y _ q4 q6 q5 :); have q8 := (Transfer.Prog.fits _ (fun ρ => γ) (fun ρ =>
                                                                                            f ρ.1.2 ρ.2) _ (fixed γ) _ q7 (@Transfer.tr_std q1 (Type w) γ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                            (@Transfer.tr_std q1 (Type v) β) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q11 :)
                                                                                          have q14 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ a (@Transfer.Prog.models_empty j) h
                                                                                          have q15 := Transfer.Prog.models_push _ (fun ρ => β) (fixed β) _ y _ b q14 h'
                                                                                          exact Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q15)
  rw [rep_hy.mp r, map₂, Equiv.apply_symm_apply, rep_hy.mp h, rep_hy.mp h']
  rfl

theorem plot_map (f : α → β) {I : Probe} {x : I → Hy α} (hx : Plot x) :
    Plot (fun i => map f (x i)) := by
  obtain ⟨x,rfl⟩ := hx.internal
  apply (plot_internal _).mpr
  refine ⟨(Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type 3) × ((delta% ρ.2) → α)) (fun ρ => (delta% (delta% ρ.1).2) → β) (fun ρ i => f ((delta% ρ.2) i)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => (delta% ρ.2) → α) (Arr I.obj
    (fixed α)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (U.standard (Type 3)) Transfer.Prog.empty (delta% I.1)) x) (Arr I.obj (fixed β)) (by
              (set_option backward.isDefEq.respectTransparency false in
               have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I.obj q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (U.standard (Type 3)) _ I.obj _ q2
                 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type u) (U.standard (Type u)) _ (fixed α) _ (fun i => α) q4 (@Transfer.tr_std q1 (Type u) α) :);
                 have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q16 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → α) (q9 : Rep q7.stage x q8) =>
                 have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (U.standard (Type 3)) _ I.obj _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _
                 (fun ρ => Type v) (U.standard (Type v)) _ (fixed β) _ (fun i => β) q10 (@Transfer.tr_std q7.stage (Type v) β) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :);
                 have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (U.standard (Type 3)) _ I.obj _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q14 := (Transfer.Prog.models_push _
                 (fun ρ => ρ.2 → α) (Arr I.obj (fixed α)) _ x _ q8 q13 q9 :); have q15 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → α)) (fun ρ => ρ.1.2 → β) (fun ρ i => f (ρ.2 i)) (Transfer.Prog.push
                 ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → α) (Arr I.obj (fixed α)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (U.standard (Type 3)) Transfer.Prog.empty I.obj) x) (Arr I.obj (fixed β)) (fun i => ⟨⟨PUnit.unit, q2
                 (q7.run i)⟩, q8 i⟩) q14 q12 :); (Transfer.doneBase q7.stage _ q15 :) :); (Transfer.discharge _ _ (Arr I.obj (fixed α)) _ _ q6 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q18 :)
               exact Transfer.doneClose _ _ q20))),funext fun i => ?_⟩
  rw [map_eq]
  (suffices q0 : ∀ (capture : Type 3) (x : capture → α) (i : capture), f (x i) = (fun i => f (x i)) i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q10 := Arr I.obj (fixed α)
      have q21 := fun (q14 : ShelfModel.Stage) => have q19 := (fun (q15 : ShelfModel.Sample → α) (q16 : Rep q14 (ieval x i) q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (ieval x i) _ q15
        (@Transfer.Prog.models_empty q14) q16 :); have q18 := (Transfer.Prog.fits _ (fun ρ => β) (fun ρ => f ρ.2) _ (fixed β) _ q17 (@Transfer.tr_std q14 (Type v) β) :); (Transfer.doneBase q14 _ q18 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type u) α) q19 :)
      let q29 := Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → α) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (U.standard (Type 3)) Transfer.Prog.empty I.obj) x
      let q30 := Arr I.obj (fixed β)
      have q49 := fun (q31 : ShelfModel.Stage) => have q47 := (fun (q32 : ShelfModel.Sample → Type 3) (q33 : Rep q31 I.obj q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (U.standard (Type 3)) _ I.obj _ q32
        (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type u) (U.standard (Type u)) _ (fixed α) _ (fun i => α) q34 (@Transfer.tr_std q31 (Type u) α) :);
        have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q46 := (fun (q37 : Reidx q31) (q38 : (i : ShelfModel.Sample) → q32 (q37.run i) → α) (q39 : Rep q37.stage x q38) =>
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (U.standard (Type 3)) _ I.obj _ (fun i => q32 (q37.run i)) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q33 q37) :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
        Type v) (U.standard (Type v)) _ (fixed β) _ (fun i => β) q40 (@Transfer.tr_std q37.stage (Type v) β) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
        Type 3) (U.standard (Type 3)) _ I.obj _ (fun i => q32 (q37.run i)) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q33 q37) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → α) q10 _ x _ q38 q43 q39 :);
        have q45 := (@Transfer.Prog.fits q37.stage ((ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → α)) (fun ρ => ρ.1.2 → β) (fun ρ i => f (ρ.2 i)) q29 q30 (fun i => ⟨⟨PUnit.unit, q32 (q37.run i)⟩, q38 i⟩) q44 q42 :);
        (Transfer.doneBase q37.stage _ q45 :) :); (Transfer.discharge _ _ q10 _ _ q36 q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 (Type 4) (Type 3)) q47 :)
      have q50 := Transfer.doneClose _ _ q49
      let q51 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → α)) (fun ρ => ρ.1.2 → β) (fun ρ i => f (ρ.2 i)) q29 q30 q50
      have q66 := fun (q1 : ShelfModel.Stage) => have q64 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I.obj q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (U.standard (Type 3)) _ I.obj _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type u) (U.standard (Type u)) _ (fixed α) _ (fun i => α) q4 (@Transfer.tr_std q1 (Type u) α) :); have q6 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q63 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → α) (q9 : Rep q7.stage x q8) => have q61 := (fun (q11 : Reidx q7.stage) (q12 : (i : ShelfModel.Sample) → q2 (q7.run
        (q11.run i))) (q13 : Rep q11.stage i q12) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (U.standard (Type 3)) _ I.obj _ (fun i => q2 (q7.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx
        (Rep.reidx q3 q7) q11) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type u) (U.standard (Type u)) _ (fixed α) _ (fun i => α) q22 (@Transfer.tr_std q11.stage (Type u) α) :); have q24 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) q10 _ x _ (fun i => q8 (q11.run i)) q23 (Rep.reidx q9 q11) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ i _ q12 q24 q13 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I.obj (fixed α) x i) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (ieval x i) _ (fun i => q8 (q11.run i) (q12 i)) (@Transfer.Prog.models_empty q11.stage) q26 :);
        have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q21) _ q27 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type v) (U.standard (Type v)) _ (fixed β) _ (fun i => β) q22 (@Transfer.tr_std q11.stage
        (Type v) β) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ q50 _ (@Transfer.Prog.models_push _ _ _ q10 _ x _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I.obj _ _ (@Transfer.Prog.models_empty q11.stage) (Rep.reidx
        (Rep.reidx q3 q7) q11)) (Rep.reidx q9 q11)) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q30 _ q51 _ (fun i i_1 => f (q8 (q11.run i) i_1)) q52 q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I.obj _ i _ q12 q54 q13 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj (fixed β) q51 i) _ q55 :); have q59 := (fun (q57 : ShelfModel.Sample) => q0 (q2 (q7.run (q11.run q57))) (q8 (q11.run q57))
        (q12 q57) :); have q60 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ (ieval q51 i) _ _ q28 q56) q59 :); (Transfer.doneBase q11.stage _ q60 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q7) q61 :) :);
        (Transfer.discharge _ _ q10 _ _ q6 q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q64 :)
      exact Transfer.doneClose _ _ q66); clear x hx i; intro capture x i)
  rfl


theorem plot_map₂ (f : α → β → γ) {I : Probe} {x : I → Hy α} {y : I → Hy β}
    (hx : Plot x) (hy : Plot y) :
    Plot (fun i => map₂ f (x i) (y i)) := by
  obtain ⟨x,rfl⟩ := hx.internal
  obtain ⟨y,rfl⟩ := hy.internal
  apply (plot_internal _).mpr
  refine ⟨(Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type 3) × ((delta% ρ.2) → α)) × ((delta% (delta% ρ.1).2) → β)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → γ) (fun ρ i => f ((delta% (delta% ρ.1).2) i) ((delta% ρ.2) i))
    (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type 3) × ((delta% ρ.2) → α)) (fun ρ => (delta% (delta% ρ.1).2) → β) (Arr I.obj (fixed β)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => (delta% ρ.2) → α) (Arr I.obj (fixed α))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (U.standard (Type 3)) Transfer.Prog.empty (delta% I.1)) x) y) (Arr I.obj (fixed γ)) (by
              (set_option backward.isDefEq.respectTransparency false in
               have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I.obj q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (U.standard (Type 3)) _ I.obj _ q2
                 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type u) (U.standard (Type u)) _ (fixed α) _ (fun i => α) q4 (@Transfer.tr_std q1 (Type u) α) :);
                 have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q25 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → α) (q9 : Rep q7.stage x q8) =>
                 have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (U.standard (Type 3)) _ I.obj _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _
                 (fun ρ => Type v) (U.standard (Type v)) _ (fixed β) _ (fun i => β) q10 (@Transfer.tr_std q7.stage (Type v) β) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q23 := (fun
                 (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run i)) → β) (q15 : Rep q13.stage y q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (U.standard (Type 3)) _ I.obj _ (fun i => q2
                 (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → α) (Arr I.obj (fixed α)) _ x _ (fun i => q8 (q13.run i)) q16
                 (Rep.reidx q9 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → β) (Arr I.obj (fixed β)) _ y _ q14 q17 q15 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (U.standard (Type 3)) _ I.obj _
                 (fun i => q2 (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type w) (U.standard (Type w)) _ (fixed γ) _ (fun i =>
                 γ) q19 (@Transfer.tr_std q13.stage (Type w) γ) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q22 := (@Transfer.Prog.fits q13.stage
                 ((ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → α)) × (ρ.1.2 → β)) (fun ρ => ρ.1.1.2 → γ) (fun ρ i => f (ρ.1.2 i) (ρ.2 i)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → α)) (fun ρ => ρ.1.2 → β) (Arr I.obj
                 (fixed β)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → α) (Arr I.obj (fixed α)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (U.standard (Type 3)) Transfer.Prog.empty I.obj) x) y) (Arr I.obj (fixed γ))
                 (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q13.run i))⟩, q8 (q13.run i)⟩, q14 i⟩) q18 q21 :); (Transfer.doneBase q13.stage _ q22 :) :); (Transfer.discharge _ _ (Arr I.obj (fixed β)) _ _ q12 q23 :) :); (Transfer.discharge _ _
                 (Arr I.obj (fixed α)) _ _ q6 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q27 :)
               exact Transfer.doneClose _ _ q29))),funext fun i => ?_⟩
  rw [map₂_eq]
  (suffices q0 : ∀ (capture : Type 3) (x : capture → α) (i : capture) (y : capture → β), f (x i) (y i) = (fun i => f (x i) (y i)) i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := U.standard (Type 3)
      let q11 := Arr I.obj (fixed α)
      let q21 := Arr I.obj (fixed β)
      have q34 := fun (q22 : ShelfModel.Stage) => have q32 := (fun (q23 : ShelfModel.Sample → α) (q24 : Rep q22 (ieval x i) q23) => have q27 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (ieval x i) _ q23
        (@Transfer.Prog.models_empty q22) q24 :); have q30 := (fun (q25 : ShelfModel.Sample → β) (q26 : Rep q22 (ieval y i) q25) => have q28 := (Transfer.Prog.models_push _ (fun ρ => β) (fixed β) _ (ieval y i) _ q25 q27 q26 :);
        have q29 := (Transfer.Prog.fits _ (fun ρ => γ) (fun ρ => f ρ.1.2 ρ.2) _ (fixed γ) _ q28 (@Transfer.tr_std q22 (Type w) γ) :); (Transfer.doneBase q22 _ q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22
        (Type v) β) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type u) α) q32 :)
      let q47 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → α)) (fun ρ => ρ.1.2 → β) q21 (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → α) q11 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type 3) q4 Transfer.Prog.empty I.obj) x) y
      let q48 := Arr I.obj (fixed γ)
      have q75 := fun (q49 : ShelfModel.Stage) => have q73 := (fun (q50 : ShelfModel.Sample → Type 3) (q51 : Rep q49 I.obj q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ q50
        (@Transfer.Prog.models_empty q49) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type u) (U.standard (Type u)) _ (fixed α) _ (fun i => α) q52 (@Transfer.tr_std q49 (Type u) α) :);
        have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q53 :); have q72 := (fun (q55 : Reidx q49) (q56 : (i : ShelfModel.Sample) → q50 (q55.run i) → α) (q57 : Rep q55.stage x q56) =>
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q50 (q55.run i)) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q51 q55) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type v)
        (U.standard (Type v)) _ (fixed β) _ (fun i => β) q58 (@Transfer.tr_std q55.stage (Type v) β) :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :); have q71 := (fun (q61 : Reidx q55.stage)
        (q62 : (i : ShelfModel.Sample) → q50 (q55.run (q61.run i)) → β) (q63 : Rep q61.stage y q62) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q50 (q55.run (q61.run i)))
        (@Transfer.Prog.models_empty q61.stage) (Rep.reidx (Rep.reidx q51 q55) q61) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → α) q11 _ x _ (fun i => q56 (q61.run i)) q64 (Rep.reidx q57 q61) :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → β) q21 _ y _ q62 q65 q63 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q50 (q55.run (q61.run i)))
        (@Transfer.Prog.models_empty q61.stage) (Rep.reidx (Rep.reidx q51 q55) q61) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type w) (U.standard (Type w)) _ (fixed γ) _ (fun i => γ) q67 (@Transfer.tr_std q61.stage
        (Type w) γ) :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q68 :); have q70 := (@Transfer.Prog.fits q61.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → α)) × (ρ.1.2 → β)) (fun ρ => ρ.1.1.2 → γ)
        (fun ρ i => f (ρ.1.2 i) (ρ.2 i)) q47 q48 (fun i => ⟨⟨⟨PUnit.unit, q50 (q55.run (q61.run i))⟩, q56 (q61.run i)⟩, q62 i⟩) q66 q69 :); (Transfer.doneBase q61.stage _ q70 :) :); (Transfer.discharge _ _ q21 _ _ q60 q71 :) :);
        (Transfer.discharge _ _ q11 _ _ q54 q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49 (Type 4) (Type 3)) q73 :)
      have q76 := Transfer.doneClose _ _ q75
      let q77 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → α)) × (ρ.1.2 → β)) (fun ρ => ρ.1.1.2 → γ) (fun ρ i => f (ρ.1.2 i) (ρ.2 i)) q47 q48 q76
      have q93 := fun (q1 : ShelfModel.Stage) => have q91 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I.obj q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u) (U.standard (Type u)) _ (fixed α) _ (fun i => α) q5 (@Transfer.tr_std q1 (Type u) α) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :);
        have q90 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → α) (q10 : Rep q8.stage x q9) => have q88 := (fun (q12 : Reidx q8.stage) (q13 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run i)))
        (q14 : Rep q12.stage i q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q2 (q8.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q8) q12) :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Type v) (U.standard (Type v)) _ (fixed β) _ (fun i => β) q15 (@Transfer.tr_std q12.stage (Type v) β) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :);
        have q87 := (fun (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run (q18.run i))) → β) (q20 : Rep q18.stage y q19) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q2
        (q8.run (q12.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q12) q18) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type u) (U.standard (Type u)) _ (fixed α) _ (fun i =>
        α) q35 (@Transfer.tr_std q18.stage (Type u) α) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ x _ (fun i => q9 (q12.run (q18.run i))) q36 (Rep.reidx (Rep.reidx q10 q12) q18) :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ i _ (fun i => q13 (q18.run i)) q37 (Rep.reidx q14 q18) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj (fixed α) x i) _ q38 :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (ieval x i) _ (fun i => q9 (q12.run (q18.run i)) (q13 (q18.run i))) (@Transfer.Prog.models_empty q18.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
        Type v) (U.standard (Type v)) _ (fixed β) _ (fun i => β) q35 (@Transfer.tr_std q18.stage (Type v) β) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q21 _ y _ q19 q41 q20 :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ i _ (fun i => q13 (q18.run i)) q42 (Rep.reidx q14 q18) :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj (fixed β) y i) _ q43 :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => β) (fixed β) _ (ieval y i) _ (fun i => q19 i (q13 (q18.run i))) q40 q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q34) _ q45 :);
        have q78 := (Transfer.Prog.rep_read _ _ _ _ _ q76 _ (@Transfer.Prog.models_push _ _ _ q21 _ y _ q19 (@Transfer.Prog.models_push _ _ _ q11 _ x _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I.obj _ _
        (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q12) q18)) (Rep.reidx (Rep.reidx q10 q12) q18)) q20) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type w) (U.standard (Type w)) _ (fixed γ) _
        (fun i => γ) q35 (@Transfer.tr_std q18.stage (Type w) γ) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q48 _ q77 _ (fun i i_1 => f (q9 (q12.run (q18.run i)) i_1) (q19 i i_1)) q79 q78 :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ i _ (fun i => q13 (q18.run i)) q80 (Rep.reidx q14 q18) :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj (fixed γ) q77 i) _ q81 :);
        have q85 := (fun (q83 : ShelfModel.Sample) => q0 (q2 (q8.run (q12.run (q18.run q83)))) (q9 (q12.run (q18.run q83))) (q13 (q18.run q83)) (q19 q83) :); have q86 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _
        (ieval q77 i) _ _ q46 q82) q85 :); (Transfer.doneBase q18.stage _ q86 :) :); (Transfer.discharge _ _ q21 _ _ q17 q87 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q8) q88 :) :); (Transfer.discharge _ _ q11 _ _ q7 q90 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q91 :)
      exact Transfer.doneClose _ _ q93); clear x hx y hy i; intro capture x i y)
  rfl

theorem liftPred_eq (p : α → Prop) (x : Hy α) :
    Germ.LiftPred p (germEquiv _ x).1 = Truth (map p x) := by
  rw [map_eq]
  obtain ⟨j,a,h⟩ := exists_rep_hy x
  rw [rep_hy.mp h]
  apply propext
  symm
  change Transfer.Tr j _ (fun i => p (a i))
  (set_option backward.isDefEq.respectTransparency false in
   have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
     have q5 := (Transfer.Prog.fits _ (fun ρ => Prop) (fun ρ => p ρ.2) _ (fixed Prop) _ q4 (@Transfer.tr_std q1 Type Prop) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q6 :)
   have q9 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ a (@Transfer.Prog.models_empty j) h
   have q10 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q8) _ q9
   have q11 := Transfer.doneClose _ _ q8
   have q12 := Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (Transfer.Prog.read ((_ : PUnit.{1}) × α) (fun ρ => Prop) (fun ρ => p ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x)
     (fixed Prop) q11) _ (fun i => p (a i)) (@Transfer.Prog.models_empty j) q10
   exact Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q12)

end Lift

namespace Transfer.Prog

variable {I : Probe}

theorem plot_push (Γ : Type u) (α : Γ → Type v)
    {A : I → Obj} {e : I → Env Γ} {x : ∀ i, A i} (he : Plot e) (hx : Plot x) :
    Plot (fun i => push Γ α (A i) (e i) (x i)) := by
  rw [push_impl]
  simpa only [pushImpl, Lift.map₂, germEquiv_ibox] using
    Lift.plot_map₂ (pushDyn α) he (plot_ibox hx)


theorem plot_assumeProof (Γ : Type u) (P : Γ → Prop)
    {p : I → Prop} {e : I → Env Γ} {x : ∀ i, p i} (he : Plot e) :
    Plot (fun i => assumeProof Γ P (p i) (e i) (x i)) := by
  rw [assumeProof_impl]
  exact Lift.plot_map (assertDyn P) he

theorem plot_readType (Γ : Type u) (F : Γ → Type v)
    {e : I → Env Γ} (he : Plot e) :
    Plot (fun i => readType Γ F (e i)) := by
  rw [readType_impl]
  exact Lift.plot_map (fun γ => Option.elim γ PEmpty F) he

theorem plot_readProp (Γ : Type u) (F : Γ → Prop)
    {e : I → Env Γ} (he : Plot e) :
    Plot (fun i => readProp Γ F (e i)) := by
  rw [readProp_impl]
  simp only [readPropImpl,Lift.liftPred_eq]
  exact legal_truth.map (Lift.plot_map _ he)

theorem plot_read (Γ : Type u) (α : Γ → Type v) (f : ∀ γ, α γ)
    {e : I → Env Γ} {A : I → Obj} {h : ∀ i, Fits Γ α f (e i) (A i)} (he : Plot e) :
    Plot (fun i => read Γ α f (e i) (A i) (h i)) := by
  let g (o : Option Γ) : D := o.elim ⟨PUnit,PUnit.unit⟩ (fun γ => ⟨_,f γ⟩)
  change IsInternal (fun i => ibox (read Γ α f (e i) (A i) (h i)))
  convert (Lift.plot_map g he).internal using 1
  ext i


  apply (germEquiv _).injective
  rw [germEquiv_ibox, read_impl, readImpl, payload_fromPayload,
    Lift.map,Equiv.apply_symm_apply]
  rfl

end Transfer.Prog


theorem legal_ieval_const {A : Obj.{u}} {B : Obj.{v}} (f : A ⟶ᵢ B) :
    Legal (ieval f) :=
  (isInternal_arr f).legal

theorem legal_ieval :
    Legal (fun (A : Obj.{u}) (B : Obj.{v}) => @ieval A B) := by
  unfold ieval
  exact fun I =>
          plot_fun fun J r x a =>
            plot_fun fun J_1 r x_1 a =>
              plot_fun fun J_2 r_1 x_2 a =>
                plot_fun fun J_3 r_2 x_3 a =>
                  Transfer.Prog.plot_read
                    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × (ρ.1.2 → ρ.2)) × ρ.1.1.2)
                    (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2)
                    (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × (ρ.1.2 → ρ.2))
                      (fun ρ => ρ.1.1.2)
                      (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type u) × Type v)
                        (fun ρ => ρ.1.2 → ρ.2)
                        (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v)
                          (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type u)
                            (legal_auto Transfer.Prog.empty J_3)
                            (Plot.app (Plot.asLegal ‹Plot x› J_3)
                              (Plot.app (legal_ieval_const r J_3)
                                (Plot.app (legal_ieval_const r_1 J_3)
                                  (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))
                          (Plot.app (Plot.asLegal ‹Plot x_1› J_3)
                            (Plot.app (legal_ieval_const r_1 J_3)
                              (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))
                        (Plot.app (Plot.asLegal ‹Plot x_2› J_3)
                          (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))
                      ‹Plot x_3›)


/-! ### Basic external syntax -/

section
variable {I : Probe} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]

theorem plot_ite {c : I → Prop} [∀ i, Decidable (c i)]
    {x y : ∀ i, α i} (hc : Plot c) (hx : Plot x) (hy : Plot y) :
    Plot (fun i => if c i then x i else y i) := by
  obtain ⟨p,hp⟩ := (plot_prop _).mp hc
  exact S.patch p hx hy
    (fun i h => congrArg Law.code (if_pos ((hp i).mpr h)))
    (fun i h => congrArg Law.code (if_neg (mt (hp i).mp h)))

theorem plot_dite {c : I → Prop} [∀ i, Decidable (c i)]
    {x : ∀ i, c i → α i} {y : ∀ i, ¬ c i → α i}
    (hc : Plot c) (hx : Plot x) (hy : Plot y) :
    Plot (fun i => if h : c i then x i h else y i h) := by
  obtain ⟨p,hp⟩ := (plot_prop _).mp hc
  apply plot_locality p
  · intro r hr
    let h i := (hp _).mpr (hr i)
    simpa only [dif_pos (h _)] using (hx.reindex r).app (plot_proof h)
  · intro r hr
    let h i := mt (hp _).mp (hr i)
    simpa only [dif_neg (h _)] using (hy.reindex r).app (plot_proof h)

end


section
variable {I : Probe} {α : I → Type u} {β : I → Type v}
  {S : Space} {T : Space} [∀ i, Law (α i) S] [∀ i, Law (β i) T]

theorem plot_pair {x : ∀ i, α i} {y : ∀ i, β i}
    (hx : Plot x) (hy : Plot y) : Plot (fun i => (x i, y i)) :=
  ⟨hx,hy⟩

theorem plot_fst {x : ∀ i, α i × β i}
    (h : Plot x) : Plot (fun i => (x i).1) := h.1

theorem plot_snd {x : ∀ i, α i × β i}
    (h : Plot x) : Plot (fun i => (x i).2) := h.2

variable {γ : ∀ i, α i → Type v} [∀ i a, Law (γ i a) T]

theorem plot_sigma_mk {x : ∀ i, α i} {y : ∀ i, γ i (x i)}
    (hx : Plot x) (hy : Plot y) :
    Plot (fun i => (⟨x i,y i⟩ : Sigma (γ i))) := ⟨hx,hy⟩

theorem plot_sigma_fst {x : ∀ i, Sigma (γ i)}
    (h : Plot x) : Plot (fun i => (x i).1) := h.1

theorem plot_sigma_snd {x : ∀ i, Sigma (γ i)}
    (h : Plot x) : Plot (fun i => (x i).2) := h.2

end


section
variable {I : Probe} {α : I → Sort u} {S : Space} [∀ i, Law (α i) S]
variable {p : ∀ i, α i → Prop}

theorem plot_subtype_mk {x : ∀ i, α i} {h : ∀ i, p i (x i)}
    (hx : Plot x) :
    Plot (fun i => (⟨x i,h i⟩ : Subtype (p i))) := hx

theorem plot_val {x : ∀ i, Subtype (p i)}
    (hx : Plot x) : Plot (fun i => (x i).val) := hx

end

theorem legal_prop_cases {α : Type u} {S : Space} [Law α S] {f : Prop → α}
    (ht : Legal (f True)) (hf : Legal (f False)) : Legal f := by
  classical
  apply legal_fun
  intro I p hp
  have eq : (fun i => f (p i)) = fun i => if p i then f True else f False := by
    funext i
    by_cases h : p i <;> simp [h]
  rw [eq]
  exact plot_ite hp ht.plot hf.plot

theorem legal_truth_unary (f : Prop → Prop) : Legal f :=
  legal_prop_cases (legal_all _) (legal_all _)

theorem legal_truth_binary (f : Prop → Prop → Prop) : Legal f :=
  legal_prop_cases (legal_truth_unary _) (legal_truth_unary _)


theorem legal_and : Legal And := legal_truth_binary _
theorem legal_or : Legal Or := legal_truth_binary _
theorem legal_not : Legal Not := legal_truth_unary _
theorem legal_iff : Legal Iff := legal_truth_binary _
theorem legal_fact : Legal Fact := legal_truth_unary _
theorem legal_prop_eq : Legal (@Eq Prop) := legal_truth_binary _

theorem legal_forall_proof :
    Legal (fun (p : Prop) (q : p → Prop) => ∀ h, q h) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Prop), Plot x → ∀ (x_1 : (i : Obj.El ↑I) → x i → Prop), Plot x_1 → Plot fun i => ∀ (h : x i), x_1 i h from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => h J_1 (fun j => x
    (ieval r j)) (Plot.reindex ‹Plot x› r) x_1 ‹Plot x_1›
  refine fun I p hp q hq => (?_ : Plot fun i => ∀ (h : p i), q i h)
  classical
  have eq : (fun i => ∀ h, q i h) = fun i => if h : p i then q i h else True := by
    funext i
    split
    · exact propext (forall_prop_of_true _)
    · rename_i h; simp [h]
  rw [eq]
  exact plot_dite hp hq (plot_fun fun J r x a => legal_auto True J)


theorem legal_internal_eq :
    Legal (fun (A : Obj) (x y : A) => x = y) := by
  have e : (fun (A : Obj) (x y : A) => x = y) =
      fun (A : Obj) (x y : A) => Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type _) × (delta% ρ.2)) × (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% ρ.1).2) = (delta% ρ.2)) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Type _) × (delta% ρ.2)) (fun ρ => (delta% (delta% ρ.1).2)) A (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => (delta% ρ.2)) A (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (U.standard
        (Type _)) Transfer.Prog.empty A) x) y) := by
    funext A x y
    apply propext
    (suffices q0 : ∀ (A : Type _) (x y : A), x = y ↔ x = y from (by
        set_option backward.isDefEq.respectTransparency false in
        have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 A q2) => have q21 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage x q5) =>
          have q19 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage y q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type _) (U.standard (Type _)) _ A _ (fun i => q2 (q4.run
          (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) A _ x _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :);
          have q12 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ y _ q8 q11 q9 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 = ρ.2) _ _ q12 :); have q14 := (Transfer.tr_iff _ _ _ _ (Transfer.tr_eq _ _ _ _ _ _
          (Rep.reidx q6 q7) q9) q13 :); have q17 := (fun (q15 : ShelfModel.Sample) => q0 (q2 (q4.run (q7.run q15))) (q5 (q7.run q15)) (q8 q15) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q14 q17) :) :);
          (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q19 :) :); (Transfer.discharge _ _ _ _ _ q3 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q22 :)
        exact Transfer.doneClose _ _ q24); clear A x y; intro A x y)
    rfl
  rw [e]
  exact fun I =>
          plot_fun fun J r x a =>
            plot_fun fun J_1 r x_1 a =>
              plot_fun fun J_2 r_1 x_2 a =>
                Transfer.Prog.plot_readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × ρ.2) × ρ.1.2)
                  (fun ρ => ρ.1.2 = ρ.2)
                  (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type u_1) × ρ.2) (fun ρ => ρ.1.2)
                    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2)
                      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type u_1)
                        (legal_auto Transfer.Prog.empty J_2)
                        (Plot.app (Plot.asLegal ‹Plot x› J_2)
                          (Plot.app (legal_ieval_const r J_2)
                            (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))
                      (Plot.app (Plot.asLegal ‹Plot x_1› J_2)
                        (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))
                    ‹Plot x_2›)

theorem legal_internal_nonempty :
    Legal (fun A : Obj => Nonempty A) := by
  have e : (fun A : Obj => Nonempty A) =
      fun A : Obj => Transfer.Prog.readProp ((_ : PUnit.{1}) × Type _) (fun ρ => Nonempty (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (U.standard (Type _)) Transfer.Prog.empty A) := by
    funext A
    apply propext
    (suffices q0 : ∀ (A : Type _), Nonempty A ↔ Nonempty A from (by
        set_option backward.isDefEq.respectTransparency false in
        have q11 := fun (q1 : ShelfModel.Stage) => have q9 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type _) (U.standard (Type _)) _ A _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.tr_readProp _ (fun ρ => Nonempty ρ.2) _ _ q4 :); have q6 := (Transfer.tr_iff _ _ _ _ (Transfer.tr_nonempty _ _ q3) q5 :); have q8 := (Transfer.finish _ _ q6 (fun
          (q7 : ShelfModel.Sample) => q0 (q2 q7)) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q9 :)
        exact Transfer.doneClose _ _ q11); clear A; intro A)
    rfl
  rw [e]
  exact fun I =>
          plot_fun fun J r x a =>
            Transfer.Prog.plot_readProp ((_ : PUnit.{1}) × Type u_1) (fun ρ => Nonempty ρ.2)
              (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type u_1) (legal_auto Transfer.Prog.empty J)
                ‹Plot x›)

end OAI.NumberTheory.RankCircuits.NSA
