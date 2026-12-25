-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Law

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

/-!
# Legality on internal types
-/

theorem IsInternal.comp {A : Obj.{u}} {B : Obj.{v}} {C : Obj.{w}}
    {f : B → C} (hf : IsInternal f) {g : A → B} (hg : IsInternal g) :
    IsInternal (fun x => f (g x)) := by
  rcases hf with ⟨f,rfl⟩
  rcases hg with ⟨g,rfl⟩
  exact ⟨icomp f g,funext fun _ => (icomp_apply ..).symm⟩

theorem isInternal_const (A : Obj.{u}) {B : Obj.{v}} (y : B) :
    IsInternal (fun _ : A => y) :=
  ⟨iconst A y, funext fun _ => (iconst_apply ..).symm⟩

/-- Space of an internal type. -/
def internalSpace (A : Obj.{u}) : Space where
  Carrier := A
  plot := IsInternal
  empty {I} h _ := by
    obtain ⟨f⟩ : Nonempty (I ⟶ᵢ A) := by
      (suffices q0 : ∀ (capture : Type 3), ¬Nonempty capture → ∀ (A : Type u), Nonempty (capture → A) from (by
          set_option backward.isDefEq.respectTransparency false in
          have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I.obj q2) => have q4 := (Transfer.tr_not _ _ (Transfer.tr_nonempty _ _ q3) :); have q17 := (fun (q5 : Reidx q1)
            (q6 : ∀ (i : ShelfModel.Sample), ¬Nonempty (q2 (q5.run i))) => have q7 := (@Transfer.tr_std q5.stage (Type (u + 1)) (Type u) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _
            (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q16 := (fun (q8 : ShelfModel.Sample → Type u) (q9 : Rep q5.stage A q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type u)
            (GermKit.U.standard (Type u)) _ A _ q8 q10 q9 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q14 := (fun (q13 : ShelfModel.Sample) => q0 _ (q6 q13) (q8 q13) :);
            have q15 := (Transfer.finish _ _ (Transfer.tr_nonempty (Arr I.obj A) _ q12) q14 :); (Transfer.doneBase q5.stage _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ q7 q16 :) :); (Transfer.dischargeProof _ _ _ h _ q4 q17 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q18 :)
          exact Transfer.doneClose _ _ q20); rename_i qc0; clear A h qc0; intro capture h A)
      exact ⟨fun i => (h ⟨i⟩).elim⟩
    exact ⟨f,funext fun i => (h ⟨i⟩).elim⟩
  reindex h r := h.comp (isInternal_arr r)


  patch := by
    rintro I p x y z ⟨f,rfl⟩ ⟨g,rfl⟩ hl hr
    obtain ⟨h,hf,hg⟩ : ∃ h : I ⟶ᵢ A,
        (∀ i, i ∈ p → h i = f i) ∧ (∀ i, i ∉ p → h i = g i) := by
      (suffices q0 : ∀ (capture : Type 3) (A : Type u) (p : capture → Prop) (f g : capture → A), ∃ (h : capture → A), (∀ (i : capture), p i → h i = f i) ∧ ∀ (i : capture), ¬p i → h i = g i from (by
          set_option backward.isDefEq.respectTransparency false in
          let q7 := fixed Prop
          let q19 := Arr I.obj A
          have q92 := fun (q1 : ShelfModel.Stage) => have q90 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I.obj q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ q2
            (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => Prop) q6 (@Transfer.tr_std q1 Type Prop) :); have q9 := (Transfer.Prog.rep_readType _
            (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q88 := (fun (q4 : ShelfModel.Sample → Type u) (q5 : Rep q1 A q4) => have q87 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q2 (q10.run i) → Prop) (q12 : Rep q10.stage p q11) =>
            have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q14 := (Transfer.Prog.models_push _
            (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q4 (q10.run i)) q13 (Rep.reidx q5 q10) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q86 := (fun (q16 : Reidx q10.stage)
            (q17 : (i : ShelfModel.Sample) → q2 (q10.run (q16.run i)) → q4 (q10.run (q16.run i))) (q18 : Rep q16.stage f q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ (fun i => q2
            (q10.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q10) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q4 (q10.run
            (q16.run i))) q20 (Rep.reidx (Rep.reidx q5 q10) q16) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q85 := (fun (q23 : Reidx q16.stage) (q24 : (i : ShelfModel.Sample) → q2 (q10.run (q16.run
            (q23.run i))) → q4 (q10.run (q16.run (q23.run i)))) (q25 : Rep q23.stage g q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ (fun i => q2 (q10.run (q16.run (q23.run i))))
            (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q16) q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q4 (q10.run (q16.run
            (q23.run i)))) q26 (Rep.reidx (Rep.reidx (Rep.reidx q5 q10) q16) q23) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q79 := (fun (q29 : Obj.El q19) (q30 : Reidx q23.stage)
            (q31 : (i : ShelfModel.Sample) → q2 (q10.run (q16.run (q23.run (q30.run i)))) → q4 (q10.run (q16.run (q23.run (q30.run i))))) (q32 : Rep q30.stage q29 q31) => have q33 := (Rep.reidx (Rep.reidx (Rep.reidx
            (Rep.reidx q3 q10) q16) q23) q30 :); have q54 := (fun (q34 : Obj.El I.obj) (q35 : Reidx q30.stage) (q36 : (i : ShelfModel.Sample) → q2 (q10.run (q16.run (q23.run (q30.run (q35.run i)))))) (q37 : Rep q35.stage q34 q36) =>
            have q38 := (Rep.reidx (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q11 q12 q16) q23) q30) q35 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ (fun i =>
            q2 (q10.run (q16.run (q23.run (q30.run (q35.run i)))))) (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ _ _ I.obj _ q33 q35) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _
            (fun i => Prop) q39 (@Transfer.tr_std q35.stage Type Prop) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I.obj q7) _ p _ (fun i => q11 (q16.run (q23.run (q30.run (q35.run i))))) q40 q38 :);
            have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ q34 _ q36 q41 q37 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj q7 p q34) _ q42 :); have q44 := (Transfer.Prog.models_push _
            (fun ρ => Prop) q7 _ (ieval p q34) _ (fun i => q11 (q16.run (q23.run (q30.run (q35.run i)))) (q36 i)) (@Transfer.Prog.models_empty q35.stage) q43 :); have q45 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q44 :);
            have q46 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q4 (q10.run (q16.run (q23.run (q30.run (q35.run i)))))) q39 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A _ (Rep.reidx
            (Rep.reidx (Rep.reidx q5 q10) q16) q23) q30) q35) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q19 _ q29 _ (fun i => q31 (q35.run i)) q46 (Rep.reidx q32 q35) :); have q48 := (Transfer.Prog.models_push _
            (fun ρ => ρ.1.1.2) I.obj _ q34 _ q36 q47 q37 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj A q29 q34) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q19 _ f _ (fun i => q17
            (q23.run (q30.run (q35.run i)))) q46 (@Rep.reidx _ q19 _ f _ (@Rep.reidx _ q19 _ f _ (@Rep.reidx _ q19 _ f q17 q18 q23) q30) q35) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ q34 _ q36 q50 q37 :);
            have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj A f q34) _ q51 :); have q53 := (Transfer.tr_eq _ _ (ieval q29 q34) (ieval f q34) _ _ q49 q52 :); (Transfer.tr_arrow (q34 ∈ p) _ _ _ q45 q53 :) :);
            have q55 := (Transfer.tr_all _ _ (fun i => i ∈ p → ieval q29 i = ieval f i) (fun i i_1 => q11 (q16.run (q23.run (q30.run i))) i_1 → q31 i i_1 = q17 (q23.run (q30.run i)) i_1) q33 q54 :); have q77 := (fun (q56 : Obj.El I.obj)
            (q57 : Reidx q30.stage) (q58 : (i : ShelfModel.Sample) → q2 (q10.run (q16.run (q23.run (q30.run (q57.run i)))))) (q59 : Rep q57.stage q56 q58) => have q60 := (Rep.reidx (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _
            (@Rep.reidx _ _ _ p q11 q12 q16) q23) q30) q57 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ (fun i => q2 (q10.run (q16.run (q23.run (q30.run (q57.run i))))))
            (@Transfer.Prog.models_empty q57.stage) (@Rep.reidx _ _ _ I.obj _ q33 q57) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => Prop) q61
            (@Transfer.tr_std q57.stage Type Prop) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I.obj q7) _ p _ (fun i => q11 (q16.run (q23.run (q30.run (q57.run i))))) q62 q60 :);
            have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ q56 _ q58 q63 q59 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj q7 p q56) _ q64 :); have q66 := (Transfer.Prog.models_push _
            (fun ρ => Prop) q7 _ (ieval p q56) _ (fun i => q11 (q16.run (q23.run (q30.run (q57.run i)))) (q58 i)) (@Transfer.Prog.models_empty q57.stage) q65 :); have q67 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q66 :);
            have q68 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q4 (q10.run (q16.run (q23.run (q30.run (q57.run i)))))) q61 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A _ (Rep.reidx
            (Rep.reidx (Rep.reidx q5 q10) q16) q23) q30) q57) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q19 _ q29 _ (fun i => q31 (q57.run i)) q68 (Rep.reidx q32 q57) :); have q70 := (Transfer.Prog.models_push _
            (fun ρ => ρ.1.1.2) I.obj _ q56 _ q58 q69 q59 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj A q29 q56) _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q19 _ g _ (fun i => q24
            (q30.run (q57.run i))) q68 (@Rep.reidx _ q19 _ g _ (@Rep.reidx _ q19 _ g q24 q25 q30) q57) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ q56 _ q58 q72 q59 :);
            have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj A g q56) _ q73 :); have q75 := (Transfer.tr_eq _ _ (ieval q29 q56) (ieval g q56) _ _ q71 q74 :); (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not
            (q56 ∈ p) _ q67) q75 :) :); have q78 := (Transfer.tr_all _ _ (fun i => i ∉ p → ieval q29 i = ieval g i) (fun i i_1 => ¬q11 (q16.run (q23.run (q30.run i))) i_1 → q31 i i_1 = q24 (q30.run i) i_1) q33 q77 :);
            (Transfer.tr_and _ _ _ _ q55 q78 :) :); have q80 := (@Transfer.tr_ex q23.stage q19 (fun i => q2 (q10.run (q16.run (q23.run i))) → q4 (q10.run (q16.run (q23.run i)))) (fun h =>
            (∀ i ∈ p, ieval h i = ieval f i) ∧ ∀ i ∉ p, ieval h i = ieval g i) (fun i h => (∀ (i_1 : q2 (q10.run (q16.run (q23.run i)))), q11 (q16.run (q23.run i)) i_1 → h i_1 = q17 (q23.run i) i_1) ∧ ∀ (i_1 : q2 (q10.run (q16.run
            (q23.run i)))), ¬q11 (q16.run (q23.run i)) i_1 → h i_1 = q24 i i_1) q28 q79 :); have q83 := (fun (q81 : ShelfModel.Sample) => q0 (q2 (q10.run (q16.run (q23.run q81)))) (q4 (q10.run (q16.run (q23.run q81)))) (q11 (q16.run
            (q23.run q81))) (q17 (q23.run q81)) (q24 q81) :); (Transfer.doneBase q23.stage _ (Transfer.finish _ _ q80 q83) :) :); (Transfer.discharge _ _ q19 _ _ q22 q85 :) :); (Transfer.discharge _ _ q19 _ _ q15 q86 :) :);
            (Transfer.discharge _ _ (IPred I.obj) _ _ q9 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q88 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q90 :)
          exact Transfer.doneClose _ _ q92); clear A p z f g hl hr; intro capture A p f g)
      classical
      exact ⟨fun i => if p i then f i else g i,fun _ h => if_pos h,fun _ h => if_neg h⟩
    refine ⟨h,funext fun i => ?_⟩
    by_cases hi : i ∈ p
    · exact (hl i hi).trans (hf i hi).symm
    · exact (hr i hi).trans (hg i hi).symm

/-- Internal dynamic type for values of varying type. -/
abbrev Dyn := fixed GermKit.D

def ibox {A : Obj.{u}} (x : A) : Dyn.{u} :=
  Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type u) × (delta% ρ.2)) (fun ρ => GermKit.D) (fun ρ => { type := (delta% (delta% ρ.1).2), val := (delta% ρ.2) }) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => (delta% ρ.2)) A
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) x) Dyn (by
      (set_option backward.isDefEq.respectTransparency false in
       have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage x q5) =>
         have q7 := (@Transfer.tr_std q4.stage (Type (u + 1)) GermKit.D :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
         (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) A _ x _ q5 q8 q6 :); have q10 := (Transfer.Prog.fits _ (fun ρ => GermKit.D) (fun ρ => { type := ρ.1.2, val := ρ.2 }) _ Dyn _ q9 q7 :);
         (Transfer.doneBase q4.stage _ q10 :) :); (Transfer.discharge _ _ _ _ _ q3 q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q12 :)
       exact Transfer.doneClose _ _ q14))

theorem ibox_inj {A : Obj.{u}} {x y : A} : ibox x = ibox y → x = y := by
  (suffices q0 : ∀ {A : Type u} {x y : A}, { type := A, val := x : GermKit.D.{u} } = { type := A, val := y } → x = y from (by
      set_option backward.isDefEq.respectTransparency false in
      have q23 := fun (q10 : ShelfModel.Stage) => have q21 := (fun (q11 : ShelfModel.Sample → Type u) (q12 : Rep q10 A q11) => have q20 := (fun (q13 : Reidx q10) (q14 : (i : ShelfModel.Sample) → q11 (q13.run i))
        (q15 : Rep q13.stage x q14) => have q16 := (@Transfer.tr_std q13.stage (Type (u + 1)) GermKit.D :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q11 (q13.run i))
        (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q12 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) A _ x _ q14 q17 q15 :); have q19 := (Transfer.Prog.fits _ (fun ρ => GermKit.D) (fun ρ =>
        { type := ρ.1.2, val := ρ.2 }) _ Dyn _ q18 q16 :); (Transfer.doneBase q13.stage _ q19 :) :); (Transfer.discharge _ _ _ _ _ q12 q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type (u + 1)) (Type u)) q21 :)
      have q38 := fun (q25 : ShelfModel.Stage) => have q36 := (fun (q26 : ShelfModel.Sample → Type u) (q27 : Rep q25 A q26) => have q35 := (fun (q28 : Reidx q25) (q29 : (i : ShelfModel.Sample) → q26 (q28.run i))
        (q30 : Rep q28.stage y q29) => have q31 := (@Transfer.tr_std q28.stage (Type (u + 1)) GermKit.D :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q26 (q28.run i))
        (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q27 q28) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) A _ y _ q29 q32 q30 :); have q34 := (Transfer.Prog.fits _ (fun ρ => GermKit.D) (fun ρ =>
        { type := ρ.1.2, val := ρ.2 }) _ Dyn _ q33 q31 :); (Transfer.doneBase q28.stage _ q34 :) :); (Transfer.discharge _ _ _ _ _ q27 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 (Type (u + 1)) (Type u)) q36 :)
      have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q49 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage x q5) =>
        have q47 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage y q8) => have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q23) _
        (@Transfer.Prog.models_push _ _ _ A _ x _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ A _ (Rep.reidx q3 q4) q7)) (@Rep.reidx _ A _ x q5 q6 q7)) :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) A _ y _ q8 q39 q9 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q40 :); have q42 := (Transfer.tr_arrow _ _ _ _ (Transfer.tr_eq _ _ (ibox x)
        (ibox y) _ _ q24 q41) (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q6 q7) q9) :); have q45 := (fun (q43 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run q43))) (q5 (q7.run q43)) (q8 q43) :); (Transfer.doneBase q7.stage _
        (Transfer.finish _ _ q42 q45) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q47 :) :); (Transfer.discharge _ _ _ _ _ q3 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q50 :)
      exact Transfer.doneClose _ _ q52); clear A x y; intro A x y)
  exact fun h => GermKit.dyn_inj h

instance (A : Obj.{u}) : Law A (internalSpace Dyn.{u}) := ⟨ibox⟩

instance (A : Obj) : AllLegal A :=
  ⟨fun x I => isInternal_const I (ibox x)⟩


theorem plot_internal {I : Probe} {A : Obj.{u}} (x : I → A) :
    Plot x ↔ IsInternal x := by
  change IsInternal (fun i => ibox (x i)) ↔ _
  constructor
  · rintro ⟨g,hg⟩
    have h : ∀ i, ∃ a : A, ibox a = g i := fun i => ⟨x i,congrFun hg i⟩
    obtain ⟨f,hf⟩ : ∃ f : I ⟶ᵢ A, ∀ i, ibox (f i) = g i := by
      (suffices q0 : ∀ (capture : Type 3) {A : Type u} (g : capture → GermKit.D), (∀ (i : capture), ∃ (a : A), { type := A, val := a } = g i) → ∃ (f : capture → A), ∀ (i : capture), { type := A, val := f i } = g i from (by
          set_option backward.isDefEq.respectTransparency false in
          have q106 := fun (q1 : ShelfModel.Stage) => have q104 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I.obj q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ q2
            (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type (u + 1)) (GermKit.U.standard (Type (u + 1))) _ Dyn _ (fun i => GermKit.D) q6 (@Transfer.tr_std q1 (Type (u + 1)) GermKit.D) :);
            have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q102 := (fun (q4 : ShelfModel.Sample → Type u) (q5 : Rep q1 A q4) => have q100 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2
            (@Reidx.run q1 q9 i) → GermKit.D.{u}) (q11 : Rep q9.stage g q10) => have q46 := (fun (q12 : Obj.El I.obj) (q13 : Reidx q9.stage) (q14 : (i : ShelfModel.Sample) → q2 (q9.run (q13.run i))) (q15 : Rep q13.stage q12 q14) =>
            have q44 := (fun (q16 : Obj.El A) (q17 : Reidx q13.stage) (q18 : (i : ShelfModel.Sample) → q4 (q9.run (q13.run (q17.run i)))) (q19 : Rep q17.stage q16 q18) => have q33 := (fun (q20 : ShelfModel.Stage) => have q31 := (fun
            (q21 : ShelfModel.Sample → Type u) (q22 : Rep q20 A q21) => have q30 := (fun (q23 : Reidx q20) (q24 : (i : ShelfModel.Sample) → q21 (q23.run i)) (q25 : Rep q23.stage q16 q24) => have q26 := (@Transfer.tr_std q23.stage (Type
            (u + 1)) GermKit.D :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q21 (q23.run i)) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q22 q23) :);
            have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) A _ q16 _ q24 q27 q25 :); have q29 := (Transfer.Prog.fits _ (fun ρ => GermKit.D) (fun ρ => { type := ρ.1.2, val := ρ.2 }) _ Dyn _ q28 q26 :);
            (Transfer.doneBase q23.stage _ q29 :) :); (Transfer.discharge _ _ _ _ _ q22 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type (u + 1)) (Type u)) q31 :) :); have q34 := (Transfer.Prog.models_push _
            (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q4 (q9.run (q13.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q13) q17) :);
            have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) A _ q16 _ q18 q34 q19 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
            (GermKit.U.standard (Type 3)) _ I.obj _ (fun i => q2 (q9.run (q13.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q13) q17) :); have q38 := (@Transfer.tr_std q17.stage (Type
            (u + 1)) GermKit.D :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type (u + 1)) (GermKit.U.standard (Type (u + 1))) _ Dyn _ (fun i => GermKit.D) q37 q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
            (Arr.{3, u + 1} (Probe.obj I) Dyn.{u}) _ g _ (fun i => q10 (q13.run (q17.run i))) q39 (Rep.reidx (Rep.reidx q11 q13) q17) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ q12 _ (fun i => q14
            (q17.run i)) q40 (Rep.reidx q15 q17) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj Dyn g q12) _ q41 :); (Transfer.tr_eq _ _ (ibox q16) (ieval g q12) _ _ q36 q42 :) :); (Transfer.tr_ex _ _ (fun a =>
            ibox a = ieval g q12) (fun i a => { type := q4 (q9.run (q13.run i)), val := a } = q10 (q13.run i) (q14 i)) (Rep.reidx (Rep.reidx q5 q9) q13) q44 :) :); have q47 := (Transfer.tr_all _ _ (fun (i : Obj.El I.obj) =>
            ∃ (a : Obj.El A), ibox a = ieval g i) (fun i i_1 => ∃ a, { type := q4 (q9.run i), val := a } = q10 i i_1) (Rep.reidx q3 q9) q46 :); have q99 := (fun (q48 : Reidx q9.stage) (q49 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q9.run
            (q48.run i))), ∃ a, { type := q4 (q9.run (q48.run i)), val := a } = q10 (q48.run i) i_1) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ (fun i => q2 (q9.run (q48.run i)))
            (@Transfer.Prog.models_empty q48.stage) (Rep.reidx (Rep.reidx q3 q9) q48) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q4 (q9.run (q48.run i))) q50 (Rep.reidx
            (Rep.reidx q5 q9) q48) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q51 :); have q94 := (fun (q53 : Obj.El (Arr I.obj A)) (q54 : Reidx q48.stage) (q55 : (i : ShelfModel.Sample) → q2 (q9.run (q48.run
            (q54.run i))) → q4 (q9.run (q48.run (q54.run i)))) (q56 : Rep q54.stage q53 q55) => have q92 := (fun (q57 : Obj.El I.obj) (q58 : Reidx q54.stage) (q59 : (i : ShelfModel.Sample) → q2 (q9.run (q48.run (q54.run (q58.run i)))))
            (q60 : Rep q58.stage q57 q59) => have q74 := (fun (q61 : ShelfModel.Stage) => have q72 := (fun (q62 : ShelfModel.Sample → Type u) (q63 : Rep q61 A q62) => have q71 := (fun (q64 : Reidx q61) (q65 : (i : ShelfModel.Sample) → q62
            (q64.run i)) (q66 : Rep q64.stage (ieval q53 q57) q65) => have q67 := (@Transfer.tr_std q64.stage (Type (u + 1)) GermKit.D :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _
            (fun i => q62 (q64.run i)) (@Transfer.Prog.models_empty q64.stage) (Rep.reidx q63 q64) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) A _ (ieval q53 q57) _ q65 q68 q66 :); have q70 := (Transfer.Prog.fits _ (fun ρ =>
            GermKit.D) (fun ρ => { type := ρ.1.2, val := ρ.2 }) _ Dyn _ q69 q67 :); (Transfer.doneBase q64.stage _ q70 :) :); (Transfer.discharge _ _ _ _ _ q63 q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61 (Type
            (u + 1)) (Type u)) q72 :) :); have q75 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q48) q54) q58 :); have q76 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q48) q54) q58 :);
            have q77 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ (fun i => q2 (q9.run (q48.run (q54.run (q58.run i))))) (@Transfer.Prog.models_empty q58.stage) q76 :);
            have q78 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q4 (q9.run (q48.run (q54.run (q58.run i))))) q77 q75 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
            (Arr I.obj A) _ q53 _ (fun i => q55 (q58.run i)) q78 (Rep.reidx q56 q58) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ q57 _ q59 q79 q60 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _
            (@ieval._proof_1 I.obj A q53 q57) _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q4 (q9.run (q48.run (q54.run (q58.run i)))))
            (@Transfer.Prog.models_empty q58.stage) q75 :); have q83 := (@Transfer.Prog.models_push q58.stage ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2) A (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
            (Type u)) Transfer.Prog.empty A) (ieval q53 q57) (fun i => ⟨PUnit.unit, q4 (q9.run (q48.run (q54.run (q58.run i))))⟩) (fun i => q55 (q58.run i) (q59 i)) q82 q81 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _
            (Transfer.doneClose _ _ q74) _ q83 :); have q85 := (@Transfer.tr_std q58.stage (Type (u + 1)) GermKit.D :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type (u + 1)) (GermKit.U.standard (Type (u + 1))) _ Dyn _ (fun i =>
            GermKit.D) q77 q85 :); have q87 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q48) q54) q58 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr.{3, u + 1} (Probe.obj I) Dyn.{u}) _ g _ (fun i => q10 (q48.run
            (q54.run (q58.run i)))) q86 q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ q57 _ q59 q88 q60 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj Dyn g q57) _ q89 :);
            (Transfer.tr_eq _ _ (ibox (ieval q53 q57)) (ieval g q57) _ _ q84 q90 :) :); (Transfer.tr_all _ _ (fun i => ibox (ieval q53 i) = ieval g i) (fun i i_1 => { type := q4 (q9.run (q48.run (q54.run i))), val := q55 i i_1 } = q10
            (q48.run (q54.run i)) i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q48) q54) q92 :) :); have q95 := (@Transfer.tr_ex q48.stage (Arr I.obj A) (fun i => q2 (q9.run (q48.run i)) → q4 (q9.run (q48.run i))) (fun f =>
            ∀ (i : Obj.El I.obj), ibox (ieval f i) = ieval g i) (fun i f => ∀ (i_1 : q2 (q9.run (q48.run i))), { type := q4 (q9.run (q48.run i)), val := f i_1 } = q10 (q48.run i) i_1) q52 q94 :); have q97 := (fun
            (q96 : ShelfModel.Sample) => q0 _ _ (q49 q96) :); (Transfer.doneBase q48.stage _ (Transfer.finish _ _ q95 q97) :) :); (Transfer.dischargeProof _ _ _ h _ q47 q99 :) :); (Transfer.discharge _ _
            (Arr.{3, u + 1} (Probe.obj I) Dyn.{u}) _ _ q8 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q102 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q104 :)
          exact Transfer.doneClose _ _ q106); clear A x g hg h; intro capture A g h)
      choose f hf using h
      exact ⟨f,hf⟩
    exact ⟨f,funext fun i => ibox_inj ((congrFun hg i).trans (hf i).symm)⟩
  · intro h
    apply IsInternal.comp _ h
    refine ⟨(Transfer.Prog.read ((_ : PUnit.{1}) × Type u) (fun ρ => (delta% ρ.2) → GermKit.D) (fun ρ => GermKit.D.mk (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A)
      (Arr A Dyn) (by
                (set_option backward.isDefEq.respectTransparency false in
                 have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q2
                   (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun (ρ : @Sigma.{0, u + 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => ρ.2 → GermKit.D.{u}) (fun ρ => GermKit.D.mk ρ.2) _
                   (Arr.{u, u + 1} A Dyn.{u}) _ q4 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q4 (@Transfer.tr_std q1 (Type (u + 1)) _))) :); (Transfer.doneBase q1 _ q5 :) :);
                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q6 :)
                 exact Transfer.doneClose _ _ q8))),funext ?_⟩
    (suffices q0 : ∀ {A : Type u} (x : A), { type := A, val := x : GermKit.D.{u} } = { type := A, val := x } from (by
        set_option backward.isDefEq.respectTransparency false in
        have q32 := fun (q25 : ShelfModel.Stage) => have q30 := (fun (q26 : ShelfModel.Sample → Type u) (q27 : Rep q25 A q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q26
          (@Transfer.Prog.models_empty q25) q27 :); have q29 := (Transfer.Prog.fits _ (fun (ρ : @Sigma.{0, u + 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => ρ.2 → GermKit.D.{u}) (fun ρ => GermKit.D.mk ρ.2) _
          (Arr.{u, u + 1} A Dyn.{u}) _ q28 (@Transfer.Prog.rep_readType q25 _ _ _ _ (@Transfer.Prog.models_push q25 _ _ _ _ _ _ _ q28 (@Transfer.tr_std q25 (Type (u + 1)) _))) :); (Transfer.doneBase q25 _ q29 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 (Type (u + 1)) (Type u)) q30 :)
        have q33 := Transfer.doneClose _ _ q32
        let q34 := Transfer.Prog.read ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → GermKit.D) (fun ρ => GermKit.D.mk ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) (Arr A Dyn) q33
        have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q41 := (fun (q4 : Obj.El A) (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → q2 (q5.run i))
          (q7 : Rep q5.stage q4 q6) => have q21 := (fun (q8 : ShelfModel.Stage) => have q19 := (fun (q9 : ShelfModel.Sample → Type u) (q10 : Rep q8 A q9) => have q18 := (fun (q11 : Reidx q8) (q12 : (i : ShelfModel.Sample) → q9 (q11.run i))
          (q13 : Rep q11.stage q4 q12) => have q14 := (@Transfer.tr_std q11.stage (Type (u + 1)) GermKit.D :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q9 (q11.run i))
          (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q10 q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) A _ q4 _ q12 q15 q13 :); have q17 := (Transfer.Prog.fits _ (fun ρ => GermKit.D) (fun ρ =>
          { type := ρ.1.2, val := ρ.2 }) _ Dyn _ q16 q14 :); (Transfer.doneBase q11.stage _ q17 :) :); (Transfer.discharge _ _ _ _ _ q10 q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 (Type (u + 1)) (Type u)) q19 :) :);
          have q22 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q23 := (Transfer.Prog.models_push _
          (fun ρ => ρ.2) A _ q4 _ q6 q22 q7 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q21) _ q23 :); have q35 := (@Transfer.tr_std q5.stage (Type (u + 1)) GermKit.D :);
          have q36 := (Transfer.Prog.models_push _ (fun ρ => Type (u + 1)) (GermKit.U.standard (Type (u + 1))) _ Dyn _ (fun i => GermKit.D) q22 q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
          (Arr.{u, u + 1} A Dyn.{u}) _ q34 _ (fun i => GermKit.D.mk (q2 (q5.run i))) q36 (Transfer.Prog.rep_read _ _ _ _ _ q33 _ q22) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q4 _ q6 q37 q7 :);
          have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A Dyn q34 q4) _ q38 :); (Transfer.tr_eq _ _ (ibox q4) (ieval q34 q4) _ _ q24 q39 :) :); have q42 := (@Transfer.tr_all q1 A q2 (fun x => ibox x = ieval q34 x) (fun
          (i : ShelfModel.Sample) (x : q2 i) => { type := q2 i, val := x : GermKit.D.{u} } = { type := q2 i, val := x }) q3 q41 :); have q44 := (Transfer.finish _ _ q42 (fun (q43 : ShelfModel.Sample) => @q0 (q2 q43)) :);
          (Transfer.doneBase q1 _ q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q45 :)
        exact Transfer.doneClose _ _ q47); clear A x h; intro A)
    intro
    rfl

theorem Plot.internal {I : Probe} {A : Obj.{u}} {x : I → A}
    (h : Plot x) : IsInternal x :=
  (plot_internal x).mp h

theorem plot_arr {I : Probe} {A : Obj.{u}} (x : I ⟶ᵢ A) :
    Plot (fun i => x i) :=
  (plot_internal _).mpr (isInternal_arr x)

theorem plot_id (I : Probe) : Plot (fun i : I => i) :=
  (plot_internal _).mpr ⟨iid I, funext fun _ => (iid_apply ..).symm⟩


theorem IsInternal.legal {A : Obj.{u}} {B : Obj.{v}} {f : A → B}
    (hf : IsInternal f) : Legal f :=
  legal_fun fun _ _ hx => (plot_internal _).mpr (hf.comp hx.internal)

theorem plot_iff_legal {I : Probe} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
    {x : ∀ i, α i} : Plot x ↔ Legal x := by
  constructor
  · intro h
    apply legal_fun
    intro J r hr
    obtain ⟨r,rfl⟩ := hr.internal
    exact h.reindex r
  · exact fun h => h.map (plot_id I)

theorem Plot.asLegal {I : Probe} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
    {x : ∀ i, α i} (h : Plot x) : Legal x :=
  plot_iff_legal.mp h

theorem Testable.exists_retract {A : Obj} [h : Testable A] :
    ∃ (I : Probe) (r : I ⟶ᵢ A) (s : A ⟶ᵢ I), ∀ a, r (s a) = a := by
  obtain ⟨ha,h⟩ := h
  obtain ⟨I,fin,eq,b⟩ : ∃ I : Obj.{3}, HFinite I ∧ hcard I = hcard A ∧
      ∃ (r : I ⟶ᵢ A) (s : A ⟶ᵢ I), ∀ a, r (s a) = a := by
    (suffices q0 : ∀ {A : Type u_1}, Finite A → ∃ (I : Type 3), Finite I ∧ Nat.card I = Nat.card A ∧ ∃ (r : I → A) (s : A → I), ∀ (a : A), r (s a) = a from (by
        set_option backward.isDefEq.respectTransparency false in
        have q59 := fun (q1 : ShelfModel.Stage) => have q57 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 A q2) => have q4 := (Transfer.tr_fact (IsHFinite A) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q56 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q52 := (fun (q7 : Obj) (q8 : Reidx q5.stage)
          (q9 : ShelfModel.Sample → Type 3) (q10 : Rep q8.stage q7 q9) => have q11 := (Transfer.tr_fact (IsHFinite q7) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q7 _ q9
          (@Transfer.Prog.models_empty _) q10)) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q7 _ q9 (@Transfer.Prog.models_empty q8.stage) q10 :);
          have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q7) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _ (fun i => q2 (q5.run (q8.run i)))
          (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q5) q8) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 A) _ q14 :); have q16 := (Transfer.tr_eq _ _ (hcard q7) (hcard A) _ _ q13 q15 :);
          have q49 := (fun (q17 : Obj.El (Arr q7 A)) (q18 : Reidx q8.stage) (q19 : (i : ShelfModel.Sample) → q9 (q18.run i) → q2 (q5.run (q8.run (q18.run i)))) (q20 : Rep q18.stage q17 q19) => have q21 := (Transfer.Prog.models_push _
          (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _ (fun i => q2 (q5.run (q8.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q18) :);
          have q22 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q7 _ (fun i => q9 (q18.run i)) q21 (Rep.reidx q10 q18) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :);
          have q47 := (fun (q24 : Obj.El (Arr A q7)) (q25 : Reidx q18.stage) (q26 : (i : ShelfModel.Sample) → q2 (q5.run (q8.run (q18.run (q25.run i)))) → q9 (q18.run (q25.run i))) (q27 : Rep q25.stage q24 q26) => have q28 := (Rep.reidx
          (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q18) q25 :); have q45 := (fun (q29 : Obj.El A) (q30 : Reidx q25.stage) (q31 : (i : ShelfModel.Sample) → q2 (q5.run (q8.run (q18.run (q25.run (q30.run i))))))
          (q32 : Rep q30.stage q29 q31) => have q33 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q18) q25) q30 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q7 _ (fun i => q9 (q18.run (q25.run
          (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _ (fun i => q2 (q5.run (q8.run (q18.run (q25.run (q30.run i)))))) q34
          (@Rep.reidx _ _ _ A _ q28 q30) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q7 A) _ q17 _ (fun i => q19 (q25.run (q30.run i))) q35 (@Rep.reidx _ _ _ q17 _ (@Rep.reidx _ _ _ q17 q19 q20 q25) q30) :);
          have q37 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _ (fun i => q2 (q5.run (q8.run (q18.run (q25.run (q30.run i)))))) (@Transfer.Prog.models_empty q30.stage)
          (@Rep.reidx _ _ _ A _ q28 q30) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q7 _ (fun i => q9 (q18.run (q25.run (q30.run i)))) q37 q33 :); have q39 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.2 → ρ.2) (Arr A q7) _ q24 _ (fun i => q26 (q30.run i)) q38 (Rep.reidx q27 q30) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q29 _ q31 q39 q32 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 A q7 q24 q29) _ q40 :); have q42 := (@Transfer.Prog.models_push q30.stage ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type u_1) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q7 (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type 3) × Type u_1) (fun ρ => ρ.1.2 → ρ.2) (Arr q7 A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3)
          (GermKit.U.standard (Type 3)) Transfer.Prog.empty q7) A) q17) (ieval q24 q29) (fun i => ⟨⟨⟨PUnit.unit, q9 (q18.run (q25.run (q30.run i)))⟩, q2 (q5.run (q8.run (q18.run (q25.run (q30.run i)))))⟩, q19 (q25.run (q30.run i))⟩)
          (fun i => q26 (q30.run i) (q31 i)) q36 q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q7 A q17 (ieval q24 q29)) _ q42 :); (Transfer.tr_eq _ _ (ieval q17 (ieval q24 q29)) _ _ _ q43 q32 :) :);
          (@Transfer.tr_all q25.stage A (fun i => q2 (q5.run (q8.run (q18.run (q25.run i))))) (fun a => ieval q17 (ieval q24 a) = a) (fun i a => q19 (q25.run i) (q26 i a) = a) q28 q45 :) :); (@Transfer.tr_ex q18.stage (Arr A q7) (fun i =>
          q2 (q5.run (q8.run (q18.run i))) → q9 (q18.run i)) (fun s => ∀ (a : Obj.El A), ieval q17 (ieval s a) = a) (fun i s => ∀ (a : q2 (q5.run (q8.run (q18.run i)))), q19 i (s a) = a) q23 q47 :) :); have q50 := (@Transfer.tr_ex q8.stage
          (Arr q7 A) (fun i => q9 i → q2 (q5.run (q8.run i))) (fun r => ∃ s, ∀ (a : Obj.El A), ieval r (ieval s a) = a) (fun (i : ShelfModel.Sample) (r : q9 i → q2 (q5.run (q8.run i))) => ∃ (s : q2 (q5.run (q8.run i)) → q9 i), ∀ (a : q2
          (q5.run (q8.run i))), r (s a) = a) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ A _ _ q12 (Rep.reidx (Rep.reidx q3 q5) q8))) q49 :); (Transfer.tr_and _ _ _ _ q11
          (Transfer.tr_and _ _ _ _ q16 q50) :) :); have q53 := (Transfer.tr_ex _ _ (fun (I : Obj) => HFinite I ∧ hcard I = hcard A ∧ ∃ (r : Obj.El (Arr I A)) (s : Obj.El (Arr A I)), ∀ (a : Obj.El A), ieval r (ieval s a) = a) (fun
          (i : ShelfModel.Sample) (I : Type 3) => Finite I ∧ Nat.card I = Nat.card (q2 (q5.run i)) ∧ ∃ (r : I → q2 (q5.run i)) (s : q2 (q5.run i) → I), ∀ (a : q2 (q5.run i)), r (s a) = a) (@Transfer.tr_std q5.stage (Type 4)
          (Type 3)) q52 :); have q55 := (Transfer.finish _ _ q53 (fun (q54 : ShelfModel.Sample) => q0 (q6 q54)) :); (Transfer.doneBase q5.stage _ q55 :) :); (Transfer.dischargeProof _ _ _ ha _ q4 q56 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q57 :)
        exact Transfer.doneClose _ _ q59); clear A ha h; intro A ha)
    let := Fintype.ofFinite A
    let e : A ≃ ULift.{3} (Fin (Fintype.card A)) := (Fintype.equivFin A).trans Equiv.ulift.symm
    exact ⟨_,inferInstance,Nat.card_congr e.symm,e.symm,e,e.left_inv⟩
  exact ⟨⟨I,fin,eq ▸ h⟩,b⟩

theorem Legal.internal {A : Obj.{u}} {B : Obj.{v}} [Testable A] {f : A → B}
    (h : Legal f) : IsInternal f := by
  obtain ⟨I,r,s,e⟩ := Testable.exists_retract (A := A)
  have := (h.map (plot_arr r)).internal.comp (isInternal_arr s)
  simpa [e] using this


instance : Law Prop (internalSpace (fixed Prop)) := ⟨std⟩

instance : AllLegal Prop := ⟨fun p I => isInternal_const I (std p)⟩

def IsPredicate {A : Obj} (p : A → Prop) : Prop :=
  ∃ q : IPred A, ∀ a, p a ↔ a ∈ q

theorem predicate_iff {A : Obj} (p : A → Prop) :
    IsPredicate p ↔ IsInternal (fun a => std (p a)) := by
  constructor
  · rintro ⟨q,h⟩
    exact ⟨q,funext fun a => truth_ext ((truth_std _).trans (h a))⟩
  · rintro ⟨q,h⟩
    exact ⟨q,fun a => (truth_std _).symm.trans
      (iff_of_eq (congrArg Truth (congrFun h a)))⟩

theorem plot_prop {I : Probe} (p : I → Prop) :
    Plot p ↔ IsPredicate p :=
  (predicate_iff p).symm

theorem legal_std_prop : Legal (fun p : Prop => std p) :=
  legal_fun fun _ _ h => (plot_internal _).mpr h

theorem legal_truth : Legal Truth :=
  legal_fun fun _ x h =>
    show IsInternal (fun i => std (Truth (x i))) from by simpa using h.internal


theorem Legal.predicate {A : Obj} [Testable A] {p : A → Prop} (h : Legal p) :
    IsPredicate p :=
  (predicate_iff p).mpr <| Legal.internal <|
    legal_fun fun _ _ hx => legal_std_prop.map (h.map hx)

theorem IsPredicate.legal {A : Obj} {p : A → Prop} (h : IsPredicate p) : Legal p :=
  legal_fun fun _ _ hx => ((predicate_iff p).mp h).comp hx.internal


theorem plot_ibox {I : Probe} {A : I → Obj} {x : ∀ i, A i} (h : Plot x) :
    Plot (fun i => ibox (x i)) :=
  (plot_internal _).mpr h

theorem Legal.dinternal {A : Obj.{u}} [Testable A] {B : A ⟶ᵢ fixed (Type v)}
    {x : ∀ a, B a} (h : Legal x) :
    ∃ g : DArr B, x = g := by
  have hx : Legal (fun a => ibox (x a)) :=
    legal_fun fun _ _ hr => plot_ibox (h.map hr)
  obtain ⟨f,hf⟩ := hx.internal
  have t : ∀ a, ∃ y : B a, ibox y = f a := fun a => ⟨x a,congrFun hf a⟩
  obtain ⟨g,hg⟩ : ∃ g : DArr B, ∀ a, ibox (g a) = f a := by
    (suffices q0 : ∀ {A : Type u} {B : A → Type v} (f : A → GermKit.D), (∀ (a : A), ∃ (y : B a), { type := B a, val := y } = f a) → ∃ (g : (x : A) → B x), ∀ (a : A), { type := B a, val := g a } = f a from (by
        set_option backward.isDefEq.respectTransparency false in
        let q10 := Arr A (fixed (Type v))
        have q130 := fun (q1 : ShelfModel.Stage) => have q128 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q4 (@Transfer.tr_std q1 (Type (v + 1))
          (Type v)) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q127 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Type v) (q9 : Rep q7.stage B q8) =>
          have q11 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q12 := (@Transfer.tr_std q7.stage (Type
          (v + 1)) GermKit.D :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ Dyn _ (fun i => GermKit.D) q11 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q13 :); have q125 := (fun (q15 : Reidx q7.stage) (q16 : (i : ShelfModel.Sample) → q2 (@Reidx.run q1 q7 (@Reidx.run (@Reidx.stage q1 q7) q15 i)) → GermKit.D.{v}) (q17 : Rep q15.stage f q16) => have q65 := (fun
          (q18 : Obj.El A) (q19 : Reidx q15.stage) (q20 : (i : ShelfModel.Sample) → q2 (q7.run (q15.run (q19.run i)))) (q21 : Rep q19.stage q18 q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
          (Type u)) _ A _ (fun i => q2 (q7.run (q15.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q15) q19) :); have q23 := (@Transfer.tr_std q19.stage (Type (v + 1)) (Type v) :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q22 q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ B _
          (fun i => q8 (q15.run (q19.run i))) q24 (Rep.reidx (Rep.reidx q9 q15) q19) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q18 _ q20 q25 q21 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A
          (fixed (Type v)) B q18) _ q26 :); let q29 := (ieval B q18 :); have q63 := (fun (q28 : Obj.El q29) (q30 : Reidx q19.stage) (q31 : (i : ShelfModel.Sample) → q8 (q15.run (q19.run (q30.run i))) (q20 (q30.run i)))
          (q32 : Rep q30.stage q28 q31) => have q46 := (fun (q33 : ShelfModel.Stage) => have q44 := (fun (q34 : ShelfModel.Sample → Type v) (q35 : Rep q33 q29 q34) => have q43 := (fun (q36 : Reidx q33) (q37 : (i : ShelfModel.Sample) → q34
          (q36.run i)) (q38 : Rep q36.stage q28 q37) => have q39 := (@Transfer.tr_std q36.stage (Type (v + 1)) GermKit.D :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ q29 _ (fun i => q34
          (q36.run i)) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx q35 q36) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) q29 _ q28 _ q37 q40 q38 :); have q42 := (Transfer.Prog.fits _ (fun ρ => GermKit.D) (fun ρ =>
          { type := ρ.1.2, val := ρ.2 }) _ Dyn _ q41 q39 :); (Transfer.doneBase q36.stage _ q42 :) :); (Transfer.discharge _ _ _ _ _ q35 q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33 (Type (v + 1)) (Type v)) q44 :) :);
          have q47 := (@Transfer.tr_std q30.stage (Type (v + 1)) (Type v) :); have q48 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q15) q19) q30 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
          (Type u)) _ A _ (fun i => q2 (q7.run (q15.run (q19.run (q30.run i))))) (@Transfer.Prog.models_empty q30.stage) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed
          (Type v)) _ (fun i => Type v) q49 q47 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ B _ (fun i => q8 (q15.run (q19.run (q30.run i)))) q50 (Rep.reidx (Rep.reidx (Rep.reidx q9 q15) q19) q30) :);
          have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q18 _ (fun i => q20 (q30.run i)) q51 (Rep.reidx q21 q30) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed (Type v)) B q18) _ q52 :);
          have q54 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ q29 _ (fun i => q8 (q15.run (q19.run (q30.run i))) (q20 (q30.run i))) (@Transfer.Prog.models_empty q30.stage) q53 :);
          have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) q29 _ q28 _ q31 q54 q32 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q46) _ q55 :); have q57 := (@Transfer.tr_std q30.stage (Type
          (v + 1)) GermKit.D :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ Dyn _ (fun i => GermKit.D) q49 q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
          (Arr.{u, v + 1} A Dyn.{v}) _ f _ (fun i => q16 (q19.run (q30.run i))) q58 (Rep.reidx (Rep.reidx q17 q19) q30) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q18 _ (fun i => q20 (q30.run i)) q59
          (Rep.reidx q21 q30) :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A Dyn f q18) _ q60 :); (Transfer.tr_eq _ _ (ibox q28) (ieval f q18) _ _ q56 q61 :) :); (@Transfer.tr_ex q19.stage q29 (fun i => q8 (q15.run
          (q19.run i)) (q20 i)) (fun y => ibox y = ieval f q18) (fun i y => { type := q8 (q15.run (q19.run i)) (q20 i), val := y } = q16 (q19.run i) (q20 i)) q27 q63 :) :); have q66 := (Transfer.tr_all _ _ (fun (a : Obj.El A) =>
          ∃ (y : Obj.El (ieval B a)), ibox y = ieval f a) (fun i a => ∃ y, { type := q8 (q15.run i) a, val := y } = q16 i a) (Rep.reidx (Rep.reidx q3 q7) q15) q65 :); have q124 := (fun (q67 : Reidx q15.stage)
          (q68 : ∀ (i : ShelfModel.Sample) (a : q2 (q7.run (q15.run (q67.run i)))), ∃ y, { type := q8 (q15.run (q67.run i)) a, val := y } = q16 (q67.run i) a) => have q69 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
          (Type u)) _ A _ (fun i => q2 (q7.run (q15.run (q67.run i)))) (@Transfer.Prog.models_empty q67.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q15) q67) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q10 _ B _
          (fun i => q8 (q15.run (q67.run i))) q69 (Rep.reidx (Rep.reidx q9 q15) q67) :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => (x : ρ.1.2) → ρ.2 x) _ _ q70 :); have q119 := (fun (q72 : Obj.El (DArr B)) (q73 : Reidx q67.stage)
          (q74 : (i : ShelfModel.Sample) → (x : q2 (q7.run (q15.run (q67.run (q73.run i))))) → q8 (q15.run (q67.run (q73.run i))) x) (q75 : Rep q73.stage q72 q74) => have q76 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q7) q15) q67) q73 :); have q117 := (fun (q77 : Obj.El A) (q78 : Reidx q73.stage) (q79 : (i : ShelfModel.Sample) → q2 (q7.run (q15.run (q67.run (q73.run (q78.run i)))))) (q80 : Rep q78.stage q77 q79) =>
          let q84 := (ieval B q77 :); have q95 := (fun (q81 : ShelfModel.Stage) => have q93 := (fun (q82 : ShelfModel.Sample → Type v) (q83 : Rep q81 q84 q82) => have q92 := (fun (q85 : Reidx q81) (q86 : (i : ShelfModel.Sample) → q82
          (q85.run i)) (q87 : Rep q85.stage (deval q72 q77) q86) => have q88 := (@Transfer.tr_std q85.stage (Type (v + 1)) GermKit.D :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ q84 _
          (fun i => q82 (q85.run i)) (@Transfer.Prog.models_empty q85.stage) (Rep.reidx q83 q85) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) q84 _ (deval q72 q77) _ q86 q89 q87 :); have q91 := (Transfer.Prog.fits _ (fun ρ =>
          GermKit.D) (fun ρ => { type := ρ.1.2, val := ρ.2 }) _ Dyn _ q90 q88 :); (Transfer.doneBase q85.stage _ q91 :) :); (Transfer.discharge _ _ _ _ _ q83 q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81 (Type (v + 1))
          (Type v)) q93 :) :); have q96 := (@Transfer.tr_std q78.stage (Type (v + 1)) (Type v) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q7.run (q15.run (q67.run
          (q73.run (q78.run i)))))) (@Transfer.Prog.models_empty q78.stage) (@Rep.reidx _ _ _ A _ q76 q78) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _
          (fun i => Type v) q97 q96 :); have q99 := (Rep.reidx (@Rep.reidx _ q10 _ B _ (Rep.reidx (Rep.reidx q9 q15) q67) q73) q78 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ B _ (fun i => q8 (q15.run (q67.run
          (q73.run (q78.run i))))) q98 q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q77 _ q79 q100 q80 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed (Type v)) B q77) _ q101 :);
          have q103 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ q84 _ (fun i => q8 (q15.run (q67.run (q73.run (q78.run i)))) (q79 i)) (@Transfer.Prog.models_empty q78.stage) q102 :);
          have q104 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q10 _ B _ (fun i => q8 (q15.run (q67.run (q73.run (q78.run i))))) q97 q99 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => (x : ρ.1.2) → ρ.2 x)
          (DArr B) _ q72 _ (fun i => q74 (q78.run i)) q104 (Rep.reidx q75 q78) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q77 _ q79 q105 q80 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _
          (@deval._proof_1 A B q72 q77) _ q106 :); have q108 := (@Transfer.Prog.models_push q78.stage ((_ : PUnit.{1}) × Type v) (fun ρ => ρ.2) q84 (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) (GermKit.U.standard
          (Type v)) Transfer.Prog.empty q84) (deval q72 q77) (fun i => ⟨PUnit.unit, q8 (q15.run (q67.run (q73.run (q78.run i)))) (q79 i)⟩) (fun i => q74 (q78.run i) (q79 i)) q103 q107 :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q95) _ q108 :); have q110 := (@Transfer.tr_std q78.stage (Type (v + 1)) GermKit.D :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ Dyn _ (fun i =>
          GermKit.D) q97 q110 :); have q112 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q16 q17 q67) q73) q78 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr.{u, v + 1} A Dyn.{v}) _ f _ (fun i => q16
          (q67.run (q73.run (q78.run i)))) q111 q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q77 _ q79 q113 q80 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A Dyn f q77) _ q114 :);
          (Transfer.tr_eq _ _ (ibox (deval q72 q77)) (ieval f q77) _ _ q109 q115 :) :); (Transfer.tr_all _ _ (fun a => ibox (deval q72 a) = ieval f a) (fun i a => { type := q8 (q15.run (q67.run (q73.run i))) a, val := q74 i a } = q16
          (q67.run (q73.run i)) a) q76 q117 :) :); have q120 := (@Transfer.tr_ex q67.stage (DArr B) (fun i => (x : q2 (q7.run (q15.run (q67.run i)))) → q8 (q15.run (q67.run i)) x) (fun g => ∀ (a : Obj.El A), ibox (deval g a) = ieval f a)
          (fun i g => ∀ (a : q2 (q7.run (q15.run (q67.run i)))), { type := q8 (q15.run (q67.run i)) a, val := g a } = q16 (q67.run i) a) q71 q119 :); have q122 := (fun (q121 : ShelfModel.Sample) => q0 _ (q68 q121) :);
          (Transfer.doneBase q67.stage _ (Transfer.finish _ _ q120 q122) :) :); (Transfer.dischargeProof _ _ _ t _ q66 q124 :) :); (Transfer.discharge _ _ (Arr.{u, v + 1} A Dyn.{v}) _ _ q14 q125 :) :);
          (Transfer.discharge _ _ q10 _ _ q6 q127 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q128 :)
        exact Transfer.doneClose _ _ q130); rename_i qc0; clear A qc0 B x h hx f hf t; intro A B f t)
    choose g hg using t
    exact ⟨g,hg⟩
  exact ⟨g,funext fun a => ibox_inj ((congrFun hf a).trans (hg a).symm)⟩

-- For automation
theorem legal_auto {α : Sort u} {S : Space} [Law α S] [AllLegal α]
    (x : α) : Legal x := legal_all x

end OAI.NumberTheory.RankCircuits.NSA
