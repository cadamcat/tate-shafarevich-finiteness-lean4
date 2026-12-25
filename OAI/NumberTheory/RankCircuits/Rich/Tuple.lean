-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Rich.Hoist

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w

/-- The generic pullbacks after a split. -/
theorem split_after {I J : Obj.{3}} (p : IPred I) {M : ∀ {K : Obj.{3}}, (K → I) → Prop}
    (l : ∀ {K : Obj.{3}} (r : K → ISub p), IsInternal r → M (fun k => ival (r k)))
    (r : ∀ {K : Obj.{3}} (r : K → ISub (otherSide p)), IsInternal r → M (fun k => ival (r k)))
    {f : J → I} (hf : IsInternal f) :
    ∃ q : IPred J, M (fun k : ISub q => f (ival k)) ∧
                    M (fun k : ISub (otherSide q) => f (ival k)) := by
  obtain ⟨f,rfl⟩ := hf
  refine ⟨icomp p f,?_,?_⟩
  · obtain ⟨v,e⟩ : ∃ v : ISub (icomp p f) ⟶ᵢ ISub p, ∀ j, ival (v j) = f (ival j) := by
      (suffices q0 : ∀ {J I : Type 3} (p : I → Prop) (f : J → I), ∃ (v : Subtype (p ∘ f) → Subtype p), ∀ (j : Subtype (p ∘ f)), (v j).val = f j.val from (by
          set_option backward.isDefEq.respectTransparency false in
          let q26 := ISub (icomp p f)
          let q31 := Arr q26 (ISub p)
          have q86 := fun (q1 : ShelfModel.Stage) => have q84 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 J q2) => have q82 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 I q4) => have q6 := (Transfer.Prog.models_push _
            (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q6
            (@Transfer.tr_std q1 Type Prop) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q81 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q4 (q9.run i) → Prop) (q11 : Rep q9.stage p q10) =>
            have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _
            (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q80 := (fun (q15 : Reidx q9.stage)
            (q16 : (i : ShelfModel.Sample) → q2 (q9.run (q15.run i)) → q4 (q9.run (q15.run i))) (q17 : Rep q15.stage f q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => q2
            (q9.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q9) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q9.run
            (q15.run i))) q18 (Rep.reidx (Rep.reidx q5 q9) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q19 (@Transfer.tr_std q15.stage Type Prop) :);
            have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) _ p _ (fun i => q10 (q15.run i)) q20 (Rep.reidx q11 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2)
            (Arr J I) _ f _ q16 q21 q17 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 J I (fixed Prop) p f) _ q22 :); have q24 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop)
            (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty J) (icomp p f) (fun i => ⟨PUnit.unit, q2 (q9.run (q15.run i))⟩) (fun i => q10 (q15.run i) ∘ q16 i) q18 q23 :);
            have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q26 _ (fun i => Subtype (q10 (q15.run i) ∘ q16 i))
            (@Transfer.Prog.models_empty q15.stage) q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ (ISub p) _ (fun i => Subtype (q10 (q15.run i))) q27
            (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q5 q9) q15))
            (Rep.reidx q11 q15))) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); have q74 := (fun (q30 : Obj.El q31) (q32 : Reidx q15.stage) (q33 : (i : ShelfModel.Sample) → Subtype (q10 (q15.run
            (q32.run i)) ∘ q16 (q32.run i)) → Subtype (q10 (q15.run (q32.run i)))) (q34 : Rep q32.stage q30 q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q9.run (q15.run
            (q32.run i)))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q15) q32) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q9.run
            (q15.run (q32.run i)))) q35 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q15) q32) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q36
            (@Transfer.tr_std q32.stage Type Prop) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) _ p _ (fun i => q10 (q15.run (q32.run i))) q37 (Rep.reidx (Rep.reidx q11 q15) q32) :);
            have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr J I) _ f _ (fun i => q16 (q32.run i)) q38 (@Rep.reidx _ _ _ f q16 q17 q32) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 J I
            (fixed Prop) p f) _ q39 :); have q41 := (@Transfer.Prog.models_push q32.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard
            (Type 3)) Transfer.Prog.empty J) (icomp p f) (fun i => ⟨PUnit.unit, q2 (q9.run (q15.run (q32.run i)))⟩) (fun i => q10 (q15.run (q32.run i)) ∘ q16 (q32.run i)) q35 q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Subtype ρ.2) _ _ q41 :); have q72 := (fun (q43 : Obj.El q26) (q44 : Reidx q32.stage) (q45 : (i : ShelfModel.Sample) → Subtype (q10 (q15.run (q32.run (q44.run i))) ∘ q16 (q32.run (q44.run i)))) (q46 : Rep q44.stage q43 q45) =>
            have q47 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q15) q32) q44 :); have q48 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q15) q32) q44 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
            (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q9.run (q15.run (q32.run (q44.run i))))) (@Transfer.Prog.models_empty q44.stage) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
            (Type 3)) _ I _ (fun i => q4 (q9.run (q15.run (q32.run (q44.run i))))) q49 q47 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q50
            (@Transfer.tr_std q44.stage Type Prop) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) _ p _ (fun i => q10 (q15.run (q32.run (q44.run i)))) q51 (@Rep.reidx _ _ _ p _ (Rep.reidx
            (Rep.reidx q11 q15) q32) q44) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr J I) _ f _ (fun i => q16 (q32.run (q44.run i))) q52 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q16 q17 q32) q44) :);
            have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 J I (fixed Prop) p f) _ q53 :); have q55 := (@Transfer.Prog.models_push q44.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty J) (icomp p f) (fun i => ⟨PUnit.unit, q2 (q9.run (q15.run (q32.run (q44.run i))))⟩) (fun i => q10 (q15.run (q32.run
            (q44.run i))) ∘ q16 (q32.run (q44.run i))) q49 q54 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q26 _
            (fun i => Subtype (q10 (q15.run (q32.run (q44.run i))) ∘ q16 (q32.run (q44.run i)))) (@Transfer.Prog.models_empty q44.stage) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _
            (ISub p) _ (fun i => Subtype (q10 (q15.run (q32.run (q44.run i))))) q57 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _
            (@Transfer.Prog.models_empty q44.stage) q47) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx q11 q15) q32) q44))) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q31 _ q30 _ (fun i => q33 (q44.run i)) q58
            (@Rep.reidx _ q31 _ q30 q33 q34 q44) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q26 _ q43 _ q45 q59 q46 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q26 (ISub p) q30 q43) _ q60 :);
            have q62 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q9.run (q15.run (q32.run (q44.run i))))) (@Transfer.Prog.models_empty q44.stage) q47 :); have q63 := (Rep.reidx
            (Rep.reidx (Rep.reidx q11 q15) q32) q44 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ p _ (fun i => q10 (q15.run (q32.run (q44.run i)))) q62 q63 :);
            have q65 := (@Transfer.Prog.models_push q44.stage ((ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (ISub p) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred I)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty I) p) (ieval q30 q43) (fun i => ⟨⟨PUnit.unit, q4 (q9.run (q15.run (q32.run (q44.run i))))⟩, q10 (q15.run (q32.run (q44.run i)))⟩)
            (fun i => q33 (q44.run i) (q45 i)) q64 q61 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I p (ieval q30 q43)) _ q65 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 J (icomp p f) q43) _
            (@Transfer.Prog.models_push _ _ _ q26 _ q43 _ q45 q55 q46) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J I) _ f _ (fun i => q16 (q32.run (q44.run i))) q50 (@Rep.reidx _ _ _ f _
            (@Rep.reidx _ _ _ f q16 q17 q32) q44) :); have q69 := (@Transfer.Prog.models_push q44.stage ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type 3) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) J (Transfer.Prog.push
            ((_ : (_ : PUnit.{1}) × Type 3) × Type 3) (fun ρ => ρ.1.2 → ρ.2) (Arr J I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type 3) (GermKit.U.standard (Type 3)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3)
            (GermKit.U.standard (Type 3)) Transfer.Prog.empty J) I) f) (ival q43) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q15.run (q32.run (q44.run i))))⟩, q4 (q9.run (q15.run (q32.run (q44.run i))))⟩, q16 (q32.run (q44.run i))⟩) (fun i =>
            (q45 i).val) q68 q67 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J I f (ival q43)) _ q69 :); (Transfer.tr_eq _ _ (ival (ieval q30 q43)) (ieval f (ival q43)) _ _ q66 q70 :) :);
            (@Transfer.tr_all q32.stage q26 (fun i => Subtype (q10 (q15.run (q32.run i)) ∘ q16 (q32.run i))) (fun j => ival (ieval q30 j) = ieval f (ival j)) (fun i j => (q33 i j).val = q16 (q32.run i) j.val) q42 q72 :) :);
            have q75 := (@Transfer.tr_ex q15.stage q31 (fun i => Subtype (q10 (q15.run i) ∘ q16 i) → Subtype (q10 (q15.run i))) (fun v => ∀ (j : Obj.El q26), ival (ieval v j) = ieval f (ival j)) (fun i v => ∀ (j : Subtype (q10
            (q15.run i) ∘ q16 i)), (v j).val = q16 i j.val) q29 q74 :); have q78 := (fun (q76 : ShelfModel.Sample) => @q0 (q2 (q9.run (q15.run q76))) (q4 (q9.run (q15.run q76))) (q10 (q15.run q76)) (q16 q76) :);
            (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q75 q78) :) :); (Transfer.discharge _ _ (Arr J I) _ _ q14 q80 :) :); (Transfer.discharge _ _ (IPred I) _ _ q8 q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
            (Type 4) (Type 3)) q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q84 :)
          exact Transfer.doneClose _ _ q86); clear I J p M l r f; intro J I p f); exact ⟨fun j => ⟨_,j.property⟩,fun _ => rfl⟩
    rw [←funext e]
    exact l _ (by (set_option backward.isDefEq.respectTransparency false in
                   have q1 := @RichMeta.boxed_read _ _ _ _ _ _ (@ieval._proof_1 (ISub (icomp p f)) (ISub p) v) (@RichMeta.internal_push _ _ _ _ _ _ (@isInternal_const _ _ _) (@IsInternal.boxed _ _ _ (@IsInternal.id _)))
                   exact @Boxed.internal _ _ (ieval v) q1))
  · obtain ⟨v,e⟩ : ∃ v : ISub (otherSide (icomp p f)) ⟶ᵢ ISub (otherSide p),
        ∀ j, ival (v j) = f (ival j) := by
      (suffices q0 : ∀ {J I : Type 3} (p : I → Prop) (f : J → I), ∃ (v : { i : J // ¬(p ∘ f) i } → { i : I // ¬p i }), ∀ (j : { i : J // ¬(p ∘ f) i }), (v j).val = f j.val from (by
          set_option backward.isDefEq.respectTransparency false in
          let q26 := otherSide (icomp p f)
          let q29 := ISub q26
          let q35 := ISub (otherSide p)
          let q39 := Arr q29 q35
          have q98 := fun (q1 : ShelfModel.Stage) => have q96 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 J q2) => have q94 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 I q4) => have q6 := (Transfer.Prog.models_push _
            (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q6
            (@Transfer.tr_std q1 Type Prop) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q93 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q4 (q9.run i) → Prop) (q11 : Rep q9.stage p q10) =>
            have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _
            (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q92 := (fun (q15 : Reidx q9.stage)
            (q16 : (i : ShelfModel.Sample) → q2 (q9.run (q15.run i)) → q4 (q9.run (q15.run i))) (q17 : Rep q15.stage f q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => q2
            (q9.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q9) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q9.run
            (q15.run i))) q18 (Rep.reidx (Rep.reidx q5 q9) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q19 (@Transfer.tr_std q15.stage Type Prop) :);
            have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) _ p _ (fun i => q10 (q15.run i)) q20 (Rep.reidx q11 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2)
            (Arr J I) _ f _ q16 q21 q17 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 J I (fixed Prop) p f) _ q22 :); have q24 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop)
            (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty J) (icomp p f) (fun i => ⟨PUnit.unit, q2 (q9.run (q15.run i))⟩) (fun i => q10 (q15.run i) ∘ q16 i) q18 q23 :);
            have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 J (icomp p f)) _ q24 :); have q27 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty J) q26 (fun i => ⟨PUnit.unit, q2 (q9.run (q15.run i))⟩) (fun i i_1 => ¬(q10 (q15.run i) ∘ q16 i) i_1) q18 q25 :);
            have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q29 _ (fun i => { i_1 // ¬(q10 (q15.run i) ∘ q16 i) i_1 })
            (@Transfer.Prog.models_empty q15.stage) q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q9.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx
            (Rep.reidx q5 q9) q15) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 I p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q31 (Rep.reidx q11 q15)) :); have q33 := (@Transfer.Prog.models_push q15.stage
            ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty I) (otherSide p) (fun i => ⟨PUnit.unit, q4 (q9.run (q15.run i))⟩)
            (fun i i_1 => ¬q10 (q15.run i) i_1) q31 q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q35 _
            (fun i => { i_1 // ¬q10 (q15.run i) i_1 }) q30 q34 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q86 := (fun (q38 : Obj.El q39) (q40 : Reidx q15.stage)
            (q41 : (i : ShelfModel.Sample) → { i_1 // ¬(q10 (q15.run (q40.run i)) ∘ q16 (q40.run i)) i_1 } → { i_1 // ¬q10 (q15.run (q40.run i)) i_1 }) (q42 : Rep q40.stage q38 q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ =>
            Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q9.run (q15.run (q40.run i)))) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q15) q40) :); have q44 := (Transfer.Prog.models_push _
            (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q9.run (q15.run (q40.run i)))) q43 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q15) q40) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type)
            (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q44 (@Transfer.tr_std q40.stage Type Prop) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) _ p _ (fun i => q10 (q15.run
            (q40.run i))) q45 (Rep.reidx (Rep.reidx q11 q15) q40) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr J I) _ f _ (fun i => q16 (q40.run i)) q46 (@Rep.reidx _ _ _ f q16 q17 q40) :);
            have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 J I (fixed Prop) p f) _ q47 :); have q49 := (@Transfer.Prog.models_push q40.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty J) (icomp p f) (fun i => ⟨PUnit.unit, q2 (q9.run (q15.run (q40.run i)))⟩) (fun i => q10 (q15.run (q40.run i)) ∘ q16
            (q40.run i)) q43 q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 J (icomp p f)) _ q49 :); have q51 := (@Transfer.Prog.models_push q40.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty J) q26 (fun i => ⟨PUnit.unit, q2 (q9.run (q15.run (q40.run i)))⟩) (fun i i_1 => ¬(q10 (q15.run (q40.run i)) ∘ q16
            (q40.run i)) i_1) q43 q50 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q51 :); have q84 := (fun (q53 : Obj.El q29) (q54 : Reidx q40.stage)
            (q55 : (i : ShelfModel.Sample) → { i_1 // ¬(q10 (q15.run (q40.run (q54.run i))) ∘ q16 (q40.run (q54.run i))) i_1 }) (q56 : Rep q54.stage q53 q55) => have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 I p) _
            (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q15) q40) q54))
            (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx q11 q15) q40) q54)) :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q15) q40) q54 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
            (Type 3)) _ I _ (fun i => q4 (q9.run (q15.run (q40.run (q54.run i))))) (@Transfer.Prog.models_empty q54.stage) q58 :); have q60 := (@Transfer.Prog.models_push q54.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred I)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty I) (otherSide p) (fun i => ⟨PUnit.unit, q4 (q9.run (q15.run (q40.run (q54.run i))))⟩) (fun i i_1 => ¬q10 (q15.run (q40.run
            (q54.run i))) i_1) q59 q57 :); have q61 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q15) q40) q54 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q9.run
            (q15.run (q40.run (q54.run i))))) (@Transfer.Prog.models_empty q54.stage) q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q9.run (q15.run (q40.run
            (q54.run i))))) q62 q58 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q63 (@Transfer.tr_std q54.stage Type Prop) :);
            have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) _ p _ (fun i => q10 (q15.run (q40.run (q54.run i)))) q64 (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx q11 q15) q40) q54) :);
            have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr J I) _ f _ (fun i => q16 (q40.run (q54.run i))) q65 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q16 q17 q40) q54) :);
            have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 J I (fixed Prop) p f) _ q66 :); have q68 := (@Transfer.Prog.models_push q54.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty J) (icomp p f) (fun i => ⟨PUnit.unit, q2 (q9.run (q15.run (q40.run (q54.run i))))⟩) (fun i => q10 (q15.run (q40.run
            (q54.run i))) ∘ q16 (q40.run (q54.run i))) q62 q67 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 J (icomp p f)) _ q68 :); have q70 := (@Transfer.Prog.models_push q54.stage ((_ : PUnit.{1}) × Type 3)
            (fun ρ => ρ.2 → Prop) (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty J) q26 (fun i => ⟨PUnit.unit, q2 (q9.run (q15.run (q40.run (q54.run i))))⟩) (fun i i_1 => ¬(q10
            (q15.run (q40.run (q54.run i))) ∘ q16 (q40.run (q54.run i))) i_1) q62 q69 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
            (GermKit.U.standard (Type 3)) _ q29 _ (fun i => { i_1 // ¬(q10 (q15.run (q40.run (q54.run i))) ∘ q16 (q40.run (q54.run i))) i_1 }) (@Transfer.Prog.models_empty q54.stage) q71 :); have q73 := (Transfer.Prog.models_push _
            (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q35 _ (fun i => { i_1 // ¬q10 (q15.run (q40.run (q54.run i))) i_1 }) q72 (@Transfer.Prog.rep_readType _ _ _ _ _ q60) :); have q74 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.1.2 → ρ.2) q39 _ q38 _ (fun i => q41 (q54.run i)) q73 (@Rep.reidx _ q39 _ q38 q41 q42 q54) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q29 _ q53 _ q55 q74 q56 :);
            have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q29 q35 q38 q53) _ q75 :); have q77 := (@Transfer.Prog.models_push q54.stage ((ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) q35
            (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty I) (otherSide p)) (ieval q38 q53) (fun i =>
            ⟨⟨PUnit.unit, q4 (q9.run (q15.run (q40.run (q54.run i))))⟩, fun i_1 => ¬q10 (q15.run (q40.run (q54.run i))) i_1⟩) (fun i => q41 (q54.run i) (q55 i)) q60 q76 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I
            (otherSide p) (ieval q38 q53)) _ q77 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 J q26 q53) _ (@Transfer.Prog.models_push _ _ _ q29 _ q53 _ q55 q70 q56) :); have q80 := (Transfer.Prog.models_push _
            (fun ρ => ρ.1.2 → ρ.2) (Arr J I) _ f _ (fun i => q16 (q40.run (q54.run i))) q63 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q16 q17 q40) q54) :); have q81 := (@Transfer.Prog.models_push q54.stage
            ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type 3) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type 3) × Type 3) (fun ρ => ρ.1.2 → ρ.2) (Arr J I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3)
            (fun ρ => Type 3) (GermKit.U.standard (Type 3)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty J) I) f) (ival q53) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q15.run (q40.run
            (q54.run i))))⟩, q4 (q9.run (q15.run (q40.run (q54.run i))))⟩, q16 (q40.run (q54.run i))⟩) (fun i => (q55 i).val) q80 q79 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J I f (ival q53)) _ q81 :);
            (Transfer.tr_eq _ _ (ival (ieval q38 q53)) (ieval f (ival q53)) _ _ q78 q82 :) :); (@Transfer.tr_all q40.stage q29 (fun i => { i_1 // ¬(q10 (q15.run (q40.run i)) ∘ q16 (q40.run i)) i_1 }) (fun j => ival (ieval q38 j) = ieval f
            (ival j)) (fun i j => (q41 i j).val = q16 (q40.run i) j.val) q52 q84 :) :); have q87 := (@Transfer.tr_ex q15.stage q39 (fun i => { i_1 // ¬(q10 (q15.run i) ∘ q16 i) i_1 } → { i_1 // ¬q10 (q15.run i) i_1 }) (fun v =>
            ∀ (j : Obj.El q29), ival (ieval v j) = ieval f (ival j)) (fun i v => ∀ (j : { i_1 // ¬(q10 (q15.run i) ∘ q16 i) i_1 }), (v j).val = q16 i j.val) q37 q86 :); have q90 := (fun (q88 : ShelfModel.Sample) => @q0 (q2 (q9.run
            (q15.run q88))) (q4 (q9.run (q15.run q88))) (q10 (q15.run q88)) (q16 q88) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q87 q90) :) :); (Transfer.discharge _ _ (Arr J I) _ _ q14 q92 :) :); (Transfer.discharge _ _
            (IPred I) _ _ q8 q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q96 :)
          exact Transfer.doneClose _ _ q98); clear I J p M l r f; intro J I p f); exact ⟨fun j => ⟨_,j.property⟩,fun _ => rfl⟩
    rw [←funext e]
    exact r _ (by (set_option backward.isDefEq.respectTransparency false in
                   have q1 := @ieval._proof_1 (ISub (otherSide (icomp p f))) (ISub (otherSide p)) v
                   have q2 := @RichMeta.boxed_read _ _ _ _ _ _ q1 (@RichMeta.internal_push _ _ _ _ _ _ (@isInternal_const _ _ _) (@IsInternal.boxed _ _ _ (@IsInternal.id _)))
                   exact @Boxed.internal _ _ (ieval v) q2))

/-- Rich function spaces over an internal index. -/
def RSpace.tuple (U : RSpace.{v}) : RSpace where
  carrier := Σ D : Obj.{u}, D → U.carrier
  live x := Petit (fun i => (x i).1) ∧
    ∀ {J : Obj.{3}} (r : J → _) (_ : IsInternal r) (k : ∀ j, (x (r j)).1),
      Petit k → U.live (fun j => (x (r j)).2 (k j))
  pull f h hf := ⟨h.1.pull f hf, fun _ hr => h.2 _ (IsInternal.comp hf hr)⟩
  split p x l r := by
    refine ⟨Petit.split p l.1 r.1, ?_⟩
    intro J f hf k hk
    obtain ⟨q,a,b⟩ := split_after (M := fun g =>
      ∀ k : ∀ j, (x (g j)).1, Petit k → U.live (fun j => (x (g j)).2 (k j))) p l.2 r.2 hf
    exact U.split q (a _ (hk.pull (hf := by (set_option backward.isDefEq.respectTransparency false in
                                  have qq49 := fun (qq1 : ShelfModel.Stage) => have qq47 := (fun (qq2 : ShelfModel.Sample → Type 3) (qq3 : Rep qq1 J qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                    (Type 3)) _ J _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq4
                                    (@Transfer.tr_std qq1 Type Prop) :); have qq6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq5 :); have qq46 := (fun (qq7 : Reidx qq1) (qq8 : (i : ShelfModel.Sample) → qq2
                                    (qq7.run i) → Prop) (qq9 : Rep qq7.stage q qq8) => have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => qq2 (qq7.run i))
                                    (@Transfer.Prog.models_empty qq7.stage) (Rep.reidx qq3 qq7) :); have qq11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred J) _ q _ qq8 qq10 qq9 :); have qq12 := (Transfer.Prog.rep_readType _
                                    (fun ρ => Subtype ρ.2) _ _ qq11 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ (ISub q) _ (fun i => Subtype (qq8 i))
                                    (@Transfer.Prog.models_empty qq7.stage) qq12 :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => qq2 (qq7.run i)) qq13 (Rep.reidx qq3 qq7) :);
                                    have qq15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq14 :); have qq40 := (fun (qq16 : Obj.El (Arr (ISub q) J)) (qq17 : Reidx qq7.stage) (qq18 : (i : ShelfModel.Sample) → Subtype (qq8
                                    (qq17.run i)) → qq2 (qq7.run (qq17.run i))) (qq19 : Rep qq17.stage qq16 qq18) => have qq20 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => qq2 (qq7.run
                                    (qq17.run i))) (@Transfer.Prog.models_empty qq17.stage) (Rep.reidx (Rep.reidx qq3 qq7) qq17) :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred J) _ q _ (fun i => qq8
                                    (qq17.run i)) qq20 (Rep.reidx qq9 qq17) :); have qq22 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ qq21 :); have qq38 := (fun (qq23 : Obj.El (ISub q)) (qq24 : Reidx qq17.stage)
                                    (qq25 : (i : ShelfModel.Sample) → Subtype (qq8 (qq17.run (qq24.run i)))) (qq26 : Rep qq24.stage qq23 qq25) => have qq27 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq7) qq17) qq24 :);
                                    have qq28 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => qq2 (qq7.run (qq17.run (qq24.run i)))) (@Transfer.Prog.models_empty qq24.stage) qq27 :);
                                    have qq29 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred J) _ q _ (fun i => qq8 (qq17.run (qq24.run i))) qq28 (Rep.reidx (Rep.reidx qq9 qq17) qq24) :);
                                    have qq30 := (Transfer.Prog.models_push _ (fun ρ => Subtype ρ.2) (ISub q) _ qq23 _ qq25 qq29 qq26 :); have qq31 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 J q qq23) _ qq30 :);
                                    have qq32 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ (ISub q) _ (fun i => Subtype (qq8 (qq17.run (qq24.run i)))) (@Transfer.Prog.models_empty qq24.stage)
                                    (@Transfer.Prog.rep_readType _ _ _ _ _ qq29) :); have qq33 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => qq2 (qq7.run (qq17.run
                                    (qq24.run i)))) qq32 qq27 :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (ISub q) J) _ qq16 _ (fun i => qq18 (qq24.run i)) qq33 (Rep.reidx qq19 qq24) :);
                                    have qq35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (ISub q) _ qq23 _ qq25 qq34 qq26 :); have qq36 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (ISub q) J qq16 qq23) _ qq35 :);
                                    (Transfer.tr_eq _ _ (ival qq23) (ieval qq16 qq23) _ _ qq31 qq36 :) :); (Transfer.tr_all (ISub q) _ (fun i => ival i = ieval qq16 i) (fun i i_1 => i_1.val = qq18 i i_1) qq22 qq38 :) :);
                                    have qq41 := (@Transfer.tr_ex qq7.stage (Arr (ISub q) J) (fun i => Subtype (qq8 i) → qq2 (qq7.run i)) (fun g => ∀ (i : Obj.El (ISub q)), ival i = ieval g i) (fun i g => ∀ (i_1 : Subtype
                                    (qq8 i)), i_1.val = g i_1) qq15 qq40 :); have qq44 := (fun (qq42 : ShelfModel.Sample) => @AutoInt.solve (Subtype (qq8 qq42)) (qq2 (qq7.run qq42)) Subtype.val :); (Transfer.doneBase qq7.stage _
                                    (Transfer.finish _ _ qq41 qq44) :) :); (Transfer.discharge _ _ (IPred J) _ _ qq6 qq46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq47 :)
                                  exact AutoInt.of_spec (Transfer.doneClose _ _ qq49))) _)) (b _ (hk.pull (hf := by (set_option backward.isDefEq.respectTransparency false in
                                                                                                          let qq14 := ISub (otherSide q)
                                                                                                          let qq19 := Arr qq14 J
                                                                                                          have qq54 := fun (qq1 : ShelfModel.Stage) => have qq52 := (fun (qq2 : ShelfModel.Sample → Type 3) (qq3 : Rep qq1 J qq2) =>
                                                                                                            have qq4 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _ qq2
                                                                                                            (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                                                                            (fixed Prop) _ (fun i => Prop) qq4 (@Transfer.tr_std qq1 Type Prop) :); have qq6 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                                            ρ.1.2 → ρ.2) _ _ qq5 :); have qq51 := (fun (qq7 : Reidx qq1) (qq8 : (i : ShelfModel.Sample) → qq2 (qq7.run i) → Prop)
                                                                                                            (qq9 : Rep qq7.stage q qq8) => have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _
                                                                                                            (fun i => qq2 (qq7.run i)) (@Transfer.Prog.models_empty qq7.stage) (Rep.reidx qq3 qq7) :);
                                                                                                            have qq11 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 J q) _
                                                                                                            (@Transfer.Prog.models_push _ _ _ _ _ q _ qq8 qq10 qq9) :); have qq12 := (@Transfer.Prog.models_push qq7.stage
                                                                                                            ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard
                                                                                                            (Type 3)) Transfer.Prog.empty J) (otherSide q) (fun i => ⟨PUnit.unit, qq2 (qq7.run i)⟩) (fun i i_1 => ¬qq8 i i_1) qq10 qq11 :);
                                                                                                            have qq13 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ qq12 :); have qq15 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                            Type 3) (GermKit.U.standard (Type 3)) _ qq14 _ (fun i => { i_1 // ¬qq8 i i_1 }) (@Transfer.Prog.models_empty qq7.stage) qq13 :);
                                                                                                            have qq16 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => qq2 (qq7.run i)) qq15
                                                                                                            (Rep.reidx qq3 qq7) :); have qq17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq16 :); have qq45 := (fun
                                                                                                            (qq18 : Obj.El qq19) (qq20 : Reidx qq7.stage) (qq21 : (i : ShelfModel.Sample) → { i_1 // ¬qq8 (qq20.run i) i_1 } → qq2 (qq7.run
                                                                                                            (qq20.run i))) (qq22 : Rep qq20.stage qq18 qq21) => have qq23 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                                                                            (Type 3)) _ J _ (fun i => qq2 (qq7.run (qq20.run i))) (@Transfer.Prog.models_empty qq20.stage) (Rep.reidx
                                                                                                            (Rep.reidx qq3 qq7) qq20) :); have qq24 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 J q) _
                                                                                                            (@Transfer.Prog.models_push _ _ _ _ _ q _ _ qq23 (@Rep.reidx _ _ _ q qq8 qq9 qq20)) :);
                                                                                                            have qq25 := (@Transfer.Prog.models_push qq20.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J)
                                                                                                            (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty J) (otherSide q) (fun i =>
                                                                                                            ⟨PUnit.unit, qq2 (qq7.run (qq20.run i))⟩) (fun i i_1 => ¬qq8 (qq20.run i) i_1) qq23 qq24 :);
                                                                                                            have qq26 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ qq25 :); have qq43 := (fun (qq27 : Obj.El qq14)
                                                                                                            (qq28 : Reidx qq20.stage) (qq29 : (i : ShelfModel.Sample) → { i_1 // ¬qq8 (qq20.run (qq28.run i)) i_1 })
                                                                                                            (qq30 : Rep qq28.stage qq27 qq29) => have qq31 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq7) qq20) qq28 :);
                                                                                                            have qq32 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => qq2 (qq7.run (qq20.run
                                                                                                            (qq28.run i)))) (@Transfer.Prog.models_empty qq28.stage) qq31 :); have qq33 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                            (@otherSide._proof_1 J q) _ (@Transfer.Prog.models_push _ _ _ _ _ q _ _ qq32 (@Rep.reidx _ _ _ q _
                                                                                                            (@Rep.reidx _ _ _ q qq8 qq9 qq20) qq28)) :); have qq34 := (@Transfer.Prog.models_push qq28.stage ((_ : PUnit.{1}) × Type 3)
                                                                                                            (fun ρ => ρ.2 → Prop) (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty J)
                                                                                                            (otherSide q) (fun i => ⟨PUnit.unit, qq2 (qq7.run (qq20.run (qq28.run i)))⟩) (fun i i_1 => ¬qq8 (qq20.run
                                                                                                            (qq28.run i)) i_1) qq32 qq33 :); have qq35 := (Transfer.Prog.models_push _ (fun ρ => Subtype ρ.2) qq14 _ qq27 _ qq29 qq34 qq30 :);
                                                                                                            have qq36 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 J (otherSide q) qq27) _ qq35 :);
                                                                                                            have qq37 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qq14 _ (fun i =>
                                                                                                            { i_1 // ¬qq8 (qq20.run (qq28.run i)) i_1 }) (@Transfer.Prog.models_empty qq28.stage)
                                                                                                            (@Transfer.Prog.rep_readType _ _ _ _ _ qq34) :); have qq38 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                                                                            (Type 3)) _ J _ (fun i => qq2 (qq7.run (qq20.run (qq28.run i)))) qq37 qq31 :); have qq39 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                            ρ.1.2 → ρ.2) qq19 _ qq18 _ (fun i => qq21 (qq28.run i)) qq38 (Rep.reidx qq22 qq28) :); have qq40 := (Transfer.Prog.models_push _
                                                                                                            (fun ρ => ρ.1.1.2) qq14 _ qq27 _ qq29 qq39 qq30 :); have qq41 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                            (@ieval._proof_1 qq14 J qq18 qq27) _ qq40 :); (Transfer.tr_eq _ _ (ival qq27) (ieval qq18 qq27) _ _ qq36 qq41 :) :);
                                                                                                            (@Transfer.tr_all qq20.stage qq14 (fun i => { i_1 // ¬qq8 (qq20.run i) i_1 }) (fun i => ival i = ieval qq18 i) (fun i i_1 =>
                                                                                                            i_1.val = qq21 i i_1) qq26 qq43 :) :); have qq46 := (@Transfer.tr_ex qq7.stage qq19 (fun i => { i_1 // ¬qq8 i i_1 } → qq2
                                                                                                            (qq7.run i)) (fun g => ∀ (i : Obj.El qq14), ival i = ieval g i) (fun i g =>
                                                                                                            ∀ (i_1 : { i_1 // ¬qq8 i i_1 }), i_1.val = g i_1) qq17 qq45 :); have qq49 := (fun (qq47 : ShelfModel.Sample) => @AutoInt.solve
                                                                                                            ({ i // ¬qq8 qq47 i }) (qq2 (qq7.run qq47)) Subtype.val :); (Transfer.doneBase qq7.stage _ (Transfer.finish _ _ qq46 qq49) :) :);
                                                                                                            (Transfer.discharge _ _ (IPred J) _ _ qq6 qq51 :) :);
                                                                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq52 :)
                                                                                                          exact AutoInt.of_spec (Transfer.doneClose _ _ qq54))) _))

instance {D : Obj} {α : D → Type v} {U : RSpace} [∀ k, RLaw (α k) U] :
    RLaw (∀ k, α k) U.tuple := ⟨fun x => ⟨D,fun k => RLaw.mark (x k)⟩⟩

variable {I : Obj.{3}} {D : I → Obj} {α : ∀ i, D i → Type v}
    {S : Space} [∀ i k, Law (α i k) S] {U : RSpace} [∀ i k, RLaw (α i k) U]
    {x : ∀ i k, α i k}

theorem Richly.tuple (hd : Petit D)
    (h : ∀ (J : Obj.{3}) (r : J → I), IsInternal r → ∀ k : ∀ j, D (r j),
       Petit k → Richly (fun j => x (r j) (k j))) :
    Richly (fun i k => x i k) := by
  refine ⟨?_, hd, fun _ hr _ hk => (h _ _ hr _ hk).live⟩
  suffices p4h : ∀ (I_1 : Probe) (x_1 : Obj.El ↑I_1 → Obj.El I), Plot x_1 → ∀ (x_2 : (i : Obj.El ↑I_1) → Obj.El (D (x_1 i))), Plot x_2 → Plot fun i => x (x_1 i) (x_2 i) from fun I_1 => plot_fun fun J r x_1 a => plot_fun fun J_1 r x a =>
    p4h J_1 (fun j => x_1 (ieval r j)) (Plot.reindex ‹Plot x_1› r) x ‹Plot x›
  refine fun P r hr k hk => (?_ : Plot fun i => x (r i) (k i))
  exact plot_iff_legal.mpr (h _ _ hr.internal k (by (set_option backward.isDefEq.respectTransparency false in
                                                     exact @Legal.petit _ _ _ _ _ (Probe.test P) (fun (q1 : Probe) => Plot.asLegal hk q1)))).legal

theorem Richly.petit_index (hx : Richly x) : Petit D := hx.live.1

theorem Richly.eval (hx : Richly x) {k} (hk : Petit k) :
    Richly (fun i => x i (k i)) :=
  ⟨by (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2
       exact fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Obj.El I) (q5 : Plot q4) => Plot.app (Plot.app (legal hx q2) q5) (Plot.app (Petit.legal hk q2) q5) :);
         (@plot_fun q1 (fun i => Obj.El I) (fun i x => α x (k x)) (internalSpace Dyn) S (fun i => instLawElInternalSpaceDyn I) (fun i x => qi1 x (k x)) (fun i i_1 => x i_1 (k i_1)) q7 :)),hx.live.2 (fun i => i) (by 
                                      (set_option backward.isDefEq.respectTransparency false in
                                       exact @IsInternal.id I)) _ hk⟩

example (h : Richly x) {k} (hk : Petit k) :
    Richly (fun i => x i (k i)) := by (set_option backward.isDefEq.respectTransparency false in
                                       rename_i qi1 qi2
                                       exact Richly.eval h hk)

example (h : Richly x) {E : I → Obj} (hd : Petit D) (he : Petit E)
    (f : ∀ i, E i → D i) (hf : Petit f) :
    Richly (fun i k => x i (f i k)) := by (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1 qi2
                                           have q34 := fun (q1 : Obj) (q2 : Obj.El q1 → Obj.El I) (q3 : IsInternal q2) (q4 : (j : Obj.El q1) → Obj.El (E (q2 j))) (q5 : Petit q4) => have q15 := (fun (q6 : Obj.El q1) (q7 : Obj.El q1) (q8 : f
                                             (q2 q6) ≍ f (q2 q7)) (q9 : q4 q6 ≍ q4 q7) (q10 : Obj.El (D (q2 q6)) ≍ Obj.El (D (q2 q7))) => have q14 := (fun (q11 : Obj.El (E (q2 q6))) (q12 : Obj.El (E (q2 q7))) (q13 : q11 ≍ q12) => q10 :);
                                             (RichMeta.Knot.applyEq _ _ _ _ _ _ _ _ q8 q9 q14 :) :); have q16 := (RichMeta.Knot.plug (OnKernel.all q15) (@Petit.knotted q1 _ _ _ _ (@Petit.pull I _ _ _ f hf q1 q2 q3)) :); have q21 := (fun
                                             (q17 : Obj.El q1) (q18 : Obj.El q1) (q19 : D (q2 q17) ≍ D (q2 q18)) => @Eq.ndrec Obj (D (q2 q17)) (fun I' => Obj.El (D (q2 q17)) ≍ Obj.El I') (@HEq.refl (Type u_1) (Obj.El (D (q2 q17)))) (D
                                             (q2 q18)) (eq_of_heq q19) :); have q22 := (RichMeta.Knot.plug (OnKernel.all q21) (Petit.knotted (Petit.pull hd _ q3)) :); have q23 := (RichMeta.Knot.plug (RichMeta.Knot.plug q16
                                             (Petit.knotted q5)) q22 :); have q32 := (fun (q24 : Probe) => have q30 := (fun (q25 : Probe) (q26 : Obj.El (Arr q25.obj q24.obj)) (q27 : Obj.El q25.obj → Obj.El q1) (q28 : Plot q27) =>
                                             have q29 := (Plot.app (Petit.legal hf q25) (Plot.app (IsInternal.legal q3 q25) q28) :); (Plot.app q29 (Plot.app (Petit.legal q5 q25) q28) :) :); (@plot_fun q24 (fun i => Obj.El q1) (fun i x =>
                                             Obj.El (D (q2 x))) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawElInternalSpaceDyn (D (q2 x))) (fun i i_1 => f (q2 i_1) (q4 i_1)) q30 :) :);
                                             (Richly.eval (Richly.pull h _ q3) (Petit.of_knotted q23 q32) :)
                                           exact @Richly.tuple _ _ (fun i k => α i (f i k)) S (fun i k => qi1 i (f i k)) U (fun i k => qi2 i (f i k)) (fun i k => x i (f i k)) he q34)

end OAI.NumberTheory.RankCircuits.NSA
