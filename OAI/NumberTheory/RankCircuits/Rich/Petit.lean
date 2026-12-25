-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Oracle.Context
public import OAI.NumberTheory.RankCircuits.NSA.Solo

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w

/-- Relation holds whenever the pair agrees on some internal test
taking values in a probe. -/
def OnKernel {I : Obj} (R : I → I → Prop) :=
  ∃ P : Probe, ∃ r : I ⟶ᵢ P, ∀ i j, r i = r j → R i j

/-- Family obtained by pullback of a legal family on a probe, up to HEq. -/
structure Petit {I : Obj} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
    (x : ∀ i, α i) : Prop where
  legal : Legal x
  small : OnKernel (fun i j => x i ≍ x j)

variable {I : Obj} {R W : I → I → Prop}

theorem OnKernel.mp (h : OnKernel R) (f : ∀ i j, R i j → W i j) : OnKernel W :=
  let ⟨_,_,h⟩ := h
  ⟨_,_,fun _ _ e => f _ _ (h _ _ e)⟩

theorem OnKernel.pull (h : OnKernel R) {J : Obj} {f : J → I} (hf : IsInternal f) :
    OnKernel (fun i j => R (f i) (f j)) := by
  obtain ⟨f,rfl⟩ := hf
  obtain ⟨_,r,h⟩ := h
  exact ⟨_,icomp r f,fun _ _ e => h _ _ (by simpa using e)⟩

theorem OnKernel.test {J : Obj} [Testable J] {f : I → J} (hf : IsInternal f) :
    OnKernel (fun i j => f i = f j) := by
  obtain ⟨f,rfl⟩ := hf
  obtain ⟨P,r,s,e⟩ := Testable.exists_retract (A := J)
  exact ⟨P,icomp s f,fun _ _ h => by simpa only [icomp_apply,e] using congrArg r h⟩

theorem OnKernel.all (h : ∀ i j, R i j) : OnKernel R :=
  ⟨.solo, iconst I (std .unit),fun _ _ _ => h _ _⟩

theorem OnKernel.and (h : OnKernel R) (g : OnKernel W) :
    OnKernel (fun i j => R i j ∧ W i j) := by
  obtain ⟨_,r,h⟩ := h
  obtain ⟨_,s,g⟩ := g
  apply (test (f := fun i => ipair (r i) (s i)) (by (set_option backward.isDefEq.respectTransparency false in
                                                     rename_i qi1 qi2
                                                     let q24 := ProdObj qi1.obj qi2.obj
                                                     let q28 := Arr I q24
                                                     have q77 := fun (q1 : ShelfModel.Stage) => have q75 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                                                       (GermKit.U.standard (Type u_1)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q73 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 qi1.obj q4) =>
                                                       have q9 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qi1.obj _ q4 q8 q5 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                       ρ.1.2 → ρ.2) _ _ q9 :); have q71 := (fun (q6 : ShelfModel.Sample → Type 3) (q7 : Rep q1 qi2.obj q6) => have q69 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q2
                                                       (q11.run i) → q4 (q11.run i)) (q13 : Rep q11.stage r q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q11.run i))
                                                       (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qi2.obj _ (fun i => q6
                                                       (q11.run i)) q14 (Rep.reidx q7 q11) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q67 := (fun (q17 : Reidx q11.stage)
                                                       (q18 : (i : ShelfModel.Sample) → q2 (q11.run (q17.run i)) → q6 (q11.run (q17.run i))) (q19 : Rep q17.stage s q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                                                       (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q11.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q11) q17) :);
                                                       have q21 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qi1.obj _ (fun i => q4 (q11.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage)
                                                       (Rep.reidx (Rep.reidx q5 q11) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qi2.obj _ (fun i => q6 (q11.run (q17.run i))) q21
                                                       (Rep.reidx (Rep.reidx q7 q11) q17) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                       (GermKit.U.standard (Type 3)) _ q24 _ (fun i => q4 (q11.run (q17.run i)) × q6 (q11.run (q17.run i))) q20 q23 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                       ρ.1.2 → ρ.2) _ _ q25 :); have q61 := (fun (q27 : Obj.El q28) (q29 : Reidx q17.stage) (q30 : (i : ShelfModel.Sample) → q2 (q11.run (q17.run (q29.run i))) → q4 (q11.run (q17.run
                                                       (q29.run i))) × q6 (q11.run (q17.run (q29.run i)))) (q31 : Rep q29.stage q27 q30) => have q59 := (fun (q32 : Obj.El I) (q33 : Reidx q29.stage) (q34 : (i : ShelfModel.Sample) → q2
                                                       (q11.run (q17.run (q29.run (q33.run i))))) (q35 : Rep q33.stage q32 q34) => have q36 := (@ipair._proof_1 qi1.obj qi2.obj (ieval r q32) (ieval s q32) :); have q37 := (Rep.reidx
                                                       (Rep.reidx (Rep.reidx (Rep.reidx q7 q11) q17) q29) q33 :); have q38 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q11) q17) q29) q33 :); have q39 := (Transfer.Prog.models_push _
                                                       (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qi1.obj _ (fun i => q4 (q11.run (q17.run (q29.run (q33.run i))))) (@Transfer.Prog.models_empty q33.stage) q38 :);
                                                       have q40 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qi2.obj _ (fun i => q6 (q11.run (q17.run (q29.run (q33.run i))))) q39 q37 :);
                                                       have q41 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q17) q29) q33 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _
                                                       (fun i => q2 (q11.run (q17.run (q29.run (q33.run i))))) (@Transfer.Prog.models_empty q33.stage) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                       (Type 3)) _ qi1.obj _ (fun i => q4 (q11.run (q17.run (q29.run (q33.run i))))) q42 q38 :); have q44 := (Rep.reidx (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q12 q13 q17) q29) q33 :);
                                                       have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I qi1.obj) _ r _ (fun i => q12 (q17.run (q29.run (q33.run i)))) q43 q44 :); have q46 := (Transfer.Prog.models_push _
                                                       (fun ρ => ρ.1.1.2) I _ q32 _ q34 q45 q35 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qi1.obj r q32) _ q46 :); have q48 := (@Transfer.Prog.models_push q33.stage
                                                       ((_ : (_ : PUnit.{1}) × Type 3) × Type 3) (fun ρ => ρ.1.2) qi1.obj (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type 3) (GermKit.U.standard (Type 3))
                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty qi1.obj) qi2.obj) (ieval r q32) (fun i => ⟨⟨PUnit.unit, q4 (q11.run (q17.run (q29.run
                                                       (q33.run i))))⟩, q6 (q11.run (q17.run (q29.run (q33.run i))))⟩) (fun i => q12 (q17.run (q29.run (q33.run i))) (q34 i)) q40 q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       Type 3) (GermKit.U.standard (Type 3)) _ qi2.obj _ (fun i => q6 (q11.run (q17.run (q29.run (q33.run i))))) q42 q37 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                                                       (Arr I qi2.obj) _ s _ (fun i => q18 (q29.run (q33.run i))) q49 (Rep.reidx (@Rep.reidx _ _ _ s q18 q19 q29) q33) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       ρ.1.1.2) I _ q32 _ q34 q50 q35 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qi2.obj s q32) _ q51 :); have q53 := (@Transfer.Prog.models_push q33.stage
                                                       ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type 3) × ρ.1.2) (fun ρ => ρ.1.2) qi2.obj (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type 3) × Type 3) (fun ρ => ρ.1.2) qi1.obj
                                                       (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type 3) (GermKit.U.standard (Type 3)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard
                                                       (Type 3)) Transfer.Prog.empty qi1.obj) qi2.obj) (ieval r q32)) (ieval s q32) (fun i => ⟨⟨⟨PUnit.unit, q4 (q11.run (q17.run (q29.run (q33.run i))))⟩, q6 (q11.run (q17.run (q29.run
                                                       (q33.run i))))⟩, q12 (q17.run (q29.run (q33.run i))) (q34 i)⟩) (fun i => q18 (q29.run (q33.run i)) (q34 i)) q48 q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                       (GermKit.U.standard (Type 3)) _ q24 _ (fun i => q4 (q11.run (q17.run (q29.run (q33.run i)))) × q6 (q11.run (q17.run (q29.run (q33.run i))))) q42
                                                       (@Transfer.Prog.rep_readType _ _ _ _ _ q40) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q28 _ q27 _ (fun i => q30 (q33.run i)) q54 (Rep.reidx q31 q33) :);
                                                       have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q32 _ q34 q55 q35 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q24 q27 q32) _ q56 :);
                                                       (Transfer.tr_eq _ _ (ipair (ieval r q32) (ieval s q32)) (ieval q27 q32) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q53) q57 :) :); (@Transfer.tr_all q29.stage I (fun i => q2 (q11.run
                                                       (q17.run (q29.run i)))) (fun i => ipair (ieval r i) (ieval s i) = ieval q27 i) (fun i i_1 => (q12 (q17.run (q29.run i)) i_1, q18 (q29.run i) i_1) = q30 i i_1) (Rep.reidx (Rep.reidx
                                                       (Rep.reidx q3 q11) q17) q29) q59 :) :); have q62 := (@Transfer.tr_ex q17.stage q28 (fun i => q2 (q11.run (q17.run i)) → q4 (q11.run (q17.run i)) × q6 (q11.run (q17.run i))) (fun g =>
                                                       ∀ (i : Obj.El I), ipair (ieval r i) (ieval s i) = ieval g i) (fun i g => ∀ (i_1 : q2 (q11.run (q17.run i))), (q12 (q17.run i) i_1, q18 i i_1) = g i_1) q26 q61 :); have q65 := (fun
                                                       (q63 : ShelfModel.Sample) => @AutoInt.solve (q2 (q11.run (q17.run q63))) (q4 (q11.run (q17.run q63)) × q6 (q11.run (q17.run q63))) (fun i => (q12 (q17.run q63) i, q18 q63 i)) :);
                                                       (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q62 q65) :) :); (Transfer.discharge _ _ (Arr I qi2.obj) _ _ q16 q67 :) :); (Transfer.discharge _ _ (Arr I qi1.obj) _ _ q10 q69 :) :);
                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q73 :) :);
                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q75 :)
                                                     exact AutoInt.of_spec (Transfer.doneClose _ _ q77)))).mp
  intro i j e
  exact ⟨h i j (by simpa using congrArg ifst e),g i j (by simpa using congrArg isnd e)⟩

/-- Compression along a probe. -/
theorem OnKernel.factor (h : OnKernel R) :
    ∃ P : Probe, ∃ u : P ⟶ᵢ I, ∃ r : I ⟶ᵢ P, ∀ i, R (u (r i)) i := by
  obtain ⟨P,r,h⟩ := h
  let t : IPred P := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type _) × ((delta% ρ.2) → (delta% (delta% ρ.1).2))) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → Prop) (fun ρ p => ∃ i, (delta% ρ.2) i = p) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × Type 3) × Type _) (fun ρ => (delta% ρ.2) → (delta% (delta% ρ.1).2)) (Arr I P.obj) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type _) (GermKit.U.standard (Type _))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty (delta% P.1)) I) r) (IPred P.obj) (by
                         (set_option backward.isDefEq.respectTransparency false in
                          have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q2
                            (@Transfer.Prog.models_empty q1) q3 :); have q20 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 P.obj q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                            (Type 3)) _ P.obj _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q19 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i))
                            (q11 : Rep q9.stage r q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage)
                            (Rep.reidx q5 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q9.run i)) q12 (Rep.reidx q3 q9) :); have q14 := (Transfer.Prog.models_push _
                            (fun ρ => ρ.2 → ρ.1.2) (Arr I P.obj) _ r _ q10 q13 q11 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q4 (q9.run i))
                            (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q15
                            (@Transfer.tr_std q9.stage Type Prop) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q18 := (@Transfer.Prog.fits q9.stage
                            ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type _) × (ρ.2 → ρ.1.2)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ p => ∃ i, ρ.2 i = p) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type 3) × Type _) (fun ρ => ρ.2 → ρ.1.2)
                            (Arr I P.obj) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard
                            (Type 3)) Transfer.Prog.empty P.obj) I) r) (IPred P.obj) (fun i => ⟨⟨⟨PUnit.unit, q4 (q9.run i)⟩, q2 (q9.run i)⟩, q10 i⟩) q14 q17 :); (Transfer.doneBase q9.stage _ q18 :) :); (Transfer.discharge _ _
                            (Arr I P.obj) _ _ q8 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q22 :)
                          exact Transfer.doneClose _ _ q24))
  obtain ⟨u,v,hv⟩ : ∃ u : ISub t ⟶ᵢ I, ∃ v : I ⟶ᵢ ISub t,
      ∀ i, r (u (v i)) = r i := by
    unfold t
    (suffices q0 : ∀ (capture : Type 3) {I : Type u_1} (r : I → capture), ∃ (u : { p : capture // ∃ (i : I), r i = p } → I) (v : I → { p : capture // ∃ (i : I), r i = p }), ∀ (i : I), r (u (v i)) = r i from (by
        set_option backward.isDefEq.respectTransparency false in
        let q12 := Arr I P.obj
        let q28 := IPred P.obj
        let q32 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type 3) × Type u_1) (fun ρ => ρ.2 → ρ.1.2) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type u_1) (GermKit.U.standard (Type u_1))
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty P.obj) I) r
        have q39 := fun (q14 : ShelfModel.Stage) => have q37 := (fun (q15 : ShelfModel.Sample → Type u_1) (q16 : Rep q14 I q15) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q15
          (@Transfer.Prog.models_empty q14) q16 :); have q35 := (fun (q17 : ShelfModel.Sample → Type 3) (q18 : Rep q14 P.obj q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
          (Type 3)) _ P.obj _ q17 q19 q18 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q34 := (fun (q22 : Reidx q14) (q23 : (i : ShelfModel.Sample) → q15 (q22.run i) → q17 (q22.run i))
          (q24 : Rep q22.stage r q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q17 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q18 q22) :);
          have q26 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q15 (q22.run i)) q25 (Rep.reidx q16 q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.2 → ρ.1.2) q12 _ r _ q23 q26 q24 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q17 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q18 q22) :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q29 (@Transfer.tr_std q22.stage Type Prop) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q30 :); have q33 := (@Transfer.Prog.fits q22.stage ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type u_1) × (ρ.2 → ρ.1.2)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ p => ∃ i, ρ.2 i = p) q32 q28 (fun i => ⟨⟨⟨PUnit.unit, q17
          (q22.run i)⟩, q15 (q22.run i)⟩, q23 i⟩) q27 q31 :); (Transfer.doneBase q22.stage _ q33 :) :); (Transfer.discharge _ _ q12 _ _ q21 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type 4) (Type 3)) q35 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type (u_1 + 1)) (Type u_1)) q37 :)
        have q41 := Transfer.doneClose _ _ q39
        let q42 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type u_1) × (ρ.2 → ρ.1.2)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ p => ∃ i, ρ.2 i = p) q32 q28 q41
        let q45 := ISub q42
        let q50 := Arr q45 I
        let q62 := Arr I q45
        have q109 := fun (q1 : ShelfModel.Stage) => have q107 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 P.obj q2) => have q105 := (fun (q4 : ShelfModel.Sample → Type u_1) (q5 : Rep q1 I q4) =>
          have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
          (Type 3)) _ P.obj _ q2 q6 q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q104 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q4 (q9.run i) → q2 (q9.run i))
          (q11 : Rep q9.stage r q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
          have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q39) _ (@Transfer.Prog.models_push _ _ _ q12 _ r _ q10 (@Transfer.Prog.models_push _ _ _ _ _ I _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ P.obj _ _
          (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9)) (@Rep.reidx q1 _ _ I q4 q5 q9)) q11) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) q28 _ q42 _ (fun i p => ∃ i_1, q10 i i_1 = p) q13 q40 :);
          have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q43 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q45 _ (fun i => { p // ∃ i_1, q10 i i_1 = p })
          (@Transfer.Prog.models_empty q9.stage) q44 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q9.run i)) q46 (Rep.reidx q5 q9) :);
          have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q47 :); have q98 := (fun (q49 : Obj.El q50) (q51 : Reidx q9.stage) (q52 : (i : ShelfModel.Sample) → { p // ∃ i_1, q10 (q51.run i) i_1 = p } → q4 (q9.run
          (q51.run i))) (q53 : Rep q51.stage q49 q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q9.run (q51.run i))) (@Transfer.Prog.models_empty q51.stage)
          (Rep.reidx (Rep.reidx q5 q9) q51) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q9.run (q51.run i))) (@Transfer.Prog.models_empty q51.stage) (Rep.reidx
          (Rep.reidx q3 q9) q51) :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ q41 _ (@Transfer.Prog.models_push _ _ _ q12 _ r _ _ (@Transfer.Prog.models_push _ _ _ _ _ I _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ P.obj _ _
          (@Transfer.Prog.models_empty q51.stage) (Rep.reidx (Rep.reidx q3 q9) q51)) (Rep.reidx (Rep.reidx q5 q9) q51)) (@Rep.reidx _ q12 _ r q10 q11 q51)) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) q28 _ q42 _
          (fun i p => ∃ i_1, q10 (q51.run i) i_1 = p) q55 q56 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q45 _
          (fun i => { p // ∃ i_1, q10 (q51.run i) i_1 = p }) q54 q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :); have q96 := (fun (q61 : Obj.El q62) (q63 : Reidx q51.stage)
          (q64 : (i : ShelfModel.Sample) → q4 (q9.run (q51.run (q63.run i))) → { p // ∃ i_1, q10 (q51.run (q63.run i)) i_1 = p }) (q65 : Rep q63.stage q61 q64) => have q94 := (fun (q66 : Obj.El I) (q67 : Reidx q63.stage)
          (q68 : (i : ShelfModel.Sample) → q4 (q9.run (q51.run (q63.run (q67.run i))))) (q69 : Rep q67.stage q66 q68) => have q70 := (@ieval._proof_1 I P.obj r (ieval q49 (ieval q61 q66)) :); have q71 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q9) q51) q63) q67 :); have q72 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q51) q63) q67 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4
          (q9.run (q51.run (q63.run (q67.run i))))) (@Transfer.Prog.models_empty q67.stage) q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q9.run (q51.run (q63.run
          (q67.run i))))) q73 q71 :); have q75 := (Rep.reidx (@Rep.reidx _ q12 _ r _ (@Rep.reidx _ q12 _ r q10 q11 q51) q63) q67 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q12 _ r _ (fun i => q10 (q51.run (q63.run
          (q67.run i)))) q74 q75 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ q41 _ (@Transfer.Prog.models_push _ _ _ q12 _ r _ _ (@Transfer.Prog.models_push _ _ _ _ _ I _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ P.obj _ _
          (@Transfer.Prog.models_empty q67.stage) q71) q72) q75) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q9.run (q51.run (q63.run (q67.run i)))))
          (@Transfer.Prog.models_empty q67.stage) q71 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) q28 _ q42 _ (fun i p => ∃ i_1, q10 (q51.run (q63.run (q67.run i))) i_1 = p) q78 q77 :);
          have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q45 _ (fun i =>
          { p // ∃ i_1, q10 (q51.run (q63.run (q67.run i))) i_1 = p }) (@Transfer.Prog.models_empty q67.stage) q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q9.run
          (q51.run (q63.run (q67.run i))))) q81 q72 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q50 _ q49 _ (fun i => q52 (q63.run (q67.run i))) q82 (@Rep.reidx _ q50 _ q49 _
          (@Rep.reidx _ q50 _ q49 q52 q53 q63) q67) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q45 _ (fun i => { p // ∃ i_1, q10 (q51.run (q63.run (q67.run i))) i_1 = p }) q73 q80 :);
          have q85 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q62 _ q61 _ (fun i => q64 (q67.run i)) q84 (Rep.reidx q65 q67) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q66 _ q68 q85 q69 :);
          have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q45 q61 q66) _ q86 :); have q88 := (@Transfer.Prog.models_push q67.stage ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type u_1) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q45
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type 3) × Type u_1) (fun ρ => ρ.1.2 → ρ.2) q50 (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty q45) I) q49) (ieval q61 q66) (fun i => ⟨⟨⟨PUnit.unit, { p // ∃ i_1, q10 (q51.run (q63.run (q67.run i))) i_1 = p }⟩, q4 (q9.run (q51.run (q63.run (q67.run i))))⟩, q52
          (q63.run (q67.run i))⟩) (fun i => q64 (q67.run i) (q68 i)) q83 q87 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q45 I q49 (ieval q61 q66)) _ q88 :); have q90 := (@Transfer.Prog.models_push q67.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type 3) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type 3) (fun ρ => ρ.1.2 → ρ.2) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1)
          (fun ρ => Type 3) (GermKit.U.standard (Type 3)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) P.obj) r) (ieval q49 (ieval q61 q66)) (fun i => ⟨⟨⟨PUnit.unit, q4 (q9.run
          (q51.run (q63.run (q67.run i))))⟩, q2 (q9.run (q51.run (q63.run (q67.run i))))⟩, q10 (q51.run (q63.run (q67.run i)))⟩) (fun i => q52 (q63.run (q67.run i)) (q64 (q67.run i) (q68 i))) q76 q89 :);
          have q91 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q66 _ q68 q76 q69 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I P.obj r q66) _ q91 :); (Transfer.tr_eq _ _ (ieval r (ieval q49
          (ieval q61 q66))) (ieval r q66) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q70 _ q90) q92 :) :); (Transfer.tr_all _ _ (fun i => ieval r (ieval q49 (ieval q61 i)) = ieval r i) (fun i i_1 => q10 (q51.run (q63.run i)) (q52 (q63.run i)
          (q64 i i_1)) = q10 (q51.run (q63.run i)) i_1) (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q51) q63) q94 :) :); (@Transfer.tr_ex q51.stage q62 (fun i => q4 (q9.run (q51.run i)) → { p // ∃ i_1, q10 (q51.run i) i_1 = p }) (fun v =>
          ∀ (i : Obj.El I), ieval r (ieval q49 (ieval v i)) = ieval r i) (fun i v => ∀ (i_1 : q4 (q9.run (q51.run i))), q10 (q51.run i) (q52 i (v i_1)) = q10 (q51.run i) i_1) q60 q96 :) :); have q99 := (@Transfer.tr_ex q9.stage q50
          (fun i => { p // ∃ i_1, q10 i i_1 = p } → q4 (q9.run i)) (fun u => ∃ v, ∀ (i : Obj.El I), ieval r (ieval u (ieval v i)) = ieval r i) (fun (i : ShelfModel.Sample)
          (u : { p : q2 (q9.run i) // ∃ (i_1 : q4 (q9.run i)), q10 i i_1 = p } → q4 (q9.run i)) => ∃ (v : q4 (q9.run i) → { p : q2 (q9.run i) // ∃ (i_1 : q4 (q9.run i)), q10 i i_1 = p }), ∀ (i_1 : q4 (q9.run i)), q10 i (u
          (v i_1)) = q10 i i_1) q48 q98 :); have q102 := (fun (q100 : ShelfModel.Sample) => @q0 (q2 (q9.run q100)) (q4 (q9.run q100)) (q10 q100) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q99 q102) :) :);
          (Transfer.discharge _ _ q12 _ _ q8 q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q107 :)
        exact Transfer.doneClose _ _ q109); clear I R factor r h t; intro capture I r)
    refine ⟨fun p => p.property.choose,fun i => ⟨r i,i,rfl⟩,fun i => ?_⟩
    exact (show ∃ j, r j = r i from ⟨i,rfl⟩).choose_spec
  exact ⟨⟨ISub t,inferInstance⟩,u,v,fun i => h _ _ (hv i)⟩

variable {α : I → Type u} {S : Space} [∀ i, Law (α i) S] {x : ∀ i, α i}

theorem Legal.petit [Testable I] (h : Legal x) : Petit x :=
  ⟨h,(OnKernel.test (f := fun i : I => i) (by (set_option backward.isDefEq.respectTransparency false in
                                               have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                                                 (GermKit.U.standard (Type u_1)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2 q4 q3 :);
                                                 have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q22 := (fun (q7 : Obj.El (Arr I I)) (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → q2
                                                 (q8.run i)) (q10 : Rep q8.stage q7 q9) => have q20 := (fun (q11 : Obj.El I) (q12 : Reidx q8.stage) (q13 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run i))) (q14 : Rep q12.stage q11 q13) =>
                                                 have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q8.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx
                                                 (Rep.reidx q3 q8) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q8.run (q12.run i))) q15 (Rep.reidx
                                                 (Rep.reidx q3 q8) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I I) _ q7 _ (fun i => q9 (q12.run i)) q16 (Rep.reidx q10 q12) :);
                                                 have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q11 _ q13 q17 q14 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I I q7 q11) _ q18 :);
                                                 (Transfer.tr_eq _ _ _ (ieval q7 q11) _ _ q14 q19 :) :); (Transfer.tr_all _ _ (fun i => i = ieval q7 i) (fun i i_1 => i_1 = q9 i i_1) (Rep.reidx q3 q8) q20 :) :);
                                                 have q23 := (@Transfer.tr_ex q1 (Arr I I) (fun i => q2 i → q2 i) (fun g => ∀ (i : Obj.El I), i = ieval g i) (fun i g => ∀ (i_1 : q2 i), i_1 = g i_1) q6 q22 :); have q25 := (fun
                                                 (q24 : ShelfModel.Sample) => @AutoInt.solve (q2 q24) (q2 q24) (fun i => i) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q23 q25) :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q27 :)
                                               exact AutoInt.of_spec (Transfer.doneClose _ _ q29)))).mp (by rintro i _ rfl; rfl)⟩

theorem Petit.pull (h : Petit x) {J : Obj} (f : J → I) (hf : IsInternal f) :
    Petit (fun j => x (f j)) :=
  ⟨by obtain ⟨_,rfl⟩ := hf; exact legal_fun fun _ _ _ => h.legal.map (by (rename_i p4_1 p4_2 p4_3 p4_4 p4_5; exact Plot.app (legal_ieval_const p4_2 p4_3) ‹Plot p4_4›)),h.small.pull hf⟩

theorem Petit.factor {α : Type u} {S : Space} [Law α S] {x : I → α} (h : Petit x) :
    ∃ P : Probe, ∃ r : I ⟶ᵢ P, ∃ y : P → α, Legal y ∧ x = fun i => y (r i) :=
  let ⟨_,u,r,e⟩ := h.small.factor
  ⟨_,r,_,(h.pull (hf := by (set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1
                 have q46 := fun (q1 : ShelfModel.Stage) => have q44 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 qi1.obj q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                   (Type 3)) _ qi1.obj _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q42 := (fun (q4 : ShelfModel.Sample → Type u_2) (q5 : Rep q1 I q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
                   (Type u_2)) _ I _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q40 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i))
                   (q11 : Rep q9.stage u q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qi1.obj _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
                   have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                   ρ.1.2 → ρ.2) _ _ q13 :); have q34 := (fun (q15 : Obj.El (Arr qi1.obj I)) (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run i)) → q4 (q9.run (q16.run i))) (q18 : Rep q16.stage q15 q17) =>
                   have q32 := (fun (q19 : Obj.El qi1.obj) (q20 : Reidx q16.stage) (q21 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run (q20.run i)))) (q22 : Rep q20.stage q19 q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ =>
                   Type 3) (GermKit.U.standard (Type 3)) _ qi1.obj _ (fun i => q2 (q9.run (q16.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q20) :);
                   have q24 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ (fun i => q4 (q9.run (q16.run (q20.run i)))) q23 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q16) q20) :);
                   have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr qi1.obj I) _ u _ (fun i => q10 (q16.run (q20.run i))) q24 (Rep.reidx (Rep.reidx q11 q16) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
                   ρ.1.1.2) qi1.obj _ q19 _ q21 q25 q22 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qi1.obj I u q19) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr qi1.obj I) _ q15 _
                   (fun i => q17 (q20.run i)) q24 (@Rep.reidx _ _ _ q15 q17 q18 q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qi1.obj _ q19 _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
                   (@ieval._proof_1 qi1.obj I q15 q19) _ q29 :); (Transfer.tr_eq _ _ (ieval u q19) (ieval q15 q19) _ _ q27 q30 :) :); (Transfer.tr_all _ _ (fun i => ieval u i = ieval q15 i) (fun i i_1 => q10 (q16.run i) i_1 = q17 i i_1)
                   (Rep.reidx (Rep.reidx q3 q9) q16) q32 :) :); have q35 := (@Transfer.tr_ex q9.stage (Arr qi1.obj I) (fun i => q2 (q9.run i) → q4 (q9.run i)) (fun g => ∀ (i : Obj.El qi1.obj), ieval u i = ieval g i) (fun i g => ∀ (i_1 : q2
                   (q9.run i)), q10 i i_1 = g i_1) q14 q34 :); have q38 := (fun (q36 : ShelfModel.Sample) => @AutoInt.solve (q2 (q9.run q36)) (q4 (q9.run q36)) (q10 q36) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q35 q38) :) :);
                   (Transfer.discharge _ _ (Arr qi1.obj I) _ _ q8 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q42 :) :);
                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q44 :)
                 exact AutoInt.of_spec (Transfer.doneClose _ _ q46))) u).legal,funext fun _ => (eq_of_heq (e _)).symm⟩

theorem Petit.internal {J : Obj} {x : I → J} (h : Petit x) : IsInternal x := by
  obtain ⟨_,_,_,l,rfl⟩ := h.factor
  obtain ⟨_,rfl⟩ := l.internal
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   have q67 := fun (q1 : ShelfModel.Stage) => have q65 := (fun (q2 : ShelfModel.Sample → Type u_2) (q3 : Rep q1 I q2) => have q63 := (fun (q4 : ShelfModel.Sample → Type u_1) (q5 : Rep q1 J q4) => have q61 := (fun
     (q6 : ShelfModel.Sample → Type 3) (q7 : Rep q1 qi1.obj q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qi1.obj _ q6 (@Transfer.Prog.models_empty q1) q7 :);
     have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ q4 q8 q5 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q59 := (fun (q11 : Reidx q1)
     (q12 : (i : ShelfModel.Sample) → q6 (q11.run i) → q4 (q11.run i)) (q13 : Rep q11.stage qi3 q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ (fun i => q2 (q11.run i))
     (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qi1.obj _ (fun i => q6 (q11.run i)) q14 (Rep.reidx q7 q11) :);
     have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q57 := (fun (q17 : Reidx q11.stage) (q18 : (i : ShelfModel.Sample) → q2 (q11.run (q17.run i)) → q6 (q11.run (q17.run i)))
     (q19 : Rep q17.stage qi2 q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ (fun i => q2 (q11.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx
     (Rep.reidx q3 q11) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q4 (q11.run (q17.run i))) q20 (Rep.reidx (Rep.reidx q5 q11) q17) :);
     have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q51 := (fun (q23 : Obj.El (Arr I J)) (q24 : Reidx q17.stage) (q25 : (i : ShelfModel.Sample) → q2 (q11.run (q17.run (q24.run i))) → q4 (q11.run (q17.run
     (q24.run i)))) (q26 : Rep q24.stage q23 q25) => have q49 := (fun (q27 : Obj.El I) (q28 : Reidx q24.stage) (q29 : (i : ShelfModel.Sample) → q2 (q11.run (q17.run (q24.run (q28.run i))))) (q30 : Rep q28.stage q27 q29) =>
     have q31 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q11) q17) q24) q28 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qi1.obj _ (fun i => q6 (q11.run (q17.run (q24.run
     (q28.run i))))) (@Transfer.Prog.models_empty q28.stage) q31 :); have q33 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q11) q17) q24) q28 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
     (Type u_1)) _ J _ (fun i => q4 (q11.run (q17.run (q24.run (q28.run i))))) q32 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr qi1.obj J) _ qi3 _ (fun i => q12 (q17.run (q24.run (q28.run i)))) q34
     (@Rep.reidx _ _ _ qi3 _ (@Rep.reidx _ _ _ qi3 _ (@Rep.reidx _ _ _ qi3 q12 q13 q17) q24) q28) :); have q36 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q17) q24) q28 :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
     Type u_2) (GermKit.U.standard (Type u_2)) _ I _ (fun i => q2 (q11.run (q17.run (q24.run (q28.run i))))) (@Transfer.Prog.models_empty q28.stage) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
     (Type 3)) _ qi1.obj _ (fun i => q6 (q11.run (q17.run (q24.run (q28.run i))))) q37 q31 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I qi1.obj) _ qi2 _ (fun i => q18 (q24.run (q28.run i))) q38 (Rep.reidx
     (@Rep.reidx _ _ _ qi2 q18 q19 q24) q28) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q27 _ q29 q39 q30 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qi1.obj qi2 q27) _ q40 :);
     have q42 := (@Transfer.Prog.models_push q28.stage ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type u_1) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) qi1.obj (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type 3) × Type u_1) (fun ρ => ρ.1.2 → ρ.2)
     (Arr qi1.obj J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty qi1.obj) J) qi3)
     (ieval qi2 q27) (fun i => ⟨⟨⟨PUnit.unit, q6 (q11.run (q17.run (q24.run (q28.run i))))⟩, q4 (q11.run (q17.run (q24.run (q28.run i))))⟩, q12 (q17.run (q24.run (q28.run i)))⟩) (fun i => q18 (q24.run (q28.run i)) (q29 i)) q35 q41 :);
     have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qi1.obj J qi3 (ieval qi2 q27)) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q4 (q11.run (q17.run
     (q24.run (q28.run i))))) q37 q33 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I J) _ q23 _ (fun i => q25 (q28.run i)) q44 (Rep.reidx q26 q28) :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
     ρ.1.1.2) I _ q27 _ q29 q45 q30 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I J q23 q27) _ q46 :); (Transfer.tr_eq _ _ (ieval qi3 (ieval qi2 q27)) (ieval q23 q27) _ _ q43 q47 :) :); (Transfer.tr_all _ _ (fun i =>
     ieval qi3 (ieval qi2 i) = ieval q23 i) (fun i i_1 => q12 (q17.run (q24.run i)) (q18 (q24.run i) i_1) = q25 i i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q17) q24) q49 :) :); have q52 := (@Transfer.tr_ex q17.stage (Arr I J) (fun i =>
     q2 (q11.run (q17.run i)) → q4 (q11.run (q17.run i))) (fun g => ∀ (i : Obj.El I), ieval qi3 (ieval qi2 i) = ieval g i) (fun i g => ∀ (i_1 : q2 (q11.run (q17.run i))), q12 (q17.run i) (q18 i i_1) = g i_1) q22 q51 :); have q55 := (fun
     (q53 : ShelfModel.Sample) => @AutoInt.solve (q2 (q11.run (q17.run q53))) (q4 (q11.run (q17.run q53))) (fun i => q12 (q17.run q53) (q18 q53 i)) :); (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q52 q55) :) :);
     (Transfer.discharge _ _ (Arr I qi1.obj) _ _ q16 q57 :) :); (Transfer.discharge _ _ (Arr qi1.obj J) _ _ q10 q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q61 :) :);
     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q65 :)
   exact AutoInt.of_spec (Transfer.doneClose _ _ q67))

end OAI.NumberTheory.RankCircuits.NSA
