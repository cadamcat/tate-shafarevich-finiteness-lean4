-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Opack

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA
universe u v

/-!
# Packing sections

For a dependent type indexed by an internal type. When the family is
internal (or equivalently -- by testability -- legal), internalizing
a dependent function allows further transfer. A common pattern will be

    -- I : Obj.{...}, x : ∀ i : I, A i, hx : Legal x
    obtain ⟨x,h,rfl⟩ := hx.sections
    standardize
    -- x : ∀ i, A i

where A is itself expressed with transferable syntax (or an arr);
thus the standard type of `x` has the expected meaning. As always see
the actual proofs (`dsimp` after standardizing to remove casts); the syntax of standardize is just for convenience.
-/

variable {I : Obj.{u}}

def ISections (A : I → Obj.{v}) : Obj := DArr (opack A)

variable {A : I → Obj.{v}}

def evalSec [Testable I] (x : ISections A) (h : Legal A) (i : I) : A i :=
  itransport _ _ (opack_apply h i)
    (deval (B := opack A) x i)

def Dyn.type (x : Dyn) : Obj := Transfer.Prog.readType ((_ : PUnit.{1}) × GermKit.D) (fun ρ => (delta% ρ.2).type) (Transfer.Prog.push PUnit.{1} (fun ρ => GermKit.D) Dyn Transfer.Prog.empty x)

@[simp] theorem Dyn.type_ibox {B : Obj} (x : B) : type (ibox x) = B := by (suffices q0 : ∀ {B : Type u_1} (x : B), { type := B, val := x : GermKit.D.{u_1} }.type = B from (by
                                                                              set_option backward.isDefEq.respectTransparency false in
                                                                              have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 B q2) => have q16 := (fun (q4 : Reidx q1)
                                                                                (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage x q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                                                                                (Type u_1)) _ B _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                ρ.2) B _ x _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@ibox._proof_1 B x) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                GermKit.D) Dyn _ (ibox x) _ (fun i => { type := q2 (q4.run i), val := q5 i }) (@Transfer.Prog.models_empty q4.stage) q9 :);
                                                                                have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.type) _ _ q10 :); have q12 := (Transfer.tr_eq _ _ (type (ibox x)) _ _ _ q11 (Rep.reidx q3 q4) :);
                                                                                have q14 := (fun (q13 : ShelfModel.Sample) => @q0 (q2 (q4.run q13)) (q5 q13) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q12 q14) :) :);
                                                                                (Transfer.discharge _ _ _ _ _ q3 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q17 :)
                                                                              exact Transfer.doneClose _ _ q19); clear B x; intro B x); rfl

theorem Legal.boxed {x : ∀ i, A i} (hx : Legal x) : Legal (fun i => ibox (x i)) :=
  legal_fun fun _ _ hi => plot_ibox (hx.map hi)

theorem Legal.family {x : ∀ i, A i} (hx : Legal x) : Legal A := by
  have h := hx.boxed
  simpa using show Legal (fun i => Dyn.type (ibox (x i))) from by exact fun I_1 => plot_fun fun J r x_1 a => Transfer.Prog.plot_readType ((_ : PUnit.{1}) × GermKit.D) (fun ρ => ρ.2.type) (Transfer.Prog.plot_push PUnit.{1} (fun ρ =>
    GermKit.D) (legal_auto Transfer.Prog.empty J) (Plot.app (h J) ‹Plot x_1›))

def Dyn.unpack (A : I ⟶ᵢ fixed (Type v)) (f : I ⟶ᵢ Dyn.{v})
    (h : ∀ i, Dyn.type (f i) = A i) : DArr A :=
  Transfer.Prog.read { ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → GermKit.D)) × ((delta% (delta% ρ.1).2) → Type v) // ∀ (i : (delta% (delta% (delta% ρ.1).1).2)), ((delta% (delta% ρ.1).2) i).type = (delta% ρ.2) i } (fun
    (ρ : { ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → GermKit.D)) × ((delta% (delta% ρ.1).2) → Type v) // ∀ (i : (delta% (delta% (delta% ρ.1).1).2)), ((delta% (delta% ρ.1).2) i).type = (delta% ρ.2) i }) =>
    (i : (delta% (delta% (delta% (delta% ρ.1).1).1).2)) → (delta% (delta% ρ.1).2) i) (fun
    (ρ : { ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → GermKit.D)) × ((delta% (delta% ρ.1).2) → Type v) // ∀ (i : (delta% (delta% (delta% ρ.1).1).2)), ((delta% (delta% ρ.1).2) i).type = (delta% ρ.2) i })
    (i : (delta% (delta% (delta% (delta% ρ.1).1).1).2)) => cast (((fun hpb0 hpb1 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property (@Sigma.{max (u + 1) u (v + 1), max u (v + 1)} (@Sigma.{u + 1, max u (v + 1)} (@Sigma.{0, u + 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type u) fun (ρ : @Sigma.{0, u + 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type u) =>
         ρ.2 → GermKit.D.{v}) fun (ρ : @Sigma.{u + 1, max u (v + 1)} (@Sigma.{0, u + 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type u) fun (ρ : @Sigma.{0, u + 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => ρ.2 → GermKit.D.{v}) => ρ.1.2 → Type v)
         (fun ρ => ∀ (i : ρ.1.1.2), (ρ.1.2 i).type = ρ.2 i) hpb0 hpb1))) : ∀ (ρ : { ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → GermKit.D)) × ((delta% (delta% ρ.1).2) → Type v) // ∀ (i : (delta% (delta% (delta% ρ.1).1).2)), ((delta% (delta% ρ.1).2) i).type = (delta% ρ.2) i }) (i : (delta% (delta% (delta% (delta% ρ.1).1).1).2)), ((delta% (delta% (delta% ρ.1).1).2) i).type = (delta% (delta% ρ.1).2) i) ρ i) ((delta% (delta% (delta% ρ.1).1).2) i).val) (Transfer.Prog.assumeProof ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → GermKit.D)) × ((delta% (delta% ρ.1).2) → Type v)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → GermKit.D)) × ((delta% (delta% ρ.1).2) → Type v)) => ∀ (i : (delta% (delta% (delta% ρ.1).1).2)), ((delta% (delta% ρ.1).2) i).type = (delta% ρ.2) i) (∀ (i : Obj.El I), type (ieval f i) = ieval A i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → GermKit.D)) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → GermKit.D)) => (delta% (delta% ρ.1).2) → Type v) (Arr I (fixed (Type v))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun (ρ : (_ : PUnit.{1}) × Type u) => (delta% ρ.2) → GermKit.D) (Arr I Dyn) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) f) A) h) (DArr A) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q17 := Arr I (fixed (Type v))
       have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ Dyn _ (fun i => GermKit.D) q4 (@Transfer.tr_std q1 (Type (v + 1)) GermKit.D) :);
         have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q49 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (@Reidx.run q1 q7 i) → GermKit.D.{v}) (q9 : Rep q7.stage f q8) =>
         have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (@Transfer.tr_std q7.stage (Type
         (v + 1)) (Type v) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q10 q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ q12 :); have q48 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → q2 (q7.run (q14.run i)) → Type v) (q16 : Rep q14.stage A q15) => have q36 := (fun (q18 : Obj.El I) (q19 : Reidx q14.stage)
         (q20 : (i : ShelfModel.Sample) → q2 (q7.run (q14.run (q19.run i)))) (q21 : Rep q19.stage q18 q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run (q14.run
         (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q14) q19) :); have q23 := (@Transfer.tr_std q19.stage (Type (v + 1)) GermKit.D :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
         Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ Dyn _ (fun i => GermKit.D) q22 q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr.{u, v + 1} I Dyn.{v}) _ f _ (fun i => q8 (q14.run (q19.run i))) q24
         (Rep.reidx (Rep.reidx q9 q14) q19) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q18 _ q20 q25 q21 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Dyn f q18) _ q26 :);
         have q28 := (Transfer.Prog.models_push _ (fun ρ => GermKit.D) Dyn _ (ieval f q18) _ (fun i => q8 (q14.run (q19.run i)) (q20 i)) (@Transfer.Prog.models_empty q19.stage) q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.2.type) _ _ q28 :); have q30 := (@Transfer.tr_std q19.stage (Type (v + 1)) (Type v) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i =>
         Type v) q22 q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ A _ (fun i => q15 (q19.run i)) q31 (Rep.reidx q16 q19) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
         ρ.1.1.2) I _ q18 _ q20 q32 q21 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) A q18) _ q33 :); (Transfer.tr_eq _ _ (type (ieval f q18)) (ieval A q18) _ _ q29 q34 :) :);
         have q37 := (Transfer.tr_all _ _ (fun i => type (ieval f i) = ieval A i) (fun i i_1 => (q8 (q14.run i) i_1).type = q15 i i_1) (Rep.reidx (Rep.reidx q3 q7) q14) q36 :); have q47 := (fun (q38 : Reidx q14.stage)
         (q39 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q7.run (q14.run (q38.run i)))), (q8 (q14.run (q38.run i)) i_1).type = q15 (q38.run i) i_1) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
         (Type u)) _ I _ (fun i => q2 (q7.run (q14.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q14) q38) :); have q41 := (Transfer.Prog.models_push _ (fun
         (ρ : @Sigma.{0, u + 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => ρ.2 → GermKit.D.{v}) (Arr.{u, v + 1} I Dyn.{v}) _ f _ (fun i => q8 (q14.run (q38.run i))) q40 (Rep.reidx (Rep.reidx q9 q14) q38) :);
         have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Type v) q17 _ A _ (fun i => q15 (q38.run i)) q41 (Rep.reidx q16 q38) :); have q43 := (@Transfer.Prog.models_assumeProof q38.stage
         (@Sigma.{max (u + 1) u (v + 1), max u (v + 1)} (@Sigma.{u + 1, max u (v + 1)} (@Sigma.{0, u + 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type u) fun (ρ : @Sigma.{0, u + 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => ρ.2 → GermKit.D.{v})
         fun (ρ : @Sigma.{u + 1, max u (v + 1)} (@Sigma.{0, u + 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type u) fun (ρ : @Sigma.{0, u + 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => ρ.2 → GermKit.D.{v}) => ρ.1.2 → Type v) (fun ρ =>
         ∀ (i : ρ.1.1.2), (ρ.1.2 i).type = ρ.2 i) (∀ (i : Obj.El I), type (ieval f i) = ieval A i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → GermKit.D)) (fun ρ => ρ.1.2 → Type v) q17 (Transfer.Prog.push
         ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → GermKit.D) (Arr I Dyn) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) f) A) h (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q14.run
         (q38.run i)))⟩, q8 (q14.run (q38.run i))⟩, q15 (q38.run i)⟩) q39 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q17 _ A _ (fun i => q15 (q38.run i)) q40 (Rep.reidx q16 q38) :);
         have q45 := (Transfer.Prog.rep_readType _ (fun ρ => (x : ρ.1.2) → ρ.2 x) _ _ q44 :); have q46 := (@Transfer.Prog.fits q38.stage
         ({ ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → GermKit.D)) × (ρ.1.2 → Type v) // ∀ (i : ρ.1.1.2), (ρ.1.2 i).type = ρ.2 i }) (fun ρ => (i : ρ.1.1.1.2) → ρ.1.2 i) (fun ρ i => cast (ρ.2 i) (ρ.1.1.2 i).val)
         (Transfer.Prog.assumeProof ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → GermKit.D)) × (ρ.1.2 → Type v)) (fun ρ => ∀ (i : ρ.1.1.2), (ρ.1.2 i).type = ρ.2 i) (∀ (i : Obj.El I), type (ieval f i) = ieval A i) (Transfer.Prog.push
         ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → GermKit.D)) (fun ρ => ρ.1.2 → Type v) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → GermKit.D) (Arr I Dyn) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
         (GermKit.U.standard (Type u)) Transfer.Prog.empty I) f) A) h) (DArr A) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q14.run (q38.run i)))⟩, q8 (q14.run (q38.run i))⟩, q15 (q38.run i)⟩, q39 i⟩) q43 q45 :);
         (Transfer.doneBase q38.stage _ q46 :) :); (Transfer.dischargeProof _ _ _ h _ q37 q47 :) :); (Transfer.discharge _ _ q17 _ _ q13 q48 :) :); (Transfer.discharge _ _ (Arr.{u, v + 1} I Dyn.{v}) _ _ q6 q49 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q51 :)
       exact Transfer.doneClose _ _ q53))

theorem Dyn.unpack_apply (A : I ⟶ᵢ fixed (Type v)) (f : I ⟶ᵢ Dyn.{v})
    (h : ∀ i, Dyn.type (f i) = A i) (i : I) :
    ibox (unpack A f h i) = f i := by
  (suffices q0 : ∀ {I : Type u} (A : I → Type v) (i : I) (f : I → GermKit.D) (h : ∀ (i : I), (f i).type = A i), { type := A i, val := (fun i => cast (unpack._proof_1 ⟨⟨⟨⟨PUnit.unit, I⟩, f⟩, A⟩, h⟩ i) (f i).val) i } = f i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q10 := Arr I (fixed (Type v))
      let q21 := Arr.{u, v + 1} I Dyn.{v}
      let q45 := deval (unpack A f h) i
      let q97 := Transfer.Prog.push.{max (u + 1) u (v + 1), max u (v + 1)} (@Sigma.{u + 1, max u (v + 1)} (@Sigma.{0, u + 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type u) fun (ρ : @Sigma.{0, u + 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type u) =>
        ρ.2 → GermKit.D.{v}) (fun (ρ : @Sigma.{u + 1, max u (v + 1)} (@Sigma.{0, u + 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type u) fun (ρ : @Sigma.{0, u + 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => ρ.2 → GermKit.D.{v}) =>
        ρ.1.2 → Type v) q10 (Transfer.Prog.push.{u + 1, max u (v + 1)} (@Sigma.{0, u + 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type u) (fun (ρ : @Sigma.{0, u + 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => ρ.2 → GermKit.D.{v}) q21
        (Transfer.Prog.push.{0, u + 1} PUnit.{1} (fun (ρ : PUnit.{1}) => Type u) (@GermKit.U.standard.{u + 2} (Type (u + 1)) (Type u)) Transfer.Prog.empty I) f) A
      have q107 := fun (q54 : ShelfModel.Stage) => have q105 := (fun (q55 : ShelfModel.Sample → Type u) (q56 : Rep q54 I q55) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ q55
        (@Transfer.Prog.models_empty q54) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ Dyn _ (fun i => GermKit.D) q57 (@Transfer.tr_std q54 (Type (v + 1)) GermKit.D) :);
        have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q58 :); have q104 := (fun (q60 : Reidx q54) (q61 : (i : ShelfModel.Sample) → q55 (@Reidx.run q54 q60 i) → GermKit.D.{v}) (q62 : Rep q60.stage f q61) =>
        have q63 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q55 (q60.run i)) (@Transfer.Prog.models_empty q60.stage) (Rep.reidx q56 q60) :); have q64 := (@Transfer.tr_std q60.stage (Type
        (v + 1)) (Type v) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q63 q64 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q65 :); have q103 := (fun (q67 : Reidx q60.stage) (q68 : (i : ShelfModel.Sample) → q55 (q60.run (q67.run i)) → Type v) (q69 : Rep q67.stage A q68) => have q89 := (fun (q70 : Obj.El I) (q71 : Reidx q67.stage)
        (q72 : (i : ShelfModel.Sample) → q55 (q60.run (q67.run (q71.run i)))) (q73 : Rep q71.stage q70 q72) => have q74 := (Rep.reidx (Rep.reidx (Rep.reidx q56 q60) q67) q71 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type u)
        (GermKit.U.standard (Type u)) _ I _ (fun i => q55 (q60.run (q67.run (q71.run i)))) (@Transfer.Prog.models_empty q71.stage) q74 :); have q76 := (@Transfer.tr_std q71.stage (Type (v + 1)) GermKit.D :);
        have q77 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ Dyn _ (fun i => GermKit.D) q75 q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q21 _ f _ (fun i => q61
        (q67.run (q71.run i))) q77 (Rep.reidx (Rep.reidx q62 q67) q71) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q70 _ q72 q78 q73 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I Dyn f q70) _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => GermKit.D) Dyn _ (ieval f q70) _ (fun i => q61 (q67.run (q71.run i)) (q72 i)) (@Transfer.Prog.models_empty q71.stage) q80 :);
        have q82 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.type) _ _ q81 :); have q83 := (@Transfer.tr_std q71.stage (Type (v + 1)) (Type v) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type
        (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q75 q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ A _ (fun i => q68 (q71.run i)) q84 (Rep.reidx q69 q71) :); have q86 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) I _ q70 _ q72 q85 q73 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) A q70) _ q86 :); (Transfer.tr_eq _ _ (type (ieval f q70)) (ieval A q70) _ _ q82 q87 :) :);
        have q90 := (Transfer.tr_all _ _ (fun i => type (ieval f i) = ieval A i) (fun i i_1 => (q61 (q67.run i) i_1).type = q68 i i_1) (Rep.reidx (Rep.reidx q56 q60) q67) q89 :); have q102 := (fun (q91 : Reidx q67.stage)
        (q92 : ∀ (i : ShelfModel.Sample) (i_1 : q55 (q60.run (q67.run (q91.run i)))), (q61 (q67.run (q91.run i)) i_1).type = q68 (q91.run i) i_1) => have q93 := (Rep.reidx (Rep.reidx (Rep.reidx q56 q60) q67) q91 :);
        have q94 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q55 (q60.run (q67.run (q91.run i)))) (@Transfer.Prog.models_empty q91.stage) q93 :); have q95 := (Transfer.Prog.models_push _
        (fun (ρ : @Sigma.{0, u + 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => ρ.2 → GermKit.D.{v}) q21 _ f _ (fun i => q61 (q67.run (q91.run i))) q94 (Rep.reidx (Rep.reidx q62 q67) q91) :); have q96 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → Type v) q10 _ A _ (fun i => q68 (q91.run i)) q95 (Rep.reidx q69 q91) :); have q98 := (@Transfer.Prog.models_assumeProof q91.stage
        (@Sigma.{max (u + 1) u (v + 1), max u (v + 1)} (@Sigma.{u + 1, max u (v + 1)} (@Sigma.{0, u + 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type u) fun (ρ : @Sigma.{0, u + 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => ρ.2 → GermKit.D.{v})
        fun (ρ : @Sigma.{u + 1, max u (v + 1)} (@Sigma.{0, u + 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type u) fun (ρ : @Sigma.{0, u + 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => ρ.2 → GermKit.D.{v}) => ρ.1.2 → Type v) (fun ρ =>
        ∀ (i : ρ.1.1.2), (ρ.1.2 i).type = ρ.2 i) (∀ (i : Obj.El I), type (ieval f i) = ieval A i) q97 h (fun i => ⟨⟨⟨PUnit.unit, q55 (q60.run (q67.run (q91.run i)))⟩, q61 (q67.run (q91.run i))⟩, q68 (q91.run i)⟩) q92 q96 :);
        have q99 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q10 _ A _ (fun i => q68 (q91.run i)) q94 (Rep.reidx q69 q91) :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => (x : ρ.1.2) → ρ.2 x) _ _ q99 :);
        have q101 := (@Transfer.Prog.fits q91.stage ({ ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → GermKit.D)) × (ρ.1.2 → Type v) // ∀ (i : ρ.1.1.2), (ρ.1.2 i).type = ρ.2 i }) (fun ρ => (i : ρ.1.1.1.2) → ρ.1.2 i) (fun ρ i => cast
        (ρ.2 i) (ρ.1.1.2 i).val) (Transfer.Prog.assumeProof ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → GermKit.D)) × (ρ.1.2 → Type v)) (fun ρ => ∀ (i : ρ.1.1.2), (ρ.1.2 i).type = ρ.2 i) (∀ (i : Obj.El I), type
        (ieval f i) = ieval A i) q97 h) (DArr A) (fun i => ⟨⟨⟨⟨PUnit.unit, q55 (q60.run (q67.run (q91.run i)))⟩, q61 (q67.run (q91.run i))⟩, q68 (q91.run i)⟩, q92 i⟩) q98 q100 :); (Transfer.doneBase q91.stage _ q101 :) :);
        (Transfer.dischargeProof _ _ _ h _ q90 q102 :) :); (Transfer.discharge _ _ q10 _ _ q66 q103 :) :); (Transfer.discharge _ _ q21 _ _ q59 q104 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q54 (Type (u + 1)) (Type u)) q105 :)
      have q132 := fun (q1 : ShelfModel.Stage) => have q130 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q4 (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) :);
        have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q129 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Type v) (q9 : Rep q7.stage A q8) => have q127 := (fun
        (q11 : Reidx q7.stage) (q12 : (i : ShelfModel.Sample) → q2 (q7.run (q11.run i))) (q13 : Rep q11.stage i q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run
        (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q7) q11) :); have q15 := (@Transfer.tr_std q11.stage (Type (v + 1)) GermKit.D :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1))
        (GermKit.U.standard (Type (v + 1))) _ Dyn _ (fun i => GermKit.D) q14 q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q126 := (fun (q18 : Reidx q11.stage) (q19 : (i : ShelfModel.Sample) → q2
        (@Reidx.run q1 q7 (@Reidx.run (@Reidx.stage q1 q7) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q11) q18 i))) → GermKit.D.{v}) (q20 : Rep q18.stage f q19) => have q41 := (fun (q22 : Obj.El I) (q23 : Reidx q18.stage)
        (q24 : (i : ShelfModel.Sample) → q2 (q7.run (q11.run (q18.run (q23.run i))))) (q25 : Rep q23.stage q22 q24) => have q26 := (@Transfer.tr_std q23.stage (Type (v + 1)) GermKit.D :); have q27 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q11) q18) q23 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run (q11.run (q18.run (q23.run i)))))
        (@Transfer.Prog.models_empty q23.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ Dyn _ (fun i => GermKit.D) q28 q26 :); have q30 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) q21 _ f _ (fun i => q19 (q23.run i)) q29 (Rep.reidx q20 q23) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q22 _ q24 q30 q25 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I Dyn f q22) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => GermKit.D) Dyn _ (ieval f q22) _ (fun i => q19 (q23.run i) (q24 i)) (@Transfer.Prog.models_empty q23.stage) q32 :);
        have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.type) _ _ q33 :); have q35 := (@Transfer.tr_std q23.stage (Type (v + 1)) (Type v) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type
        (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q28 q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ A _ (fun i => q8 (q11.run (q18.run (q23.run i)))) q36 (Rep.reidx (Rep.reidx
        (Rep.reidx q9 q11) q18) q23) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q22 _ q24 q37 q25 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) A q22) _ q38 :);
        (Transfer.tr_eq _ _ (type (ieval f q22)) (ieval A q22) _ _ q34 q39 :) :); have q42 := (Transfer.tr_all _ _ (fun i => type (ieval f i) = ieval A i) (fun i i_1 => (q19 i i_1).type = q8 (q11.run (q18.run i)) i_1) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q11) q18) q41 :); have q125 := (fun (q43 : Reidx q18.stage) (q44 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q7.run (q11.run (q18.run (q43.run i))))), (q19 (q43.run i) i_1).type = q8 (q11.run (q18.run
        (q43.run i))) i_1) => have q46 := (@Transfer.tr_std q43.stage (Type (v + 1)) (Type v) :); have q47 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q11) q18) q43 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type u)
        (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run (q11.run (q18.run (q43.run i))))) (@Transfer.Prog.models_empty q43.stage) q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type
        (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q48 q46 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ A _ (fun i => q8 (q11.run (q18.run (q43.run i)))) q49 (Rep.reidx (Rep.reidx
        (Rep.reidx q9 q11) q18) q43) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q12 (q18.run (q43.run i))) q50 (Rep.reidx (Rep.reidx q13 q18) q43) :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I (fixed (Type v)) A i) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ (ieval A i) _ (fun i => q8 (q11.run (q18.run (q43.run i))) (q12 (q18.run (q43.run i))))
        (@Transfer.Prog.models_empty q43.stage) q52 :); have q108 := (@Transfer.Prog.models_assumeProof q43.stage (@Sigma.{max (u + 1) u (v + 1), max u (v + 1)} (@Sigma.{u + 1, max u (v + 1)} (@Sigma.{0, u + 1} PUnit.{1} fun
        (ρ : PUnit.{1}) => Type u) fun (ρ : @Sigma.{0, u + 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => ρ.2 → GermKit.D.{v}) fun (ρ : @Sigma.{u + 1, max u (v + 1)} (@Sigma.{0, u + 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type u) fun
        (ρ : @Sigma.{0, u + 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => ρ.2 → GermKit.D.{v}) => ρ.1.2 → Type v) (fun ρ => ∀ (i : ρ.1.1.2), (ρ.1.2 i).type = ρ.2 i) (∀ (i : Obj.El I), type (ieval f i) = ieval A i) q97 h (fun i =>
        ⟨⟨⟨PUnit.unit, q2 (q7.run (q11.run (q18.run (q43.run i))))⟩, q19 (q43.run i)⟩, q8 (q11.run (q18.run (q43.run i)))⟩) q44 (@Transfer.Prog.models_push _ _ _ q10 _ A _ _ (@Transfer.Prog.models_push _ _ _ q21 _ f _ _ q48
        (@Rep.reidx _ q21 _ f q19 q20 q43)) (Rep.reidx (Rep.reidx (Rep.reidx q9 q11) q18) q43)) :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q107) _ q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2 → Type v) q10 _ A _ (fun i => q8 (q11.run (q18.run (q43.run i)))) q48 (Rep.reidx (Rep.reidx (Rep.reidx q9 q11) q18) q43) :); have q111 := (@Transfer.Prog.models_push q43.stage ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v))
        (fun ρ => (x : ρ.1.2) → ρ.2 x) (DArr A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Type v) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) A)
        (unpack A f h) (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q11.run (q18.run (q43.run i))))⟩, q8 (q11.run (q18.run (q43.run i)))⟩) (fun (i : ShelfModel.Sample) (i_1 : q2 (q7.run (q11.run (q18.run (q43.run i))))) => cast (α := (q19
        (q43.run i) i_1).type) ((⟨Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → GermKit.D)) => ρ.1.2 → Type v) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type u) => ρ.2 → GermKit.D) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
        Type u) PUnit.unit (q2 (q7.run (q11.run (q18.run (q43.run i)))))) (q19 (q43.run i))) (q8 (q11.run (q18.run
        (q43.run i)))), q44 i⟩ : { ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → GermKit.D)) × (ρ.1.2 → Type v) // ∀ (i : ρ.1.1.2), GermKit.D.type (ρ.1.2 i) = ρ.2 i }).2 i_1) (q19 (q43.run i) i_1).val) q110 q109 :);
        have q112 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q12 (q18.run (q43.run i))) q111 (Rep.reidx (Rep.reidx q13 q18) q43) :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (@deval._proof_1 I A
        (unpack A f h) i) _ q112 :); have q114 := (@Transfer.Prog.models_push q43.stage ((_ : PUnit.{1}) × Type v) (fun ρ => ρ.2) (ieval A i) (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) (GermKit.U.standard (Type v)) Transfer.Prog.empty
        (ieval A i)) q45 (fun i => ⟨PUnit.unit, q8 (q11.run (q18.run (q43.run i))) (q12 (q18.run (q43.run i)))⟩) (fun (i : ShelfModel.Sample) => cast (α := (q19 (q43.run i) (q12 (q18.run (q43.run i)))).type) ((⟨Sigma.mk (β := fun
        (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → GermKit.D)) => ρ.1.2 → Type v) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type u) => ρ.2 → GermKit.D) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type u) PUnit.unit (q2 (q7.run (q11.run
        (q18.run (q43.run i)))))) (q19 (q43.run i))) (q8 (q11.run (q18.run (q43.run i)))), q44 i⟩ : { ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → GermKit.D)) × (ρ.1.2 → Type v) // ∀ (i : ρ.1.1.2), GermKit.D.type (ρ.1.2 i) = ρ.2 i }).2
        (q12 (q18.run (q43.run i)))) (q19 (q43.run i) (q12 (q18.run (q43.run i)))).val) q53 q113 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (@ibox._proof_1 (ieval A i) q45) _ q114 :); have q116 := (@Transfer.tr_std q43.stage (Type
        (v + 1)) GermKit.D :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ Dyn _ (fun i => GermKit.D) q48 q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) q21 _ f _ (fun i => q19 (q43.run i)) q117 (Rep.reidx q20 q43) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q12 (q18.run (q43.run i))) q118 (Rep.reidx (Rep.reidx q13 q18) q43) :);
        have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Dyn f i) _ q119 :); have q121 := (Transfer.tr_eq _ _ (ibox q45) (ieval f i) _ _ q115 q120 :); have q123 := (fun (q122 : ShelfModel.Sample) => q0 _ (q12 (q18.run
        (q43.run q122))) _ (q44 q122) :); (Transfer.doneBase q43.stage _ (Transfer.finish _ _ q121 q123) :) :); (Transfer.dischargeProof _ _ _ h _ q42 q125 :) :); (Transfer.discharge _ _ q21 _ _ q17 q126 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q3 q7) q127 :) :); (Transfer.discharge _ _ q10 _ _ q6 q129 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q130 :)
      exact Transfer.doneClose _ _ q132); clear I unpack_apply A f h i; intro I A i f h)
  change GermKit.D.mk (A i) (cast (h i) (f i).val) = _
  suffices ∀ T (e : (f i).type = T), GermKit.D.mk T (cast e (f i).val) = f i from this _ _
  rintro _ rfl; rfl

@[simp] theorem ibox_itransport (A B : Obj) (h : A = B) (x : A) :
    ibox (itransport _ _ h x) = ibox x := by subst B; rw [itransport_eq]

variable [Testable I]

def packSec (x : ∀ i, A i) (hx : Legal x) : ISections A :=
  Dyn.unpack (opack A) (opack fun i => ibox (x i)) fun i => by
    rw [opack_apply hx.boxed, opack_apply hx.family, Dyn.type_ibox]

@[simp] theorem eval_pack_sec (x : ∀ i, A i) (hx : Legal x) (h : Legal A) (i : I) :
    evalSec (packSec x hx) h i = x i := by
  apply ibox_inj
  unfold evalSec packSec
  rw [ibox_itransport, Dyn.unpack_apply, opack_apply hx.boxed]

theorem evalSec_ext (h : Legal A) {x y : ISections A}
    (e : ∀ i, evalSec x h i = evalSec y h i) : x = y := by
  refine darr_ext (B := opack A) fun i => ibox_inj ?_
  simpa [evalSec] using congrArg ibox (e i)

theorem Legal.sections {x : ∀ i, A i} (hx : Legal x) :
    ∃ y : ISections A, ∃ h, x = evalSec y h :=
  ⟨packSec x hx, hx.family, funext fun _ => (eval_pack_sec ..).symm⟩

set_option maxRecDepth 100000 in
theorem legal_evalSec :
    Legal (@evalSec.{u,v}) := by (set_option backward.isDefEq.respectTransparency false in
                                  let q10 := internalSpace Dyn
                                  have q51 := instAllLegalEl (GermKit.U.standard (Type (v + 1)))
                                  let q63 := Space.hom (trivialSpace Unit) (Space.hom q10 (internalSpace Dyn))
                                  let q66 := Space.hom (internalSpace Dyn) q63
                                  let q69 := Space.hom (trivialSpace Unit) q66
                                  exact fun (q1 : Probe) => have q71 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El.{3} (Probe.obj q2) → Obj.{u}) (q5 : Plot q4) => have q68 := (fun (q6 : Probe) (q7 : Obj.El
                                    (Arr q6.obj q2.obj)) (q8 : (j : Obj.El.{3} (Probe.obj q6)) → Obj.El.{u} (q4 (@ieval.{3, 3} (Probe.obj q6) (Probe.obj q2) q7 j)) → Obj.{v}) (q9 : Plot q8) => have q65 := (fun (q11 : Probe) (q12 : Obj.El
                                    (Arr q11.obj q6.obj)) (q13 : ∀ (j : Obj.El q11.obj), Testable (q4 (ieval q7 (ieval q12 j)))) (q14 : Plot q13) => have q62 := (fun (q15 : Probe) (q16 : Obj.El (Arr q15.obj q11.obj))
                                    (q17 : (j : Obj.El q15.obj) → Obj.El (ISections (q8 (ieval q12 (ieval q16 j))))) (q18 : Plot q17) => have q60 := (fun (q19 : Probe) (q20 : Obj.El (Arr q19.obj q15.obj))
                                    (q21 : ∀ (j : Obj.El q19.obj), Legal (q8 (ieval q12 (ieval q16 (ieval q20 j))))) (q22 : Plot q21) => have q58 := (fun (q23 : Probe) (q24 : Obj.El (Arr q23.obj q19.obj))
                                    (q25 : (j : Obj.El q23.obj) → Obj.El (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q20 (ieval q24 j))))))) (q26 : Plot q25) => have q30 := (fun (q27 : Obj.El q23.obj) => have q28 := (@opack_apply _ _ (q13
                                    (ieval q16 (ieval q20 (ieval q24 q27)))) _ (q21 (ieval q24 q27)) (q25 q27) :); (itransport._proof_2 _ _ q28 (deval (q17 (ieval q20 (ieval q24 q27))) (q25 q27)) :) :); have q33 := (fun
                                    (q31 : Obj.El q23.obj) => @opack_apply _ _ (q13 (ieval q16 (ieval q20 (ieval q24 q31)))) _ (q21 (ieval q24 q31)) (q25 q31) :); have q34 := (@legal_auto _ _ _ (instAllLegalEl (fixed
                                    (Option Unit))) Transfer.Prog.empty q23 :); have q35 := (Plot.app (@legal_ieval_const q23.obj q19.obj q24 q23) (plot_id q23) :); have q36 := (Plot.app (@legal_ieval_const q19.obj q15.obj q20 q23) q35 :);
                                    have q37 := (Plot.app (@legal_ieval_const q15.obj q11.obj q16 q23) q36 :); have q38 := (Plot.app (@legal_ieval_const q11.obj q6.obj q12 q23) q37 :); have q39 := (Plot.app
                                    (@legal_ieval_const q6.obj q2.obj q7 q23) q38 :); have q40 := (Plot.app (legal_ieval q23) (Plot.app (Plot.asLegal q5 q23) q39) :); have q41 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Type (v + 1))))
                                    (GermKit.U.standard (Type v)) q23 :); have q43 := (fun (q42 : Obj.El q23.obj) => q13 (ieval q16 (ieval q20 (ieval q24 q42))) :); have q44 := (@plot_opack _ _ _ q43 _ (Plot.app
                                    (Plot.asLegal q5 q23) q39) q41 (Plot.app (Plot.asLegal q9 q23) q38) :); have q45 := (Transfer.Prog.plot_push _ (fun ρ => Type v) q34 (Plot.app (Plot.app (Plot.app q40 q41) q44) q26) :);
                                    have q46 := (Transfer.Prog.plot_push _ (fun ρ => Type v) q45 (@Plot.app q23 _ _ q10 _ _ _ _ (Plot.app (Plot.asLegal q9 q23) q38) _ q26) :); have q47 := (@Transfer.Prog.plot_assumeProof _ _ (fun ρ =>
                                    ρ.1.2 = ρ.2) _ _ q33 q46 :); have q50 := (fun (q48 : Obj.El q23.obj) => @deval._proof_1 (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q48)))))) (opack (q8 (ieval q12 (ieval q16 (ieval q20
                                    (ieval q24 q48)))))) (q17 (ieval q20 (ieval q24 q48))) (q25 q48) :); have q52 := (@plot_opack _ _ _ q43 _ (Plot.app (Plot.asLegal q5 q23) q39) (@legal_auto _ _ _ q51 (fixed (Type v)) q23) (Plot.app
                                    (Plot.asLegal q9 q23) q38) :); have q53 := (Transfer.Prog.plot_push _ (fun ρ => Type u) q34 (Plot.app (Plot.asLegal q5 q23) q39) :); have q54 := (Transfer.Prog.plot_push _ (fun ρ =>
                                    ρ.2 → Type v) q53 q52 :); have q55 := (@Transfer.Prog.plot_push _ _ (fun ρ => (x : ρ.1.2) → ρ.2 x) (fun i => DArr (opack (q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i))))))) _ _ q54 (Plot.app
                                    (Plot.asLegal q18 q23) q36) :); have q56 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q55 q26 :); have q57 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i => deval (q17 (ieval q20
                                    (ieval q24 i))) (q25 i)) q47 (@Transfer.Prog.plot_read _ _ _ _ _ _ q50 q56) :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q30 q57 :) :); (@plot_fun q19 (fun i => Obj.El (q4 (ieval q7 (ieval q12 (ieval q16
                                    (ieval q20 i)))))) (fun i x => Obj.El (q8 (ieval q12 (ieval q16 (ieval q20 i))) x)) q10 (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q20 i))))))
                                    (fun i x => instLawElInternalSpaceDyn (q8 (ieval q12 (ieval q16 (ieval q20 i))) x)) (fun i i_1 => itransport (ieval (opack (q8 (ieval q12 (ieval q16 (ieval q20 i))))) i_1) (q8 (ieval q12 (ieval q16
                                    (ieval q20 i))) i_1) (evalSec._proof_1 (q21 i) i_1) (deval (q17 (ieval q20 i)) i_1)) q58 :) :); (@plot_fun q15 (fun i => Legal (q8 (ieval q12 (ieval q16 i)))) (fun i x => (i_1 : Obj.El (q4 (ieval q7
                                    (ieval q12 (ieval q16 i))))) → Obj.El (q8 (ieval q12 (ieval q16 i)) i_1)) (trivialSpace Unit) (Space.hom.{u + 1, v + 1} q10 (internalSpace Dyn)) (fun i => instLawTrivialSpaceUnit (Legal (q8 (ieval q12
                                    (ieval q16 i))))) (fun i x => instLawForallHom) (fun i h i_1 => itransport (ieval (opack (q8 (ieval q12 (ieval q16 i)))) i_1) (q8 (ieval q12 (ieval q16 i)) i_1) (evalSec._proof_1 h i_1) (deval
                                    (q17 i) i_1)) q60 :) :); (@plot_fun q11 (fun i => Obj.El (ISections (q8 (ieval q12 i)))) (fun i x => Legal (q8 (ieval q12 i)) → (i_1 : Obj.El (q4 (ieval q7 (ieval q12 i)))) → Obj.El (q8
                                    (ieval q12 i) i_1)) (internalSpace Dyn) q63 (fun i => instLawElInternalSpaceDyn (ISections (q8 (ieval q12 i)))) (fun i x => instLawForallHom) (fun i x h i_1 => itransport (ieval (opack (q8
                                    (ieval q12 i))) i_1) (q8 (ieval q12 i) i_1) (evalSec._proof_1 h i_1) (deval x i_1)) q62 :) :); (@plot_fun q6 (fun i => Testable (q4 (ieval q7 i))) (fun i x => Obj.El (ISections (q8 i)) → Legal
                                    (q8 i) → (i_1 : Obj.El (q4 (ieval q7 i))) → Obj.El (q8 i i_1)) (trivialSpace Unit) q66 (fun i => instLawTrivialSpaceUnit (Testable (q4 (ieval q7 i)))) (fun i x => instLawForallHom) (fun i [Testable (q4
                                    (ieval q7 i))] x h i_1 => itransport (ieval (opack (q8 i)) i_1) (q8 i i_1) (evalSec._proof_1 h i_1) (deval x i_1)) q65 :) :); (@plot_fun q2 (fun (i : Obj.El.{3} (Probe.obj q2)) =>
                                    Obj.El.{u} (q4 i) → Obj.{v}) (fun i x => [Testable (q4 i)] → Obj.El (ISections x) → Legal x → (i : Obj.El (q4 i)) → Obj.El (x i)) (Space.hom.{u + 1, v + 2} q10 (internalSpace Dyn)) q69 (fun i =>
                                    instLawForallHom) (fun i x => instLawForallHom) (fun i {A} [Testable (q4 i)] x h i_1 => itransport (ieval (opack A) i_1) (A i_1) (evalSec._proof_1 h i_1) (deval x i_1)) q68 :) :);
                                    (@plot_fun q1 (fun i => Obj) (fun (i : Obj.El q1.obj) (x : Obj.{u}) => {A : Obj.El x → Obj.{v}} → [Testable x] → Obj.El (ISections A) → Legal A → (i : Obj.El x) → Obj.El (A i)) (internalSpace Dyn)
                                       (Space.hom (Space.hom.{u + 1, v + 2} q10 (internalSpace Dyn)) q69) (fun i => instLawElInternalSpaceDyn (GermKit.U.standard (Type u))) (fun i x => instLawForallHom)
                                       (fun i {I} {A} [Testable I] x h i_1 => itransport (ieval (opack A) i_1) (A i_1) (evalSec._proof_1 h i_1) (deval x i_1)) q71 :))

theorem legal_packSec :
    Legal (@packSec.{u,v}) := by exact fun (I : Probe) => plot_fun fun (J : Probe) (r : Obj.El (↑J ⟶ᵢ ↑I)) (x : Obj.El ↑J → Obj) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : Obj.El (↑J_1 ⟶ᵢ ↑J)) (x_1 : (j : Obj.El ↑J_1) → Obj.El (x
                                   (ieval r j)) → Obj) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : ∀ (j : Obj.El ↑J_2), Testable (x (ieval r (ieval r_1 j)))) (a : Plot x_2) => plot_fun fun (J_3 : Probe)
                                   (r_2 : Obj.El (↑J_3 ⟶ᵢ ↑J_2)) (x_3 : (j : Obj.El ↑J_3) → (i : Obj.El (x (ieval r (ieval r_1 (ieval r_2 j))))) → Obj.El (x_1 (ieval r_1 (ieval r_2 j)) i)) (a : Plot x_3) => plot_fun fun (J_4 : Probe)
                                   (r_3 : Obj.El (↑J_4 ⟶ᵢ ↑J_3)) (x_4 : ∀ (j : Obj.El ↑J_4), Legal (x_3 (ieval r_3 j))) (a : Plot x_4) =>
                                   Transfer.Prog.plot_read { ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → GermKit.D)) × (ρ.1.2 → Type v) // ∀ (i : ρ.1.1.2), (ρ.1.2 i).type = ρ.2 i } (fun
                                   (ρ : { ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → GermKit.D)) × (ρ.1.2 → Type v) // ∀ (i : ρ.1.1.2), (ρ.1.2 i).type = ρ.2 i }) => (i : ρ.1.1.1.2) → ρ.1.2 i) (fun
                                   (ρ : { ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → GermKit.D)) × (ρ.1.2 → Type v) // ∀ (i : ρ.1.1.2), (ρ.1.2 i).type = ρ.2 i }) (i : ρ.1.1.1.2) => cast ((fun
                                   (ρ : { ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → GermKit.D)) × (ρ.1.2 → Type v) // ∀ (i : ρ.1.1.2), (ρ.1.2 i).type = ρ.2 i }) (i : ρ.1.1.1.2) => ρ.2 i) ρ i) (ρ.1.1.2 i).val)
                                   (Transfer.Prog.plot_assumeProof ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → GermKit.D)) × (ρ.1.2 → Type v)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → GermKit.D)) × (ρ.1.2 → Type v)) =>
      ∀ (i : ρ.1.1.2), (ρ.1.2 i).type = ρ.2 i) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → GermKit.D)) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → GermKit.D)) => ρ.1.2 → Type v) (Transfer.Prog.plot_push
      ((_ : PUnit.{1}) × Type u) (fun (ρ : (_ : PUnit.{1}) × Type u) => ρ.2 → GermKit.D) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Type u) (legal_auto Transfer.Prog.empty J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app
      (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_opack (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app
      (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (legal_auto Dyn J_4) (plot_fun fun (J_5 : Probe) (r_4 : Obj.El
      (↑J_5 ⟶ᵢ ↑J_4)) (x_5 : (j : Obj.El ↑J_5) → Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j))))))) (a : Plot x_5) => plot_ibox (Plot.app (Plot.app (Plot.asLegal ‹Plot x_3› J_5) (Plot.app (legal_ieval_const r_3 J_5)
      (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) ‹Plot x_5›)))) (plot_opack (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4)
      (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (legal_auto (fixed (Type v)) J_4) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
      (legal_ieval_const r_3 J_4) (plot_id J_4))))))))

end OAI.NumberTheory.RankCircuits.NSA
