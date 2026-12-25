-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Oracle.Base
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Split

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v

/-- Family predicate on a type over large domains. -/
structure Club (α : Type u) where
  member {I : Obj.{3}} (x : I → α) : Prop
  empty {I : Obj.{3}} (x : I → α) : (¬ Nonempty I) → member x
  pull {I J : Obj.{3}} {x : I → α} (f : J → I) :
    member x → IsInternal f → member (fun j => x (f j))
  split {I : Obj.{3}} {x : I → α} (p : IPred I) :
    member (fun i : ISub p => x (ival i)) →
    member (fun i : ISub (otherSide p) => x (ival i)) →
    member x

namespace Club
variable {I J : Obj.{3}} {α : Type u} {β : Type v}

def map (t : Club β) (f : α → β) : Club α where
  member x := t.member (fun i => f (x i))
  empty _ := t.empty _
  pull p h := t.pull p h
  split {_ x} p := t.split (x:=fun i => f (x i)) p

def space (s : Club α) : Space where
  Carrier := α
  plot x := s.member x
  empty h x := s.empty x h
  reindex h r := s.pull r h (isInternal_arr _)
  patch := by
    intro I p x y z hx hy l r
    apply s.split p
    · rw [show (fun i : ISub p => z (ival i)) = fun i => x (ival i)
          from funext fun i => l _ (by (suffices q0 : ∀ (capture : Type 3) (p : capture → Prop) (i : Subtype p), p i.val from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I.obj q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                             (Type 3)) _ I.obj _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4
                                             (@Transfer.tr_std q1 Type Prop) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q29 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2
                                             (q7.run i) → Prop) (q9 : Rep q7.stage p q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ (fun i => q2 (q7.run i))
                                             (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I.obj) _ p _ q8 q10 q9 :);
                                             have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q11 :); have q28 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → Subtype (q8 (q13.run i)))
                                             (q15 : Rep q13.stage i q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ (fun i => q2 (q7.run (q13.run i)))
                                             (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i =>
                                             Prop) q16 (@Transfer.tr_std q13.stage Type Prop) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I.obj (fixed Prop)) _ p _ (fun i => q8 (q13.run i)) q17
                                             (Rep.reidx q9 q13) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I.obj p i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ q14 (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q16
                                             (Rep.reidx q9 q13)) q15) :); have q20 := (@Transfer.Prog.models_push q13.stage ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I.obj (Transfer.Prog.push
                                             ((_ : (_ : PUnit.{1}) × Type 3) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I.obj (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type) (GermKit.U.standard Type)
                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty I.obj) (fixed Prop)) p) (ival i) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q13.run i))⟩, Prop⟩, q8
                                             (q13.run i)⟩) (fun i => (q14 i).val) q18 q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj (fixed Prop) p (ival i)) _ q20 :); have q22 := (Transfer.Prog.models_push _
                                             (fun ρ => Prop) (fixed Prop) _ (ieval p (ival i)) _ (fun i => q8 (q13.run i) (q14 i).val) (@Transfer.Prog.models_empty q13.stage) q21 :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                             ρ.2) _ _ q22 :); have q26 := (fun (q24 : ShelfModel.Sample) => q0 (q2 (q7.run (q13.run q24))) (q8 (q13.run q24)) (q14 q24) :); (Transfer.doneBase q13.stage _ (Transfer.finish
                                             (ival i ∈ p) _ q23 q26) :) :); (Transfer.discharge _ _ (ISub p) _ _ q12 q28 :) :); (Transfer.discharge _ _ (IPred I.obj) _ _ q6 q29 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q30 :)
                                           exact Transfer.doneClose _ _ q32); clear p l r i; intro capture p i); exact i.property)]
      exact s.pull _ hx (by (set_option backward.isDefEq.respectTransparency false in
                             have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I.obj q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                               (Type 3)) _ I.obj _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4
                               (@Transfer.tr_std q1 Type Prop) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q45 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Prop)
                               (q9 : Rep q7.stage p q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
                               (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I.obj) _ p _ q8 q10 q9 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q11 :);
                               have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ (ISub p) _ (fun i => Subtype (q8 i)) (@Transfer.Prog.models_empty q7.stage) q12 :);
                               have q14 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ (fun i => q2 (q7.run i)) q13 (Rep.reidx q3 q7) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
                               ρ.1.2 → ρ.2) _ _ q14 :); have q39 := (fun (q16 : Obj.El (Arr (ISub p) I.obj)) (q17 : Reidx q7.stage) (q18 : (i : ShelfModel.Sample) → Subtype (q8 (q17.run i)) → q2 (q7.run (q17.run i)))
                               (q19 : Rep q17.stage q16 q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ (fun i => q2 (q7.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage)
                               (Rep.reidx (Rep.reidx q3 q7) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I.obj) _ p _ (fun i => q8 (q17.run i)) q20 (Rep.reidx q9 q17) :);
                               have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q21 :); have q37 := (fun (q23 : Obj.El (ISub p)) (q24 : Reidx q17.stage) (q25 : (i : ShelfModel.Sample) → Subtype (q8 (q17.run
                               (q24.run i)))) (q26 : Rep q24.stage q23 q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ (fun i => q2 (q7.run (q17.run (q24.run i))))
                               (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q17) q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I.obj) _ p _ (fun i => q8 (q17.run
                               (q24.run i))) q27 (Rep.reidx (Rep.reidx q9 q17) q24) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Subtype ρ.2) (ISub p) _ q23 _ q25 q28 q26 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
                               (@ival._proof_1 I.obj p q23) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ (ISub p) _ (fun i => Subtype (q8 (q17.run (q24.run i))))
                               (@Transfer.Prog.models_empty q24.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ (fun i => q2 (q7.run
                               (q17.run (q24.run i)))) q31 (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q17) q24) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (ISub p) I.obj) _ q16 _ (fun i => q18 (q24.run i)) q32
                               (Rep.reidx q19 q24) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (ISub p) _ q23 _ q25 q33 q26 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1
                               (ISub p) I.obj q16 q23) _ q34 :); (Transfer.tr_eq _ _ (ival q23) (ieval q16 q23) _ _ q30 q35 :) :); (Transfer.tr_all (ISub p) _ (fun i => ival i = ieval q16 i) (fun i i_1 => i_1.val = q18 i i_1) q22 q37 :) :);
                               have q40 := (@Transfer.tr_ex q7.stage (Arr (ISub p) I.obj) (fun i => Subtype (q8 i) → q2 (q7.run i)) (fun g => ∀ (i : Obj.El (ISub p)), ival i = ieval g i) (fun i g => ∀ (i_1 : Subtype
                               (q8 i)), i_1.val = g i_1) q15 q39 :); have q43 := (fun (q41 : ShelfModel.Sample) => @AutoInt.solve (Subtype (q8 q41)) (q2 (q7.run q41)) Subtype.val :); (Transfer.doneBase q7.stage _
                               (Transfer.finish _ _ q40 q43) :) :); (Transfer.discharge _ _ (IPred I.obj) _ _ q6 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q46 :)
                             exact AutoInt.of_spec (Transfer.doneClose _ _ q48)))

    · rw [show (fun i : ISub (otherSide p) => z (ival i)) = fun i => y (ival i)
          from funext fun i => r _ (by (suffices q0 : ∀ (capture : Type 3) (p : capture → Prop) (i : { i // ¬p i }), ¬p i.val from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I.obj q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                             (Type 3)) _ I.obj _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4
                                             (@Transfer.tr_std q1 Type Prop) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q34 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2
                                             (q7.run i) → Prop) (q9 : Rep q7.stage p q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ (fun i => q2 (q7.run i))
                                             (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 I.obj p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ q8 q10 q9) :);
                                             have q12 := (@Transfer.Prog.models_push q7.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred I.obj) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard
                                             (Type 3)) Transfer.Prog.empty I.obj) (otherSide p) (fun i => ⟨PUnit.unit, q2 (q7.run i)⟩) (fun i i_1 => ¬q8 i i_1) q10 q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                             Subtype ρ.2) _ _ q12 :); have q32 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → { i_1 // ¬q8 (q14.run i) i_1 }) (q16 : Rep q14.stage i q15) =>
                                             have q17 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ (fun i => q2 (q7.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx
                                             (Rep.reidx q3 q7) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q17 (@Transfer.tr_std q14.stage Type Prop) :);
                                             have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I.obj (fixed Prop)) _ p _ (fun i => q8 (q14.run i)) q18 (Rep.reidx q9 q14) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
                                             (@otherSide._proof_1 I.obj p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q17 (Rep.reidx q9 q14)) :); have q21 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Type 3) (fun ρ =>
                                             ρ.2 → Prop) (IPred I.obj) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty I.obj) (otherSide p) (fun i => ⟨PUnit.unit, q2 (q7.run (q14.run i))⟩)
                                             (fun i i_1 => ¬q8 (q14.run i) i_1) q17 q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Subtype ρ.2) (ISub (otherSide p)) _ i _ q15 q21 q16 :);
                                             have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I.obj (otherSide p) i) _ q22 :); have q24 := (@Transfer.Prog.models_push q14.stage
                                             ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I.obj (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type 3) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I.obj (fixed Prop))
                                             (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty I.obj)
                                             (fixed Prop)) p) (ival i) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q14.run i))⟩, Prop⟩, q8 (q14.run i)⟩) (fun i => (q15 i).val) q19 q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _
                                             (@ieval._proof_1 I.obj (fixed Prop) p (ival i)) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval p (ival i)) _ (fun i => q8 (q14.run i) (q15 i).val)
                                             (@Transfer.Prog.models_empty q14.stage) q25 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q26 :); have q30 := (fun (q28 : ShelfModel.Sample) => q0 (q2 (q7.run (q14.run q28)))
                                             (q8 (q14.run q28)) (q15 q28) :); have q31 := (Transfer.finish _ _ (Transfer.tr_not (ival i ∈ p) _ q27) q30 :); (Transfer.doneBase q14.stage _ q31 :) :); (Transfer.discharge _ _ (ISub
                                             (otherSide p)) _ _ q13 q32 :) :); (Transfer.discharge _ _ (IPred I.obj) _ _ q6 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q35 :)
                                           exact Transfer.doneClose _ _ q37); clear p l r i; intro capture p i); exact i.property)]
      exact s.pull _ hy (by (set_option backward.isDefEq.respectTransparency false in
                             let q14 := ISub (otherSide p)
                             let q19 := Arr q14 I.obj
                             have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I.obj q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                               (Type 3)) _ I.obj _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4
                               (@Transfer.tr_std q1 Type Prop) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q50 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Prop)
                               (q9 : Rep q7.stage p q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
                               (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 I.obj p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ q8 q10 q9) :); have q12 := (@Transfer.Prog.models_push q7.stage
                               ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred I.obj) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty I.obj) (otherSide p) (fun i => ⟨PUnit.unit, q2
                               (q7.run i)⟩) (fun i i_1 => ¬q8 i i_1) q10 q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                               (Type 3)) _ q14 _ (fun i => { i_1 // ¬q8 i i_1 }) (@Transfer.Prog.models_empty q7.stage) q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ (fun i => q2
                               (q7.run i)) q15 (Rep.reidx q3 q7) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q44 := (fun (q18 : Obj.El q19) (q20 : Reidx q7.stage)
                               (q21 : (i : ShelfModel.Sample) → { i_1 // ¬q8 (q20.run i) i_1 } → q2 (q7.run (q20.run i))) (q22 : Rep q20.stage q18 q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                               (Type 3)) _ I.obj _ (fun i => q2 (q7.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q3 q7) q20) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
                               (@otherSide._proof_1 I.obj p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q23 (@Rep.reidx _ _ _ p q8 q9 q20)) :); have q25 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Type 3) (fun ρ =>
                               ρ.2 → Prop) (IPred I.obj) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty I.obj) (otherSide p) (fun i => ⟨PUnit.unit, q2 (q7.run (q20.run i))⟩) (fun i i_1 =>
                               ¬q8 (q20.run i) i_1) q23 q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q25 :); have q42 := (fun (q27 : Obj.El q14) (q28 : Reidx q20.stage)
                               (q29 : (i : ShelfModel.Sample) → { i_1 // ¬q8 (q20.run (q28.run i)) i_1 }) (q30 : Rep q28.stage q27 q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _
                               (fun i => q2 (q7.run (q20.run (q28.run i)))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q20) q28) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
                               (@otherSide._proof_1 I.obj p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q31 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q8 q9 q20) q28)) :); have q33 := (@Transfer.Prog.models_push q28.stage
                               ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred I.obj) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty I.obj) (otherSide p) (fun i => ⟨PUnit.unit, q2
                               (q7.run (q20.run (q28.run i)))⟩) (fun i i_1 => ¬q8 (q20.run (q28.run i)) i_1) q31 q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Subtype ρ.2) q14 _ q27 _ q29 q33 q30 :);
                               have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I.obj (otherSide p) q27) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q14 _ (fun i =>
                               { i_1 // ¬q8 (q20.run (q28.run i)) i_1 }) (@Transfer.Prog.models_empty q28.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q33) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                               (Type 3)) _ I.obj _ (fun i => q2 (q7.run (q20.run (q28.run i)))) q36 (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q20) q28) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q19 _ q18 _ (fun i =>
                               q21 (q28.run i)) q37 (Rep.reidx q22 q28) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q14 _ q27 _ q29 q38 q30 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
                               (@ieval._proof_1 q14 I.obj q18 q27) _ q39 :); (Transfer.tr_eq _ _ (ival q27) (ieval q18 q27) _ _ q35 q40 :) :); (@Transfer.tr_all q20.stage q14 (fun i => { i_1 // ¬q8 (q20.run i) i_1 }) (fun i =>
                               ival i = ieval q18 i) (fun i i_1 => i_1.val = q21 i i_1) q26 q42 :) :); have q45 := (@Transfer.tr_ex q7.stage q19 (fun i => { i_1 // ¬q8 i i_1 } → q2 (q7.run i)) (fun g =>
                               ∀ (i : Obj.El q14), ival i = ieval g i) (fun i g => ∀ (i_1 : { i_1 // ¬q8 i i_1 }), i_1.val = g i_1) q17 q44 :); have q48 := (fun (q46 : ShelfModel.Sample) => @AutoInt.solve ({ i // ¬q8 q46 i }) (q2
                               (q7.run q46)) Subtype.val :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q45 q48) :) :); (Transfer.discharge _ _ (IPred I.obj) _ _ q6 q50 :) :);
                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q51 :)
                             exact AutoInt.of_spec (Transfer.doneClose _ _ q53)))

theorem viaKernel (s : Club α) {x : I → α}
    (h : OnKernel (fun i j => x i = x j))
    (l : ∀ (P : Probe) (r : P ⟶ᵢ I), s.member (fun p => x (r p))) : s.member x := by
  obtain ⟨_,r,q,e⟩ := h.factor
  exact (funext e) ▸ s.pull (fun i => q i) (l _ r) (by (set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qqi1
                                                        have qq48 := fun (qq1 : ShelfModel.Stage) => have qq46 := (fun (qq2 : ShelfModel.Sample → Type 3) (qq3 : Rep qq1 I qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                          (GermKit.U.standard (Type 3)) _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq44 := (fun (qq4 : ShelfModel.Sample → Type 3) (qq5 : Rep qq1 qqi1.obj qq4) =>
                                                          have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qqi1.obj _ qq4 qq6 qq5 :); have qq8 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                          ρ.1.2 → ρ.2) _ _ qq7 :); have qq42 := (fun (qq9 : Reidx qq1) (qq10 : (i : ShelfModel.Sample) → qq2 (qq9.run i) → qq4 (qq9.run i)) (qq11 : Rep qq9.stage q qq10) =>
                                                          have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => qq2 (qq9.run i)) (@Transfer.Prog.models_empty qq9.stage)
                                                          (Rep.reidx qq3 qq9) :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qqi1.obj _ (fun i => qq4 (qq9.run i)) qq12 (Rep.reidx qq5 qq9) :);
                                                          have qq14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq13 :); have qq36 := (fun (qq15 : Obj.El (Arr I qqi1.obj)) (qq16 : Reidx qq9.stage)
                                                          (qq17 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq16.run i)) → qq4 (qq9.run (qq16.run i))) (qq18 : Rep qq16.stage qq15 qq17) => have qq34 := (fun (qq19 : Obj.El I)
                                                          (qq20 : Reidx qq16.stage) (qq21 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq16.run (qq20.run i)))) (qq22 : Rep qq20.stage qq19 qq21) => have qq23 := (Rep.reidx (Rep.reidx
                                                          (Rep.reidx qq3 qq9) qq16) qq20 :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => qq2 (qq9.run (qq16.run (qq20.run i))))
                                                          (@Transfer.Prog.models_empty qq20.stage) qq23 :); have qq25 := (Rep.reidx (Rep.reidx (Rep.reidx qq5 qq9) qq16) qq20 :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                          (GermKit.U.standard (Type 3)) _ qqi1.obj _ (fun i => qq4 (qq9.run (qq16.run (qq20.run i)))) qq24 qq25 :); have qq27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                                                          (Arr I qqi1.obj) _ q _ (fun i => qq10 (qq16.run (qq20.run i))) qq26 (Rep.reidx (Rep.reidx qq11 qq16) qq20) :); have qq28 := (Transfer.Prog.models_push _ (fun ρ =>
                                                          ρ.1.1.2) I _ qq19 _ qq21 qq27 qq22 :); have qq29 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qqi1.obj q qq19) _ qq28 :); have qq30 := (Transfer.Prog.models_push _
                                                          (fun ρ => ρ.1.2 → ρ.2) (Arr I qqi1.obj) _ qq15 _ (fun i => qq17 (qq20.run i)) qq26 (@Rep.reidx _ _ _ qq15 qq17 qq18 qq20) :); have qq31 := (Transfer.Prog.models_push _ (fun ρ =>
                                                          ρ.1.1.2) I _ qq19 _ qq21 qq30 qq22 :); have qq32 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qqi1.obj qq15 qq19) _ qq31 :); (Transfer.tr_eq _ _ (ieval q qq19)
                                                          (ieval qq15 qq19) _ _ qq29 qq32 :) :); (Transfer.tr_all _ _ (fun i => ieval q i = ieval qq15 i) (fun i i_1 => qq10 (qq16.run i) i_1 = qq17 i i_1) (Rep.reidx
                                                          (Rep.reidx qq3 qq9) qq16) qq34 :) :); have qq37 := (@Transfer.tr_ex qq9.stage (Arr I qqi1.obj) (fun i => qq2 (qq9.run i) → qq4 (qq9.run i)) (fun g =>
                                                          ∀ (i : Obj.El I), ieval q i = ieval g i) (fun i g => ∀ (i_1 : qq2 (qq9.run i)), qq10 i i_1 = g i_1) qq14 qq36 :); have qq40 := (fun (qq38 : ShelfModel.Sample) => @AutoInt.solve (qq2
                                                          (qq9.run qq38)) (qq4 (qq9.run qq38)) (qq10 qq38) :); (Transfer.doneBase qq9.stage _ (Transfer.finish _ _ qq37 qq40) :) :); (Transfer.discharge _ _
                                                          (Arr I qqi1.obj) _ _ qq8 qq42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq44 :) :);
                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq46 :)
                                                        exact AutoInt.of_spec (Transfer.doneClose _ _ qq48)))

variable {X : α → Type v}

private def imp (s t : Club (Σ a, X a)) (x : I → α) :=
  ∀ y : (i : I) → X (x i), s.member (fun i => ⟨_,y i⟩) → t.member (fun i => ⟨_,y i⟩)

/-- Family preserves a condition from one club to another. -/
def Preserves (s t : Club (Σ a, X a)) (x : I → α) :=
  ∀ (J : Obj.{3}) (u : J → I), IsInternal u →
    ∀ y : (j : J) → X (x (u j)),
      s.member (fun j => ⟨_,y j⟩) → t.member (fun j => ⟨_,y j⟩)

def guard (s t : Club (Σ a, X a)) : Club α where
  member x := Preserves s t x
  empty _ e _ u _ _ _ := t.empty _ (fun ⟨j⟩ => e ⟨u j⟩)
  pull _ h f _ _ g := h _ _ (IsInternal.comp f g)
  split := by
    intro I x p l r J u w
    obtain ⟨u,rfl⟩ := w
    intro y hy
    apply t.split (icomp p u)

    · obtain ⟨v,e⟩ : ∃ v : ISub (icomp p u) ⟶ᵢ ISub p, ∀ j, ival (v j) = u (ival j) := by
        (suffices q0 : ∀ (J : Type 3) {I : Type 3} (p : I → Prop) (u : J → I), ∃ (v : Subtype (p ∘ u) → Subtype p), ∀ (j : Subtype (p ∘ u)), (v j).val = u j.val from (by
            set_option backward.isDefEq.respectTransparency false in
            let q26 := ISub (icomp p u)
            let q31 := Arr q26 (ISub p)
            have q86 := fun (q1 : ShelfModel.Stage) => have q84 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 J q2) => have q82 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 I q4) => have q6 := (Transfer.Prog.models_push _
              (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q6
              (@Transfer.tr_std q1 Type Prop) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q81 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q4 (q9.run i) → Prop)
              (q11 : Rep q9.stage p q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
              have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :);
              have q80 := (fun (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → q2 (q9.run (q15.run i)) → q4 (q9.run (q15.run i))) (q17 : Rep q15.stage u q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
              (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q9.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q9) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
              (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q9.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q5 q9) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i =>
              Prop) q19 (@Transfer.tr_std q15.stage Type Prop) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) _ p _ (fun i => q10 (q15.run i)) q20 (Rep.reidx q11 q15) :);
              have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr J I) _ u _ q16 q21 q17 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 J I (fixed Prop) p u) _ q22 :);
              have q24 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty J) (icomp p u)
              (fun i => ⟨PUnit.unit, q2 (q9.run (q15.run i))⟩) (fun i => q10 (q15.run i) ∘ q16 i) q18 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
              Type 3) (GermKit.U.standard (Type 3)) _ q26 _ (fun i => Subtype (q10 (q15.run i) ∘ q16 i)) (@Transfer.Prog.models_empty q15.stage) q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
              (Type 3)) _ (ISub p) _ (fun i => Subtype (q10 (q15.run i))) q27 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _
              (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q5 q9) q15)) (Rep.reidx q11 q15))) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); have q74 := (fun (q30 : Obj.El q31)
              (q32 : Reidx q15.stage) (q33 : (i : ShelfModel.Sample) → Subtype (q10 (q15.run (q32.run i)) ∘ q16 (q32.run i)) → Subtype (q10 (q15.run (q32.run i)))) (q34 : Rep q32.stage q30 q33) => have q35 := (Transfer.Prog.models_push _
              (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q9.run (q15.run (q32.run i)))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q15) q32) :);
              have q36 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q9.run (q15.run (q32.run i)))) q35 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q15) q32) :);
              have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q36 (@Transfer.tr_std q32.stage Type Prop) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
              (Arr I (fixed Prop)) _ p _ (fun i => q10 (q15.run (q32.run i))) q37 (Rep.reidx (Rep.reidx q11 q15) q32) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr J I) _ u _ (fun i => q16 (q32.run i)) q38
              (@Rep.reidx _ _ _ u q16 q17 q32) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 J I (fixed Prop) p u) _ q39 :); have q41 := (@Transfer.Prog.models_push q32.stage ((_ : PUnit.{1}) × Type 3) (fun ρ =>
              ρ.2 → Prop) (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty J) (icomp p u) (fun i => ⟨PUnit.unit, q2 (q9.run (q15.run (q32.run i)))⟩) (fun i => q10 (q15.run
              (q32.run i)) ∘ q16 (q32.run i)) q35 q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q41 :); have q72 := (fun (q43 : Obj.El q26) (q44 : Reidx q32.stage) (q45 : (i : ShelfModel.Sample) → Subtype (q10
              (q15.run (q32.run (q44.run i))) ∘ q16 (q32.run (q44.run i)))) (q46 : Rep q44.stage q43 q45) => have q47 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q15) q32) q44 :); have q48 := (Rep.reidx (Rep.reidx (Rep.reidx
              (Rep.reidx q3 q9) q15) q32) q44 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q9.run (q15.run (q32.run (q44.run i)))))
              (@Transfer.Prog.models_empty q44.stage) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q9.run (q15.run (q32.run (q44.run i))))) q49 q47 :);
              have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q50 (@Transfer.tr_std q44.stage Type Prop) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
              (Arr I (fixed Prop)) _ p _ (fun i => q10 (q15.run (q32.run (q44.run i)))) q51 (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx q11 q15) q32) q44) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2)
              (Arr J I) _ u _ (fun i => q16 (q32.run (q44.run i))) q52 (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u q16 q17 q32) q44) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 J I (fixed Prop) p u) _ q53 :);
              have q55 := (@Transfer.Prog.models_push q44.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty J) (icomp p u)
              (fun i => ⟨PUnit.unit, q2 (q9.run (q15.run (q32.run (q44.run i))))⟩) (fun i => q10 (q15.run (q32.run (q44.run i))) ∘ q16 (q32.run (q44.run i))) q49 q54 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ =>
              Subtype ρ.2) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q26 _ (fun i => Subtype (q10 (q15.run (q32.run (q44.run i))) ∘ q16 (q32.run (q44.run i))))
              (@Transfer.Prog.models_empty q44.stage) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ (ISub p) _ (fun i => Subtype (q10 (q15.run (q32.run (q44.run i))))) q57
              (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty q44.stage) q47) (@Rep.reidx _ _ _ p _ (Rep.reidx
              (Rep.reidx q11 q15) q32) q44))) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q31 _ q30 _ (fun i => q33 (q44.run i)) q58 (@Rep.reidx _ q31 _ q30 q33 q34 q44) :); have q60 := (Transfer.Prog.models_push _
              (fun ρ => ρ.1.1.2) q26 _ q43 _ q45 q59 q46 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q26 (ISub p) q30 q43) _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
              (Type 3)) _ I _ (fun i => q4 (q9.run (q15.run (q32.run (q44.run i))))) (@Transfer.Prog.models_empty q44.stage) q47 :); have q63 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q15) q32) q44 :); have q64 := (Transfer.Prog.models_push _
              (fun ρ => ρ.2 → Prop) (IPred I) _ p _ (fun i => q10 (q15.run (q32.run (q44.run i)))) q62 q63 :); have q65 := (@Transfer.Prog.models_push q44.stage ((ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (ISub p)
              (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty I) p) (ieval q30 q43) (fun i => ⟨⟨PUnit.unit, q4
              (q9.run (q15.run (q32.run (q44.run i))))⟩, q10 (q15.run (q32.run (q44.run i)))⟩) (fun i => q33 (q44.run i) (q45 i)) q64 q61 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I p (ieval q30 q43)) _ q65 :);
              have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 J (icomp p u) q43) _ (@Transfer.Prog.models_push _ _ _ q26 _ q43 _ q45 q55 q46) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J I) _ u _
              (fun i => q16 (q32.run (q44.run i))) q50 (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u q16 q17 q32) q44) :); have q69 := (@Transfer.Prog.models_push q44.stage ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type 3) × (ρ.1.2 → ρ.2))
              (fun ρ => ρ.1.1.2) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type 3) × Type 3) (fun ρ => ρ.1.2 → ρ.2) (Arr J I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type 3) (GermKit.U.standard (Type 3))
              (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty J) I) u) (ival q43) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q15.run (q32.run (q44.run i))))⟩, q4 (q9.run (q15.run (q32.run
              (q44.run i))))⟩, q16 (q32.run (q44.run i))⟩) (fun i => (q45 i).val) q68 q67 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J I u (ival q43)) _ q69 :); (Transfer.tr_eq _ _ (ival (ieval q30 q43)) (ieval u
              (ival q43)) _ _ q66 q70 :) :); (@Transfer.tr_all q32.stage q26 (fun i => Subtype (q10 (q15.run (q32.run i)) ∘ q16 (q32.run i))) (fun j => ival (ieval q30 j) = ieval u (ival j)) (fun i j => (q33 i j).val = q16
              (q32.run i) j.val) q42 q72 :) :); have q75 := (@Transfer.tr_ex q15.stage q31 (fun i => Subtype (q10 (q15.run i) ∘ q16 i) → Subtype (q10 (q15.run i))) (fun v => ∀ (j : Obj.El q26), ival (ieval v j) = ieval u (ival j))
              (fun i v => ∀ (j : Subtype (q10 (q15.run i) ∘ q16 i)), (v j).val = q16 i j.val) q29 q74 :); have q78 := (fun (q76 : ShelfModel.Sample) => @q0 (q2 (q9.run (q15.run q76))) (q4 (q9.run (q15.run q76))) (q10 (q15.run q76))
              (q16 q76) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q75 q78) :) :); (Transfer.discharge _ _ (Arr J I) _ _ q14 q80 :) :); (Transfer.discharge _ _ (IPred I) _ _ q8 q81 :) :); (Transfer.dischargeFixed _ _ _ _ _
              (@Transfer.tr_std q1 (Type 4) (Type 3)) q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q84 :)
            exact Transfer.doneClose _ _ q86); clear I x p l r J u y hy; intro J I p u); exact ⟨fun j => ⟨_,j.property⟩,fun _ => rfl⟩
      have a := l _ v (by (set_option backward.isDefEq.respectTransparency false in
                           let q4 := GermKit.U.standard (Type 3)
                           let q20 := Arr I (fixed Prop)
                           let q28 := ISub (icomp p u)
                           let q35 := Arr q28 (ISub p)
                           have q99 := fun (q1 : ShelfModel.Stage) => have q97 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 J q2) => have q95 := (fun (q5 : ShelfModel.Sample → Type 3) (q6 : Rep q1 I q5) =>
                             have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
                             (fun i => Prop) q7 (@Transfer.tr_std q1 Type Prop) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q94 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q5
                             (q10.run i) → Prop) (q12 : Rep q10.stage p q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ J _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :);
                             have q14 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I _ (fun i => q5 (q10.run i)) q13 (Rep.reidx q6 q10) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :);
                             have q93 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → q2 (q10.run (q16.run i)) → q5 (q10.run (q16.run i))) (q18 : Rep q16.stage u q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                             Type 3) q4 _ J _ (fun i => q2 (q10.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q10) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I _ (fun i =>
                             q5 (q10.run (q16.run i))) q19 (Rep.reidx (Rep.reidx q6 q10) q16) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q21
                             (@Transfer.tr_std q16.stage Type Prop) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q20 _ p _ (fun i => q11 (q16.run i)) q22 (Rep.reidx q12 q16) :);
                             have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr J I) _ u _ q17 q23 q18 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 J I (fixed Prop) p u) _ q24 :);
                             have q26 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) q4 Transfer.Prog.empty J) (icomp p u) (fun i =>
                             ⟨PUnit.unit, q2 (q10.run (q16.run i))⟩) (fun i => q11 (q16.run i) ∘ q17 i) q19 q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q26 :); have q29 := (Transfer.Prog.models_push _
                             (fun ρ => Type 3) q4 _ q28 _ (fun i => Subtype (q11 (q16.run i) ∘ q17 i)) (@Transfer.Prog.models_empty q16.stage) q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ (ISub p) _ (fun i =>
                             Subtype (q11 (q16.run i))) q29 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty q16.stage)
                             (Rep.reidx (Rep.reidx q6 q10) q16)) (Rep.reidx q12 q16))) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q92 := (fun (q32 : Reidx q16.stage)
                             (q33 : (i : ShelfModel.Sample) → Subtype (q11 (q16.run (q32.run i)) ∘ q17 (q32.run i)) → Subtype (q11 (q16.run (q32.run i)))) (q34 : Rep q32.stage v q33) => have q36 := (Transfer.Prog.models_push _ (fun ρ =>
                             Type 3) q4 _ J _ (fun i => q2 (q10.run (q16.run (q32.run i)))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q16) q32) :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
                             Type 3) q4 _ I _ (fun i => q5 (q10.run (q16.run (q32.run i)))) q36 (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q16) q32) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                             (fixed Prop) _ (fun i => Prop) q37 (@Transfer.tr_std q32.stage Type Prop) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q20 _ p _ (fun i => q11 (q16.run (q32.run i))) q38 (Rep.reidx
                             (Rep.reidx q12 q16) q32) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr J I) _ u _ (fun i => q17 (q32.run i)) q39 (@Rep.reidx _ _ _ u q17 q18 q32) :);
                             have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 J I (fixed Prop) p u) _ q40 :); have q42 := (@Transfer.Prog.models_push q32.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J)
                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) q4 Transfer.Prog.empty J) (icomp p u) (fun i => ⟨PUnit.unit, q2 (q10.run (q16.run (q32.run i)))⟩) (fun i => q11 (q16.run (q32.run i)) ∘ q17
                             (q32.run i)) q36 q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ q28 _ (fun i => Subtype (q11 (q16.run
                             (q32.run i)) ∘ q17 (q32.run i))) (@Transfer.Prog.models_empty q32.stage) q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ (ISub p) _ (fun i => Subtype (q11 (q16.run (q32.run i)))) q44
                             (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx
                             (Rep.reidx q6 q10) q16) q32)) (Rep.reidx (Rep.reidx q12 q16) q32))) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q45 :); have q86 := (fun (q47 : Obj.El q35) (q48 : Reidx q32.stage)
                             (q49 : (i : ShelfModel.Sample) → Subtype (q11 (q16.run (q32.run (q48.run i))) ∘ q17 (q32.run (q48.run i))) → Subtype (q11 (q16.run (q32.run (q48.run i))))) (q50 : Rep q48.stage q47 q49) => have q51 := (Rep.reidx
                             (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q16) q32) q48 :); have q52 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q16) q32) q48 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ J _
                             (fun i => q2 (q10.run (q16.run (q32.run (q48.run i))))) (@Transfer.Prog.models_empty q48.stage) q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I _ (fun i => q5 (q10.run (q16.run (q32.run
                             (q48.run i))))) q53 q51 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q54 (@Transfer.tr_std q48.stage Type Prop) :);
                             have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q20 _ p _ (fun i => q11 (q16.run (q32.run (q48.run i)))) q55 (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx q12 q16) q32) q48) :);
                             have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr J I) _ u _ (fun i => q17 (q32.run (q48.run i))) q56 (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u q17 q18 q32) q48) :);
                             have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 J I (fixed Prop) p u) _ q57 :); have q59 := (@Transfer.Prog.models_push q48.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J)
                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) q4 Transfer.Prog.empty J) (icomp p u) (fun i => ⟨PUnit.unit, q2 (q10.run (q16.run (q32.run (q48.run i))))⟩) (fun i => q11 (q16.run (q32.run (q48.run i))) ∘ q17
                             (q32.run (q48.run i))) q53 q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q59 :); have q84 := (fun (q61 : Obj.El q28) (q62 : Reidx q48.stage)
                             (q63 : (i : ShelfModel.Sample) → Subtype (q11 (q16.run (q32.run (q48.run (q62.run i)))) ∘ q17 (q32.run (q48.run (q62.run i))))) (q64 : Rep q62.stage q61 q63) => have q65 := (Transfer.Prog.models_push _ (fun ρ =>
                             Type 3) q4 _ J _ (fun i => q2 (q10.run (q16.run (q32.run (q48.run (q62.run i)))))) (@Transfer.Prog.models_empty q62.stage) (@Rep.reidx _ q4 _ J _ q52 q62) :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
                             Type 3) q4 _ I _ (fun i => q5 (q10.run (q16.run (q32.run (q48.run (q62.run i)))))) q65 (Rep.reidx q51 q62) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
                             (fun i => Prop) q66 (@Transfer.tr_std q62.stage Type Prop) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q20 _ p _ (fun i => q11 (q16.run (q32.run (q48.run (q62.run i))))) q67
                             (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx q12 q16) q32) q48) q62) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr J I) _ u _ (fun i => q17 (q32.run
                             (q48.run (q62.run i)))) q68 (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u q17 q18 q32) q48) q62) :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 J I
                             (fixed Prop) p u) _ q69 :); have q71 := (@Transfer.Prog.models_push q62.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) q4 Transfer.Prog.empty J)
                             (icomp p u) (fun i => ⟨PUnit.unit, q2 (q10.run (q16.run (q32.run (q48.run (q62.run i)))))⟩) (fun i => q11 (q16.run (q32.run (q48.run (q62.run i)))) ∘ q17 (q32.run (q48.run (q62.run i)))) q65 q70 :);
                             have q72 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ q28 _ (fun i => Subtype (q11 (q16.run (q32.run (q48.run
                             (q62.run i)))) ∘ q17 (q32.run (q48.run (q62.run i))))) (@Transfer.Prog.models_empty q62.stage) q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I _ (fun i => q5 (q10.run (q16.run (q32.run
                             (q48.run (q62.run i)))))) (@Transfer.Prog.models_empty q62.stage) (Rep.reidx q51 q62) :); have q75 := (Rep.reidx (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx q12 q16) q32) q48) q62 :);
                             have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ p _ (fun i => q11 (q16.run (q32.run (q48.run (q62.run i))))) q74 q75 :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ =>
                             Subtype ρ.2) _ _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ (ISub p) _ (fun i => Subtype (q11 (q16.run (q32.run (q48.run (q62.run i)))))) q73 q77 :);
                             have q79 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q35 _ v _ (fun i => q33 (q48.run (q62.run i))) q78 (@Rep.reidx _ q35 _ v _ (@Rep.reidx _ q35 _ v q33 q34 q48) q62) :);
                             have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q28 _ q61 _ q63 q79 q64 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q28 (ISub p) v q61) _ q80 :);
                             have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q28 (ISub p) q47 q61) _ (@Transfer.Prog.models_push _ _ _ q28 _ q61 _ q63 (@Transfer.Prog.models_push _ _ _ q35 _ q47 _ _ q78
                             (@Rep.reidx _ q35 _ q47 q49 q50 q62)) q64) :); (Transfer.tr_eq _ _ (ieval v q61) (ieval q47 q61) _ _ q81 q82 :) :); (@Transfer.tr_all q48.stage q28 (fun i => Subtype (q11 (q16.run (q32.run (q48.run i))) ∘ q17
                             (q32.run (q48.run i)))) (fun i => ieval v i = ieval q47 i) (fun i i_1 => q33 (q48.run i) i_1 = q49 i i_1) q60 q84 :) :); have q87 := (@Transfer.tr_ex q32.stage q35 (fun i => Subtype (q11 (q16.run
                             (q32.run i)) ∘ q17 (q32.run i)) → Subtype (q11 (q16.run (q32.run i)))) (fun g => ∀ (i : Obj.El q28), ieval v i = ieval g i) (fun i g => ∀ (i_1 : Subtype (q11 (q16.run (q32.run i)) ∘ q17
                             (q32.run i))), q33 i i_1 = g i_1) q46 q86 :); have q90 := (fun (q88 : ShelfModel.Sample) => @AutoInt.solve (Subtype (q11 (q16.run (q32.run q88)) ∘ q17 (q32.run q88))) (Subtype (q11 (q16.run (q32.run q88))))
                             (q33 q88) :); (Transfer.doneBase q32.stage _ (Transfer.finish _ _ q87 q90) :) :); (Transfer.discharge _ _ q35 _ _ q31 q92 :) :); (Transfer.discharge _ _ (Arr J I) _ _ q15 q93 :) :); (Transfer.discharge _ _
                             (IPred I) _ _ q9 q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q97 :)
                           exact AutoInt.of_spec (Transfer.doneClose _ _ q99)))
      have b := (congrArg (fun f : _ → I => imp s t (fun j => x (f j))) (funext e)).mp a
      exact b _ (s.pull (fun j => ival j) hy (by (set_option backward.isDefEq.respectTransparency false in
                                                  let q26 := ISub (icomp p u)
                                                  let q31 := Arr q26 J
                                                  have q78 := fun (q1 : ShelfModel.Stage) => have q76 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 J q2) => have q74 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 I q4) =>
                                                    have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ =>
                                                    Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q6 (@Transfer.tr_std q1 Type Prop) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :);
                                                    have q73 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q4 (q9.run i) → Prop) (q11 : Rep q9.stage p q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                    (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                    (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q72 := (fun
                                                    (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → q2 (q9.run (q15.run i)) → q4 (q9.run (q15.run i))) (q17 : Rep q15.stage u q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ =>
                                                    Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q9.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q9) q15) :);
                                                    have q19 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q9.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q5 q9) q15) :);
                                                    have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q19 (@Transfer.tr_std q15.stage Type Prop) :);
                                                    have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) _ p _ (fun i => q10 (q15.run i)) q20 (Rep.reidx q11 q15) :); have q22 := (Transfer.Prog.models_push _
                                                    (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr J I) _ u _ q16 q21 q17 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 J I (fixed Prop) p u) _ q22 :);
                                                    have q24 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard
                                                    (Type 3)) Transfer.Prog.empty J) (icomp p u) (fun i => ⟨PUnit.unit, q2 (q9.run (q15.run i))⟩) (fun i => q10 (q15.run i) ∘ q16 i) q18 q23 :); have q25 := (Transfer.Prog.rep_readType _
                                                    (fun ρ => Subtype ρ.2) _ _ q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q26 _ (fun i => Subtype (q10 (q15.run i) ∘ q16 i))
                                                    (@Transfer.Prog.models_empty q15.stage) q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q9.run (q15.run i))) q27
                                                    (Rep.reidx (Rep.reidx q3 q9) q15) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); have q66 := (fun (q30 : Obj.El q31) (q32 : Reidx q15.stage)
                                                    (q33 : (i : ShelfModel.Sample) → Subtype (q10 (q15.run (q32.run i)) ∘ q16 (q32.run i)) → q2 (q9.run (q15.run (q32.run i)))) (q34 : Rep q32.stage q30 q33) =>
                                                    have q35 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q9.run (q15.run (q32.run i)))) (@Transfer.Prog.models_empty q32.stage)
                                                    (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q15) q32) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q9.run (q15.run
                                                    (q32.run i)))) q35 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q15) q32) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i =>
                                                    Prop) q36 (@Transfer.tr_std q32.stage Type Prop) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) _ p _ (fun i => q10 (q15.run (q32.run i))) q37
                                                    (Rep.reidx (Rep.reidx q11 q15) q32) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr J I) _ u _ (fun i => q16 (q32.run i)) q38
                                                    (@Rep.reidx _ _ _ u q16 q17 q32) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 J I (fixed Prop) p u) _ q39 :); have q41 := (@Transfer.Prog.models_push q32.stage
                                                    ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty J) (icomp p u) (fun i =>
                                                    ⟨PUnit.unit, q2 (q9.run (q15.run (q32.run i)))⟩) (fun i => q10 (q15.run (q32.run i)) ∘ q16 (q32.run i)) q35 q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                    Subtype ρ.2) _ _ q41 :); have q64 := (fun (q43 : Obj.El q26) (q44 : Reidx q32.stage) (q45 : (i : ShelfModel.Sample) → Subtype (q10 (q15.run (q32.run (q44.run i))) ∘ q16 (q32.run
                                                    (q44.run i)))) (q46 : Rep q44.stage q43 q45) => have q47 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q15) q32) q44 :); have q48 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                    (Rep.reidx q3 q9) q15) q32) q44 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q9.run (q15.run (q32.run (q44.run i)))))
                                                    (@Transfer.Prog.models_empty q44.stage) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q9.run (q15.run (q32.run
                                                    (q44.run i))))) q49 q47 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q50
                                                    (@Transfer.tr_std q44.stage Type Prop) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) _ p _ (fun i => q10 (q15.run (q32.run (q44.run i)))) q51
                                                    (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx q11 q15) q32) q44) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr J I) _ u _ (fun i => q16 (q32.run
                                                    (q44.run i))) q52 (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u q16 q17 q32) q44) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 J I (fixed Prop) p u) _ q53 :);
                                                    have q55 := (@Transfer.Prog.models_push q44.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard
                                                    (Type 3)) Transfer.Prog.empty J) (icomp p u) (fun i => ⟨PUnit.unit, q2 (q9.run (q15.run (q32.run (q44.run i))))⟩) (fun i => q10 (q15.run (q32.run (q44.run i))) ∘ q16 (q32.run
                                                    (q44.run i))) q49 q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Subtype ρ.2) q26 _ q43 _ q45 q55 q46 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 J
                                                    (icomp p u) q43) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q26 _ (fun i => Subtype (q10 (q15.run (q32.run (q44.run i))) ∘ q16
                                                    (q32.run (q44.run i)))) (@Transfer.Prog.models_empty q44.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q55) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                    (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q9.run (q15.run (q32.run (q44.run i))))) q58 q48 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q31 _ q30 _ (fun i =>
                                                    q33 (q44.run i)) q59 (Rep.reidx q34 q44) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q26 _ q43 _ q45 q60 q46 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _
                                                    (@ieval._proof_1 q26 J q30 q43) _ q61 :); (Transfer.tr_eq _ _ (ival q43) (ieval q30 q43) _ _ q57 q62 :) :); (@Transfer.tr_all q32.stage q26 (fun i => Subtype (q10 (q15.run
                                                    (q32.run i)) ∘ q16 (q32.run i))) (fun i => ival i = ieval q30 i) (fun i i_1 => i_1.val = q33 i i_1) q42 q64 :) :); have q67 := (@Transfer.tr_ex q15.stage q31 (fun i => Subtype (q10
                                                    (q15.run i) ∘ q16 i) → q2 (q9.run (q15.run i))) (fun g => ∀ (i : Obj.El q26), ival i = ieval g i) (fun i g => ∀ (i_1 : Subtype (q10 (q15.run i) ∘ q16 i)), i_1.val = g i_1) q29 q66 :);
                                                    have q70 := (fun (q68 : ShelfModel.Sample) => @AutoInt.solve (Subtype (q10 (q15.run q68) ∘ q16 q68)) (q2 (q9.run (q15.run q68))) Subtype.val :); (Transfer.doneBase q15.stage _
                                                    (Transfer.finish _ _ q67 q70) :) :); (Transfer.discharge _ _ (Arr J I) _ _ q14 q72 :) :); (Transfer.discharge _ _ (IPred I) _ _ q8 q73 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                    (@Transfer.tr_std q1 (Type 4) (Type 3)) q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q76 :)
                                                  exact AutoInt.of_spec (Transfer.doneClose _ _ q78))))
    · obtain ⟨v,e⟩ : ∃ v : ISub (otherSide (icomp p u)) ⟶ᵢ ISub (otherSide p),
          ∀ j, ival (v j) = u (ival j) := by
        (suffices q0 : ∀ (J : Type 3) {I : Type 3} (p : I → Prop) (u : J → I), ∃ (v : { i : J // ¬(p ∘ u) i } → { i : I // ¬p i }), ∀ (j : { i : J // ¬(p ∘ u) i }), (v j).val = u j.val from (by
            set_option backward.isDefEq.respectTransparency false in
            let q26 := otherSide (icomp p u)
            let q29 := ISub q26
            let q35 := ISub (otherSide p)
            let q39 := Arr q29 q35
            have q98 := fun (q1 : ShelfModel.Stage) => have q96 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 J q2) => have q94 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 I q4) => have q6 := (Transfer.Prog.models_push _
              (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q6
              (@Transfer.tr_std q1 Type Prop) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q93 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q4 (q9.run i) → Prop)
              (q11 : Rep q9.stage p q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
              have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :);
              have q92 := (fun (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → q2 (q9.run (q15.run i)) → q4 (q9.run (q15.run i))) (q17 : Rep q15.stage u q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
              (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q9.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q9) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
              (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q9.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q5 q9) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i =>
              Prop) q19 (@Transfer.tr_std q15.stage Type Prop) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) _ p _ (fun i => q10 (q15.run i)) q20 (Rep.reidx q11 q15) :);
              have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr J I) _ u _ q16 q21 q17 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 J I (fixed Prop) p u) _ q22 :);
              have q24 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty J) (icomp p u)
              (fun i => ⟨PUnit.unit, q2 (q9.run (q15.run i))⟩) (fun i => q10 (q15.run i) ∘ q16 i) q18 q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 J (icomp p u)) _ q24 :);
              have q27 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty J) q26 (fun i =>
              ⟨PUnit.unit, q2 (q9.run (q15.run i))⟩) (fun i i_1 => ¬(q10 (q15.run i) ∘ q16 i) i_1) q18 q25 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
              Type 3) (GermKit.U.standard (Type 3)) _ q29 _ (fun i => { i_1 // ¬(q10 (q15.run i) ∘ q16 i) i_1 }) (@Transfer.Prog.models_empty q15.stage) q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
              (Type 3)) _ I _ (fun i => q4 (q9.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q5 q9) q15) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 I p) _
              (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q31 (Rep.reidx q11 q15)) :); have q33 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ =>
              Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty I) (otherSide p) (fun i => ⟨PUnit.unit, q4 (q9.run (q15.run i))⟩) (fun i i_1 => ¬q10 (q15.run i) i_1) q31 q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ =>
              Subtype ρ.2) _ _ q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q35 _ (fun i => { i_1 // ¬q10 (q15.run i) i_1 }) q30 q34 :); have q37 := (Transfer.Prog.rep_readType _
              (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q86 := (fun (q38 : Obj.El q39) (q40 : Reidx q15.stage)
              (q41 : (i : ShelfModel.Sample) → { i_1 // ¬(q10 (q15.run (q40.run i)) ∘ q16 (q40.run i)) i_1 } → { i_1 // ¬q10 (q15.run (q40.run i)) i_1 }) (q42 : Rep q40.stage q38 q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ =>
              Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q9.run (q15.run (q40.run i)))) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q15) q40) :); have q44 := (Transfer.Prog.models_push _
              (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q9.run (q15.run (q40.run i)))) q43 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q15) q40) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type)
              (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q44 (@Transfer.tr_std q40.stage Type Prop) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) _ p _ (fun i => q10 (q15.run
              (q40.run i))) q45 (Rep.reidx (Rep.reidx q11 q15) q40) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr J I) _ u _ (fun i => q16 (q40.run i)) q46 (@Rep.reidx _ _ _ u q16 q17 q40) :);
              have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 J I (fixed Prop) p u) _ q47 :); have q49 := (@Transfer.Prog.models_push q40.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J)
              (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty J) (icomp p u) (fun i => ⟨PUnit.unit, q2 (q9.run (q15.run (q40.run i)))⟩) (fun i => q10 (q15.run (q40.run i)) ∘ q16
              (q40.run i)) q43 q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 J (icomp p u)) _ q49 :); have q51 := (@Transfer.Prog.models_push q40.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J)
              (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty J) q26 (fun i => ⟨PUnit.unit, q2 (q9.run (q15.run (q40.run i)))⟩) (fun i i_1 => ¬(q10 (q15.run (q40.run i)) ∘ q16
              (q40.run i)) i_1) q43 q50 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q51 :); have q84 := (fun (q53 : Obj.El q29) (q54 : Reidx q40.stage)
              (q55 : (i : ShelfModel.Sample) → { i_1 // ¬(q10 (q15.run (q40.run (q54.run i))) ∘ q16 (q40.run (q54.run i))) i_1 }) (q56 : Rep q54.stage q53 q55) => have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 I p) _
              (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q15) q40) q54))
              (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx q11 q15) q40) q54)) :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q15) q40) q54 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
              (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q9.run (q15.run (q40.run (q54.run i))))) (@Transfer.Prog.models_empty q54.stage) q58 :); have q60 := (@Transfer.Prog.models_push q54.stage ((_ : PUnit.{1}) × Type 3) (fun ρ =>
              ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty I) (otherSide p) (fun i => ⟨PUnit.unit, q4 (q9.run (q15.run (q40.run (q54.run i))))⟩) (fun i i_1 => ¬q10
              (q15.run (q40.run (q54.run i))) i_1) q59 q57 :); have q61 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q15) q40) q54 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _
              (fun i => q2 (q9.run (q15.run (q40.run (q54.run i))))) (@Transfer.Prog.models_empty q54.stage) q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q9.run
              (q15.run (q40.run (q54.run i))))) q62 q58 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q63 (@Transfer.tr_std q54.stage Type Prop) :);
              have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) _ p _ (fun i => q10 (q15.run (q40.run (q54.run i)))) q64 (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx q11 q15) q40) q54) :);
              have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr J I) _ u _ (fun i => q16 (q40.run (q54.run i))) q65 (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u q16 q17 q40) q54) :);
              have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 J I (fixed Prop) p u) _ q66 :); have q68 := (@Transfer.Prog.models_push q54.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J)
              (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty J) (icomp p u) (fun i => ⟨PUnit.unit, q2 (q9.run (q15.run (q40.run (q54.run i))))⟩) (fun i => q10 (q15.run (q40.run
              (q54.run i))) ∘ q16 (q40.run (q54.run i))) q62 q67 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 J (icomp p u)) _ q68 :); have q70 := (@Transfer.Prog.models_push q54.stage ((_ : PUnit.{1}) × Type 3)
              (fun ρ => ρ.2 → Prop) (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty J) q26 (fun i => ⟨PUnit.unit, q2 (q9.run (q15.run (q40.run (q54.run i))))⟩) (fun i i_1 => ¬(q10
              (q15.run (q40.run (q54.run i))) ∘ q16 (q40.run (q54.run i))) i_1) q62 q69 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
              (GermKit.U.standard (Type 3)) _ q29 _ (fun i => { i_1 // ¬(q10 (q15.run (q40.run (q54.run i))) ∘ q16 (q40.run (q54.run i))) i_1 }) (@Transfer.Prog.models_empty q54.stage) q71 :); have q73 := (Transfer.Prog.models_push _
              (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q35 _ (fun i => { i_1 // ¬q10 (q15.run (q40.run (q54.run i))) i_1 }) q72 (@Transfer.Prog.rep_readType _ _ _ _ _ q60) :); have q74 := (Transfer.Prog.models_push _ (fun ρ =>
              ρ.1.2 → ρ.2) q39 _ q38 _ (fun i => q41 (q54.run i)) q73 (@Rep.reidx _ q39 _ q38 q41 q42 q54) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q29 _ q53 _ q55 q74 q56 :);
              have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q29 q35 q38 q53) _ q75 :); have q77 := (@Transfer.Prog.models_push q54.stage ((ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) q35
              (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty I) (otherSide p)) (ieval q38 q53) (fun i =>
              ⟨⟨PUnit.unit, q4 (q9.run (q15.run (q40.run (q54.run i))))⟩, fun i_1 => ¬q10 (q15.run (q40.run (q54.run i))) i_1⟩) (fun i => q41 (q54.run i) (q55 i)) q60 q76 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I
              (otherSide p) (ieval q38 q53)) _ q77 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 J q26 q53) _ (@Transfer.Prog.models_push _ _ _ q29 _ q53 _ q55 q70 q56) :); have q80 := (Transfer.Prog.models_push _
              (fun ρ => ρ.1.2 → ρ.2) (Arr J I) _ u _ (fun i => q16 (q40.run (q54.run i))) q63 (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u q16 q17 q40) q54) :); have q81 := (@Transfer.Prog.models_push q54.stage
              ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type 3) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type 3) × Type 3) (fun ρ => ρ.1.2 → ρ.2) (Arr J I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3)
              (fun ρ => Type 3) (GermKit.U.standard (Type 3)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty J) I) u) (ival q53) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q15.run (q40.run
              (q54.run i))))⟩, q4 (q9.run (q15.run (q40.run (q54.run i))))⟩, q16 (q40.run (q54.run i))⟩) (fun i => (q55 i).val) q80 q79 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J I u (ival q53)) _ q81 :);
              (Transfer.tr_eq _ _ (ival (ieval q38 q53)) (ieval u (ival q53)) _ _ q78 q82 :) :); (@Transfer.tr_all q40.stage q29 (fun i => { i_1 // ¬(q10 (q15.run (q40.run i)) ∘ q16 (q40.run i)) i_1 }) (fun j => ival (ieval q38 j) = ieval u
              (ival j)) (fun i j => (q41 i j).val = q16 (q40.run i) j.val) q52 q84 :) :); have q87 := (@Transfer.tr_ex q15.stage q39 (fun i => { i_1 // ¬(q10 (q15.run i) ∘ q16 i) i_1 } → { i_1 // ¬q10 (q15.run i) i_1 }) (fun v =>
              ∀ (j : Obj.El q29), ival (ieval v j) = ieval u (ival j)) (fun i v => ∀ (j : { i_1 // ¬(q10 (q15.run i) ∘ q16 i) i_1 }), (v j).val = q16 i j.val) q37 q86 :); have q90 := (fun (q88 : ShelfModel.Sample) => @q0 (q2 (q9.run
              (q15.run q88))) (q4 (q9.run (q15.run q88))) (q10 (q15.run q88)) (q16 q88) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q87 q90) :) :); (Transfer.discharge _ _ (Arr J I) _ _ q14 q92 :) :); (Transfer.discharge _ _
              (IPred I) _ _ q8 q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q96 :)
            exact Transfer.doneClose _ _ q98); clear I x p l r J u y hy; intro J I p u); exact ⟨fun j => ⟨_,j.property⟩,fun _ => rfl⟩
      have a := r _ v (by (set_option backward.isDefEq.respectTransparency false in
                           let q4 := GermKit.U.standard (Type 3)
                           let q20 := icomp p u
                           let q21 := Arr I (fixed Prop)
                           let q29 := otherSide q20
                           let q32 := ISub q29
                           let q38 := ISub (otherSide p)
                           let q44 := Arr q32 q38
                           have q118 := fun (q1 : ShelfModel.Stage) => have q116 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 J q2) => have q114 := (fun (q5 : ShelfModel.Sample → Type 3) (q6 : Rep q1 I q5) =>
                             have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
                             (fun i => Prop) q7 (@Transfer.tr_std q1 Type Prop) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q113 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q5
                             (q10.run i) → Prop) (q12 : Rep q10.stage p q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ J _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :);
                             have q14 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I _ (fun i => q5 (q10.run i)) q13 (Rep.reidx q6 q10) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :);
                             have q112 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → q2 (q10.run (q16.run i)) → q5 (q10.run (q16.run i))) (q18 : Rep q16.stage u q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                             Type 3) q4 _ J _ (fun i => q2 (q10.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q10) q16) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I _ (fun i =>
                             q5 (q10.run (q16.run i))) q19 (Rep.reidx (Rep.reidx q6 q10) q16) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q22
                             (@Transfer.tr_std q16.stage Type Prop) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q21 _ p _ (fun i => q11 (q16.run i)) q23 (Rep.reidx q12 q16) :);
                             have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr J I) _ u _ q17 q24 q18 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 J I (fixed Prop) p u) _ q25 :);
                             have q27 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) q4 Transfer.Prog.empty J) q20 (fun i =>
                             ⟨PUnit.unit, q2 (q10.run (q16.run i))⟩) (fun i => q11 (q16.run i) ∘ q17 i) q19 q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 J q20) _ q27 :);
                             have q30 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) q4 Transfer.Prog.empty J) q29 (fun i =>
                             ⟨PUnit.unit, q2 (q10.run (q16.run i))⟩) (fun i i_1 => ¬(q11 (q16.run i) ∘ q17 i) i_1) q19 q28 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q30 :);
                             have q33 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ q32 _ (fun i => { i_1 // ¬(q11 (q16.run i) ∘ q17 i) i_1 }) (@Transfer.Prog.models_empty q16.stage) q31 :); have q34 := (Transfer.Prog.models_push _
                             (fun ρ => Type 3) q4 _ I _ (fun i => q5 (q10.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q6 q10) q16) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _
                             (@otherSide._proof_1 I p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q34 (Rep.reidx q12 q16)) :); have q36 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred I)
                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) q4 Transfer.Prog.empty I) (otherSide p) (fun i => ⟨PUnit.unit, q5 (q10.run (q16.run i))⟩) (fun i i_1 => ¬q11 (q16.run i) i_1) q34 q35 :);
                             have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q36 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ q38 _ (fun i => { i_1 // ¬q11 (q16.run i) i_1 }) q33 q37 :);
                             have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :); have q111 := (fun (q41 : Reidx q16.stage)
                             (q42 : (i : ShelfModel.Sample) → { i_1 // ¬(q11 (q16.run (q41.run i)) ∘ q17 (q41.run i)) i_1 } → { i_1 // ¬q11 (q16.run (q41.run i)) i_1 }) (q43 : Rep q41.stage v q42) => have q45 := (Transfer.Prog.models_push _
                             (fun ρ => Type 3) q4 _ J _ (fun i => q2 (q10.run (q16.run (q41.run i)))) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q16) q41) :); have q46 := (Transfer.Prog.models_push _
                             (fun ρ => Type 3) q4 _ I _ (fun i => q5 (q10.run (q16.run (q41.run i)))) q45 (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q16) q41) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type)
                             (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q46 (@Transfer.tr_std q41.stage Type Prop) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q21 _ p _ (fun i => q11 (q16.run
                             (q41.run i))) q47 (Rep.reidx (Rep.reidx q12 q16) q41) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr J I) _ u _ (fun i => q17 (q41.run i)) q48
                             (@Rep.reidx _ _ _ u q17 q18 q41) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 J I (fixed Prop) p u) _ q49 :); have q51 := (@Transfer.Prog.models_push q41.stage ((_ : PUnit.{1}) × Type 3)
                             (fun ρ => ρ.2 → Prop) (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) q4 Transfer.Prog.empty J) q20 (fun i => ⟨PUnit.unit, q2 (q10.run (q16.run (q41.run i)))⟩) (fun i => q11 (q16.run (q41.run i)) ∘ q17
                             (q41.run i)) q45 q50 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 J q20) _ q51 :); have q53 := (@Transfer.Prog.models_push q41.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop)
                             (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) q4 Transfer.Prog.empty J) q29 (fun i => ⟨PUnit.unit, q2 (q10.run (q16.run (q41.run i)))⟩) (fun i i_1 => ¬(q11 (q16.run (q41.run i)) ∘ q17
                             (q41.run i)) i_1) q45 q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ q32 _ (fun i =>
                             { i_1 // ¬(q11 (q16.run (q41.run i)) ∘ q17 (q41.run i)) i_1 }) (@Transfer.Prog.models_empty q41.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I _ (fun i => q5 (q10.run (q16.run
                             (q41.run i)))) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q16) q41) :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 I p) _
                             (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q56 (Rep.reidx (Rep.reidx q12 q16) q41)) :); have q58 := (@Transfer.Prog.models_push q41.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred I)
                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) q4 Transfer.Prog.empty I) (otherSide p) (fun i => ⟨PUnit.unit, q5 (q10.run (q16.run (q41.run i)))⟩) (fun i i_1 => ¬q11 (q16.run (q41.run i)) i_1) q56 q57 :);
                             have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ q38 _ (fun i => { i_1 // ¬q11 (q16.run (q41.run i)) i_1 }) q55 q59 :);
                             have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q60 :); have q105 := (fun (q62 : Obj.El q44) (q63 : Reidx q41.stage)
                             (q64 : (i : ShelfModel.Sample) → { i_1 // ¬(q11 (q16.run (q41.run (q63.run i))) ∘ q17 (q41.run (q63.run i))) i_1 } → { i_1 // ¬q11 (q16.run (q41.run (q63.run i))) i_1 }) (q65 : Rep q63.stage q62 q64) =>
                             have q66 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q16) q41) q63 :); have q67 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q16) q41) q63 :); have q68 := (Transfer.Prog.models_push _
                             (fun ρ => Type 3) q4 _ J _ (fun i => q2 (q10.run (q16.run (q41.run (q63.run i))))) (@Transfer.Prog.models_empty q63.stage) q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I _ (fun i => q5
                             (q10.run (q16.run (q41.run (q63.run i))))) q68 q66 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q69
                             (@Transfer.tr_std q63.stage Type Prop) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q21 _ p _ (fun i => q11 (q16.run (q41.run (q63.run i)))) q70 (@Rep.reidx _ _ _ p _ (Rep.reidx
                             (Rep.reidx q12 q16) q41) q63) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr J I) _ u _ (fun i => q17 (q41.run (q63.run i))) q71 (@Rep.reidx _ _ _ u _
                             (@Rep.reidx _ _ _ u q17 q18 q41) q63) :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 J I (fixed Prop) p u) _ q72 :); have q74 := (@Transfer.Prog.models_push q63.stage
                             ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) q4 Transfer.Prog.empty J) q20 (fun i => ⟨PUnit.unit, q2 (q10.run (q16.run (q41.run (q63.run i))))⟩)
                             (fun i => q11 (q16.run (q41.run (q63.run i))) ∘ q17 (q41.run (q63.run i))) q68 q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 J q20) _ q74 :);
                             have q76 := (@Transfer.Prog.models_push q63.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) q4 Transfer.Prog.empty J) q29 (fun i =>
                             ⟨PUnit.unit, q2 (q10.run (q16.run (q41.run (q63.run i))))⟩) (fun i i_1 => ¬(q11 (q16.run (q41.run (q63.run i))) ∘ q17 (q41.run (q63.run i))) i_1) q68 q75 :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ =>
                             Subtype ρ.2) _ _ q76 :); have q103 := (fun (q78 : Obj.El q32) (q79 : Reidx q63.stage)
                             (q80 : (i : ShelfModel.Sample) → { i_1 // ¬(q11 (q16.run (q41.run (q63.run (q79.run i)))) ∘ q17 (q41.run (q63.run (q79.run i)))) i_1 }) (q81 : Rep q79.stage q78 q80) => have q82 := (Transfer.Prog.models_push _
                             (fun ρ => Type 3) q4 _ J _ (fun i => q2 (q10.run (q16.run (q41.run (q63.run (q79.run i)))))) (@Transfer.Prog.models_empty q79.stage) (@Rep.reidx _ q4 _ J _ q67 q79) :); have q83 := (Transfer.Prog.models_push _
                             (fun ρ => Type 3) q4 _ I _ (fun i => q5 (q10.run (q16.run (q41.run (q63.run (q79.run i)))))) q82 (Rep.reidx q66 q79) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                             (fixed Prop) _ (fun i => Prop) q83 (@Transfer.tr_std q79.stage Type Prop) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q21 _ p _ (fun i => q11 (q16.run (q41.run (q63.run
                             (q79.run i))))) q84 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx q12 q16) q41) q63) q79) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr J I) _ u _ (fun i =>
                             q17 (q41.run (q63.run (q79.run i)))) q85 (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u q17 q18 q41) q63) q79) :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 J I
                             (fixed Prop) p u) _ q86 :); have q88 := (@Transfer.Prog.models_push q79.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                             Type 3) q4 Transfer.Prog.empty J) q20 (fun i => ⟨PUnit.unit, q2 (q10.run (q16.run (q41.run (q63.run (q79.run i)))))⟩) (fun i => q11 (q16.run (q41.run (q63.run (q79.run i)))) ∘ q17 (q41.run (q63.run
                             (q79.run i)))) q82 q87 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 J q20) _ q88 :); have q90 := (@Transfer.Prog.models_push q79.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop)
                             (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) q4 Transfer.Prog.empty J) q29 (fun i => ⟨PUnit.unit, q2 (q10.run (q16.run (q41.run (q63.run (q79.run i)))))⟩) (fun i i_1 => ¬(q11 (q16.run (q41.run
                             (q63.run (q79.run i)))) ∘ q17 (q41.run (q63.run (q79.run i)))) i_1) q82 q89 :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ =>
                             Type 3) q4 _ q32 _ (fun i => { i_1 // ¬(q11 (q16.run (q41.run (q63.run (q79.run i)))) ∘ q17 (q41.run (q63.run (q79.run i)))) i_1 }) (@Transfer.Prog.models_empty q79.stage) q91 :);
                             have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 I p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _
                             (@Transfer.Prog.models_empty q79.stage) (Rep.reidx q66 q79)) (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx q12 q16) q41) q63) q79)) :); have q94 := (Transfer.Prog.models_push _ (fun ρ =>
                             Type 3) q4 _ I _ (fun i => q5 (q10.run (q16.run (q41.run (q63.run (q79.run i)))))) (@Transfer.Prog.models_empty q79.stage) (Rep.reidx q66 q79) :); have q95 := (@Transfer.Prog.models_push q79.stage
                             ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) q4 Transfer.Prog.empty I) (otherSide p) (fun i => ⟨PUnit.unit, q5 (q10.run (q16.run (q41.run (q63.run
                             (q79.run i)))))⟩) (fun i i_1 => ¬q11 (q16.run (q41.run (q63.run (q79.run i)))) i_1) q94 q93 :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q95 :);
                             have q97 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ q38 _ (fun i => { i_1 // ¬q11 (q16.run (q41.run (q63.run (q79.run i)))) i_1 }) q92 q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ =>
                             ρ.1.2 → ρ.2) q44 _ v _ (fun i => q42 (q63.run (q79.run i))) q97 (@Rep.reidx _ q44 _ v _ (@Rep.reidx _ q44 _ v q42 q43 q63) q79) :); have q99 := (Transfer.Prog.models_push _ (fun ρ =>
                             ρ.1.1.2) q32 _ q78 _ q80 q98 q81 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q32 q38 v q78) _ q99 :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q32 q38 q62 q78) _
                             (@Transfer.Prog.models_push _ _ _ q32 _ q78 _ q80 (@Transfer.Prog.models_push _ _ _ q44 _ q62 _ _ q97 (@Rep.reidx _ q44 _ q62 q64 q65 q79)) q81) :); (Transfer.tr_eq _ _ (ieval v q78)
                             (ieval q62 q78) _ _ q100 q101 :) :); (@Transfer.tr_all q63.stage q32 (fun i => { i_1 // ¬(q11 (q16.run (q41.run (q63.run i))) ∘ q17 (q41.run (q63.run i))) i_1 }) (fun i => ieval v i = ieval q62 i) (fun i i_1 =>
                             q42 (q63.run i) i_1 = q64 i i_1) q77 q103 :) :); have q106 := (@Transfer.tr_ex q41.stage q44 (fun i => { i_1 // ¬(q11 (q16.run (q41.run i)) ∘ q17 (q41.run i)) i_1 } → { i_1 // ¬q11 (q16.run (q41.run i)) i_1 })
                             (fun g => ∀ (i : Obj.El q32), ieval v i = ieval g i) (fun i g => ∀ (i_1 : { i_1 // ¬(q11 (q16.run (q41.run i)) ∘ q17 (q41.run i)) i_1 }), q42 i i_1 = g i_1) q61 q105 :); have q109 := (fun
                             (q107 : ShelfModel.Sample) => @AutoInt.solve ({ i // ¬(q11 (q16.run (q41.run q107)) ∘ q17 (q41.run q107)) i }) ({ i // ¬q11 (q16.run (q41.run q107)) i }) (q42 q107) :); (Transfer.doneBase q41.stage _
                             (Transfer.finish _ _ q106 q109) :) :); (Transfer.discharge _ _ q44 _ _ q40 q111 :) :); (Transfer.discharge _ _ (Arr J I) _ _ q15 q112 :) :); (Transfer.discharge _ _ (IPred I) _ _ q9 q113 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q114 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q116 :)
                           exact AutoInt.of_spec (Transfer.doneClose _ _ q118)))
      have b := (congrArg (fun f : _ → I => imp s t (fun j => x (f j))) (funext e)).mp a
      exact b _ (s.pull (fun j => ival j) hy (by (set_option backward.isDefEq.respectTransparency false in
                                                  let q26 := otherSide (icomp p u)
                                                  let q29 := ISub q26
                                                  let q34 := Arr q29 J
                                                  have q85 := fun (q1 : ShelfModel.Stage) => have q83 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 J q2) => have q81 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 I q4) =>
                                                    have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ =>
                                                    Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q6 (@Transfer.tr_std q1 Type Prop) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :);
                                                    have q80 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q4 (q9.run i) → Prop) (q11 : Rep q9.stage p q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                    (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                    (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q79 := (fun
                                                    (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → q2 (q9.run (q15.run i)) → q4 (q9.run (q15.run i))) (q17 : Rep q15.stage u q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ =>
                                                    Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q9.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q9) q15) :);
                                                    have q19 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q9.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q5 q9) q15) :);
                                                    have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q19 (@Transfer.tr_std q15.stage Type Prop) :);
                                                    have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) _ p _ (fun i => q10 (q15.run i)) q20 (Rep.reidx q11 q15) :); have q22 := (Transfer.Prog.models_push _
                                                    (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr J I) _ u _ q16 q21 q17 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 J I (fixed Prop) p u) _ q22 :);
                                                    have q24 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard
                                                    (Type 3)) Transfer.Prog.empty J) (icomp p u) (fun i => ⟨PUnit.unit, q2 (q9.run (q15.run i))⟩) (fun i => q10 (q15.run i) ∘ q16 i) q18 q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _
                                                    (@otherSide._proof_1 J (icomp p u)) _ q24 :); have q27 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J)
                                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty J) q26 (fun i => ⟨PUnit.unit, q2 (q9.run (q15.run i))⟩) (fun i i_1 => ¬(q10
                                                    (q15.run i) ∘ q16 i) i_1) q18 q25 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                    (GermKit.U.standard (Type 3)) _ q29 _ (fun i => { i_1 // ¬(q10 (q15.run i) ∘ q16 i) i_1 }) (@Transfer.Prog.models_empty q15.stage) q28 :); have q31 := (Transfer.Prog.models_push _
                                                    (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q9.run (q15.run i))) q30 (Rep.reidx (Rep.reidx q3 q9) q15) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                    ρ.1.2 → ρ.2) _ _ q31 :); have q73 := (fun (q33 : Obj.El q34) (q35 : Reidx q15.stage) (q36 : (i : ShelfModel.Sample) → { i_1 // ¬(q10 (q15.run (q35.run i)) ∘ q16 (q35.run i)) i_1 } → q2
                                                    (q9.run (q15.run (q35.run i)))) (q37 : Rep q35.stage q33 q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q9.run
                                                    (q15.run (q35.run i)))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q15) q35) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                    (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q9.run (q15.run (q35.run i)))) q38 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q15) q35) :); have q40 := (Transfer.Prog.models_push _
                                                    (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q39 (@Transfer.tr_std q35.stage Type Prop) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                                                    (Arr I (fixed Prop)) _ p _ (fun i => q10 (q15.run (q35.run i))) q40 (Rep.reidx (Rep.reidx q11 q15) q35) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2)
                                                    (Arr J I) _ u _ (fun i => q16 (q35.run i)) q41 (@Rep.reidx _ _ _ u q16 q17 q35) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 J I (fixed Prop) p u) _ q42 :);
                                                    have q44 := (@Transfer.Prog.models_push q35.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard
                                                    (Type 3)) Transfer.Prog.empty J) (icomp p u) (fun i => ⟨PUnit.unit, q2 (q9.run (q15.run (q35.run i)))⟩) (fun i => q10 (q15.run (q35.run i)) ∘ q16 (q35.run i)) q38 q43 :);
                                                    have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 J (icomp p u)) _ q44 :); have q46 := (@Transfer.Prog.models_push q35.stage ((_ : PUnit.{1}) × Type 3) (fun ρ =>
                                                    ρ.2 → Prop) (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty J) q26 (fun i => ⟨PUnit.unit, q2 (q9.run (q15.run (q35.run i)))⟩)
                                                    (fun i i_1 => ¬(q10 (q15.run (q35.run i)) ∘ q16 (q35.run i)) i_1) q38 q45 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q46 :); have q71 := (fun
                                                    (q48 : Obj.El q29) (q49 : Reidx q35.stage) (q50 : (i : ShelfModel.Sample) → { i_1 // ¬(q10 (q15.run (q35.run (q49.run i))) ∘ q16 (q35.run (q49.run i))) i_1 })
                                                    (q51 : Rep q49.stage q48 q50) => have q52 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q15) q35) q49 :); have q53 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                    (Rep.reidx q3 q9) q15) q35) q49 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q9.run (q15.run (q35.run (q49.run i)))))
                                                    (@Transfer.Prog.models_empty q49.stage) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q9.run (q15.run (q35.run
                                                    (q49.run i))))) q54 q52 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q55
                                                    (@Transfer.tr_std q49.stage Type Prop) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) _ p _ (fun i => q10 (q15.run (q35.run (q49.run i)))) q56
                                                    (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx q11 q15) q35) q49) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr J I) _ u _ (fun i => q16 (q35.run
                                                    (q49.run i))) q57 (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u q16 q17 q35) q49) :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 J I (fixed Prop) p u) _ q58 :);
                                                    have q60 := (@Transfer.Prog.models_push q49.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard
                                                    (Type 3)) Transfer.Prog.empty J) (icomp p u) (fun i => ⟨PUnit.unit, q2 (q9.run (q15.run (q35.run (q49.run i))))⟩) (fun i => q10 (q15.run (q35.run (q49.run i))) ∘ q16 (q35.run
                                                    (q49.run i))) q54 q59 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 J (icomp p u)) _ q60 :); have q62 := (@Transfer.Prog.models_push q49.stage
                                                    ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty J) q26 (fun i =>
                                                    ⟨PUnit.unit, q2 (q9.run (q15.run (q35.run (q49.run i))))⟩) (fun i i_1 => ¬(q10 (q15.run (q35.run (q49.run i))) ∘ q16 (q35.run (q49.run i))) i_1) q54 q61 :);
                                                    have q63 := (Transfer.Prog.models_push _ (fun ρ => Subtype ρ.2) q29 _ q48 _ q50 q62 q51 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 J q26 q48) _ q63 :);
                                                    have q65 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q29 _ (fun i =>
                                                    { i_1 // ¬(q10 (q15.run (q35.run (q49.run i))) ∘ q16 (q35.run (q49.run i))) i_1 }) (@Transfer.Prog.models_empty q49.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q62) :);
                                                    have q66 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q9.run (q15.run (q35.run (q49.run i))))) q65 q53 :);
                                                    have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q34 _ q33 _ (fun i => q36 (q49.run i)) q66 (Rep.reidx q37 q49) :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
                                                    ρ.1.1.2) q29 _ q48 _ q50 q67 q51 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q29 J q33 q48) _ q68 :); (Transfer.tr_eq _ _ (ival q48)
                                                    (ieval q33 q48) _ _ q64 q69 :) :); (@Transfer.tr_all q35.stage q29 (fun i => { i_1 // ¬(q10 (q15.run (q35.run i)) ∘ q16 (q35.run i)) i_1 }) (fun i => ival i = ieval q33 i) (fun i i_1 =>
                                                    i_1.val = q36 i i_1) q47 q71 :) :); have q74 := (@Transfer.tr_ex q15.stage q34 (fun i => { i_1 // ¬(q10 (q15.run i) ∘ q16 i) i_1 } → q2 (q9.run (q15.run i))) (fun g =>
                                                    ∀ (i : Obj.El q29), ival i = ieval g i) (fun i g => ∀ (i_1 : { i_1 // ¬(q10 (q15.run i) ∘ q16 i) i_1 }), i_1.val = g i_1) q32 q73 :); have q77 := (fun (q75 : ShelfModel.Sample) =>
                                                    @AutoInt.solve ({ i // ¬(q10 (q15.run q75) ∘ q16 q75) i }) (q2 (q9.run (q15.run q75))) Subtype.val :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q74 q77) :) :);
                                                    (Transfer.discharge _ _ (Arr J I) _ _ q14 q79 :) :); (Transfer.discharge _ _ (IPred I) _ _ q8 q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4)
                                                    (Type 3)) q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q83 :)
                                                  exact AutoInt.of_spec (Transfer.doneClose _ _ q85))))

end Club

def penaltyClub (G : Scale) : Club G.R where
  member := Penalty
  empty _ e := (Reward.const 0).congr (fun i => (e ⟨i⟩).elim)
  pull u h e := Reward.pull h u e
  split {_ x} p := Reward.split (x:=fun i => - x i) p

end OAI.NumberTheory.RankCircuits.NSA
