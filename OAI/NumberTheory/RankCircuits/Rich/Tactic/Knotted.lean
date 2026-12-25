-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Rich.Petit
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Attr

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w

/-- Just the small-kernel condition (without legality). Used for petit
automation. `Congr` can automate even dependent composition across binders. -/
def Knotted {I : Obj.{u}} {α : I → Sort v} (x : ∀ i, α i) :=
  OnKernel (fun i j => x i ≍ x j)

variable {I : Obj} {α : I → Sort u} {x : ∀ i, α i}

theorem Knotted.pull {J : Obj} (h : Knotted x)
    (f : J → I) (hf : IsInternal f) :
    Knotted (fun j => x (f j)) := OnKernel.pull h hf

theorem Knotted.const {A : Sort u} (x : A) :
    Knotted (fun _ : I => x) := OnKernel.all fun _ _ => .refl _

theorem Knotted.domain [Testable I] : Knotted x :=
  (OnKernel.test (f := fun i : I => i) (by (set_option backward.isDefEq.respectTransparency false in
                                            have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                                              (GermKit.U.standard (Type u_1)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2 q4 q3 :);
                                              have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q22 := (fun (q7 : Obj.El (Arr I I)) (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → q2 (q8.run i))
                                              (q10 : Rep q8.stage q7 q9) => have q20 := (fun (q11 : Obj.El I) (q12 : Reidx q8.stage) (q13 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run i))) (q14 : Rep q12.stage q11 q13) =>
                                              have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q8.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx
                                              (Rep.reidx q3 q8) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q8.run (q12.run i))) q15 (Rep.reidx
                                              (Rep.reidx q3 q8) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I I) _ q7 _ (fun i => q9 (q12.run i)) q16 (Rep.reidx q10 q12) :);
                                              have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q11 _ q13 q17 q14 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I I q7 q11) _ q18 :); (Transfer.tr_eq _ _ _
                                              (ieval q7 q11) _ _ q14 q19 :) :); (Transfer.tr_all _ _ (fun i => i = ieval q7 i) (fun i i_1 => i_1 = q9 i i_1) (Rep.reidx q3 q8) q20 :) :); have q23 := (@Transfer.tr_ex q1 (Arr I I) (fun i =>
                                              q2 i → q2 i) (fun g => ∀ (i : Obj.El I), i = ieval g i) (fun i g => ∀ (i_1 : q2 i), i_1 = g i_1) q6 q22 :); have q25 := (fun (q24 : ShelfModel.Sample) => @AutoInt.solve (q2 q24) (q2 q24)
                                              (fun i => i) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q23 q25) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q27 :)
                                            exact AutoInt.of_spec (Transfer.doneClose _ _ q29)))).mp (by rintro i _ rfl; rfl)

namespace RichMeta.Knot

theorem plug {R Q : I → I → Prop} (h : OnKernel fun i j => R i j → Q i j)
    (a : OnKernel R) : OnKernel Q :=
  (h.and a).mp fun _ _ hh => hh.1 hh.2

theorem proof {p q : Prop} (a : p) (b : q) : a ≍ b :=
  proof_irrel_heq ..

theorem cod (A B : Sort u) (C : A → Sort v) (D : B → Sort v)
    (h : A ≍ B) (H : ∀ x y, x ≍ y → C x ≍ D y) :
    C ≍ D := by
  obtain rfl := eq_of_heq h
  exact heq_of_eq (funext fun _ => eq_of_heq (H _ _ (.refl _)))

theorem piEq (A B : Sort u) (C : A → Sort v) (D : B → Sort v)
    (h : A ≍ B) (H : ∀ x y, x ≍ y → C x ≍ D y) :
    (∀ x, C x) ≍ (∀ y, D y) := by
  have e := cod _ _ _ _ h H
  obtain rfl := eq_of_heq h
  obtain rfl := eq_of_heq e
  rfl

theorem applyEq (A B : Sort u) (C : A → Sort v) (D : B → Sort v)
    (f : ∀ x, C x) (g : ∀ y, D y) (a : A) (b : B)
    (fg : f ≍ g) (ab : a ≍ b) (H : ∀ x y, x ≍ y → C x ≍ D y) :
    f a ≍ g b := by
  cases ab
  obtain rfl := eq_of_heq (cod _ _ _ _ (.refl _) H)
  obtain rfl := eq_of_heq fg
  rfl

theorem lambdaEq (A B : Sort u) (C : A → Sort v) (D : B → Sort v)
    (f : ∀ x, C x) (g : ∀ y, D y)
    (h : A ≍ B) (fg : ∀ x y, x ≍ y → f x ≍ g y) :
    f ≍ g := by
  exact Function.hfunext (eq_of_heq h) fg

/-- Internal knot search goal in an open binder context; see Congr. -/
def Open (R : I → I → Prop) : Prop := OnKernel R
