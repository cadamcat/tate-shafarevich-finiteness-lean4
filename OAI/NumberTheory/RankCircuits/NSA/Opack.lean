-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: bounded-history NSA model. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Legal

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v
open ShelfModel
variable {j : Stage}

def opack {A : Obj.{u}} {B : Obj.{v}} (f : A → B) : A ⟶ᵢ B := ipack f

theorem opack_apply {A : Obj} {B : Obj} [Testable A]
    {f : A → B} (h : Legal f) (a : A) : opack f a = f a :=
  ipack_apply h a

theorem plot_opack {I : Probe} {A : I → Obj} {B : I → Obj} [∀ i, Testable (A i)]
    {f : ∀ i, A i → B i} (hA : Plot A) (hB : Plot B) (hf : Plot f) :
    Plot (fun i => opack (f i)) := plot_ipack hA hB hf

private theorem ieval_rep {A : Obj.{u}} {B : Obj.{v}}
    {a : Sample → Type u} {b : Sample → Type v} {f : A ⟶ᵢ B} {g : ∀ i, a i → b i}
    {x : A} {y : ∀ i, a i} (ha : Rep j A a) (hb : Rep j B b)
    (hf : Rep j f g) (hx : Rep j x y) :
    Rep j (f x) (fun i => g i (y i)) := by (set_option backward.isDefEq.respectTransparency false in
                                            have q1 := Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ a (@Transfer.Prog.models_empty j) ha
                                            have q2 := Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ b q1 hb
                                            have q3 := Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A B) _ f _ g q2 hf
                                            have q4 := Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ x _ y q3 hx
                                            exact Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A B f x) _ q4)


private theorem opack_impl (A : Obj.{u}) (B : Obj.{v}) (f : A → B)
    (a : Sample → Type u) (b : Sample → Type v) (g : ∀ i, a i → b i)
    (ha : Rep j A a) (hb : Rep j B b)
    (hf : ∀ (x : A) (r : Reidx j) (y : ∀ i, a (r i)), Rep r.stage x y →
      Rep r.stage (f x) (fun i => g (r i) (y i))) :
    IsInternal f ∧ Rep j (opack f) g := by
  have h : Rep j (A ⟶ᵢ B) (fun i => a i → b i) := by (set_option backward.isDefEq.respectTransparency false in
                                                      have q1 := Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ a (@Transfer.Prog.models_empty j) ha
                                                      have q2 := Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ b q1 hb
                                                      exact Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q2)
  obtain ⟨e, he⟩ := h.exists_represented g
  have eq : f = e := by
    funext x
    obtain ⟨r,y,hx⟩ := ha.exists_rep x
    exact (hf x r y hx).unique (ieval_rep (ha.reidx r) (hb.reidx r) (he.reidx r) hx)
  have eq' : opack f = e := arr_ext fun x =>
    (ipack_apply_of_internal ⟨_,eq⟩ _).trans (congrFun eq x)
  exact ⟨⟨_,eq⟩,eq'.symm ▸ he⟩

theorem opack_rep (A : Obj.{u}) (B : Obj.{v}) (f : A → B)
    (a : Sample → Type u) (b : Sample → Type v) (g : ∀ i, a i → b i)
    (ha : Rep j A a) (hb : Rep j B b)
    (hf : ∀ (x : A) (r : Reidx j) (y : ∀ i, a (r i)), Rep r.stage x y →
      Rep r.stage (f x) (fun i => g (r i) (y i))) :
    Rep j (opack f) g := (opack_impl A B f a b g ha hb hf).2

/-- As `opack`; for functions only internalizable on a part, ensure agreement there. -/
def opackOn {A : Obj.{u}} {B : Obj.{v}} (p : IPred A) (f : A → B) : A ⟶ᵢ B := by
  classical
  exact if IsInternal f then opack f
    else if h : ∃ g : A ⟶ᵢ B, ∀ i ∈ p, g i = f i then h.choose
    else opack f

theorem opackOn_spec {A : Obj} {B : Obj} {p : IPred A} {f : A → B}
    (h : ∃ g : A ⟶ᵢ B, ∀ i ∈ p, g i = f i) (i : A) (hi : i ∈ p) :
    opackOn p f i = f i := by
  unfold opackOn
  split
  · exact ipack_apply_of_internal ‹_› i
  exact h.choose_spec i hi

theorem opackOn_rep (A : Obj.{u}) (B : Obj.{v}) (f : A → B)
    (a : Sample → Type u) (b : Sample → Type v) (g : ∀ i, a i → b i)
    (ha : Rep j A a) (hb : Rep j B b)
    (hf : ∀ (x : A) (r : Reidx j) (y : ∀ i, a (r i)), Rep r.stage x y →
      Rep r.stage (f x) (fun i => g (r i) (y i)))
    (p : IPred A) : Rep j (opackOn p f) g := by
  obtain ⟨h,r⟩ := opack_impl A B f a b g ha hb hf
  rwa [opackOn,if_pos h]

theorem opack_arr {A : Obj} {B : Obj} (f : A ⟶ᵢ B) :
    opack (fun i => f i) = f := by (suffices q0 : ∀ {A : Type u_1} {B : Type u_2} (f : A → B), (fun i => f i) = f from (by
                                       set_option backward.isDefEq.respectTransparency false in
                                       have q32 := fun (q1 : Stage) => have q30 := (fun (q2 : Sample → Type u_1) (q3 : Rep q1 A q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _ q2
                                         (@Transfer.Prog.models_empty q1) q3 :); have q28 := (fun (q4 : Sample → Type u_2) (q5 : Rep q1 B q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
                                         (Type u_2)) _ B _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q27 := (fun (q9 : Reidx q1) (q10 : (i : Sample) → q2 (q9.run i) → q4 (q9.run i))
                                         (q11 : Rep q9.stage f q10) => have q21 := (fun (q12 : Obj.El A) (q13 : Reidx q9.stage) (q14 : (i : Sample) → q2 (q9.run (q13.run i))) (q15 : Rep q13.stage q12 q14) =>
                                         have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _ (fun i => q2 (q9.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx
                                         (Rep.reidx q3 q9) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ B _ (fun i => q4 (q9.run (q13.run i))) q16 (Rep.reidx
                                         (Rep.reidx q5 q9) q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A B) _ f _ (fun i => q10 (q13.run i)) q17 (Rep.reidx q11 q13) :);
                                         have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q12 _ q14 q18 q15 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A B f q12) _ q19 :) :); have q22 := (opack_rep _ _ (fun i =>
                                         ieval f i) _ _ _ (Rep.reidx q3 q9) (Rep.reidx q5 q9) q21 :); have q25 := (fun (q23 : Sample) => @q0 (q2 (q9.run q23)) (q4 (q9.run q23)) (q10 q23) :); have q26 := (Transfer.finish _ _
                                         (Transfer.tr_eq _ _ _ _ _ _ q22 q11) q25 :); (Transfer.doneBase q9.stage _ q26 :) :); (Transfer.discharge _ _ (Arr A B) _ _ q8 q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type
                                         (u_2 + 1)) (Type u_2)) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q30 :)
                                       exact Transfer.doneClose _ _ q32); clear A B f; intro A B f); rfl

end OAI.NumberTheory.RankCircuits.NSA
