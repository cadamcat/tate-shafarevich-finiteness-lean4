-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Wheel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
open scoped OAI.NumberTheory.EllipticRank.FQ
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

namespace Wheel

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G}
  {Ω I : NSA.Obj.{0}} {D : ℕˢ} {X Y V Z : C.Obj} [G.Small I]

abbrev OddStock (X : C.Obj) := (Hom.id X + Hom.id X).Injective

open HX.Obj

/-- If doubling injective, can halve within every cut (dimension). -/
theorem half (h : OddStock X) (U : X.Sub) (x : X.El s) (hx : x+x ∈ₕ U) : x ∈ₕ U := by
  have e : (Hom.id X + Hom.id X).image U = U := by
    refine Sub.eq_of_le_of_dim_ge ?_ (h.dim_image U).ge
    rw [Hom.image_le]
    intro t y hy
    simpa using U.add_mem hy hy
  rw [← h.apply_mem_image,e]
  simpa using hx

theorem odd_power (h : OddStock V) : OddStock (V.pow I) := by
  rw [OddStock,Hom.injective_iff_top]
  intro x y e
  ext i
  apply h
  simpa using congrArg (fun z => El.eval z i) e

abbrev Stays (U : X.Sub) (f : X ⟶ₕ X) := f.image U ≤ U

theorem Stays.mem {U : X.Sub} {f : X ⟶ₕ X} (p : Stays U f)
    {x : X.El s} (hx : x ∈ₕ U) : f x ∈ₕ U :=
  p (f.mem_image_of_mem hx)

/-- Factor a stable cut in a product along a sign flip. -/
theorem halve (h : OddStock X) (W : (X ×ₕ Y).Sub)
    (flip : Stays W ((-Hom.id X).prod (Hom.id Y))) :
    W = ((Hom.fst X Y).image W).prod ((Hom.snd X Y).image W) := by
  have cut (z : (X ×ₕ Y).El ⊤) (hz : z ∈ₕ W) : z.fst.pair 0 ∈ₕ W := by
    let T := ((Hom.id X).pair (0 : X ⟶ₕ Y)).preimage W
    have m : z.fst ∈ₕ T := by
      apply half h
      unfold T
      rw [Hom.mem_preimage]
      convert W.sub_mem hz (flip.mem hz) using 2
      ext <;> simp
    simpa [T] using m
  ext z
  rw [Sub.mem_prod,Hom.mem_image,Hom.mem_image]
  constructor
  · exact fun hz => ⟨⟨z,hz,by simp⟩,⟨z,hz,by simp⟩⟩
  · simp only [Hom.fst_apply,Hom.snd_apply]
    rintro ⟨⟨a,ha,e⟩,⟨b,hb,d⟩⟩
    convert W.add_mem (cut a ha) (W.sub_mem hb (cut b hb)) using 2
    ext <;> simp [e,d]

theorem Stays.push {U : X.Sub} {f : X ⟶ₕ X} (p : Stays U f) {g : Y ⟶ₕ Y} {q : X ⟶ₕ Y}
    (e : g.comp q = q.comp f) : Stays (q.image U) g := by
  rw [Stays,← Hom.image_comp,e,Hom.image_comp]
  exact q.image_mono p

variable (w : Wheel Ω I D) (b : fixed Bool) {W : (V.pow I).Sub}

open Classical

/-- Projector to slots satisfying a legal predicate. -/
def mask (V : C.Obj) (p : I → Prop) : V.pow I ⟶ₕ V.pow I :=
  Hom.pi (fun i => if p i then Hom.eval _ i else 0)

theorem legal_mask : Legal (mask (I := I) V) := by unfold mask; exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_pi J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›))
                                                     (legal_auto (pow V I) J)) (plot_fun fun J_1 r x a => legal_auto V J_1)) (plot_fun fun J_1 r x_1 a => plot_ite (Plot.app (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
  (legal_ieval_const r J_1) (plot_id J_1))) ‹Plot x_1›) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval J_1) (legal_auto I J_1)) (plot_proof fun i => ‹Scale.Small G I›)) (plot_fun fun J r x a => legal_auto V J)) ‹Plot x_1›)
  (legal_auto 0 J_1))

theorem eval_mask {p : I → Prop} (x : (V.pow I).El s) (i : I) (lp : Legal p) :
    (mask V p x).eval i = if p i then x.eval i else 0 := by
  rw [mask,Hom.eval_pi (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto V J)
    (hf := by exact fun I_1 => plot_fun fun J r x a => plot_ite (Plot.app (lp J) ‹Plot x›) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (plot_fun fun J_1 r x a =>
                legal_auto V J_1)) ‹Plot x›) (legal_auto 0 J))]
  split <;> simp

theorem stays_mask (h : OddStock V) {a} (p : Stays W (w.row V b a))
    (e : ∀ j, w.src a j = j) :
    Stays W (mask V (w.mute b a)) := by
  rw [Stays,Hom.image_le,Sub.le_iff]
  intro x hx
  rw [Hom.mem_preimage]
  apply half (odd_power h)
  convert W.sub_mem hx (p.mem hx) using 2
  ext i
  rw [El.eval_add,El.eval_sub,eval_mask (lp := by exact fun I_1 => plot_fun fun J r x a_1 => Transfer.Prog.plot_readProp
                                                    ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Rotor ρ.1.1.2 ρ.1.2 ρ.2) × Bool) × ρ.1.1.1.1.2) × ρ.1.1.1.1.2) (fun ρ => ρ.1.1.1.2.mute ρ.1.1.2 ρ.1.2 ρ.2)
                                                    (Transfer.Prog.plot_push ((ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Rotor ρ.1.1.2 ρ.1.2 ρ.2) × Bool) × ρ.1.1.1.1.2) (fun ρ => ρ.1.1.1.1.2) (legal_auto
    (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Rotor ρ.1.1.2 ρ.1.2 ρ.2) × Bool) (fun ρ => ρ.1.1.1.1.2) Ω (Transfer.Prog.push
    ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Rotor ρ.1.1.2 ρ.1.2 ρ.2) (fun ρ => Bool) (fixed Bool) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => Rotor ρ.1.1.2 ρ.1.2 ρ.2) (wheelSpace Ω I D)
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty Ω) I) D) w) b) a) J) a_1)),eval_row,e]
  split <;> simp

/-- Slots surviving all pure-sign masks in `p` that keep `i`. -/
def keepsPred (i : I) : IPred Ω ⟶ᵢ IPred I :=
  Transfer.Prog.read ((ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Rotor (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) × Bool) × (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ =>
    ((delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) → Prop) → (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → Prop) (fun ρ p j =>
    ∀ (a : (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)), p a → (∀ (k : (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)), (delta% (delta% (delta% ρ.1).1).2).src a k = k) → (delta% (delta% (delta% ρ.1).1).2).mute
    (delta% (delta% ρ.1).2) a (delta% ρ.2) → (delta% (delta% (delta% ρ.1).1).2).mute (delta% (delta% ρ.1).2) a j) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Rotor (delta% (delta% (delta% ρ.1).1).2)
    (delta% (delta% ρ.1).2) (delta% ρ.2)) × Bool) (fun ρ => (delta% (delta% (delta% (delta% ρ.1).1).1).2)) I (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Rotor (delta% (delta% (delta% ρ.1).1).2)
    (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => Bool) (fixed Bool) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => Rotor (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2))
    (wheelSpace Ω I D) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty Ω) I) D) w) b) i) (Arr (IPred Ω) (IPred I)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := GermKit.U.standard Type
       have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 Ω q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Ω _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q39 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 I q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q5 q9 q6 :); have q37 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 D q7) =>
         have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _ q7 q10 q8 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Rotor ρ.1.1.2 ρ.1.2 ρ.2) _ _ q11 :); have q35 := (fun (q13 : Reidx q1)
         (q14 : (i : ShelfModel.Sample) → Rotor (q2 (q13.run i)) (q5 (q13.run i)) (q7 (q13.run i))) (q15 : Rep q13.stage w q14) => have q33 := (fun (q16 : ShelfModel.Sample → Bool) (q17 : Rep q13.stage b q16) => have q31 := (fun
         (q18 : Reidx q13.stage) (q19 : (i : ShelfModel.Sample) → q5 (q13.run (q18.run i))) (q20 : Rep q18.stage i q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Ω _ (fun i => q2 (q13.run (q18.run i)))
         (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q3 q13) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q13.run (q18.run i))) q21 (Rep.reidx (Rep.reidx q6 q13) q18) :);
         have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _ (fun i => q7 (q13.run (q18.run i))) q22 (Rep.reidx (Rep.reidx q8 q13) q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Rotor ρ.1.1.2 ρ.1.2 ρ.2)
         (wheelSpace Ω I D) _ w _ (fun i => q14 (q18.run i)) q23 (@Rep.reidx _ _ _ w q14 q15 q18) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ b _ (fun i => q16 (q18.run i)) q24 (Rep.reidx q17 q18) :);
         have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) I _ i _ q19 q25 q20 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (IPred Ω) _ (fun i => q2 (q13.run (q18.run i)) → Prop)
         (@Transfer.Prog.models_empty q18.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q21 (@Transfer.tr_std _ Type Prop))) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
         (IPred I) _ (fun i => q5 (q13.run (q18.run i)) → Prop) q27 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _
         (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q6 q13) q18)) (@Transfer.tr_std _ Type Prop))) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :);
         have q30 := (@Transfer.Prog.fits q18.stage ((ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Rotor ρ.1.1.2 ρ.1.2 ρ.2) × Bool) × ρ.1.1.1.2) (fun ρ => (ρ.1.1.1.1.1.2 → Prop) → ρ.1.1.1.1.2 → Prop) (fun ρ p j =>
         ∀ (a : ρ.1.1.1.1.1.2), p a → (∀ (k : ρ.1.1.1.1.2), ρ.1.1.2.src a k = k) → ρ.1.1.2.mute ρ.1.2 a ρ.2 → ρ.1.1.2.mute ρ.1.2 a j) (Transfer.Prog.push
         ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Rotor ρ.1.1.2 ρ.1.2 ρ.2) × Bool) (fun ρ => ρ.1.1.1.2) I (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Rotor ρ.1.1.2 ρ.1.2 ρ.2) (fun ρ => Bool)
         (fixed Bool) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => Rotor ρ.1.1.2 ρ.1.2 ρ.2) (wheelSpace Ω I D) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ)
         (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty Ω) I) D) w) b) i) (Arr (IPred Ω) (IPred I)) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q13.run
         (q18.run i))⟩, q5 (q13.run (q18.run i))⟩, q7 (q13.run (q18.run i))⟩, q14 (q18.run i)⟩, q16 (q18.run i)⟩, q19 i⟩) q26 q29 :); (Transfer.doneBase q18.stage _ q30 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q6 q13) q31 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage Type Bool) q33 :) :); (Transfer.discharge _ _ (wheelSpace Ω I D) _ _ q12 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q37 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q41 :)
       exact Transfer.doneClose _ _ q43))

def keeps (i : I) (p : IPred Ω) (j : I) : Prop :=
  j ∈ w.keepsPred b i p

theorem legal_keeps (i : I) : Legal (w.keeps b i) := by
  unfold keeps
  exact fun I_1 =>
          plot_fun fun J r x a =>
            plot_fun fun J_1 r x_1 a =>
              Plot.app (legal_truth J_1)
                (Plot.app
                  (Plot.app
                    (Plot.app (Plot.app (legal_ieval J_1) (legal_auto I J_1)) (legal_auto (fixed Prop) J_1))
                    (Plot.app (legal_ieval_const (keepsPred w b i) J_1)
                      (Plot.app (Plot.asLegal ‹Plot x› J_1)
                        (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))
                  ‹Plot x_1›)

theorem full_keeps (i j) : w.keeps b i IPred.fullP j ↔ j = i := by
  (suffices q0 : ∀ {I Ω : Type} {D : ℕ} (w : Rotor Ω I D) (b : Bool) (i j : I), (fun p j => ∀ (a : Ω), p a → (∀ (k : I), w.src a k = k) → w.mute b a i → w.mute b a j) (fun x => True) j ↔ j = i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q16 := wheelSpace Ω I D
      let q25 := keepsPred w b i
      let q26 := ieval q25 IPred.fullP
      have q27 := @ieval._proof_1 (IPred Ω) (IPred I) q25 IPred.fullP
      have q76 := fun (q36 : ShelfModel.Stage) => have q74 := (fun (q37 : ShelfModel.Sample → Type) (q38 : Rep q36 Ω q37) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Ω _ q37 (@Transfer.Prog.models_empty q36) q38 :);
        have q72 := (fun (q39 : ShelfModel.Sample → Type) (q40 : Rep q36 I q39) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q39 q43 q40 :); have q70 := (fun (q41 : ShelfModel.Sample → ℕ) (q42 : Rep q36 D q41) =>
        have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _ q41 q44 q42 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Rotor ρ.1.1.2 ρ.1.2 ρ.2) _ _ q45 :); have q69 := (fun (q47 : Reidx q36)
        (q48 : (i : ShelfModel.Sample) → Rotor (q37 (q47.run i)) (q39 (q47.run i)) (q41 (q47.run i))) (q49 : Rep q47.stage w q48) => have q67 := (fun (q50 : ShelfModel.Sample → Bool) (q51 : Rep q47.stage b q50) => have q65 := (fun
        (q52 : Reidx q47.stage) (q53 : (i : ShelfModel.Sample) → q39 (q47.run (q52.run i))) (q54 : Rep q52.stage i q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Ω _ (fun i => q37 (q47.run (q52.run i)))
        (@Transfer.Prog.models_empty q52.stage) (Rep.reidx (Rep.reidx q38 q47) q52) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q39 (q47.run (q52.run i))) q55 (Rep.reidx (Rep.reidx q40 q47) q52) :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _ (fun i => q41 (q47.run (q52.run i))) q56 (Rep.reidx (Rep.reidx q42 q47) q52) :); have q58 := (Transfer.Prog.models_push _ (fun ρ =>
        Rotor ρ.1.1.2 ρ.1.2 ρ.2) q16 _ w _ (fun i => q48 (q52.run i)) q57 (@Rep.reidx _ q16 _ w q48 q49 q52) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ b _ (fun i => q50 (q52.run i)) q58
        (Rep.reidx q51 q52) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) I _ i _ q53 q59 q54 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (IPred Ω) _ (fun i => q37 (q47.run (q52.run i)) → Prop)
        (@Transfer.Prog.models_empty q52.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q55 (@Transfer.tr_std _ Type Prop))) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
        (IPred I) _ (fun i => q39 (q47.run (q52.run i)) → Prop) q61 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _
        (@Transfer.Prog.models_empty q52.stage) (Rep.reidx (Rep.reidx q40 q47) q52)) (@Transfer.tr_std _ Type Prop))) :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q62 :);
        have q64 := (@Transfer.Prog.fits q52.stage ((ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Rotor ρ.1.1.2 ρ.1.2 ρ.2) × Bool) × ρ.1.1.1.2) (fun ρ => (ρ.1.1.1.1.1.2 → Prop) → ρ.1.1.1.1.2 → Prop) (fun ρ p j =>
        ∀ (a : ρ.1.1.1.1.1.2), p a → (∀ (k : ρ.1.1.1.1.2), ρ.1.1.2.src a k = k) → ρ.1.1.2.mute ρ.1.2 a ρ.2 → ρ.1.1.2.mute ρ.1.2 a j) (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Rotor ρ.1.1.2 ρ.1.2 ρ.2) × Bool) (fun ρ => ρ.1.1.1.2) I (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Rotor ρ.1.1.2 ρ.1.2 ρ.2) (fun ρ => Bool)
        (fixed Bool) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => Rotor ρ.1.1.2 ρ.1.2 ρ.2) q16 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty Ω) I) D) w) b) i) (Arr (IPred Ω) (IPred I)) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q37 (q47.run (q52.run i))⟩, q39 (q47.run
        (q52.run i))⟩, q41 (q47.run (q52.run i))⟩, q48 (q52.run i)⟩, q50 (q52.run i)⟩, q53 i⟩) q60 q63 :); (Transfer.doneBase q52.stage _ q64 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q40 q47) q65 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47.stage Type Bool) q67 :) :); (Transfer.discharge _ _ q16 _ _ q46 q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 Type ℕ) q70 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 (Type 1) Type) q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 (Type 1) Type) q74 :)
      let q83 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (IPred Ω)) (IPred I)
      have q112 := fun (q1 : ShelfModel.Stage) => have q110 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q108 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 Ω q5) => have q9 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ Ω _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 q9 q3 :); have q106 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 D q7) =>
        have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _ q7 q10 q8 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Rotor ρ.1.1.2 ρ.1.2 ρ.2) _ _ q11 :); have q105 := (fun (q13 : Reidx q1)
        (q14 : (i : ShelfModel.Sample) → Rotor (q5 (q13.run i)) (q2 (q13.run i)) (q7 (q13.run i))) (q15 : Rep q13.stage w q14) => have q103 := (fun (q17 : ShelfModel.Sample → Bool) (q18 : Rep q13.stage b q17) => have q101 := (fun
        (q19 : Reidx q13.stage) (q20 : (i : ShelfModel.Sample) → q2 (q13.run (q19.run i))) (q21 : Rep q19.stage i q20) => have q99 := (fun (q22 : Reidx q19.stage) (q23 : (i : ShelfModel.Sample) → q2 (q13.run (q19.run (q22.run i))))
        (q24 : Rep q22.stage j q23) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Ω _ (fun i => q5 (q13.run (q19.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q6 q13) q19) q22) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q28 (@Transfer.tr_std q22.stage Type Prop) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (IPred Ω) _ (fun i => q5 (q13.run (q19.run (q22.run i))) → Prop) (@Transfer.Prog.models_empty q22.stage) q30 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q13.run (q19.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q19) q22) :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q32 (@Transfer.tr_std q22.stage Type Prop) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (IPred I) _ (fun i => q2 (q13.run (q19.run (q22.run i))) → Prop) q31 q34 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q13.run
        (q19.run (q22.run i)))) q28 (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q19) q22) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _ (fun i => q7 (q13.run (q19.run (q22.run i)))) q77 (Rep.reidx (Rep.reidx
        (Rep.reidx q8 q13) q19) q22) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Rotor ρ.1.1.2 ρ.1.2 ρ.2) q16 _ w _ (fun i => q14 (q19.run (q22.run i))) q78 (@Rep.reidx _ q16 _ w _ (@Rep.reidx _ q16 _ w q14 q15 q19) q22) :);
        have q80 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ b _ (fun i => q17 (q19.run (q22.run i))) q79 (Rep.reidx (Rep.reidx q18 q19) q22) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) I _ i _
        (fun i => q20 (q22.run i)) q80 (Rep.reidx q21 q22) :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q76) _ q81 :); have q84 := (@Transfer.Prog.models_push q22.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 → ρ.2) (Arr (IPred Ω) (IPred I)) q83 q25 (fun i => ⟨⟨PUnit.unit, q5 (q13.run (q19.run (q22.run i))) → Prop⟩, q2 (q13.run (q19.run (q22.run i))) → Prop⟩) (fun i p j => ∀ (a : q5 (q13.run (q19.run
        (q22.run i)))), p a → (∀ (k : q2 (q13.run (q19.run (q22.run i)))), (q14 (q19.run (q22.run i))).src a k = k) → (q14 (q19.run (q22.run i))).mute (q17 (q19.run (q22.run i))) a (q20 (q22.run i)) → (q14 (q19.run (q22.run i))).mute (q17
        (q19.run (q22.run i))) a j) q35 q82 :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@IPred.fullP._proof_1 Ω) _ q28 :); have q86 := (@Transfer.Prog.models_push q22.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2))
        (fun ρ => ρ.1.1.2) (IPred Ω) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (IPred Ω) (IPred I)) q83 q25) IPred.fullP (fun i => ⟨⟨⟨PUnit.unit, q5 (q13.run (q19.run (q22.run i))) → Prop⟩, q2
        (q13.run (q19.run (q22.run i))) → Prop⟩, fun p j => ∀ (a : q5 (q13.run (q19.run (q22.run i)))), p a → (∀ (k : q2 (q13.run (q19.run (q22.run i)))), (q14 (q19.run (q22.run i))).src a k = k) → (q14 (q19.run (q22.run i))).mute (q17
        (q19.run (q22.run i))) a (q20 (q22.run i)) → (q14 (q19.run (q22.run i))).mute (q17 (q19.run (q22.run i))) a j⟩) (fun i x => True) q84 q85 :); have q87 := (@Transfer.Prog.models_push q22.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) (fixed Prop)) q26 (fun i => ⟨⟨PUnit.unit, q2
        (q13.run (q19.run (q22.run i)))⟩, Prop⟩) (fun i j => ∀ (a : q5 (q13.run (q19.run (q22.run i)))), True → (∀ (k : q2 (q13.run (q19.run (q22.run i)))), (q14 (q19.run (q22.run i))).src a k = k) → (q14 (q19.run (q22.run i))).mute (q17
        (q19.run (q22.run i))) a (q20 (q22.run i)) → (q14 (q19.run (q22.run i))).mute (q17 (q19.run (q22.run i))) a j) q33 (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q86) :); have q88 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ j _ q23 q87 q24 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed Prop) q26 j) _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval q26 j) _ (fun i =>
        ∀ (a : q5 (q13.run (q19.run (q22.run i)))), True → (∀ (k : q2 (q13.run (q19.run (q22.run i)))), (q14 (q19.run (q22.run i))).src a k = k) → (q14 (q19.run (q22.run i))).mute (q17 (q19.run (q22.run i))) a (q20 (q22.run i)) → (q14
        (q19.run (q22.run i))).mute (q17 (q19.run (q22.run i))) a (q23 i)) (@Transfer.Prog.models_empty q22.stage) q89 :); have q91 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q90 :); have q92 := (Transfer.tr_eq _ _ _ _ _ _ q24
        (Rep.reidx q21 q22) :); have q93 := (Transfer.tr_iff (keeps w b i IPred.fullP j) _ _ _ q91 q92 :); have q97 := (fun (q94 : ShelfModel.Sample) => let q95 := (q13.run (q19.run (q22.run q94)) :); (@q0 (q2 q95) (q5 q95) (q7 q95) (q14
        (q19.run (q22.run q94))) (q17 (q19.run (q22.run q94))) (q20 (q22.run q94)) (q23 q94) :) :); (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q93 q97) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
        (Rep.reidx q3 q13) q19) q99 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q13) q101 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage Type Bool) q103 :) :); (Transfer.discharge _ _ q16 _ _ q12 q105 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q106 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q108 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q110 :)
      exact Transfer.doneClose _ _ q112); clear Ω I D w b full_keeps i j; intro I Ω D w b i j)
  constructor
  · intro h
    by_contra z
    obtain ⟨a,e,m,k⟩ := w.separate b _ _ (Ne.symm z)
    exact k (h a trivial e m)
  · rintro rfl _ _ _ l; exact l

set_option maxHeartbeats 4000000 in
/-- Stable under individual slot projectors.
  Successive masking down to slot: leakage relative to original cut cannot increase
  (each mask preserves the cut); telescope. -/
theorem stays_cell [G.Small Ω] (h : OddStock V) (q : ∀ a, Stays W (w.row V b a)) (i : I) :
    (Hom.single (fun _ => V) i).image ((Hom.eval _ i).image W) ≤ W := by
  have step (p : IPred Ω) (a : Ω) :
      ((mask V (w.keeps b i (IPred.plus a p))).image W).leak W ≤
      ((mask V (w.keeps b i p)).image W).leak W := by
    by_cases ok : (∀ k, w.src a k = k) ∧ w.mute b a i
    · have eq (j) : w.keeps b i (IPred.plus a p) j ↔ w.keeps b i p j ∧ w.mute b a j := by
        (suffices qqq0 : ∀ {I Ω : Type} {D : ℕ} (w : Rotor Ω I D) (a : Ω) (b : Bool) (i : I), (∀ (k : I), w.src a k = k) ∧ w.mute b a i → ∀ (p : Ω → Prop) (j : I), (fun p j =>
           ∀ (a : Ω), p a → (∀ (k : I), w.src a k = k) → w.mute b a i → w.mute b a j) (fun j => j = a ∨ p j) j ↔ (fun p j => ∀ (a : Ω), p a → (∀ (k : I), w.src a k = k) → w.mute b a i → w.mute b a j) p j ∧ w.mute b a j from (by
            set_option backward.isDefEq.respectTransparency false in
            let qq4 := GermKit.U.standard Type
            let qq16 := wheelSpace Ω I D
            let qq52 := fixed Prop
            let qq62 := keepsPred w b i
            let qq63 := ieval qq62 (IPred.plus a p)
            have qq66 := @ieval._proof_1 (IPred Ω) (IPred I) qq62 (IPred.plus a p)
            have qq112 := fun (qq72 : ShelfModel.Stage) => have qq110 := (fun (qq73 : ShelfModel.Sample → Type) (qq74 : Rep qq72 Ω qq73) => have qq79 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Ω _ qq73
              (@Transfer.Prog.models_empty qq72) qq74 :); have qq108 := (fun (qq75 : ShelfModel.Sample → Type) (qq76 : Rep qq72 I qq75) => have qq80 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ qq75 qq79 qq76 :);
              have qq106 := (fun (qq77 : ShelfModel.Sample → ℕ) (qq78 : Rep qq72 D qq77) => have qq81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _ qq77 qq80 qq78 :); have qq82 := (Transfer.Prog.rep_readType _ (fun ρ =>
              Rotor ρ.1.1.2 ρ.1.2 ρ.2) _ _ qq81 :); have qq105 := (fun (qq83 : Reidx qq72) (qq84 : (i : ShelfModel.Sample) → Rotor (qq73 (qq83.run i)) (qq75 (qq83.run i)) (qq77 (qq83.run i))) (qq85 : Rep qq83.stage w qq84) =>
              have qq103 := (fun (qq86 : ShelfModel.Sample → Bool) (qq87 : Rep qq83.stage b qq86) => have qq101 := (fun (qq88 : Reidx qq83.stage) (qq89 : (i : ShelfModel.Sample) → qq75 (qq83.run (qq88.run i)))
              (qq90 : Rep qq88.stage i qq89) => have qq91 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Ω _ (fun i => qq73 (qq83.run (qq88.run i))) (@Transfer.Prog.models_empty qq88.stage) (Rep.reidx (Rep.reidx qq74 qq83) qq88) :);
              have qq92 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq75 (qq83.run (qq88.run i))) qq91 (Rep.reidx (Rep.reidx qq76 qq83) qq88) :); have qq93 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _
              (fun i => qq77 (qq83.run (qq88.run i))) qq92 (Rep.reidx (Rep.reidx qq78 qq83) qq88) :); have qq94 := (Transfer.Prog.models_push _ (fun ρ => Rotor ρ.1.1.2 ρ.1.2 ρ.2) qq16 _ w _ (fun i => qq84 (qq88.run i)) qq93
              (@Rep.reidx _ qq16 _ w qq84 qq85 qq88) :); have qq95 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ b _ (fun i => qq86 (qq88.run i)) qq94 (Rep.reidx qq87 qq88) :); have qq96 := (Transfer.Prog.models_push _
              (fun ρ => ρ.1.1.1.2) I _ i _ qq89 qq95 qq90 :); have qq97 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (IPred Ω) _ (fun i => qq73 (qq83.run (qq88.run i)) → Prop) (@Transfer.Prog.models_empty qq88.stage)
              (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ qq4 _ qq52 _ _ qq91 (@Transfer.tr_std _ Type Prop))) :); have qq98 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (IPred I) _ (fun i => qq75
              (qq83.run (qq88.run i)) → Prop) qq97 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ qq4 _ qq52 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ I _ _ (@Transfer.Prog.models_empty qq88.stage)
              (Rep.reidx (Rep.reidx qq76 qq83) qq88)) (@Transfer.tr_std _ Type Prop))) :); have qq99 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq98 :); have qq100 := (@Transfer.Prog.fits qq88.stage
              ((ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Rotor ρ.1.1.2 ρ.1.2 ρ.2) × Bool) × ρ.1.1.1.2) (fun ρ => (ρ.1.1.1.1.1.2 → Prop) → ρ.1.1.1.1.2 → Prop) (fun ρ p j =>
              ∀ (a : ρ.1.1.1.1.1.2), p a → (∀ (k : ρ.1.1.1.1.2), ρ.1.1.2.src a k = k) → ρ.1.1.2.mute ρ.1.2 a ρ.2 → ρ.1.1.2.mute ρ.1.2 a j) (Transfer.Prog.push
              ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Rotor ρ.1.1.2 ρ.1.2 ρ.2) × Bool) (fun ρ => ρ.1.1.1.2) I (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Rotor ρ.1.1.2 ρ.1.2 ρ.2) (fun ρ =>
              Bool) (fixed Bool) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => Rotor ρ.1.1.2 ρ.1.2 ρ.2) qq16 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ)
              (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty Ω) I) D) w) b) i) (Arr (IPred Ω) (IPred I)) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, qq73 (qq83.run
              (qq88.run i))⟩, qq75 (qq83.run (qq88.run i))⟩, qq77 (qq83.run (qq88.run i))⟩, qq84 (qq88.run i)⟩, qq86 (qq88.run i)⟩, qq89 i⟩) qq96 qq99 :); (Transfer.doneBase qq88.stage _ qq100 :) :); (Transfer.discharge _ _ _ _ _
              (Rep.reidx qq76 qq83) qq101 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq83.stage Type Bool) qq103 :) :); (Transfer.discharge _ _ qq16 _ _ qq82 qq105 :) :); (Transfer.dischargeFixed _ _ _ _ _
              (@Transfer.tr_std qq72 Type ℕ) qq106 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq72 (Type 1) Type) qq108 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq72 (Type 1) Type) qq110 :)
            let qq131 := ieval qq62 p
            have qq165 := fun (qq1 : ShelfModel.Stage) => have qq163 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 I qq2) => have qq161 := (fun (qq5 : ShelfModel.Sample → Type) (qq6 : Rep qq1 Ω qq5) =>
              have qq9 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Ω _ qq5 (@Transfer.Prog.models_empty qq1) qq6 :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ qq2 qq9 qq3 :); have qq159 := (fun
              (qq7 : ShelfModel.Sample → ℕ) (qq8 : Rep qq1 D qq7) => have qq11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _ qq7 qq10 qq8 :); have qq12 := (Transfer.Prog.rep_readType _ (fun ρ =>
              Rotor ρ.1.1.2 ρ.1.2 ρ.2) _ _ qq11 :); have qq158 := (fun (qq13 : Reidx qq1) (qq14 : (i : ShelfModel.Sample) → Rotor (qq5 (qq13.run i)) (qq2 (qq13.run i)) (qq7 (qq13.run i))) (qq15 : Rep qq13.stage w qq14) => have qq156 := (fun
              (qq17 : Reidx qq13.stage) (qq18 : (i : ShelfModel.Sample) → qq5 (qq13.run (qq17.run i))) (qq19 : Rep qq17.stage a qq18) => have qq154 := (fun (qq20 : ShelfModel.Sample → Bool) (qq21 : Rep qq17.stage b qq20) =>
              have qq152 := (fun (qq22 : Reidx qq17.stage) (qq23 : (i : ShelfModel.Sample) → qq2 (qq13.run (qq17.run (qq22.run i)))) (qq24 : Rep qq22.stage i qq23) => have qq25 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq13) qq17) qq22 :);
              have qq30 := (Rep.reidx (Rep.reidx (Rep.reidx qq6 qq13) qq17) qq22 :); have qq33 := (Rep.reidx (Rep.reidx (Rep.reidx qq8 qq13) qq17) qq22 :); have qq40 := (fun (qq26 : NSA.Obj.El I) (qq27 : Reidx qq22.stage)
              (qq28 : (i : ShelfModel.Sample) → qq2 (qq13.run (qq17.run (qq22.run (qq27.run i))))) (qq29 : Rep qq27.stage qq26 qq28) => have qq31 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Ω _ (fun i => qq5 (qq13.run (qq17.run
              (qq22.run (qq27.run i))))) (@Transfer.Prog.models_empty qq27.stage) (Rep.reidx qq30 qq27) :); have qq32 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq2 (qq13.run (qq17.run (qq22.run
              (qq27.run i))))) qq31 (Rep.reidx qq25 qq27) :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _ (fun i => qq7 (qq13.run (qq17.run (qq22.run (qq27.run i))))) qq32 (Rep.reidx qq33 qq27) :);
              have qq35 := (Transfer.Prog.models_push _ (fun ρ => Rotor ρ.1.1.2 ρ.1.2 ρ.2) qq16 _ w _ (fun i => qq14 (qq17.run (qq22.run (qq27.run i)))) qq34 (@Rep.reidx _ qq16 _ w _ (@Rep.reidx _ qq16 _ w _
              (@Rep.reidx _ qq16 _ w qq14 qq15 qq17) qq22) qq27) :); have qq36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) Ω _ a _ (fun i => qq18 (qq22.run (qq27.run i))) qq35 (Rep.reidx (Rep.reidx qq19 qq22) qq27) :);
              have qq37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) I _ qq26 _ qq28 qq36 qq29 :); have qq38 := (Transfer.Prog.rep_read _ _ _ _ _ (@src._proof_1 Ω I D w a qq26) _ qq37 :); (Transfer.tr_eq _ _
              (src w a qq26) _ _ _ qq38 qq29 :) :); have qq41 := (@Transfer.tr_all qq22.stage I (fun i => qq2 (qq13.run (qq17.run (qq22.run i)))) (fun k => src w a k = k) (fun i k => (qq14 (qq17.run (qq22.run i))).src (qq18
              (qq22.run i)) k = k) qq25 qq40 :); have qq42 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Ω _ (fun i => qq5 (qq13.run (qq17.run (qq22.run i)))) (@Transfer.Prog.models_empty qq22.stage) qq30 :);
              have qq43 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq2 (qq13.run (qq17.run (qq22.run i)))) qq42 qq25 :); have qq44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _ (fun i => qq7 (qq13.run
              (qq17.run (qq22.run i)))) qq43 qq33 :); have qq45 := (Transfer.Prog.models_push _ (fun ρ => Rotor ρ.1.1.2 ρ.1.2 ρ.2) qq16 _ w _ (fun i => qq14 (qq17.run (qq22.run i))) qq44 (@Rep.reidx _ qq16 _ w _
              (@Rep.reidx _ qq16 _ w qq14 qq15 qq17) qq22) :); have qq46 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ b _ (fun i => qq20 (qq22.run i)) qq45 (Rep.reidx qq21 qq22) :);
              have qq47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2) Ω _ a _ (fun i => qq18 (qq22.run i)) qq46 (Rep.reidx qq19 qq22) :); have qq48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2) I _ i _ qq23 qq47 qq24 :);
              have qq49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.1.1.2.mute ρ.1.1.2 ρ.1.2 ρ.2) _ _ qq48 :); have qq150 := (fun (qq50 : Reidx qq22.stage) (qq51 : ∀ (i : ShelfModel.Sample), (∀ (k : qq2 (qq13.run (qq17.run (qq22.run
              (qq50.run i))))), (qq14 (qq17.run (qq22.run (qq50.run i)))).src (qq18 (qq22.run (qq50.run i))) k = k) ∧ (qq14 (qq17.run (qq22.run (qq50.run i)))).mute (qq20 (qq22.run (qq50.run i))) (qq18 (qq22.run (qq50.run i))) (qq23
              (qq50.run i))) => have qq53 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Ω _ (fun i => qq5 (qq13.run (qq17.run (qq22.run (qq50.run i))))) (@Transfer.Prog.models_empty qq50.stage) (Rep.reidx qq30 qq50) :);
              have qq54 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq52 _ (fun i => Prop) qq53 (@Transfer.tr_std qq50.stage Type Prop) :); have qq55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq54 :);
              have qq149 := (fun (qq56 : Reidx qq50.stage) (qq57 : (i : ShelfModel.Sample) → qq5 (qq13.run (qq17.run (qq22.run (qq50.run (qq56.run i))))) → Prop) (qq58 : Rep qq56.stage p qq57) => have qq115 := (Rep.reidx
              (@Rep.reidx _ qq16 _ w _ (@Rep.reidx _ qq16 _ w _ (@Rep.reidx _ qq16 _ w qq14 qq15 qq17) qq22) qq50) qq56 :); have qq117 := (Rep.reidx (Rep.reidx (Rep.reidx qq21 qq22) qq50) qq56 :); have qq147 := (fun
              (qq59 : Reidx qq56.stage) (qq60 : (i : ShelfModel.Sample) → qq2 (qq13.run (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i))))))) (qq61 : Rep qq59.stage j qq60) => have qq64 := (Transfer.Prog.models_push _ (fun ρ =>
              Type) qq4 _ I _ (fun i => qq2 (qq13.run (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i))))))) (@Transfer.Prog.models_empty qq59.stage) (@Rep.reidx _ qq4 _ I _ (@Rep.reidx _ qq4 _ I _
              (@Rep.reidx _ qq4 _ I _ qq25 qq50) qq56) qq59) :); have qq65 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq52 _ (fun i => Prop) qq64 (@Transfer.tr_std qq59.stage Type Prop) :);
              have qq67 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Ω _ (fun i => qq5 (qq13.run (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i))))))) (@Transfer.Prog.models_empty qq59.stage) (@Rep.reidx _ qq4 _ Ω _
              (@Rep.reidx _ qq4 _ Ω _ (Rep.reidx qq30 qq50) qq56) qq59) :); have qq68 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq52 _ (fun i => Prop) qq67 (@Transfer.tr_std qq59.stage Type Prop) :);
              have qq69 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq68 :); have qq70 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (IPred Ω) _ (fun i => qq5 (qq13.run (qq17.run (qq22.run (qq50.run (qq56.run
              (qq59.run i)))))) → Prop) (@Transfer.Prog.models_empty qq59.stage) qq69 :); have qq71 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (IPred I) _ (fun i => qq2 (qq13.run (qq17.run (qq22.run (qq50.run (qq56.run
              (qq59.run i)))))) → Prop) qq70 (@Transfer.Prog.rep_readType _ _ _ _ _ qq65) :); have qq113 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq2 (qq13.run (qq17.run (qq22.run (qq50.run (qq56.run
              (qq59.run i))))))) qq67 (@Rep.reidx _ qq4 _ I _ (@Rep.reidx _ qq4 _ I _ (@Rep.reidx _ qq4 _ I _ qq25 qq50) qq56) qq59) :); have qq114 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _ (fun i => qq7 (qq13.run
              (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i))))))) qq113 (@Rep.reidx _ _ _ D _ (@Rep.reidx _ _ _ D _ (@Rep.reidx _ _ _ D _ qq33 qq50) qq56) qq59) :); have qq116 := (Transfer.Prog.models_push _ (fun ρ =>
              Rotor ρ.1.1.2 ρ.1.2 ρ.2) qq16 _ w _ (fun i => qq14 (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i)))))) qq114 (Rep.reidx qq115 qq59) :); have qq118 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ b _
              (fun i => qq20 (qq22.run (qq50.run (qq56.run (qq59.run i))))) qq116 (Rep.reidx qq117 qq59) :); have qq119 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) I _ i _ (fun i => qq23 (qq50.run (qq56.run (qq59.run i)))) qq118
              (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i qq23 qq24 qq50) qq56) qq59) :); have qq120 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq112) _ qq119 :);
              have qq121 := (@Transfer.Prog.models_push qq59.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (IPred Ω) (IPred I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq4
              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty (IPred Ω)) (IPred I)) qq62 (fun i => ⟨⟨PUnit.unit, qq5 (qq13.run (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i)))))) → Prop⟩, qq2 (qq13.run (qq17.run
              (qq22.run (qq50.run (qq56.run (qq59.run i)))))) → Prop⟩) (fun i p j => ∀ (a : qq5 (qq13.run (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i))))))), p a → (∀ (k : qq2 (qq13.run (qq17.run (qq22.run (qq50.run (qq56.run
              (qq59.run i))))))), (qq14 (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i)))))).src a k = k) → (qq14 (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i)))))).mute (qq20 (qq22.run (qq50.run (qq56.run (qq59.run i))))) a
              (qq23 (qq50.run (qq56.run (qq59.run i)))) → (qq14 (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i)))))).mute (qq20 (qq22.run (qq50.run (qq56.run (qq59.run i))))) a j) qq71 qq120 :);
              have qq122 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) Ω _ a _ (fun i => qq18 (qq22.run (qq50.run (qq56.run (qq59.run i))))) qq67 (@Rep.reidx _ Ω _ a _ (@Rep.reidx _ Ω _ a _ (@Rep.reidx _ Ω _ a _
              (Rep.reidx qq19 qq22) qq50) qq56) qq59) :); have qq123 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred Ω) _ p _ (fun i => qq57 (qq59.run i)) qq122 (@Rep.reidx _ _ _ p qq57 qq58 qq59) :);
              have qq124 := (Transfer.Prog.rep_read _ _ _ _ _ (@IPred.plus._proof_1 Ω a p) _ qq123 :); have qq125 := (@Transfer.Prog.models_push qq59.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2)
              (IPred Ω) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (IPred Ω) (IPred I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
              Type) qq4 Transfer.Prog.empty (IPred Ω)) (IPred I)) qq62) (IPred.plus a p) (fun i => ⟨⟨⟨PUnit.unit, qq5 (qq13.run (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i)))))) → Prop⟩, qq2 (qq13.run (qq17.run (qq22.run (qq50.run
              (qq56.run (qq59.run i)))))) → Prop⟩, fun p j => ∀ (a : qq5 (qq13.run (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i))))))), p a → (∀ (k : qq2 (qq13.run (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i))))))), (qq14
              (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i)))))).src a k = k) → (qq14 (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i)))))).mute (qq20 (qq22.run (qq50.run (qq56.run (qq59.run i))))) a (qq23 (qq50.run (qq56.run
              (qq59.run i)))) → (qq14 (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i)))))).mute (qq20 (qq22.run (qq50.run (qq56.run (qq59.run i))))) a j⟩) (fun i j => j = qq18 (qq22.run (qq50.run (qq56.run (qq59.run i)))) ∨ qq57
              (qq59.run i) j) qq121 qq124 :); have qq126 := (@Transfer.Prog.models_push qq59.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I qq52) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq4
              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty I) qq52) qq63 (fun i => ⟨⟨PUnit.unit, qq2 (qq13.run (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i))))))⟩, Prop⟩) (fun i j => ∀ (a : qq5 (qq13.run
              (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i))))))), a = qq18 (qq22.run (qq50.run (qq56.run (qq59.run i)))) ∨ qq57 (qq59.run i) a → (∀ (k : qq2 (qq13.run (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i))))))), (qq14
              (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i)))))).src a k = k) → (qq14 (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i)))))).mute (qq20 (qq22.run (qq50.run (qq56.run (qq59.run i))))) a (qq23 (qq50.run (qq56.run
              (qq59.run i)))) → (qq14 (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i)))))).mute (qq20 (qq22.run (qq50.run (qq56.run (qq59.run i))))) a j) qq65 (Transfer.Prog.rep_read _ _ _ _ _ qq66 _ qq125) :);
              have qq127 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ j _ qq60 qq126 qq61 :); have qq128 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq52 qq63 j) _ qq127 :); have qq129 := (Transfer.Prog.models_push _
              (fun ρ => Prop) qq52 _ (ieval qq63 j) _ (fun i => ∀ (a : qq5 (qq13.run (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i))))))), a = qq18 (qq22.run (qq50.run (qq56.run (qq59.run i)))) ∨ qq57 (qq59.run i) a → (∀ (k : qq2
              (qq13.run (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i))))))), (qq14 (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i)))))).src a k = k) → (qq14 (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i)))))).mute (qq20
              (qq22.run (qq50.run (qq56.run (qq59.run i))))) a (qq23 (qq50.run (qq56.run (qq59.run i)))) → (qq14 (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i)))))).mute (qq20 (qq22.run (qq50.run (qq56.run (qq59.run i))))) a (qq60 i))
              (@Transfer.Prog.models_empty qq59.stage) qq128 :); have qq130 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq129 :); have qq132 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (IPred Ω) (IPred I) qq62 p) _
              (@Transfer.Prog.models_push _ _ _ _ _ p _ _ qq121 (@Rep.reidx _ _ _ p qq57 qq58 qq59)) :); have qq133 := (@Transfer.Prog.models_push qq59.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I qq52)
              (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty I) qq52) qq131 (fun i => ⟨⟨PUnit.unit, qq2 (qq13.run (qq17.run (qq22.run (qq50.run
              (qq56.run (qq59.run i))))))⟩, Prop⟩) (fun i j => ∀ (a : qq5 (qq13.run (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i))))))), qq57 (qq59.run i) a → (∀ (k : qq2 (qq13.run (qq17.run (qq22.run (qq50.run (qq56.run
              (qq59.run i))))))), (qq14 (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i)))))).src a k = k) → (qq14 (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i)))))).mute (qq20 (qq22.run (qq50.run (qq56.run (qq59.run i))))) a
              (qq23 (qq50.run (qq56.run (qq59.run i)))) → (qq14 (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i)))))).mute (qq20 (qq22.run (qq50.run (qq56.run (qq59.run i))))) a j) qq65 qq132 :);
              have qq134 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ j _ qq60 qq133 qq61 :); have qq135 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq52 qq131 j) _ qq134 :); have qq136 := (Transfer.Prog.models_push _
              (fun ρ => Prop) qq52 _ (ieval qq131 j) _ (fun i => ∀ (a : qq5 (qq13.run (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i))))))), qq57 (qq59.run i) a → (∀ (k : qq2 (qq13.run (qq17.run (qq22.run (qq50.run (qq56.run
              (qq59.run i))))))), (qq14 (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i)))))).src a k = k) → (qq14 (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i)))))).mute (qq20 (qq22.run (qq50.run (qq56.run (qq59.run i))))) a
              (qq23 (qq50.run (qq56.run (qq59.run i)))) → (qq14 (qq17.run (qq22.run (qq50.run (qq56.run (qq59.run i)))))).mute (qq20 (qq22.run (qq50.run (qq56.run (qq59.run i))))) a (qq60 i))
              (@Transfer.Prog.models_empty qq59.stage) qq135 :); have qq137 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq136 :); have qq138 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2) Ω _ a _ (fun i => qq18 (qq22.run
              (qq50.run (qq56.run (qq59.run i))))) qq118 (@Rep.reidx _ Ω _ a _ (@Rep.reidx _ Ω _ a _ (@Rep.reidx _ Ω _ a _ (Rep.reidx qq19 qq22) qq50) qq56) qq59) :); have qq139 := (Transfer.Prog.models_push _ (fun ρ =>
              ρ.1.1.1.1.2) I _ j _ qq60 qq138 qq61 :); have qq140 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.1.1.2.mute ρ.1.1.2 ρ.1.2 ρ.2) _ _ qq139 :); have qq141 := (Transfer.tr_and (keeps w b i p j) (mute w b a j) _ _ qq137 qq140 :);
              have qq142 := (Transfer.tr_iff (keeps w b i (IPred.plus a p) j) _ _ _ qq130 qq141 :); have qq145 := (fun (qq143 : ShelfModel.Sample) => qqq0 _ _ _ _ (qq51 (qq56.run (qq59.run qq143))) (qq57 (qq59.run qq143)) (qq60 qq143) :);
              (Transfer.doneBase qq59.stage _ (Transfer.finish _ _ qq142 qq145) :) :); (Transfer.discharge _ _ _ _ _ (@Rep.reidx _ qq4 _ I _ (@Rep.reidx _ qq4 _ I _ qq25 qq50) qq56) qq147 :) :); (Transfer.discharge _ _
              (IPred Ω) _ _ qq55 qq149 :) :); (Transfer.dischargeProof _ _ _ ok _ (Transfer.tr_and _ (mute w b a i) _ _ qq41 qq49) qq150 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx qq3 qq13) qq17) qq152 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq17.stage Type Bool) qq154 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx qq6 qq13) qq156 :) :); (Transfer.discharge _ _ qq16 _ _ qq12 qq158 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq159 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq161 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq163 :)
            exact Transfer.doneClose _ _ qq165); rename_i qqc1 qqc0; clear Ω I D qqc1 w b W stays_cell qqc0 q i p a ok j; intro I Ω D w a b i ok p j)
        grind
      have g := w.stays_mask b h (q a) ok.1
      have e : mask V (w.keeps b i (IPred.plus a p)) =
          (mask V (w.keeps b i p)).comp (mask V (w.mute b a)) := by
        ext x j
        rw [Hom.comp_apply,eval_mask (lp := by exact fun I_1 => (Plot.app (legal_keeps w b i I_1) (legal_auto (IPred.plus a p) I_1) :)),eval_mask (lp := by exact fun I_1 => (Plot.app (legal_keeps w b i I_1) (legal_auto p I_1) :)),eval_mask
          (lp := by exact fun I_1 => plot_fun fun J r x a_1 => Transfer.Prog.plot_readProp ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Rotor ρ.1.1.2 ρ.1.2 ρ.2) × Bool) × ρ.1.1.1.1.2) × ρ.1.1.1.1.2) (fun ρ =>
                      ρ.1.1.1.2.mute ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Rotor ρ.1.1.2 ρ.1.2 ρ.2) × Bool) × ρ.1.1.1.1.2) (fun ρ => ρ.1.1.1.1.2) (legal_auto
          (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Rotor ρ.1.1.2 ρ.1.2 ρ.2) × Bool) (fun ρ => ρ.1.1.1.1.2) Ω (Transfer.Prog.push
          ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Rotor ρ.1.1.2 ρ.1.2 ρ.2) (fun ρ => Bool) (fixed Bool) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => Rotor ρ.1.1.2 ρ.1.2 ρ.2) (wheelSpace Ω I D)
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty Ω) I) D) w) b) a) J) a_1))]
        simp [eq,ite_and]
      rw [e,Hom.image_comp]
      exact Sub.leak_mono_left ((mask V _).image_mono g) _
    · have e : w.keeps b i (IPred.plus a p) = w.keeps b i p := by
        ext j
        (suffices qqq0 : ∀ {I Ω : Type} {D : ℕ} (w : Rotor Ω I D) (a : Ω) (b : Bool) (i : I), ¬((∀ (k : I), w.src a k = k) ∧ w.mute b a i) → ∀ (p : Ω → Prop) (j : I), (fun p j =>
           ∀ (a : Ω), p a → (∀ (k : I), w.src a k = k) → w.mute b a i → w.mute b a j) (fun j => j = a ∨ p j) j ↔ (fun p j => ∀ (a : Ω), p a → (∀ (k : I), w.src a k = k) → w.mute b a i → w.mute b a j) p j from (by
            set_option backward.isDefEq.respectTransparency false in
            let qq4 := GermKit.U.standard Type
            let qq16 := wheelSpace Ω I D
            let qq53 := fixed Prop
            let qq63 := keepsPred w b i
            let qq64 := ieval qq63 (IPred.plus a p)
            have qq67 := @ieval._proof_1 (IPred Ω) (IPred I) qq63 (IPred.plus a p)
            have qq113 := fun (qq73 : ShelfModel.Stage) => have qq111 := (fun (qq74 : ShelfModel.Sample → Type) (qq75 : Rep qq73 Ω qq74) => have qq80 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Ω _ qq74
              (@Transfer.Prog.models_empty qq73) qq75 :); have qq109 := (fun (qq76 : ShelfModel.Sample → Type) (qq77 : Rep qq73 I qq76) => have qq81 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ qq76 qq80 qq77 :);
              have qq107 := (fun (qq78 : ShelfModel.Sample → ℕ) (qq79 : Rep qq73 D qq78) => have qq82 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _ qq78 qq81 qq79 :); have qq83 := (Transfer.Prog.rep_readType _ (fun ρ =>
              Rotor ρ.1.1.2 ρ.1.2 ρ.2) _ _ qq82 :); have qq106 := (fun (qq84 : Reidx qq73) (qq85 : (i : ShelfModel.Sample) → Rotor (qq74 (qq84.run i)) (qq76 (qq84.run i)) (qq78 (qq84.run i))) (qq86 : Rep qq84.stage w qq85) =>
              have qq104 := (fun (qq87 : ShelfModel.Sample → Bool) (qq88 : Rep qq84.stage b qq87) => have qq102 := (fun (qq89 : Reidx qq84.stage) (qq90 : (i : ShelfModel.Sample) → qq76 (qq84.run (qq89.run i)))
              (qq91 : Rep qq89.stage i qq90) => have qq92 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Ω _ (fun i => qq74 (qq84.run (qq89.run i))) (@Transfer.Prog.models_empty qq89.stage) (Rep.reidx (Rep.reidx qq75 qq84) qq89) :);
              have qq93 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq76 (qq84.run (qq89.run i))) qq92 (Rep.reidx (Rep.reidx qq77 qq84) qq89) :); have qq94 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _
              (fun i => qq78 (qq84.run (qq89.run i))) qq93 (Rep.reidx (Rep.reidx qq79 qq84) qq89) :); have qq95 := (Transfer.Prog.models_push _ (fun ρ => Rotor ρ.1.1.2 ρ.1.2 ρ.2) qq16 _ w _ (fun i => qq85 (qq89.run i)) qq94
              (@Rep.reidx _ qq16 _ w qq85 qq86 qq89) :); have qq96 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ b _ (fun i => qq87 (qq89.run i)) qq95 (Rep.reidx qq88 qq89) :); have qq97 := (Transfer.Prog.models_push _
              (fun ρ => ρ.1.1.1.2) I _ i _ qq90 qq96 qq91 :); have qq98 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (IPred Ω) _ (fun i => qq74 (qq84.run (qq89.run i)) → Prop) (@Transfer.Prog.models_empty qq89.stage)
              (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ qq4 _ qq53 _ _ qq92 (@Transfer.tr_std _ Type Prop))) :); have qq99 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (IPred I) _ (fun i => qq76
              (qq84.run (qq89.run i)) → Prop) qq98 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ qq4 _ qq53 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ I _ _ (@Transfer.Prog.models_empty qq89.stage)
              (Rep.reidx (Rep.reidx qq77 qq84) qq89)) (@Transfer.tr_std _ Type Prop))) :); have qq100 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq99 :); have qq101 := (@Transfer.Prog.fits qq89.stage
              ((ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Rotor ρ.1.1.2 ρ.1.2 ρ.2) × Bool) × ρ.1.1.1.2) (fun ρ => (ρ.1.1.1.1.1.2 → Prop) → ρ.1.1.1.1.2 → Prop) (fun ρ p j =>
              ∀ (a : ρ.1.1.1.1.1.2), p a → (∀ (k : ρ.1.1.1.1.2), ρ.1.1.2.src a k = k) → ρ.1.1.2.mute ρ.1.2 a ρ.2 → ρ.1.1.2.mute ρ.1.2 a j) (Transfer.Prog.push
              ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Rotor ρ.1.1.2 ρ.1.2 ρ.2) × Bool) (fun ρ => ρ.1.1.1.2) I (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Rotor ρ.1.1.2 ρ.1.2 ρ.2) (fun ρ =>
              Bool) (fixed Bool) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => Rotor ρ.1.1.2 ρ.1.2 ρ.2) qq16 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ)
              (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty Ω) I) D) w) b) i) (Arr (IPred Ω) (IPred I)) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, qq74 (qq84.run
              (qq89.run i))⟩, qq76 (qq84.run (qq89.run i))⟩, qq78 (qq84.run (qq89.run i))⟩, qq85 (qq89.run i)⟩, qq87 (qq89.run i)⟩, qq90 i⟩) qq97 qq100 :); (Transfer.doneBase qq89.stage _ qq101 :) :); (Transfer.discharge _ _ _ _ _
              (Rep.reidx qq77 qq84) qq102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq84.stage Type Bool) qq104 :) :); (Transfer.discharge _ _ qq16 _ _ qq83 qq106 :) :); (Transfer.dischargeFixed _ _ _ _ _
              (@Transfer.tr_std qq73 Type ℕ) qq107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq73 (Type 1) Type) qq109 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq73 (Type 1) Type) qq111 :)
            let qq132 := ieval qq63 p
            have qq161 := fun (qq1 : ShelfModel.Stage) => have qq159 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 I qq2) => have qq157 := (fun (qq5 : ShelfModel.Sample → Type) (qq6 : Rep qq1 Ω qq5) =>
              have qq9 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Ω _ qq5 (@Transfer.Prog.models_empty qq1) qq6 :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ qq2 qq9 qq3 :); have qq155 := (fun
              (qq7 : ShelfModel.Sample → ℕ) (qq8 : Rep qq1 D qq7) => have qq11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _ qq7 qq10 qq8 :); have qq12 := (Transfer.Prog.rep_readType _ (fun ρ =>
              Rotor ρ.1.1.2 ρ.1.2 ρ.2) _ _ qq11 :); have qq154 := (fun (qq13 : Reidx qq1) (qq14 : (i : ShelfModel.Sample) → Rotor (qq5 (qq13.run i)) (qq2 (qq13.run i)) (qq7 (qq13.run i))) (qq15 : Rep qq13.stage w qq14) => have qq152 := (fun
              (qq17 : Reidx qq13.stage) (qq18 : (i : ShelfModel.Sample) → qq5 (qq13.run (qq17.run i))) (qq19 : Rep qq17.stage a qq18) => have qq150 := (fun (qq20 : ShelfModel.Sample → Bool) (qq21 : Rep qq17.stage b qq20) =>
              have qq148 := (fun (qq22 : Reidx qq17.stage) (qq23 : (i : ShelfModel.Sample) → qq2 (qq13.run (qq17.run (qq22.run i)))) (qq24 : Rep qq22.stage i qq23) => have qq25 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq13) qq17) qq22 :);
              have qq30 := (Rep.reidx (Rep.reidx (Rep.reidx qq6 qq13) qq17) qq22 :); have qq33 := (Rep.reidx (Rep.reidx (Rep.reidx qq8 qq13) qq17) qq22 :); have qq40 := (fun (qq26 : NSA.Obj.El I) (qq27 : Reidx qq22.stage)
              (qq28 : (i : ShelfModel.Sample) → qq2 (qq13.run (qq17.run (qq22.run (qq27.run i))))) (qq29 : Rep qq27.stage qq26 qq28) => have qq31 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Ω _ (fun i => qq5 (qq13.run (qq17.run
              (qq22.run (qq27.run i))))) (@Transfer.Prog.models_empty qq27.stage) (Rep.reidx qq30 qq27) :); have qq32 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq2 (qq13.run (qq17.run (qq22.run
              (qq27.run i))))) qq31 (Rep.reidx qq25 qq27) :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _ (fun i => qq7 (qq13.run (qq17.run (qq22.run (qq27.run i))))) qq32 (Rep.reidx qq33 qq27) :);
              have qq35 := (Transfer.Prog.models_push _ (fun ρ => Rotor ρ.1.1.2 ρ.1.2 ρ.2) qq16 _ w _ (fun i => qq14 (qq17.run (qq22.run (qq27.run i)))) qq34 (@Rep.reidx _ qq16 _ w _ (@Rep.reidx _ qq16 _ w _
              (@Rep.reidx _ qq16 _ w qq14 qq15 qq17) qq22) qq27) :); have qq36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) Ω _ a _ (fun i => qq18 (qq22.run (qq27.run i))) qq35 (Rep.reidx (Rep.reidx qq19 qq22) qq27) :);
              have qq37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) I _ qq26 _ qq28 qq36 qq29 :); have qq38 := (Transfer.Prog.rep_read _ _ _ _ _ (@src._proof_1 Ω I D w a qq26) _ qq37 :); (Transfer.tr_eq _ _
              (src w a qq26) _ _ _ qq38 qq29 :) :); have qq41 := (@Transfer.tr_all qq22.stage I (fun i => qq2 (qq13.run (qq17.run (qq22.run i)))) (fun k => src w a k = k) (fun i k => (qq14 (qq17.run (qq22.run i))).src (qq18
              (qq22.run i)) k = k) qq25 qq40 :); have qq42 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Ω _ (fun i => qq5 (qq13.run (qq17.run (qq22.run i)))) (@Transfer.Prog.models_empty qq22.stage) qq30 :);
              have qq43 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq2 (qq13.run (qq17.run (qq22.run i)))) qq42 qq25 :); have qq44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _ (fun i => qq7 (qq13.run
              (qq17.run (qq22.run i)))) qq43 qq33 :); have qq45 := (Transfer.Prog.models_push _ (fun ρ => Rotor ρ.1.1.2 ρ.1.2 ρ.2) qq16 _ w _ (fun i => qq14 (qq17.run (qq22.run i))) qq44 (@Rep.reidx _ qq16 _ w _
              (@Rep.reidx _ qq16 _ w qq14 qq15 qq17) qq22) :); have qq46 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ b _ (fun i => qq20 (qq22.run i)) qq45 (Rep.reidx qq21 qq22) :);
              have qq47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2) Ω _ a _ (fun i => qq18 (qq22.run i)) qq46 (Rep.reidx qq19 qq22) :); have qq48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2) I _ i _ qq23 qq47 qq24 :);
              have qq49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.1.1.2.mute ρ.1.1.2 ρ.1.2 ρ.2) _ _ qq48 :); have qq50 := (Transfer.tr_not _ _ (Transfer.tr_and _ (mute w b a i) _ _ qq41 qq49) :); have qq147 := (fun
              (qq51 : Reidx qq22.stage) (qq52 : ∀ (i : ShelfModel.Sample), ¬((∀ (k : qq2 (qq13.run (qq17.run (qq22.run (qq51.run i))))), (qq14 (qq17.run (qq22.run (qq51.run i)))).src (qq18 (qq22.run (qq51.run i))) k = k) ∧ (qq14 (qq17.run
              (qq22.run (qq51.run i)))).mute (qq20 (qq22.run (qq51.run i))) (qq18 (qq22.run (qq51.run i))) (qq23 (qq51.run i)))) => have qq54 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Ω _ (fun i => qq5 (qq13.run (qq17.run
              (qq22.run (qq51.run i))))) (@Transfer.Prog.models_empty qq51.stage) (Rep.reidx qq30 qq51) :); have qq55 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq53 _ (fun i => Prop) qq54
              (@Transfer.tr_std qq51.stage Type Prop) :); have qq56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq55 :); have qq146 := (fun (qq57 : Reidx qq51.stage) (qq58 : (i : ShelfModel.Sample) → qq5 (qq13.run (qq17.run
              (qq22.run (qq51.run (qq57.run i))))) → Prop) (qq59 : Rep qq57.stage p qq58) => have qq116 := (Rep.reidx (@Rep.reidx _ qq16 _ w _ (@Rep.reidx _ qq16 _ w _ (@Rep.reidx _ qq16 _ w qq14 qq15 qq17) qq22) qq51) qq57 :);
              have qq118 := (Rep.reidx (Rep.reidx (Rep.reidx qq21 qq22) qq51) qq57 :); have qq144 := (fun (qq60 : Reidx qq57.stage) (qq61 : (i : ShelfModel.Sample) → qq2 (qq13.run (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i)))))))
              (qq62 : Rep qq60.stage j qq61) => have qq65 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq2 (qq13.run (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i))))))) (@Transfer.Prog.models_empty qq60.stage)
              (@Rep.reidx _ qq4 _ I _ (@Rep.reidx _ qq4 _ I _ (@Rep.reidx _ qq4 _ I _ qq25 qq51) qq57) qq60) :); have qq66 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq53 _ (fun i => Prop) qq65
              (@Transfer.tr_std qq60.stage Type Prop) :); have qq68 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Ω _ (fun i => qq5 (qq13.run (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i)))))))
              (@Transfer.Prog.models_empty qq60.stage) (@Rep.reidx _ qq4 _ Ω _ (@Rep.reidx _ qq4 _ Ω _ (Rep.reidx qq30 qq51) qq57) qq60) :); have qq69 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq53 _ (fun i => Prop) qq68
              (@Transfer.tr_std qq60.stage Type Prop) :); have qq70 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq69 :); have qq71 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (IPred Ω) _ (fun i => qq5 (qq13.run
              (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i)))))) → Prop) (@Transfer.Prog.models_empty qq60.stage) qq70 :); have qq72 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (IPred I) _ (fun i => qq2 (qq13.run (qq17.run
              (qq22.run (qq51.run (qq57.run (qq60.run i)))))) → Prop) qq71 (@Transfer.Prog.rep_readType _ _ _ _ _ qq66) :); have qq114 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq2 (qq13.run (qq17.run (qq22.run
              (qq51.run (qq57.run (qq60.run i))))))) qq68 (@Rep.reidx _ qq4 _ I _ (@Rep.reidx _ qq4 _ I _ (@Rep.reidx _ qq4 _ I _ qq25 qq51) qq57) qq60) :); have qq115 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _ (fun i =>
              qq7 (qq13.run (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i))))))) qq114 (@Rep.reidx _ _ _ D _ (@Rep.reidx _ _ _ D _ (@Rep.reidx _ _ _ D _ qq33 qq51) qq57) qq60) :); have qq117 := (Transfer.Prog.models_push _ (fun ρ =>
              Rotor ρ.1.1.2 ρ.1.2 ρ.2) qq16 _ w _ (fun i => qq14 (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i)))))) qq115 (Rep.reidx qq116 qq60) :); have qq119 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ b _
              (fun i => qq20 (qq22.run (qq51.run (qq57.run (qq60.run i))))) qq117 (Rep.reidx qq118 qq60) :); have qq120 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) I _ i _ (fun i => qq23 (qq51.run (qq57.run (qq60.run i)))) qq119
              (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i qq23 qq24 qq51) qq57) qq60) :); have qq121 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq113) _ qq120 :);
              have qq122 := (@Transfer.Prog.models_push qq60.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (IPred Ω) (IPred I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq4
              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty (IPred Ω)) (IPred I)) qq63 (fun i => ⟨⟨PUnit.unit, qq5 (qq13.run (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i)))))) → Prop⟩, qq2 (qq13.run (qq17.run
              (qq22.run (qq51.run (qq57.run (qq60.run i)))))) → Prop⟩) (fun i p j => ∀ (a : qq5 (qq13.run (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i))))))), p a → (∀ (k : qq2 (qq13.run (qq17.run (qq22.run (qq51.run (qq57.run
              (qq60.run i))))))), (qq14 (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i)))))).src a k = k) → (qq14 (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i)))))).mute (qq20 (qq22.run (qq51.run (qq57.run (qq60.run i))))) a
              (qq23 (qq51.run (qq57.run (qq60.run i)))) → (qq14 (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i)))))).mute (qq20 (qq22.run (qq51.run (qq57.run (qq60.run i))))) a j) qq72 qq121 :);
              have qq123 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) Ω _ a _ (fun i => qq18 (qq22.run (qq51.run (qq57.run (qq60.run i))))) qq68 (@Rep.reidx _ Ω _ a _ (@Rep.reidx _ Ω _ a _ (@Rep.reidx _ Ω _ a _
              (Rep.reidx qq19 qq22) qq51) qq57) qq60) :); have qq124 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred Ω) _ p _ (fun i => qq58 (qq60.run i)) qq123 (@Rep.reidx _ _ _ p qq58 qq59 qq60) :);
              have qq125 := (Transfer.Prog.rep_read _ _ _ _ _ (@IPred.plus._proof_1 Ω a p) _ qq124 :); have qq126 := (@Transfer.Prog.models_push qq60.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2)
              (IPred Ω) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (IPred Ω) (IPred I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
              Type) qq4 Transfer.Prog.empty (IPred Ω)) (IPred I)) qq63) (IPred.plus a p) (fun i => ⟨⟨⟨PUnit.unit, qq5 (qq13.run (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i)))))) → Prop⟩, qq2 (qq13.run (qq17.run (qq22.run (qq51.run
              (qq57.run (qq60.run i)))))) → Prop⟩, fun p j => ∀ (a : qq5 (qq13.run (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i))))))), p a → (∀ (k : qq2 (qq13.run (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i))))))), (qq14
              (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i)))))).src a k = k) → (qq14 (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i)))))).mute (qq20 (qq22.run (qq51.run (qq57.run (qq60.run i))))) a (qq23 (qq51.run (qq57.run
              (qq60.run i)))) → (qq14 (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i)))))).mute (qq20 (qq22.run (qq51.run (qq57.run (qq60.run i))))) a j⟩) (fun i j => j = qq18 (qq22.run (qq51.run (qq57.run (qq60.run i)))) ∨ qq58
              (qq60.run i) j) qq122 qq125 :); have qq127 := (@Transfer.Prog.models_push qq60.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I qq53) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq4
              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty I) qq53) qq64 (fun i => ⟨⟨PUnit.unit, qq2 (qq13.run (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i))))))⟩, Prop⟩) (fun i j => ∀ (a : qq5 (qq13.run
              (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i))))))), a = qq18 (qq22.run (qq51.run (qq57.run (qq60.run i)))) ∨ qq58 (qq60.run i) a → (∀ (k : qq2 (qq13.run (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i))))))), (qq14
              (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i)))))).src a k = k) → (qq14 (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i)))))).mute (qq20 (qq22.run (qq51.run (qq57.run (qq60.run i))))) a (qq23 (qq51.run (qq57.run
              (qq60.run i)))) → (qq14 (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i)))))).mute (qq20 (qq22.run (qq51.run (qq57.run (qq60.run i))))) a j) qq66 (Transfer.Prog.rep_read _ _ _ _ _ qq67 _ qq126) :);
              have qq128 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ j _ qq61 qq127 qq62 :); have qq129 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq53 qq64 j) _ qq128 :); have qq130 := (Transfer.Prog.models_push _
              (fun ρ => Prop) qq53 _ (ieval qq64 j) _ (fun i => ∀ (a : qq5 (qq13.run (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i))))))), a = qq18 (qq22.run (qq51.run (qq57.run (qq60.run i)))) ∨ qq58 (qq60.run i) a → (∀ (k : qq2
              (qq13.run (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i))))))), (qq14 (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i)))))).src a k = k) → (qq14 (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i)))))).mute (qq20
              (qq22.run (qq51.run (qq57.run (qq60.run i))))) a (qq23 (qq51.run (qq57.run (qq60.run i)))) → (qq14 (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i)))))).mute (qq20 (qq22.run (qq51.run (qq57.run (qq60.run i))))) a (qq61 i))
              (@Transfer.Prog.models_empty qq60.stage) qq129 :); have qq131 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq130 :); have qq133 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (IPred Ω) (IPred I) qq63 p) _
              (@Transfer.Prog.models_push _ _ _ _ _ p _ _ qq122 (@Rep.reidx _ _ _ p qq58 qq59 qq60)) :); have qq134 := (@Transfer.Prog.models_push qq60.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I qq53)
              (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty I) qq53) qq132 (fun i => ⟨⟨PUnit.unit, qq2 (qq13.run (qq17.run (qq22.run (qq51.run
              (qq57.run (qq60.run i))))))⟩, Prop⟩) (fun i j => ∀ (a : qq5 (qq13.run (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i))))))), qq58 (qq60.run i) a → (∀ (k : qq2 (qq13.run (qq17.run (qq22.run (qq51.run (qq57.run
              (qq60.run i))))))), (qq14 (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i)))))).src a k = k) → (qq14 (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i)))))).mute (qq20 (qq22.run (qq51.run (qq57.run (qq60.run i))))) a
              (qq23 (qq51.run (qq57.run (qq60.run i)))) → (qq14 (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i)))))).mute (qq20 (qq22.run (qq51.run (qq57.run (qq60.run i))))) a j) qq66 qq133 :);
              have qq135 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ j _ qq61 qq134 qq62 :); have qq136 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq53 qq132 j) _ qq135 :); have qq137 := (Transfer.Prog.models_push _
              (fun ρ => Prop) qq53 _ (ieval qq132 j) _ (fun i => ∀ (a : qq5 (qq13.run (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i))))))), qq58 (qq60.run i) a → (∀ (k : qq2 (qq13.run (qq17.run (qq22.run (qq51.run (qq57.run
              (qq60.run i))))))), (qq14 (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i)))))).src a k = k) → (qq14 (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i)))))).mute (qq20 (qq22.run (qq51.run (qq57.run (qq60.run i))))) a
              (qq23 (qq51.run (qq57.run (qq60.run i)))) → (qq14 (qq17.run (qq22.run (qq51.run (qq57.run (qq60.run i)))))).mute (qq20 (qq22.run (qq51.run (qq57.run (qq60.run i))))) a (qq61 i))
              (@Transfer.Prog.models_empty qq60.stage) qq136 :); have qq138 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq137 :); have qq139 := (Transfer.tr_iff (keeps w b i (IPred.plus a p) j) (keeps w b i p j) _ _ qq131 qq138 :);
              have qq142 := (fun (qq140 : ShelfModel.Sample) => qqq0 _ _ _ _ (qq52 (qq57.run (qq60.run qq140))) (qq58 (qq60.run qq140)) (qq61 qq140) :); (Transfer.doneBase qq60.stage _ (Transfer.finish _ _ qq139 qq142) :) :);
              (Transfer.discharge _ _ _ _ _ (@Rep.reidx _ qq4 _ I _ (@Rep.reidx _ qq4 _ I _ qq25 qq51) qq57) qq144 :) :); (Transfer.discharge _ _ (IPred Ω) _ _ qq56 qq146 :) :); (Transfer.dischargeProof _ _ _ ok _ qq50 qq147 :) :);
              (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx qq3 qq13) qq17) qq148 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq17.stage Type Bool) qq150 :) :); (Transfer.discharge _ _ _ _ _
              (Rep.reidx qq6 qq13) qq152 :) :); (Transfer.discharge _ _ qq16 _ _ qq12 qq154 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq155 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1
              (Type 1) Type) qq157 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq159 :)
            exact Transfer.doneClose _ _ qq161); rename_i qqc1 qqc0; clear Ω I D qqc1 w b W stays_cell qqc0 q i p a ok j; intro I Ω D w a b i ok p j)
        grind
      rw [e]
  have e : mask V (w.keeps b i IPred.fullP) =
      (Hom.single (fun _ => V) i).comp (Hom.eval _ i) := by
    ext x j
    rw [eval_mask (lp := by exact fun I_1 => (Plot.app (legal_keeps w b i I_1) (legal_auto IPred.fullP I_1) :)),Hom.comp_apply,Hom.eval_apply,Hom.eval_single]
    simp only [full_keeps]
    split <;> simp_all only
  have f : mask V (w.keeps b i IPred.emptyP) = Hom.id _ := by
    ext x j; rw [eval_mask (lp := by exact fun I_1 => (Plot.app (legal_keeps w b i I_1) (legal_auto IPred.emptyP I_1) :)),if_pos,Hom.id_apply]
    (suffices qqq0 : ∀ {I Ω : Type} {D : ℕ} (w : Rotor Ω I D) (b : Bool) (i j : I) (a : Ω), (fun x => False) a → (∀ (k : I), w.src a k = k) → w.mute b a i → w.mute b a j from (by
        set_option backward.isDefEq.respectTransparency false in
        let qq4 := GermKit.U.standard Type
        let qq16 := wheelSpace Ω I D
        let qq25 := keepsPred w b i
        let qq26 := ieval qq25 IPred.emptyP
        have qq27 := @ieval._proof_1 (IPred Ω) (IPred I) qq25 IPred.emptyP
        have qq78 := fun (qq38 : ShelfModel.Stage) => have qq76 := (fun (qq39 : ShelfModel.Sample → Type) (qq40 : Rep qq38 Ω qq39) => have qq45 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Ω _ qq39
          (@Transfer.Prog.models_empty qq38) qq40 :); have qq74 := (fun (qq41 : ShelfModel.Sample → Type) (qq42 : Rep qq38 I qq41) => have qq46 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ qq41 qq45 qq42 :); have qq72 := (fun
          (qq43 : ShelfModel.Sample → ℕ) (qq44 : Rep qq38 D qq43) => have qq47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _ qq43 qq46 qq44 :); have qq48 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Rotor ρ.1.1.2 ρ.1.2 ρ.2) _ _ qq47 :); have qq71 := (fun (qq49 : Reidx qq38) (qq50 : (i : ShelfModel.Sample) → Rotor (qq39 (qq49.run i)) (qq41 (qq49.run i)) (qq43 (qq49.run i))) (qq51 : Rep qq49.stage w qq50) => have qq69 := (fun
          (qq52 : ShelfModel.Sample → Bool) (qq53 : Rep qq49.stage b qq52) => have qq67 := (fun (qq54 : Reidx qq49.stage) (qq55 : (i : ShelfModel.Sample) → qq41 (qq49.run (qq54.run i))) (qq56 : Rep qq54.stage i qq55) =>
          have qq57 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Ω _ (fun i => qq39 (qq49.run (qq54.run i))) (@Transfer.Prog.models_empty qq54.stage) (Rep.reidx (Rep.reidx qq40 qq49) qq54) :);
          have qq58 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq41 (qq49.run (qq54.run i))) qq57 (Rep.reidx (Rep.reidx qq42 qq49) qq54) :); have qq59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _
          (fun i => qq43 (qq49.run (qq54.run i))) qq58 (Rep.reidx (Rep.reidx qq44 qq49) qq54) :); have qq60 := (Transfer.Prog.models_push _ (fun ρ => Rotor ρ.1.1.2 ρ.1.2 ρ.2) qq16 _ w _ (fun i => qq50 (qq54.run i)) qq59
          (@Rep.reidx _ qq16 _ w qq50 qq51 qq54) :); have qq61 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ b _ (fun i => qq52 (qq54.run i)) qq60 (Rep.reidx qq53 qq54) :); have qq62 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.1.1.2) I _ i _ qq55 qq61 qq56 :); have qq63 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (IPred Ω) _ (fun i => qq39 (qq49.run (qq54.run i)) → Prop) (@Transfer.Prog.models_empty qq54.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ qq4 _ _ _ _ qq57 (@Transfer.tr_std _ Type Prop))) :); have qq64 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (IPred I) _ (fun i => qq41 (qq49.run
          (qq54.run i)) → Prop) qq63 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ qq4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ I _ _ (@Transfer.Prog.models_empty qq54.stage) (Rep.reidx
          (Rep.reidx qq42 qq49) qq54)) (@Transfer.tr_std _ Type Prop))) :); have qq65 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq64 :); have qq66 := (@Transfer.Prog.fits qq54.stage
          ((ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Rotor ρ.1.1.2 ρ.1.2 ρ.2) × Bool) × ρ.1.1.1.2) (fun ρ => (ρ.1.1.1.1.1.2 → Prop) → ρ.1.1.1.1.2 → Prop) (fun ρ p j =>
          ∀ (a : ρ.1.1.1.1.1.2), p a → (∀ (k : ρ.1.1.1.1.2), ρ.1.1.2.src a k = k) → ρ.1.1.2.mute ρ.1.2 a ρ.2 → ρ.1.1.2.mute ρ.1.2 a j) (Transfer.Prog.push
          ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Rotor ρ.1.1.2 ρ.1.2 ρ.2) × Bool) (fun ρ => ρ.1.1.1.2) I (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Rotor ρ.1.1.2 ρ.1.2 ρ.2) (fun ρ =>
          Bool) (fixed Bool) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => Rotor ρ.1.1.2 ρ.1.2 ρ.2) qq16 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty Ω) I) D) w) b) i) (Arr (IPred Ω) (IPred I)) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, qq39 (qq49.run (qq54.run i))⟩, qq41
          (qq49.run (qq54.run i))⟩, qq43 (qq49.run (qq54.run i))⟩, qq50 (qq54.run i)⟩, qq52 (qq54.run i)⟩, qq55 i⟩) qq62 qq65 :); (Transfer.doneBase qq54.stage _ qq66 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx qq42 qq49) qq67 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq49.stage Type Bool) qq69 :) :); (Transfer.discharge _ _ qq16 _ _ qq48 qq71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq38 Type ℕ) qq72 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq38 (Type 1) Type) qq74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq38 (Type 1) Type) qq76 :)
        let qq86 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty (IPred Ω)) (IPred I)
        have qq113 := fun (qq1 : ShelfModel.Stage) => have qq111 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 I qq2) => have qq109 := (fun (qq5 : ShelfModel.Sample → Type) (qq6 : Rep qq1 Ω qq5) =>
          have qq9 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Ω _ qq5 (@Transfer.Prog.models_empty qq1) qq6 :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ qq2 qq9 qq3 :); have qq107 := (fun
          (qq7 : ShelfModel.Sample → ℕ) (qq8 : Rep qq1 D qq7) => have qq11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _ qq7 qq10 qq8 :); have qq12 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Rotor ρ.1.1.2 ρ.1.2 ρ.2) _ _ qq11 :); have qq106 := (fun (qq13 : Reidx qq1) (qq14 : (i : ShelfModel.Sample) → Rotor (qq5 (qq13.run i)) (qq2 (qq13.run i)) (qq7 (qq13.run i))) (qq15 : Rep qq13.stage w qq14) => have qq104 := (fun
          (qq17 : ShelfModel.Sample → Bool) (qq18 : Rep qq13.stage b qq17) => have qq102 := (fun (qq19 : Reidx qq13.stage) (qq20 : (i : ShelfModel.Sample) → qq2 (qq13.run (qq19.run i))) (qq21 : Rep qq19.stage i qq20) => have qq100 := (fun
          (qq22 : Reidx qq19.stage) (qq23 : (i : ShelfModel.Sample) → qq2 (qq13.run (qq19.run (qq22.run i)))) (qq24 : Rep qq22.stage j qq23) => have qq28 := (Rep.reidx (Rep.reidx (Rep.reidx qq6 qq13) qq19) qq22 :);
          have qq29 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Ω _ (fun i => qq5 (qq13.run (qq19.run (qq22.run i)))) (@Transfer.Prog.models_empty qq22.stage) qq28 :); have qq30 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) qq4 _ (fixed Prop) _ (fun i => Prop) qq29 (@Transfer.tr_std qq22.stage Type Prop) :); have qq31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq30 :); have qq32 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) qq4 _ (IPred Ω) _ (fun i => qq5 (qq13.run (qq19.run (qq22.run i))) → Prop) (@Transfer.Prog.models_empty qq22.stage) qq31 :); have qq33 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq13) qq19) qq22 :);
          have qq34 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq2 (qq13.run (qq19.run (qq22.run i)))) (@Transfer.Prog.models_empty qq22.stage) qq33 :); have qq35 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) qq4 _ (fixed Prop) _ (fun i => Prop) qq34 (@Transfer.tr_std qq22.stage Type Prop) :); have qq36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq35 :); have qq37 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) qq4 _ (IPred I) _ (fun i => qq2 (qq13.run (qq19.run (qq22.run i))) → Prop) qq32 qq36 :); have qq79 := (Rep.reidx (Rep.reidx (Rep.reidx qq8 qq13) qq19) qq22 :); have qq80 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) qq4 _ I _ (fun i => qq2 (qq13.run (qq19.run (qq22.run i)))) qq29 qq33 :); have qq81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _ (fun i => qq7 (qq13.run (qq19.run (qq22.run i)))) qq80 qq79 :);
          have qq82 := (Transfer.Prog.models_push _ (fun ρ => Rotor ρ.1.1.2 ρ.1.2 ρ.2) qq16 _ w _ (fun i => qq14 (qq19.run (qq22.run i))) qq81 (@Rep.reidx _ qq16 _ w _ (@Rep.reidx _ qq16 _ w qq14 qq15 qq19) qq22) :);
          have qq83 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ b _ (fun i => qq17 (qq19.run (qq22.run i))) qq82 (Rep.reidx (Rep.reidx qq18 qq19) qq22) :); have qq84 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.1.2) I _ i _ (fun i => qq20 (qq22.run i)) qq83 (Rep.reidx qq21 qq22) :); have qq85 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq78) _ qq84 :); have qq87 := (@Transfer.Prog.models_push qq22.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (IPred Ω) (IPred I)) qq86 qq25 (fun i => ⟨⟨PUnit.unit, qq5 (qq13.run (qq19.run (qq22.run i))) → Prop⟩, qq2 (qq13.run (qq19.run (qq22.run i))) → Prop⟩) (fun i p j =>
          ∀ (a : qq5 (qq13.run (qq19.run (qq22.run i)))), p a → (∀ (k : qq2 (qq13.run (qq19.run (qq22.run i)))), (qq14 (qq19.run (qq22.run i))).src a k = k) → (qq14 (qq19.run (qq22.run i))).mute (qq17 (qq19.run (qq22.run i))) a (qq20
          (qq22.run i)) → (qq14 (qq19.run (qq22.run i))).mute (qq17 (qq19.run (qq22.run i))) a j) qq37 qq85 :); have qq88 := (Transfer.Prog.rep_read _ _ _ _ _ (@IPred.emptyP._proof_1 Ω) _ qq29 :);
          have qq89 := (@Transfer.Prog.models_push qq22.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (IPred Ω) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr
          (IPred Ω) (IPred I)) qq86 qq25) IPred.emptyP (fun i => ⟨⟨⟨PUnit.unit, qq5 (qq13.run (qq19.run (qq22.run i))) → Prop⟩, qq2 (qq13.run (qq19.run (qq22.run i))) → Prop⟩, fun p j => ∀ (a : qq5 (qq13.run (qq19.run
          (qq22.run i)))), p a → (∀ (k : qq2 (qq13.run (qq19.run (qq22.run i)))), (qq14 (qq19.run (qq22.run i))).src a k = k) → (qq14 (qq19.run (qq22.run i))).mute (qq17 (qq19.run (qq22.run i))) a (qq20 (qq22.run i)) → (qq14 (qq19.run
          (qq22.run i))).mute (qq17 (qq19.run (qq22.run i))) a j⟩) (fun i x => False) qq87 qq88 :); have qq90 := (@Transfer.Prog.models_push qq22.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop))
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty I) (fixed Prop)) qq26 (fun i => ⟨⟨PUnit.unit, qq2 (qq13.run (qq19.run (qq22.run i)))⟩, Prop⟩)
          (fun i j => ∀ (a : qq5 (qq13.run (qq19.run (qq22.run i)))), False → (∀ (k : qq2 (qq13.run (qq19.run (qq22.run i)))), (qq14 (qq19.run (qq22.run i))).src a k = k) → (qq14 (qq19.run (qq22.run i))).mute (qq17 (qq19.run
          (qq22.run i))) a (qq20 (qq22.run i)) → (qq14 (qq19.run (qq22.run i))).mute (qq17 (qq19.run (qq22.run i))) a j) qq35 (Transfer.Prog.rep_read _ _ _ _ _ qq27 _ qq89) :); have qq91 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) I _ j _ qq23 qq90 qq24 :); have qq92 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed Prop) qq26 j) _ qq91 :); have qq93 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval qq26 j) _
          (fun i => ∀ (a : qq5 (qq13.run (qq19.run (qq22.run i)))), False → (∀ (k : qq2 (qq13.run (qq19.run (qq22.run i)))), (qq14 (qq19.run (qq22.run i))).src a k = k) → (qq14 (qq19.run (qq22.run i))).mute (qq17 (qq19.run (qq22.run i))) a
          (qq20 (qq22.run i)) → (qq14 (qq19.run (qq22.run i))).mute (qq17 (qq19.run (qq22.run i))) a (qq23 i)) (@Transfer.Prog.models_empty qq22.stage) qq92 :); have qq94 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq93 :);
          have qq98 := (fun (qq95 : ShelfModel.Sample) => let qq96 := (qq13.run (qq19.run (qq22.run qq95)) :); (@qqq0 (qq2 qq96) (qq5 qq96) (qq7 qq96) (qq14 (qq19.run (qq22.run qq95))) (qq17 (qq19.run (qq22.run qq95))) (qq20
          (qq22.run qq95)) (qq23 qq95) :) :); have qq99 := (Transfer.finish (keeps w b i IPred.emptyP j) _ qq94 qq98 :); (Transfer.doneBase qq22.stage _ qq99 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
          (Rep.reidx qq3 qq13) qq19) qq100 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx qq3 qq13) qq102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq13.stage Type Bool) qq104 :) :);
          (Transfer.discharge _ _ qq16 _ _ qq12 qq106 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq109 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq111 :)
        exact Transfer.doneClose _ _ qq113); rename_i qqc1 qqc0; clear Ω I D qqc1 w b W stays_cell qqc0 q i step e x j; intro I Ω D w b i j); simp
  have d := ipred_telescope (hμ := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sub.legal_leak J) (legal_auto (pow V I) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto (pow V I) J))
                                        (legal_auto (pow V I) J)) (Plot.app (legal_mask J) (Plot.app (legal_keeps w b i J) ‹Plot x›))) (legal_auto W J))) (legal_auto W J)) (fun p => ((mask V (w.keeps b i p)).image W).leak W)
    (fun p a _ => step p a)
  rw [e,f,Hom.image_comp,show (Hom.id _).image W = W by ext; simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_rollIm, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_join, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]] at d
  exact Sub.leak_eq_zero.mp (le_antisymm (by simpa using d) (Sub.leak_nonneg ..))

/-- Stability under slot projectors gives product form;
  transitivity makes components equal. -/
theorem uniform [G.Small Ω] [Nonempty I] (h : OddStock V)
    (q : ∀ a, Stays W (w.row V b a)) :
    ∃ U : V.Sub, W = U.pow I := by
  have e (i j : I) : (Hom.eval _ j).image W ≤ (Hom.eval _ i).image W := by
    obtain ⟨a,r⟩ : ∃ a, w.src a i = j := by (suffices qqq0 : ∀ {Ω I : Type} {D : ℕ} (w : Rotor Ω I D) (i j : I), ∃ a, w.src a i = j from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                have qq55 := fun (qq1 : ShelfModel.Stage) => have qq53 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 Ω qq2) => have qq8 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                  (GermKit.U.standard Type) _ Ω _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq51 := (fun (qq4 : ShelfModel.Sample → Type) (qq5 : Rep qq1 I qq4) =>
                                                  have qq9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ qq4 qq8 qq5 :); have qq49 := (fun (qq6 : ShelfModel.Sample → ℕ) (qq7 : Rep qq1 D qq6) =>
                                                  have qq10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _ qq6 qq9 qq7 :); have qq11 := (Transfer.Prog.rep_readType _ (fun ρ => Rotor ρ.1.1.2 ρ.1.2 ρ.2) _ _ qq10 :);
                                                  have qq47 := (fun (qq12 : Reidx qq1) (qq13 : (i : ShelfModel.Sample) → Rotor (qq2 (qq12.run i)) (qq4 (qq12.run i)) (qq6 (qq12.run i))) (qq14 : Rep qq12.stage w qq13) => have qq45 := (fun
                                                  (qq15 : Reidx qq12.stage) (qq16 : (i : ShelfModel.Sample) → qq4 (qq12.run (qq15.run i))) (qq17 : Rep qq15.stage i qq16) => have qq43 := (fun (qq18 : Reidx qq15.stage)
                                                  (qq19 : (i : ShelfModel.Sample) → qq4 (qq12.run (qq15.run (qq18.run i)))) (qq20 : Rep qq18.stage j qq19) => have qq21 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq12) qq15) qq18 :);
                                                  have qq26 := (Rep.reidx (Rep.reidx (Rep.reidx qq7 qq12) qq15) qq18 :); have qq27 := (Rep.reidx (Rep.reidx (Rep.reidx qq5 qq12) qq15) qq18 :); have qq36 := (fun (qq22 : NSA.Obj.El Ω)
                                                  (qq23 : Reidx qq18.stage) (qq24 : (i : ShelfModel.Sample) → qq2 (qq12.run (qq15.run (qq18.run (qq23.run i))))) (qq25 : Rep qq23.stage qq22 qq24) => have qq28 := (Transfer.Prog.models_push _
                                                  (fun ρ => Type) (GermKit.U.standard Type) _ Ω _ (fun i => qq2 (qq12.run (qq15.run (qq18.run (qq23.run i))))) (@Transfer.Prog.models_empty qq23.stage) (Rep.reidx qq21 qq23) :);
                                                  have qq29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => qq4 (qq12.run (qq15.run (qq18.run (qq23.run i))))) qq28 (Rep.reidx qq27 qq23) :);
                                                  have qq30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _ (fun i => qq6 (qq12.run (qq15.run (qq18.run (qq23.run i))))) qq29 (Rep.reidx qq26 qq23) :);
                                                  have qq31 := (Transfer.Prog.models_push _ (fun ρ => Rotor ρ.1.1.2 ρ.1.2 ρ.2) (wheelSpace Ω I D) _ w _ (fun i => qq13 (qq15.run (qq18.run (qq23.run i)))) qq30 (@Rep.reidx _ _ _ w _
                                                  (@Rep.reidx _ _ _ w _ (@Rep.reidx _ _ _ w qq13 qq14 qq15) qq18) qq23) :); have qq32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) Ω _ qq22 _ qq24 qq31 qq25 :);
                                                  have qq33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) I _ i _ (fun i => qq16 (qq18.run (qq23.run i))) qq32 (Rep.reidx (Rep.reidx qq17 qq18) qq23) :);
                                                  have qq34 := (Transfer.Prog.rep_read _ _ _ _ _ (@src._proof_1 Ω I D w qq22 i) _ qq33 :); (Transfer.tr_eq _ _ (src w qq22 i) _ _ _ qq34 (Rep.reidx qq20 qq23) :) :);
                                                  have qq37 := (Transfer.tr_ex _ _ (fun a => src w a i = j) (fun i a => (qq13 (qq15.run (qq18.run i))).src a (qq16 (qq18.run i)) = qq19 i) qq21 qq36 :); have qq41 := (fun
                                                  (qq38 : ShelfModel.Sample) => let qq39 := (qq12.run (qq15.run (qq18.run qq38)) :); (@qqq0 (qq2 qq39) (qq4 qq39) (qq6 qq39) (qq13 (qq15.run (qq18.run qq38))) (qq16 (qq18.run qq38))
                                                  (qq19 qq38) :) :); (Transfer.doneBase qq18.stage _ (Transfer.finish _ _ qq37 qq41) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx qq5 qq12) qq15) qq43 :) :);
                                                  (Transfer.discharge _ _ _ _ _ (Rep.reidx qq5 qq12) qq45 :) :); (Transfer.discharge _ _ (wheelSpace Ω I D) _ _ qq11 qq47 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                  (@Transfer.tr_std qq1 Type ℕ) qq49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq51 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq53 :)
                                                exact Transfer.doneClose _ _ qq55); rename_i qqc2 qqc1 qqc0; clear Ω I D qqc2 w W uniform qqc1 qqc0 q i j; intro Ω I D w i j); exact w.transit i j
    rw [Hom.image_le]
    intro s x hx
    rw [Hom.mem_preimage,Hom.eval_apply]
    have t := (Hom.eval _ i).mem_image_of_mem ((q a).mem hx)
    rw [Hom.eval_apply,eval_row,r] at t
    split at t <;> simpa using t
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨(Hom.eval _ i).image W,le_antisymm ?_ ?_⟩
  · rw [Sub.le_iff]
    intro x hx
    rw [Sub.mem_pi (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto V J) (hU := by exact fun I_1 => plot_fun fun J r x a => legal_auto (Hom.image (Hom.eval (fun i => V) i) W) J)]
    exact fun j => (e i j) (Hom.mem_image.mpr ⟨x,hx,by simp⟩)
  · rw [Sub.pow, Sub.pi_eq_join (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto V J) (hU := by exact fun I_1 => plot_fun fun J r x a => legal_auto (Hom.image (Hom.eval (fun i => V) i) W) J)]
    exact Sub.join_le (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto V J)) (legal_auto (Πₕ (j : NSA.Obj.El I), V) J)) (Plot.app (Plot.app (Plot.app (Plot.app
                                  (Hom.legal_single J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (plot_fun fun J_1 r x a => legal_auto V J_1)) ‹Plot x›)) (legal_auto (Hom.image (Hom.eval (fun i => V) i) W) J)) (fun j =>
      ((Hom.single _ j).image_mono (e j i)).trans (w.stays_cell b h q j))

theorem isolate :
    ∃ a, (w.row V b a = -Hom.id _) ∧ ∀ c, c ≠ b → w.row V c a = Hom.id _ := by
  obtain ⟨a,l,r⟩ : ∃ a, (∀ i, w.src a i = i) ∧ ∀ c i, w.mute c a i ↔ c = b := by
    (suffices q0 : ∀ {Ω I : Type} {D : ℕ} (w : Rotor Ω I D) (b : Bool), ∃ a, (∀ (i : I), w.src a i = i) ∧ ∀ (c : Bool) (i : I), w.mute c a i ↔ c = b from (by
        set_option backward.isDefEq.respectTransparency false in
        have q76 := fun (q1 : ShelfModel.Stage) => have q74 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 Ω q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Ω _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q72 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 I q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q4 q8 q5 :); have q70 := (fun
          (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 D q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _ q6 q9 q7 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Rotor ρ.1.1.2 ρ.1.2 ρ.2) _ _ q10 :);
          have q68 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Rotor (q2 (q12.run i)) (q4 (q12.run i)) (q6 (q12.run i))) (q14 : Rep q12.stage w q13) => have q66 := (fun (q15 : ShelfModel.Sample → Bool)
          (q16 : Rep q12.stage b q15) => have q60 := (fun (q17 : NSA.Obj.El Ω) (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → q2 (q12.run (q18.run i))) (q20 : Rep q18.stage q17 q19) => have q32 := (fun (q21 : NSA.Obj.El I)
          (q22 : Reidx q18.stage) (q23 : (i : ShelfModel.Sample) → q4 (q12.run (q18.run (q22.run i)))) (q24 : Rep q22.stage q21 q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Ω _ (fun i => q2
          (q12.run (q18.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q18) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q4
          (q12.run (q18.run (q22.run i)))) q25 (Rep.reidx (Rep.reidx (Rep.reidx q5 q12) q18) q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _ (fun i => q6 (q12.run (q18.run (q22.run i)))) q26 (Rep.reidx
          (Rep.reidx (Rep.reidx q7 q12) q18) q22) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Rotor ρ.1.1.2 ρ.1.2 ρ.2) (wheelSpace Ω I D) _ w _ (fun i => q13 (q18.run (q22.run i))) q27 (@Rep.reidx _ _ _ w _
          (@Rep.reidx _ _ _ w q13 q14 q18) q22) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) Ω _ q17 _ (fun i => q19 (q22.run i)) q28 (Rep.reidx q20 q22) :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.1.2) I _ q21 _ q23 q29 q24 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@src._proof_1 Ω I D w q17 q21) _ q30 :); (Transfer.tr_eq _ _ (src w q17 q21) _ _ _ q31 q24 :) :); have q33 := (@Transfer.tr_all q18.stage I
          (fun i => q4 (q12.run (q18.run i))) (fun i => src w q17 i = i) (fun i i_1 => (q13 (q18.run i)).src (q19 i) i_1 = i_1) (Rep.reidx (Rep.reidx q5 q12) q18) q32 :); have q58 := (fun (q34 : NSA.Obj.El (fixed Bool))
          (q35 : Reidx q18.stage) (q36 : ShelfModel.Sample → Bool) (q37 : Rep q35.stage q34 q36) => have q56 := (fun (q38 : NSA.Obj.El I) (q39 : Reidx q35.stage) (q40 : (i : ShelfModel.Sample) → q4 (q12.run (q18.run (q35.run (q39.run i)))))
          (q41 : Rep q39.stage q38 q40) => have q42 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q12) q18) q35) q39 :); have q43 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q18) q35) q39 :);
          have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Ω _ (fun i => q2 (q12.run (q18.run (q35.run (q39.run i))))) (@Transfer.Prog.models_empty q39.stage) q43 :);
          have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q4 (q12.run (q18.run (q35.run (q39.run i))))) q44 q42 :); have q46 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q7 q12) q18) q35) q39 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _ (fun i => q6 (q12.run (q18.run (q35.run (q39.run i))))) q45 q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
          Rotor ρ.1.1.2 ρ.1.2 ρ.2) (wheelSpace Ω I D) _ w _ (fun i => q13 (q18.run (q35.run (q39.run i)))) q47 (@Rep.reidx _ _ _ w _ (@Rep.reidx _ _ _ w _ (@Rep.reidx _ _ _ w q13 q14 q18) q35) q39) :);
          have q49 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ q34 _ (fun i => q36 (q39.run i)) q48 (Rep.reidx q37 q39) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2) Ω _ q17 _ (fun i => q19 (q35.run
          (q39.run i))) q49 (Rep.reidx (Rep.reidx q20 q35) q39) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2) I _ q38 _ q40 q50 q41 :); have q52 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.1.1.2.mute ρ.1.1.2 ρ.1.2 ρ.2) _ _ q51 :); have q53 := (Rep.reidx (Rep.reidx (Rep.reidx q16 q18) q35) q39 :); have q54 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q37 q39) q53 :); (Transfer.tr_iff
          (mute w q34 q17 q38) _ _ _ q52 q54 :) :); (Transfer.tr_all _ _ (fun i => mute w q34 q17 i ↔ q34 = b) (fun i i_1 => (q13 (q18.run (q35.run i))).mute (q36 i) (q19 (q35.run i)) i_1 ↔ q36 i = q15 (q18.run (q35.run i))) (Rep.reidx
          (Rep.reidx (Rep.reidx q5 q12) q18) q35) q56 :) :); have q59 := (Transfer.tr_all _ _ (fun c => ∀ (i : NSA.Obj.El I), mute w c q17 i ↔ c = b) (fun i c => ∀ (i_1 : q4 (q12.run (q18.run i))), (q13 (q18.run i)).mute c
          (q19 i) i_1 ↔ c = q15 (q18.run i)) (@Transfer.tr_std q18.stage Type Bool) q58 :); (Transfer.tr_and _ _ _ _ q33 q59 :) :); have q61 := (Transfer.tr_ex _ _ (fun a => (∀ (i : NSA.Obj.El I), src w a i = i) ∧ ∀ (c : NSA.Obj.El
          (fixed Bool)) (i : NSA.Obj.El I), mute w c a i ↔ c = b) (fun i a => (∀ (i_1 : q4 (q12.run i)), (q13 i).src a i_1 = i_1) ∧ ∀ (c : Bool) (i_1 : q4 (q12.run i)), (q13 i).mute c a i_1 ↔ c = q15 i) (Rep.reidx q3 q12) q60 :);
          have q64 := (fun (q62 : ShelfModel.Sample) => @q0 (q2 (q12.run q62)) (q4 (q12.run q62)) (q6 (q12.run q62)) (q13 q62) (q15 q62) :); (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q61 q64) :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type Bool) q66 :) :); (Transfer.discharge _ _ (wheelSpace Ω I D) _ _ q11 q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q70 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q74 :)
        exact Transfer.doneClose _ _ q76); rename_i qc0; clear Ω I D qc0 w b isolate; intro Ω I D w b); exact w.isolate b
  refine ⟨a,?_,fun c hc => ?_⟩
  · ext x i; simp [eval_row,r,l]
  · ext x i; simp [eval_row,r,hc,l]

theorem peel [G.Small Ω] [Nonempty I] (h : OddStock V) (s : Ω → (Z ⟶ₕ Z))
    {T : (V.pow I ×ₕ Z).Sub}
    (q : ∀ a, Stays T ((w.row V b a).prod (s a)))
    (e : ∃ a, w.row V b a = -Hom.id _ ∧ s a = Hom.id _) :
    ∃ U : V.Sub, ∃ R : Z.Sub, T = (U.pow I).prod R ∧ ∀ a, Stays R (s a) := by
  obtain ⟨a,f,r⟩ := e
  have sp := halve (odd_power h) T (by simpa [f,r] using q a)
  obtain ⟨U,u⟩ := w.uniform b h (W := (Hom.fst _ _).image T) (fun g =>
    (q g).push (by apply Hom.ext; intro x; simp))
  rw [u] at sp
  exact ⟨U,_,sp,fun g => (q g).push (by apply Hom.ext; intro x; simp)⟩

/-- Every symmetric cut has diagonal form. -/
theorem unfold_swing [G.Small Ω] [Nonempty I] (h : OddStock V)
    {T : (V.pow I ×ₕ (V.pow I ×ₕ Z)).Sub}
    (q : ∀ a, (w.swing V Z a).image T = T) :
    ∃ U S : V.Sub, ∃ R : Z.Sub, T = (U.pow I).prod ((S.pow I).prod R) := by
  obtain ⟨a,f,d⟩ := w.isolate (V := V) (std false)
  obtain ⟨U,L,t,k⟩ := w.peel (std false) h
    (fun g => (w.row V (std true) g).prod (Hom.id Z)) (T := T) (fun g => (q g).le)
    ⟨a,f,by
      rw [d _ (by (suffices qqq0 : ¬true = false from (by
                      set_option backward.isDefEq.respectTransparency false in
                      have qq1 := @Transfer.tr_std ShelfModel.Stage.first Bool true
                      have qq2 := @Transfer.tr_std ShelfModel.Stage.first Bool false
                      have qq3 := Transfer.tr_not _ _ (Transfer.tr_eq _ _ _ _ _ _ qq1 qq2)
                      exact Transfer.finish _ _ qq3 (fun (qq4 : ShelfModel.Sample) => qqq0))); decide)]
      apply Hom.ext; intro x; simp⟩
  obtain ⟨g,r,_⟩ := w.isolate (V := V) (std true)
  obtain ⟨S,R,l,_⟩ := w.peel (std true) h (fun _ => Hom.id Z) k ⟨g,r,rfl⟩
  exact ⟨U,S,R,by rw [t,l]⟩
