-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Packing

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

/-- Split morphism pair, for transferring all Scores. -/
structure Embed (a b : p.Seat) where
  f : a.X ⟶ₕ b.X
  r : b.X ⟶ₕ a.X
  forward : Moves a b f
  backward : Moves b a r
  back : r.comp f = Hom.id _

namespace Embed
variable {a b c : p.Seat}

theorem score (e : Embed a b) {v : Form p} (h : Score v) (U) :
    v b (e.f.image U) = v a U :=
  h.inject e.forward e.backward e.back U

def trans (e : Embed a b) (d : Embed b c) : Embed a c where
  f := d.f.comp e.f
  r := e.r.comp d.r
  forward := d.forward.comp e.forward
  backward := e.backward.comp d.backward
  back := by rw [Hom.comp_assoc,←Hom.comp_assoc d.r,d.back,Hom.id_comp,e.back]

def refl (a : p.Seat) : Embed a a where
  f := Hom.id _
  r := Hom.id _
  forward := .id a
  backward := .id a
  back := Hom.id_comp _

def single (a : p.Seat) (i : I) : Embed a (a.pow I) where
  f := Hom.single (fun _ => a.X) i
  r := Hom.eval _ i
  forward := .single a i
  backward := .eval a i
  back := by ext; (rename_i p4_1 p4_2 p4_3 p4_4; exact of_eq_true (Eq.trans (congr (congrArg Eq (Eq.trans (Hom.comp_apply (Hom.eval (fun i => a.X) i) (Hom.single (fun x => a.X) i) p4_4) (Hom.eval_single_self (id fun I_1 => plot_fun
    fun J r x a_1 => legal_auto a.X J)))) (Hom.id_apply p4_4)) (eq_self p4_4)))

open Scale

theorem by_hcard (a : p.Seat) (h : hcard I ≤ hcard J) :
    Nonempty (Embed (a.pow I) (a.pow J)) := by
  have hI := z.G.small_hFinite I
  have hJ := z.G.small_hFinite J
  obtain ⟨g,hg⟩ : ∃ g : I ⟶ᵢ J, Function.Injective (fun i => g i) := by
    unfold Function.Injective
    (suffices q0 : ∀ {I J : Type}, Nat.card I ≤ Nat.card J → Finite I → Finite J → ∃ (g : I → J), ∀ ⦃a₁ a₂ : I⦄, g a₁ = g a₂ → a₁ = a₂ from (by
        set_option backward.isDefEq.respectTransparency false in
        have q66 := fun (q1 : ShelfModel.Stage) => have q64 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q2 i))
          (@Transfer.Prog.models_empty q1) q7 :); have q62 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 J q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ q4
          (@Transfer.Prog.models_empty q1) q5 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 J) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard J) _ (fun i => Nat.card (q4 i)) q8 q10 :);
          have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q61 := (fun (q13 : Reidx q1) (q14 : ∀ (i : ShelfModel.Sample), Nat.card (q2 (q13.run i)) ≤ Nat.card (q4 (q13.run i))) =>
          have q15 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ I q2 q3 q13))) :); have q60 := (fun
          (q16 : Reidx q13.stage) (q17 : ∀ (i : ShelfModel.Sample), Finite (q2 (q13.run (q16.run i)))) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q4 (q13.run (q16.run i)))
          (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q5 q13) q16) :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q18 :); have q58 := (fun (q20 : Reidx q16.stage)
          (q21 : ∀ (i : ShelfModel.Sample), Finite (q4 (q13.run (q16.run (q20.run i))))) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q13.run (q16.run (q20.run i))))
          (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q16) q20) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q4 (q13.run (q16.run
          (q20.run i)))) q22 (Rep.reidx (Rep.reidx (Rep.reidx q5 q13) q16) q20) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q52 := (fun (q25 : NSA.Obj.El (Arr I J)) (q26 : Reidx q20.stage)
          (q27 : (i : ShelfModel.Sample) → q2 (q13.run (q16.run (q20.run (q26.run i)))) → q4 (q13.run (q16.run (q20.run (q26.run i))))) (q28 : Rep q26.stage q25 q27) => have q29 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q13) q16) q20) q26 :); have q50 := (fun (q30 : NSA.Obj.El I) (q31 : Reidx q26.stage) (q32 : (i : ShelfModel.Sample) → q2 (q13.run (q16.run (q20.run (q26.run (q31.run i)))))) (q33 : Rep q31.stage q30 q32) =>
          have q48 := (fun (q34 : NSA.Obj.El I) (q35 : Reidx q31.stage) (q36 : (i : ShelfModel.Sample) → q2 (q13.run (q16.run (q20.run (q26.run (q31.run (q35.run i))))))) (q37 : Rep q35.stage q34 q36) =>
          have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q13.run (q16.run (q20.run (q26.run (q31.run (q35.run i))))))) (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ _ _ I _
          (@Rep.reidx _ _ _ I _ q29 q31) q35) :); have q39 := (Rep.reidx (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (Rep.reidx (Rep.reidx (Rep.reidx q5 q13) q16) q20) q26) q31) q35 :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ J _ (fun i => q4 (q13.run (q16.run (q20.run (q26.run (q31.run (q35.run i))))))) q38 q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I J) _ q25 _ (fun i => q27 (q31.run
          (q35.run i))) q40 (@Rep.reidx _ _ _ q25 _ (@Rep.reidx _ _ _ q25 q27 q28 q31) q35) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q30 _ (fun i => q32 (q35.run i)) q41 (@Rep.reidx _ I _ q30 q32 q33 q35) :);
          have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I J q25 q30) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q34 _ q36 q41 q37 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 I J q25 q34) _ q44 :); have q46 := (Transfer.tr_eq _ _ (ieval q25 q30) (ieval q25 q34) _ _ q43 q45 :); (Transfer.tr_arrow _ _ _ _ q46 (@Transfer.tr_eq _ I _ q30 q34 _ q36
          (@Rep.reidx _ I _ q30 q32 q33 q35) q37) :) :); (Transfer.tr_all _ _ (fun ⦃a₂⦄ => ieval q25 q30 = ieval q25 a₂ → q30 = a₂) (fun i ⦃a₂⦄ => q27 (q31.run i) (q32 i) = q27 (q31.run i) a₂ → q32 i = a₂)
          (@Rep.reidx _ _ _ I _ q29 q31) q48 :) :); (Transfer.tr_all _ _ (fun ⦃a₁⦄ => ∀ ⦃a₂ : NSA.Obj.El I⦄, ieval q25 a₁ = ieval q25 a₂ → a₁ = a₂) (fun i ⦃a₁⦄ => ∀ ⦃a₂ : q2 (q13.run (q16.run (q20.run
          (q26.run i))))⦄, q27 i a₁ = q27 i a₂ → a₁ = a₂) q29 q50 :) :); have q53 := (@Transfer.tr_ex q20.stage (Arr I J) (fun i => q2 (q13.run (q16.run (q20.run i))) → q4 (q13.run (q16.run (q20.run i)))) (fun g =>
          ∀ ⦃a₁ a₂ : NSA.Obj.El I⦄, ieval g a₁ = ieval g a₂ → a₁ = a₂) (fun i g => ∀ ⦃a₁ a₂ : q2 (q13.run (q16.run (q20.run i)))⦄, g a₁ = g a₂ → a₁ = a₂) q24 q52 :); have q56 := (fun (q54 : ShelfModel.Sample) => q0 (q14 (q16.run
          (q20.run q54))) (q17 (q20.run q54)) (q21 q54) :); (Transfer.doneBase q20.stage _ (Transfer.finish _ _ q53 q56) :) :); (Transfer.dischargeProof _ _ _ hJ _ (Transfer.tr_fact (IsHFinite J) _ q19) q58 :) :);
          (Transfer.dischargeProof _ _ _ hI _ q15 q60 :) :); (Transfer.dischargeProof _ _ _ h _ q12 q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q62 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q64 :)
        exact Transfer.doneClose _ _ q66); rename_i qc1 qc0; clear I J qc1 qc0 by_hcard h hI hJ; intro I J h hI hJ)
    let e := (Finite.equivFin I).toEmbedding.trans ((Fin.castLEEmb h).trans (Finite.equivFin J).symm.toEmbedding)
    exact ⟨e,e.injective⟩
  let F := MatZ.pick (hp := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (legal_ieval_const g J_1) a) z.G (fun i => g i)
  refine ⟨⟨_,_,Moves.actZ a le_rfl F.transpose,Moves.actZ a le_rfl F,?_⟩⟩
  rw [← Hom.actZ_comp, ← Hom.actZ_id (le_refl z.G)]
  congr 1
  apply MatZ.eq_of_entries; intro i j
  rw [MatZ.pick_comp_entry,MatZ.transpose_entry,MatZ.pick_entry,MatZ.id_entry]
  split <;> split <;> first | rfl | grind [Function.Injective]
