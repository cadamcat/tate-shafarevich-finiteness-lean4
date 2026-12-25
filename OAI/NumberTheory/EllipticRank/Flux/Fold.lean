-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Shade

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open HX.Obj
variable {m : Mill z} {α : Type*} {X Y : m.C.Obj}

/-- Layout, read as a test cut depending on params. -/
structure Mold (m : Mill z) (α : Type*) where
  carrier : m.C.Obj
  cut : α → carrier.Sub

namespace Mold
variable (a b c : Mold m α)

abbrev prod : Mold m α where
  carrier := a.carrier ×ₕ b.carrier
  cut x := (a.cut x).prod (b.cut x)

abbrev pow (I : NSA.Obj.{0}) [z.G.Small I] : Mold m α where
  carrier := a.carrier.pow I
  cut x := (a.cut x).pow I

/-- Can be folded with spellings, so PP noise can move. -/
def Folds : Prop :=
  ∃ f : a.carrier ⟶ₕ b.carrier, f.Surjective ∧ Nonempty (Spell f) ∧
    ∀ x, f.preimage (b.cut x) = a.cut x

namespace Folds

theorem refl : a.Folds a :=
  ⟨_,fun _ y => ⟨y,by simp⟩,⟨.id _⟩,fun x => by ext; simp⟩

variable {a b c}

theorem trans (h : a.Folds b) (k : b.Folds c) : a.Folds c :=
  let ⟨f,s,⟨p⟩,e⟩ := h
  let ⟨g,t,⟨q⟩,w⟩ := k
  ⟨_,t.comp s,⟨q.comp p⟩,fun x => by rw [Hom.preimage_comp,w,e]⟩

theorem prod {d : Mold m α} (h : a.Folds c) (k : b.Folds d) : (a.prod b).Folds (c.prod d) := by
  obtain ⟨f,s,⟨p⟩,e⟩ := h
  obtain ⟨g,t,⟨q⟩,w⟩ := k
  refine ⟨_,?_,⟨(p.comp (Spell.fst ..)).pair (q.comp (.snd ..))⟩,fun x => ?_⟩
  · intro _ z
    obtain ⟨u,hu⟩ := s z.fst
    obtain ⟨v,hv⟩ := t z.snd
    exact ⟨u.pair v,by simp [hu,hv]⟩
  · change Hom.preimage _ ((c.cut _).prod _) = (a.cut _).prod _
    rw [←e,←w]
    ext; simp

variable (a b c)

theorem assoc : ((a.prod b).prod c).Folds (a.prod (b.prod c)) := by
  refine ⟨_,?_,⟨((Spell.fst ..).comp (Spell.fst ..)).pair
    (((Spell.snd ..).comp (Spell.fst ..)).pair (.snd ..))⟩,?_⟩
  · intro _ z; exact ⟨(z.fst.pair z.snd.fst).pair z.snd.snd,by simp⟩
  intro x; ext; simp [Mold.prod,and_assoc]

theorem unassoc : (a.prod (b.prod c)).Folds ((a.prod b).prod c) := by
  refine ⟨_,?_,⟨((Spell.fst ..).pair ((Spell.fst ..).comp (.snd ..))).pair
    ((Spell.snd ..).comp (.snd ..))⟩,?_⟩
  · intro _ z; exact ⟨z.fst.fst.pair (z.fst.snd.pair z.snd),by simp⟩
  intro x; ext; simp [Mold.prod,and_assoc]

open Harp
variable (I J : NSA.Obj.{0}) [z.G.Small I] [z.G.Small J]

theorem split :
    (a.pow (UnionObj I J)).Folds ((a.pow I).prod (a.pow J)) := by
  have : (⊤ : Obs z.G).q.Small (UnionObj I J) :=
    inferInstanceAs (z.G.Small _)
  refine ⟨_,(a.carrier.powSum I J).surjective,⟨?spell⟩,fun x => ?_⟩
  case spell =>
    exact (Spell.pi (hA := by exact fun I_1 => plot_fun fun J r x a_1 => legal_auto a.carrier J)
      (hp := by exact fun I_1 => plot_fun fun J_1 r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Spell.legal_eval J_1) (legal_auto (UnionObj I J) J_1)) (plot_proof fun i => UnionObj.instSmall)) (plot_fun fun J_2 r x a_2 =>
                  legal_auto a.carrier J_2)) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.1.2 ⊕ ρ.1.2) (fun ρ => Sum.inl ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
      (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_1) ‹Plot x›)))
      fun _ => .eval ..).pair (Spell.pi (hA := by exact fun I => plot_fun fun J_1 r x a_1 => legal_auto a.carrier J_1)
      (hp := by exact fun I_1 => plot_fun fun J_1 r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Spell.legal_eval J_1) (legal_auto (UnionObj I J) J_1)) (plot_proof fun i => UnionObj.instSmall)) (plot_fun fun J_2 r x a_2 =>
                  legal_auto a.carrier J_2)) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.2) (fun ρ => ρ.1.1.2 ⊕ ρ.1.2) (fun ρ => Sum.inr ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
      (fun ρ => ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_1) ‹Plot x›)))
      fun _ => .eval ..)
  ext
  have p4l_1 : Legal fun (x : NSA.Obj.El I) => a.carrier := id fun (I_1 : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I_1)) (x : NSA.Obj.El ↑J → NSA.Obj.El I) (a_1 : Plot x) => legal_auto a.carrier J
  have p4l_2 : Legal fun (x_1 : NSA.Obj.El I) => a.cut x := id fun (I_1 : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I_1)) (x_1 : NSA.Obj.El ↑J → NSA.Obj.El I) (a_1 : Plot x_1) => legal_auto (a.cut x) J
  have p4l_3 : Legal fun (x : NSA.Obj.El J) => a.carrier := id fun (I : Probe) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (Arr ↑J_1 ↑I)) (x : NSA.Obj.El ↑J_1 → NSA.Obj.El J) (a_1 : Plot x) => legal_auto a.carrier J_1
  have p4l_4 : Legal fun (x_1 : NSA.Obj.El J) => a.cut x := id fun (I : Probe) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (Arr ↑J_1 ↑I)) (x_1 : NSA.Obj.El ↑J_1 → NSA.Obj.El J) (a_1 : Plot x_1) => legal_auto (a.cut x) J_1
  have p4l_5 : Legal fun (x : NSA.Obj.El (UnionObj I J)) => a.carrier := id fun (I_1 : Probe) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (Arr ↑J_1 ↑I_1)) (x : NSA.Obj.El ↑J_1 → NSA.Obj.El (UnionObj I J)) (a_1 : Plot x) =>
    legal_auto a.carrier J_1
  have p4l_6 : Legal fun (x_1 : NSA.Obj.El (UnionObj I J)) => a.cut x := id fun (I_1 : Probe) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (Arr ↑J_1 ↑I_1)) (x_1 : NSA.Obj.El ↑J_1 → NSA.Obj.El (UnionObj I J)) (a_1 : Plot x_1) => legal_auto
    (a.cut x) J_1
  simp (disch := assumption) [Mold.prod,pow,Sub.pow]
  constructor
  · rintro ⟨h,k⟩ i
    rcases UnionObj.cases i with (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact h _
    · exact k _
  · exact fun h => ⟨fun _ => h _,fun _ => h _⟩

theorem block :
    (a.pow (I ×ᵢ J)).Folds ((a.pow J).pow I) := by
  have : (⊤ : Obs z.G).q.Small (I ×ᵢ J) := inferInstanceAs (z.G.Small _)
  refine ⟨_,(a.carrier.powProd I J).surjective,⟨?spell⟩,fun x => ?_⟩
  case spell => exact Spell.pi (hA := by exact fun I_1 => plot_fun fun J_1 r x a_1 => legal_auto (Obj.pow a.carrier J) J_1) (hp := by exact fun I_1 => plot_fun fun J_1 r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Spell.legal_pi J_1) (legal_auto J J_1)) (legal_auto (pow a (I ×ᵢ J)).carrier J_1)) (plot_fun fun J_2 r x a_2 => legal_auto a.carrier J_2)) (plot_proof fun i => ‹Scale.Small z.G J›)) (plot_fun fun J_2 r x_1 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval J_2) (legal_auto (I ×ᵢ J) J_2)) (plot_proof fun i => Scale.instSmallProdObj)) (plot_fun fun J_3 r x a_3 => legal_auto a.carrier J_3)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))) ‹Plot x_1›)))) (plot_fun fun J_2 r x_1 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (Spell.legal_eval J_2) (legal_auto (I ×ᵢ J) J_2)) (plot_proof fun i => Scale.instSmallProdObj)) (plot_fun fun J_3 r x a_3 => legal_auto a.carrier J_3)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))) ‹Plot x_1›)))) (plot_proof fun i I => plot_fun fun J_2 r x a_2 => legal_auto a.carrier J_2)) (plot_proof fun i I_2 => plot_fun fun J_2 r x_1 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (Spell.legal_eval J_2) (legal_auto (I ×ᵢ J) J_2)) (plot_proof fun i => Scale.instSmallProdObj)) (plot_fun fun J_3 r x a_3 => legal_auto a.carrier J_3)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) (x i)) J_2) ‹Plot x_1›)))) fun _ => Spell.pi (hA := by exact fun I => plot_fun fun J_1 r x a_1 => legal_auto a.carrier J_1) (hp := by rename_i p4_1 p4_2 p4_3; exact fun I_1 => plot_fun fun J_1 r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Spell.legal_eval J_1) (legal_auto (I ×ᵢ J) J_1)) (plot_proof fun i => Scale.instSmallProdObj)) (plot_fun fun J_2 r x a_2 => legal_auto a.carrier J_2)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) p4_3) J_1) ‹Plot x›))) fun _ => .eval ..
  ext
  have p4l_1 : Legal fun (x : NSA.Obj.El I) => Obj.pow a.carrier J := id fun (I_1 : Probe) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (Arr ↑J_1 ↑I_1)) (x : NSA.Obj.El ↑J_1 → NSA.Obj.El I) (a_1 : Plot x) => legal_auto
    (Obj.pow a.carrier J) J_1
  have p4l_2 : Legal fun (x_1 : NSA.Obj.El I) => Sub.pi fun (x_2 : NSA.Obj.El J) => a.cut x := id fun (I_1 : Probe) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (Arr ↑J_1 ↑I_1)) (x_1 : NSA.Obj.El ↑J_1 → NSA.Obj.El I) (a_1 : Plot x_1) =>
    legal_auto (Sub.pi fun (x_2 : NSA.Obj.El J) => a.cut x) J_1
  have p4l_3 : Legal fun (x : NSA.Obj.El J) => a.carrier := id fun (I : Probe) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (Arr ↑J_1 ↑I)) (x : NSA.Obj.El ↑J_1 → NSA.Obj.El J) (a_1 : Plot x) => legal_auto a.carrier J_1
  have p4l_4 : Legal fun (x_1 : NSA.Obj.El J) => a.cut x := id fun (I : Probe) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (Arr ↑J_1 ↑I)) (x_1 : NSA.Obj.El ↑J_1 → NSA.Obj.El J) (a_1 : Plot x_1) => legal_auto (a.cut x) J_1
  have p4l_5 : Legal fun (x : NSA.Obj.El (ProdObj I J)) => a.carrier := id fun (I_1 : Probe) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (Arr ↑J_1 ↑I_1)) (x : NSA.Obj.El ↑J_1 → NSA.Obj.El (ProdObj I J)) (a_1 : Plot x) =>
    legal_auto a.carrier J_1
  have p4l_6 : Legal fun (x_1 : NSA.Obj.El (ProdObj I J)) => a.cut x := id fun (I_1 : Probe) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (Arr ↑J_1 ↑I_1)) (x_1 : NSA.Obj.El ↑J_1 → NSA.Obj.El (ProdObj I J)) (a_1 : Plot x_1) => legal_auto
    (a.cut x) J_1
  simp (disch := assumption) [pow,Sub.pow]
  constructor
  · intro h z
    rw [← ipair_eta z]; exact h _ _
  · exact fun h _ _ => h _

variable {I J}
theorem rename (eq : hcard I = hcard J) :
    (a.pow I).Folds (a.pow J) := by
  have i := z.G.small_hFinite I
  have j := z.G.small_hFinite J
  obtain ⟨e⟩ : Nonempty (HEquiv I J) := by
    (suffices q0 : ∀ {I : Type}, Finite I → ∀ {J : Type}, Finite J → Nat.card I = Nat.card J → Nonempty (I ≃ J) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q30 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q28 := (fun (q7 : ShelfModel.Sample → Type)
          (q8 : Rep q5.stage J q7) => have q9 := (Transfer.tr_fact (IsHFinite J) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ q7 (@Transfer.Prog.models_empty _) q8)) :); have q27 := (fun
          (q10 : Reidx q5.stage) (q11 : ∀ (i : ShelfModel.Sample), Finite (q7 (q10.run i))) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q10.run i)))
          (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q5) q10) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ J _ (fun i => q7 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q8 q10) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 J) _ q14 :); have q16 := (Transfer.tr_eq _ _
          (hcard I) (hcard J) _ _ q13 q15 :); have q26 := (fun (q17 : Reidx q10.stage) (q18 : ∀ (i : ShelfModel.Sample), Nat.card (q2 (q5.run (q10.run (q17.run i)))) = Nat.card (q7 (q10.run (q17.run i)))) =>
          have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q10.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q17) :);
          have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q7 (q10.run (q17.run i))) q19 (Rep.reidx (Rep.reidx q8 q10) q17) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 ≃ ρ.2) _ _ q20 :); have q24 := (fun (q22 : ShelfModel.Sample) => q0 (q6 (q10.run (q17.run q22))) (q11 (q17.run q22)) (q18 q22) :); have q25 := (Transfer.finish _ _ (Transfer.tr_nonempty (HEquiv I J) _ q21) q24 :);
          (Transfer.doneBase q17.stage _ q25 :) :); (Transfer.dischargeProof _ _ _ eq _ q16 q26 :) :); (Transfer.dischargeProof _ _ _ j _ q9 q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage (Type 1) Type) q28 :) :);
          (Transfer.dischargeProof _ _ _ i _ q4 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q31 :)
        exact Transfer.doneClose _ _ q33); rename_i qc1 qc0; clear! I J qc1 qc0 rename eq i j; intro I i J j eq)
    exact ⟨(Finite.equivFin I).trans ((finCongr eq).trans (Finite.equivFin J).symm)⟩
  refine ⟨_,(a.carrier.repow e).surjective,⟨?spell⟩,fun x => ?_⟩
  case spell => exact Spell.pi (hA := by exact fun I => plot_fun fun J_1 r x a_1 => legal_auto a.carrier J_1) (hp := by exact fun I_1 => plot_fun fun J_1 r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Spell.legal_eval J_1) (legal_auto I J_1)) (plot_proof fun i => ‹Scale.Small z.G I›)) (plot_fun fun J r x a_2 => legal_auto a.carrier J)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv J I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) I) (hsymm e)) J_1) ‹Plot x›))) fun _ => .eval ..
  ext
  have p4l_1 : Legal fun (x : NSA.Obj.El J) => a.carrier := id fun (I : Probe) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (Arr ↑J_1 ↑I)) (x : NSA.Obj.El ↑J_1 → NSA.Obj.El J) (a_1 : Plot x) => legal_auto a.carrier J_1
  have p4l_2 : Legal fun (x_1 : NSA.Obj.El J) => a.cut x := id fun (I : Probe) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (Arr ↑J_1 ↑I)) (x_1 : NSA.Obj.El ↑J_1 → NSA.Obj.El J) (a_1 : Plot x_1) => legal_auto (a.cut x) J_1
  have p4l_3 : Legal fun (x : NSA.Obj.El I) => a.carrier := id fun (I_1 : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I_1)) (x : NSA.Obj.El ↑J → NSA.Obj.El I) (a_1 : Plot x) => legal_auto a.carrier J
  have p4l_4 : Legal fun (x_1 : NSA.Obj.El I) => a.cut x := id fun (I_1 : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I_1)) (x_1 : NSA.Obj.El ↑J → NSA.Obj.El I) (a_1 : Plot x_1) => legal_auto (a.cut x) J
  simp (disch := assumption) [pow,Sub.pow]
  constructor
  · intro h t
    simpa using h (e t)
  · exact fun h _ => h _

end Folds
