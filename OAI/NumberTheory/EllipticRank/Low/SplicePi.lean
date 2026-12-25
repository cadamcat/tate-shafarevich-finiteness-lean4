-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Cable
public import OAI.NumberTheory.RankCircuits.HX.WirePi
public import OAI.NumberTheory.RankCircuits.NSA.RSumMore

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

theorem topSmall {G : Scale} {I : NSA.Obj} [h : G.Small I] : (⊤ : Obs G).q.Small I := h

attribute [local instance] topSmall

namespace Cable
variable {r : Reel}

/-- Force underlying wire defeq. -/
def force (a : Cable r) (w : r.K.Wire) (e : a.w = w) : Cable r :=
  ⟨w,a.J,e ▸ a.plug⟩

theorem force_eq (a : Cable r) (w) (e : a.w = w) : a.force w e = a := by
  subst w; rfl

theorem legal_force : Legal (@force r) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Cable r), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → r.K.Wire), Plot x_1 → ∀ (x_2 : ∀ (i : NSA.Obj.El ↑I), (x i).w = x_1 i), Plot x_2 → Plot fun i => force (x i) (x_1 i) (x_2 i) from fun I =>
    plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun fun J_2 r_3 x_2 a => h J_2 (fun j => x (ieval r_2 (ieval r_3 j))) (Plot.reindex (Plot.reindex ‹Plot x› r_2) r_3) (fun j => x_1 (ieval r_3 j))
    (Plot.reindex ‹Plot x_1› r_3) x_2 ‹Plot x_2›
  refine fun P a ha w hw e he => (?_ : Plot fun i => force (a i) (w i) (e i))
  simpa only [force_eq] using ha

def icast (A B : NSA.Obj.{0}) (e : A = B) (x : A) : B :=
  Transfer.Prog.read ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // (delta% (delta% ρ.1).2) = (delta% ρ.2) }) × (delta% (delta% (delta% ρ.1).1).2)) (fun
    (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // (delta% (delta% ρ.1).2) = (delta% ρ.2) }) × (delta% (delta% (delta% ρ.1).1).2)) => (delta% (delta% (delta% ρ.1).1).2)) (fun
    (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // (delta% (delta% ρ.1).2) = (delta% ρ.2) }) × (delta% (delta% (delta% ρ.1).1).2)) => cast (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
         ρ.1.2 = ρ.2) hpb0.fst))) : ∀ (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // (delta% (delta% ρ.1).2) = (delta% ρ.2) }) × (delta% (delta% (delta% ρ.1).1).2)), (delta% (delta% (delta% (delta% ρ.1).1).1).2) = (delta% (delta% (delta% ρ.1).1).2)) ρ) (delta% ρ.2)) (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // (delta% (delta% ρ.1).2) = (delta% ρ.2) } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // (delta% (delta% ρ.1).2) = (delta% ρ.2) }) => (delta% (delta% (delta% ρ.1).1).2)) A (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => (delta% (delta% ρ.1).2) = (delta% ρ.2)) (A = B) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) B) e) x) B (by
      (set_option backward.isDefEq.respectTransparency false in
       have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q19 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 B q4) => have q17 := (fun (q6 : Reidx q1)
         (q7 : ∀ (i : ShelfModel.Sample), q2 (q6.run i) = q4 (q6.run i)) => have q15 := (fun (q8 : Reidx q6.stage) (q9 : (i : ShelfModel.Sample) → q2 (q6.run (q8.run i))) (q10 : Rep q8.stage x q9) =>
         have q12 := (@Transfer.Prog.models_assumeProof q8.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 = ρ.2) (A = B) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) B) e (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q8.run i))⟩, q4 (q6.run (q8.run i))⟩) (fun (q11 : ShelfModel.Sample) => q7 (q8.run q11))
         (@Transfer.Prog.models_push _ _ _ _ _ B _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ A _ (Rep.reidx q3 q6) q8)) (@Rep.reidx _ _ _ B _
         (@Rep.reidx q1 _ _ B q4 q5 q6) q8)) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ x _ q9 q12 q10 :); have q14 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => cast ρ.1.2 ρ.2) _ B _ q13 (Rep.reidx
         (Rep.reidx q5 q6) q8) :); (Transfer.doneBase q8.stage _ q14 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q6) q15 :) :); (Transfer.dischargeProof _ _ _ e _ (Transfer.tr_eq _ _ _ _ _ _ q3 q5) q17 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q21 :)
       exact Transfer.doneClose _ _ q23))

theorem icast_back {A B : NSA.Obj.{0}} (e : A = B) (x : A) :
    icast B A e.symm (icast A B e x) = x := by
  subst B; (suffices q0 : ∀ {A : Type} (capture capture_1 : A = A) (x : A), cast (icast._proof_1 ⟨⟨⟨⟨PUnit.unit, A⟩, A⟩, capture⟩, cast (icast._proof_1 ⟨⟨⟨⟨PUnit.unit, A⟩, A⟩, capture_1⟩, x⟩) x⟩) (cast (icast._proof_1
              ⟨⟨⟨⟨PUnit.unit, A⟩, A⟩, capture_1⟩, x⟩) x) = x from (by
               set_option backward.isDefEq.respectTransparency false in
               have q22 := @Eq.refl Obj A
               let q23 := icast A A q22 x
               let q26 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) A
               have q38 := fun (q12 : ShelfModel.Stage) => have q36 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q12 A q13) => have q34 := (fun (q15 : ShelfModel.Sample → Type) (q16 : Rep q12 A q15) => have q32 := (fun
                 (q17 : Reidx q12) (q18 : ∀ (i : ShelfModel.Sample), q13 (q17.run i) = q15 (q17.run i)) => have q30 := (fun (q19 : Reidx q17.stage) (q20 : (i : ShelfModel.Sample) → q13 (q17.run (q19.run i))) (q21 : Rep q19.stage q23 q20) =>
                 have q25 := (fun (q24 : ShelfModel.Sample) => q18 (q19.run q24) :); have q27 := (@Transfer.Prog.models_assumeProof q19.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 = ρ.2) (A = A) q26 (Eq.symm
                 (@Eq.refl Obj A)) (fun i => ⟨⟨PUnit.unit, q13 (q17.run (q19.run i))⟩, q15 (q17.run (q19.run i))⟩) q25 (@Transfer.Prog.models_push _ _ _ _ _ A _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _
                 (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ A _ (Rep.reidx q14 q17) q19)) (@Rep.reidx _ _ _ A _ (@Rep.reidx q12 _ _ A q15 q16 q17) q19)) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                 ρ.1.1.2) A _ q23 _ q20 q27 q21 :); have q29 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => cast ρ.1.2 ρ.2) _ A _ q28 (Rep.reidx (Rep.reidx q16 q17) q19) :); (Transfer.doneBase q19.stage _ q29 :) :);
                 (Transfer.discharge _ _ _ _ _ (Rep.reidx q14 q17) q30 :) :); (Transfer.dischargeProof _ _ _ (Eq.symm (@Eq.refl Obj A)) _ (Transfer.tr_eq _ _ _ _ _ _ q14 q16) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _
                 (@Transfer.tr_std q12 (Type 1) Type) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 1) Type) q36 :)
               have q65 := fun (q42 : ShelfModel.Stage) => have q63 := (fun (q43 : ShelfModel.Sample → Type) (q44 : Rep q42 A q43) => have q61 := (fun (q45 : ShelfModel.Sample → Type) (q46 : Rep q42 A q45) => have q59 := (fun
                 (q47 : Reidx q42) (q48 : ∀ (i : ShelfModel.Sample), q43 (q47.run i) = q45 (q47.run i)) => have q57 := (fun (q49 : Reidx q47.stage) (q50 : (i : ShelfModel.Sample) → q43 (q47.run (q49.run i))) (q51 : Rep q49.stage x q50) =>
                 have q53 := (fun (q52 : ShelfModel.Sample) => q48 (q49.run q52) :); have q54 := (@Transfer.Prog.models_assumeProof q49.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 = ρ.2) (A = A) q26 rfl (fun i =>
                 ⟨⟨PUnit.unit, q43 (q47.run (q49.run i))⟩, q45 (q47.run (q49.run i))⟩) q53 (@Transfer.Prog.models_push _ _ _ _ _ A _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty _)
                 (@Rep.reidx _ _ _ A _ (Rep.reidx q44 q47) q49)) (@Rep.reidx _ _ _ A _ (@Rep.reidx q42 _ _ A q45 q46 q47) q49)) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ x _ q50 q54 q51 :);
                 have q56 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => cast ρ.1.2 ρ.2) _ A _ q55 (Rep.reidx (Rep.reidx q46 q47) q49) :); (Transfer.doneBase q49.stage _ q56 :) :); (Transfer.discharge _ _ _ _ _
                 (Rep.reidx q44 q47) q57 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q44 q46) q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 (Type 1) Type) q61 :) :);
                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 (Type 1) Type) q63 :)
               have q70 := Eq.symm q22
               have q86 := fun (q1 : ShelfModel.Stage) => have q84 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q82 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
                 have q6 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q3 q4) (Rep.reidx q3 q4) :); have q80 := (fun (q7 : Reidx q4.stage) (q8 : ∀ (i : ShelfModel.Sample), q2 (q4.run (q7.run i)) = q2 (q4.run (q7.run i))) => have q78 := (fun
                 (q9 : Reidx q7.stage) (q10 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q9.run i)))) (q11 : Rep q9.stage x q10) => have q40 := (fun (q39 : ShelfModel.Sample) => q5 (q7.run (q9.run q39)) :);
                 have q41 := (@Transfer.Prog.models_assumeProof q9.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 = ρ.2) (A = A) q26 (Eq.symm (@Eq.refl Obj A)) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q7.run (q9.run i)))⟩, q2
                 (q4.run (q7.run (q9.run i)))⟩) q40 (@Transfer.Prog.models_push _ _ _ _ _ A _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ A _ (Rep.reidx
                 (Rep.reidx q3 q4) q7) q9)) (@Rep.reidx _ _ _ A _ (Rep.reidx (Rep.reidx q3 q4) q7) q9)) :); have q67 := (@Transfer.Prog.models_assumeProof q9.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 = ρ.2) (A = A) q26 rfl
                 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q7.run (q9.run i)))⟩, q2 (q4.run (q7.run (q9.run i)))⟩) (fun (q66 : ShelfModel.Sample) => q8 (q9.run q66)) (@Transfer.Prog.models_push _ _ _ _ _ A _ _ (@Transfer.Prog.models_push _
                 (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ A _ (Rep.reidx (Rep.reidx q3 q4) q7) q9)) (@Rep.reidx _ _ _ A _ (Rep.reidx (Rep.reidx q3 q4) q7) q9)) :); have q68 := (Transfer.Prog.models_push _
                 (fun ρ => ρ.1.1.2) A _ x _ q10 q67 q11 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q65) _ q68 :); have q71 := (@Transfer.Prog.models_push q9.stage
                 ({ ρ : (_ : (_ : PUnit.{1}) × Type) × Type // ρ.1.2 = ρ.2 }) (fun ρ => ρ.1.1.2) A (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 = ρ.2) (A = A) q26 q70) q23 (fun i => ⟨⟨⟨PUnit.unit, q2
                 (q4.run (q7.run (q9.run i)))⟩, q2 (q4.run (q7.run (q9.run i)))⟩, q5 (q7.run (q9.run i))⟩) (fun (i : ShelfModel.Sample) => cast (Sigma.mk (β := fun
                 (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Eq (α := Type) ρ.1.2 ρ.2 }) => ρ.1.1.2) ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q4.run (q7.run
                 (q9.run i))))) (q2 (q4.run (q7.run (q9.run i)))), q8 (q9.run i)⟩ (q10 i)).1.2 (q10 i)) q41 q69 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q71 :); have q73 := (Transfer.tr_eq _ _
                 (icast A A q70 q23) _ _ _ q72 q11 :); have q76 := (fun (q74 : ShelfModel.Sample) => q0 (q5 (q7.run (q9.run q74))) (q8 (q9.run q74)) (q10 q74) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q73 q76) :) :);
                 (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q4) q7) q78 :) :); (Transfer.dischargeProof _ _ _ (id (@Eq.refl Obj A)) _ q6 q80 :) :); (Transfer.dischargeProof _ _ _ (id (Eq.symm (@Eq.refl Obj A))) _
                 (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q84 :)
               exact Transfer.doneClose _ _ q86); clear A x; intro A capture capture x); rfl

variable {I : NSA.Obj.{0}} (a : I → Cable r)

section Valid

variable [r.L.Small I]

abbrev strips : I ⟶ᵢ fixed (Type) :=
  opack (fun i => (a i).J)

theorem strips_eq (ha : Legal a) (i : I) : strips a i = (a i).J :=
  opack_apply (by exact fun I_1 => plot_fun fun J r_1 x a_1 => Plot.app (legal_J J) (Plot.app (ha J) ‹Plot x›)) i

def fabric (_ha : Legal a) : NSA.Obj.{0} := ISigma (strips a)

instance fabric_small (ha : Legal a) : r.L.Small (fabric a ha) := by
  have (i : I) : r.L.Small (strips a i) := strips_eq a ha i ▸ (a i).small
  unfold fabric
  infer_instance

theorem legal_fabric :
    Legal (fun I [r.L.Small I] => @fabric r I) := by unfold fabric strips; exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun fun J_2 r_3 x_2 a => plot_fun fun J_3 r_4 x_3 a => Transfer.Prog.plot_readType
                                                       ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Type)) (fun ρ => Sigma ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Type) (Transfer.Prog.plot_push PUnit.{1} (fun ρ =>
      Type) (legal_auto Transfer.Prog.empty J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (plot_opack
      (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (legal_auto (fixed Type) J_3) (plot_fun fun J_4 r_5 x_4 a =>
      Plot.app (legal_J J_4) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4)))) ‹Plot x_4›))))

def locate (ha : Legal a) (i : I) (j : (a i).J) : fabric a ha :=
  ISigma.mk i (icast _ _ (strips_eq a ha i).symm j)

theorem legal_locate : Legal (@locate r) := by unfold locate strips; exact fun (I : Probe) => plot_fun fun (J : Probe) (r_1 : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → Obj) (a : Plot x) => plot_fun fun (J_1 : Probe) (r_2 : NSA.Obj.El
                                                 (↑J_1 ⟶ᵢ ↑J)) (x_1 : (j : NSA.Obj.El ↑J_1) → NSA.Obj.El (x (ieval r_2 j)) → Cable r) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_3 : NSA.Obj.El (↑J_2 ⟶ᵢ ↑J_1))
                                                 (x_2 : ∀ (j : NSA.Obj.El ↑J_2), Scale.Small r.L (x (ieval r_2 (ieval r_3 j)))) (a : Plot x_2) => plot_fun fun (J_3 : Probe) (r_4 : NSA.Obj.El (↑J_3 ⟶ᵢ ↑J_2))
                                                 (x_3 : ∀ (j : NSA.Obj.El ↑J_3), Legal (x_1 (ieval r_3 (ieval r_4 j)))) (a : Plot x_3) => plot_fun fun (J_4 : Probe) (r_5 : NSA.Obj.El (↑J_4 ⟶ᵢ ↑J_3)) (x_4 : (j : NSA.Obj.El ↑J_4) → NSA.Obj.El
                                                 (x (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 j)))))) (a : Plot x_4) => plot_fun fun (J_5 : Probe) (r_6 : NSA.Obj.El (↑J_5 ⟶ᵢ ↑J_4)) (x_5 : (j : NSA.Obj.El ↑J_5) → NSA.Obj.El (x_1 (ieval r_3
                                                 (ieval r_4 (ieval r_5 (ieval r_6 j)))) (x_4 (ieval r_6 j))).J) (a : Plot x_5) => Transfer.Prog.plot_read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Type)) × ρ.1.2) × ρ.1.2 ρ.2) (fun
                                                 (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Type)) × ρ.1.2) × ρ.1.2 ρ.2) => Sigma ρ.1.1.2) (fun (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Type)) × ρ.1.2) × ρ.1.2 ρ.2) =>
                                                 ⟨ρ.1.2, ρ.2⟩) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Type)) × ρ.1.2) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Type)) × ρ.1.2) => ρ.1.2 ρ.2)
  (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Type)) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Type)) => ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → Type)
  (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (legal_auto Transfer.Prog.empty J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app
  (legal_ieval_const r_4 J_5) (Plot.app (legal_ieval_const r_5 J_5) (Plot.app (legal_ieval_const r_6 J_5) (plot_id J_5)))))))) (plot_opack (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
  (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (Plot.app (legal_ieval_const r_5 J_5) (Plot.app (legal_ieval_const r_6 J_5) (plot_id J_5))))))) (legal_auto (fixed Type) J_5) (plot_fun fun (J_6 : Probe) (r_7 : NSA.Obj.El
  (↑J_6 ⟶ᵢ ↑J_5)) (x_6 : (j : NSA.Obj.El ↑J_6) → NSA.Obj.El (x (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 j)))))))) (a : Plot x_6) => Plot.app (legal_J J_6) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_1› J_6) (Plot.app
  (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (Plot.app (legal_ieval_const r_6 J_6) (Plot.app (legal_ieval_const r_7 J_6) (plot_id J_6))))))) ‹Plot x_6›)))) (Plot.app
  (Plot.asLegal ‹Plot x_4› J_5) (Plot.app (legal_ieval_const r_6 J_5) (plot_id J_5))))
  (Transfer.Prog.plot_read ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // ρ.1.2 = ρ.2 }) × ρ.1.1.2) (fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // ρ.1.2 = ρ.2 }) × ρ.1.1.2) => ρ.1.1.2) (fun
     (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // ρ.1.2 = ρ.2 }) × ρ.1.1.2) => cast ((fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // ρ.1.2 = ρ.2 }) × ρ.1.1.2) => ρ.1.2) ρ) ρ.2)
     (Transfer.Prog.plot_push { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // ρ.1.2 = ρ.2 } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // ρ.1.2 = ρ.2 }) => ρ.1.1.2) (Transfer.Prog.plot_assumeProof ((_ : (_ : PUnit.{1}) × Type) × Type)
    (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 = ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
    (legal_auto Transfer.Prog.empty J_5) (Plot.app (legal_J J_5) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (Plot.app (legal_ieval_const r_5 J_5) (Plot.app
    (legal_ieval_const r_6 J_5) (plot_id J_5)))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_5) (Plot.app (legal_ieval_const r_6 J_5) (plot_id J_5)))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_5) (Plot.app
    (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (Plot.app (legal_ieval_const r_5 J_5) (Plot.app (legal_ieval_const r_6 J_5)
    (plot_id J_5)))))))) (legal_auto (fixed Type) J_5)) (plot_opack (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (Plot.app
    (legal_ieval_const r_5 J_5) (Plot.app (legal_ieval_const r_6 J_5) (plot_id J_5))))))) (legal_auto (fixed Type) J_5) (plot_fun fun (J_6 : Probe) (r_7 : NSA.Obj.El (↑J_6 ⟶ᵢ ↑J_5)) (x_6 : (j : NSA.Obj.El ↑J_6) → NSA.Obj.El (x (ieval r_2
    (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 j)))))))) (a : Plot x_6) => Plot.app (legal_J J_6) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_1› J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6)
    (Plot.app (legal_ieval_const r_5 J_6) (Plot.app (legal_ieval_const r_6 J_6) (Plot.app (legal_ieval_const r_7 J_6) (plot_id J_6))))))) ‹Plot x_6›)))) (Plot.app (Plot.asLegal ‹Plot x_4› J_5) (Plot.app (legal_ieval_const r_6 J_5)
    (plot_id J_5)))))) ‹Plot x_5›)))

def comb (ha : Legal a) (i : I) :
    r.K.Arr (Knobs.pi fun _ : fabric a ha => r.tape.wire)
      (Knobs.pi fun _ : (a i).J => r.tape.wire) :=
  Knobs.tuple fun j => Knobs.eval _ (locate a ha i j)

theorem legal_comb : Legal (@comb r) := by unfold comb; exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun fun J_2 r_3 x_2 a => plot_fun fun J_3 r_4 x_3 a => plot_fun fun J_4 r_5 x_4 a => Plot.app (Plot.app
                                             (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_tuple J_4) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J_4) (Plot.app (Plot.app (Plot.app (Plot.app (legal_fabric J_4) (Plot.app
                                             (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4)
                                             (plot_id J_4))))))) (plot_proof fun i => x_2 (ieval r_4 (ieval r_5 i)))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4)
                                             (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4)))))) (plot_proof fun i => x_3 (ieval r_5 i)))) (plot_proof fun i => r.K.arity)) (plot_fun fun J_5 r_6 x_5 a => legal_auto r.tape.wire J_5)))
                                             (Plot.app (legal_J J_4) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4)
                                             (plot_id J_4))))) ‹Plot x_4›))) (plot_proof fun i => r.K.arity)) (plot_fun fun J r_6 x a => legal_auto r.tape.wire J)) (plot_fun fun J_5 r_6 x_5 a => Plot.app (Plot.app (Plot.app (Plot.app
  (Knobs.Coherent.legal_eval J_5) (Plot.app (Plot.app (Plot.app (Plot.app (legal_fabric J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app
  (legal_ieval_const r_4 J_5) (Plot.app (legal_ieval_const r_5 J_5) (Plot.app (legal_ieval_const r_6 J_5) (plot_id J_5)))))))) (plot_proof fun i => x_2 (ieval r_4 (ieval r_5 (ieval r_6 i))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_5)
  (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (Plot.app (legal_ieval_const r_5 J_5) (Plot.app (legal_ieval_const r_6 J_5) (plot_id J_5))))))) (plot_proof fun i => x_3 (ieval r_5 (ieval r_6 i))))) (plot_proof
  fun i => r.K.arity)) (plot_fun fun J_6 r_7 x_6 a => legal_auto r.tape.wire J_6)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_locate J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r_2 J_5)
  (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (Plot.app (legal_ieval_const r_5 J_5) (Plot.app (legal_ieval_const r_6 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app
  (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (Plot.app (legal_ieval_const r_5 J_5) (Plot.app (legal_ieval_const r_6 J_5) (plot_id J_5))))))) (plot_proof fun i => x_2 (ieval r_4 (ieval r_5 (ieval r_6 i))))) (plot_proof
  fun i => x_3 (ieval r_5 (ieval r_6 i)))) (Plot.app (Plot.asLegal ‹Plot x_4› J_5) (Plot.app (legal_ieval_const r_6 J_5) (plot_id J_5)))) ‹Plot x_5›))

def stitched (ha : Legal a) : Cable r :=
  ⟨Knobs.pi (fun i => (a i).w), fabric a ha,
    Knobs.tuple fun i => (a i).plug.comp (comb a ha i)⟩

theorem legal_stitched : Legal (@stitched r) := by unfold stitched; exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun fun J_2 r_3 x_2 a => plot_fun fun J_3 r_4 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app
  (legal_mk J_3) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3)
  (plot_id J_3)))))) (plot_proof fun i => r.K.arity)) (plot_fun fun J_4 r_5 x_4 a => Plot.app (legal_w J_4) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4)
  (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))) ‹Plot x_4›)))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_fabric J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app
  (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (plot_proof fun i => x_2 (ieval r_4 i))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app
  (legal_ieval_const r_4 J_3) (plot_id J_3))))) (plot_proof fun i => x_3 i))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_tuple J_3) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J_3) (Plot.app (Plot.app
  (Plot.app (Plot.app (legal_fabric J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (plot_proof fun i => x_2
  (ieval r_4 i))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (plot_proof fun i => x_3 i))) (plot_proof fun i => r.K.arity)) (plot_fun
  fun J_4 r_5 x_4 a => legal_auto r.tape.wire J_4))) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (plot_proof
  fun i => r.K.arity)) (plot_fun fun J_4 r_5 x_4 a => Plot.app (legal_w J_4) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4)
  (plot_id J_4))))) ‹Plot x_4›))) (plot_fun fun J_4 r_5 x_4 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_comp J_4) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J_4) (Plot.app (Plot.app (Plot.app
  (Plot.app (legal_fabric J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4)))))))
  (plot_proof fun i => x_2 (ieval r_4 (ieval r_5 i)))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4)
                                                              (plot_id J_4)))))) (plot_proof fun i => x_3 (ieval r_5 i)))) (plot_proof fun i => r.K.arity)) (plot_fun fun J_5 r_6 x_5 a => legal_auto r.tape.wire J_5))) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J_4) (Plot.app (legal_J J_4) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))) ‹Plot x_4›))) (plot_proof fun i => r.K.arity)) (plot_fun fun J r_6 x a => legal_auto r.tape.wire J))) (Plot.app (legal_w J_4) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))) ‹Plot x_4›))) (Plot.app (legal_plug J_4) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))) ‹Plot x_4›))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comb J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4)))))) (plot_proof fun i => x_2 (ieval r_4 (ieval r_5 i)))) (plot_proof fun i => x_3 (ieval r_5 i))) ‹Plot x_4›)))) (plot_proof fun i => fabric_small (x_1 (ieval r_3 (ieval r_4 i))) (x_3 i))

set_option maxRecDepth 100000 in
theorem stitched_edge (ha : Legal a) (Z) :
    (stitched a ha).edge Z = Zone.pi (fun i => (a i).edge Z) := by
  dsimp only [edge,stitched]
  ext y
  rw [Zone.mem_image, Zone.mem_pi (hW := by exact fun I_1 => plot_fun fun J r_1 x a_1 => Plot.app (legal_w J) (Plot.app (ha J) ‹Plot x›))
    (hU := by exact fun I_1 => plot_fun fun J r_1 x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_image J) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J) (Plot.app (legal_J J) (Plot.app (ha J) ‹Plot x›))) (plot_proof
                fun i => r.K.arity)) (plot_fun fun J_1 r_2 x_1 a => legal_auto r.tape.wire J_1))) (Plot.app (legal_w J) (Plot.app (ha J) ‹Plot x›))) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_pi J) (Plot.app (legal_J J) (Plot.app
                (ha J) ‹Plot x›))) (plot_proof fun i => edge._proof_1 (a (x i)))) (plot_fun fun J_1 r_2 x_1 a => legal_auto r.tape.wire J_1)) (plot_fun fun J_1 r_2 x_1 a => legal_auto Z J_1))) (Plot.app (legal_plug J) (Plot.app
    (ha J) ‹Plot x›)))]
  constructor
  · rintro ⟨x,hx,rfl⟩ i
    rw [Pin.eval_act_tuple (hW := by exact fun I_1 => plot_fun fun J r_1 x a_1 => Plot.app (legal_w J) (Plot.app (ha J) ‹Plot x›))
      (hf := by exact fun I_1 => plot_fun fun J r_1 x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_comp J) (legal_auto (Knobs.pi fun x => r.tape.wire) J)) (Plot.app (Plot.app (Plot.app
                  (Knobs.Coherent.legal_pi J) (Plot.app (legal_J J) (Plot.app (ha J) ‹Plot x›))) (plot_proof fun i => r.K.arity)) (plot_fun fun J_1 r_2 x_1 a => legal_auto r.tape.wire J_1))) (Plot.app (legal_w J) (Plot.app
                  (ha J) ‹Plot x›))) (Plot.app (legal_plug J) (Plot.app (ha J) ‹Plot x›))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comb J) (legal_auto I J)) (ha J)) (plot_proof fun i => ‹Scale.Small r.L I›)) (plot_proof
      fun i => ha)) ‹Plot x›)), HX.act_comp, Zone.mem_image]
    refine ⟨_, ?_,rfl⟩
    rw [Zone.mem_pi (hW := by exact fun I => plot_fun fun J r_1 x a => legal_auto r.tape.wire J) (hU := by exact fun I => plot_fun fun J r_1 x a => legal_auto Z J)]
    intro j
    rw [comb,Pin.eval_act_tuple (hW := by exact fun I => plot_fun fun J r_1 x a => legal_auto r.tape.wire J)
      (hf := by exact fun I_1 => plot_fun fun J r_1 x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_eval J) (legal_auto (fabric a ha) J)) (plot_proof fun i => r.K.arity)) (plot_fun fun J_1 r_2 x a =>
                  legal_auto r.tape.wire J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_locate J) (legal_auto I J)) (ha J)) (plot_proof fun i => ‹Scale.Small r.L I›)) (plot_proof fun i => ha))
      (legal_auto i J)) ‹Plot x›)),Pin.act_eval]
    exact Zone.eval_mem hx _
  · intro h
    obtain ⟨x,hx,b⟩ := Zone.lift_image (hA := by exact fun I_1 => plot_fun fun J r_1 x a_1 => Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J) (Plot.app (legal_J J) (Plot.app (ha J) ‹Plot x›))) (plot_proof fun i => r.K.arity))
                                                   (plot_fun fun J_1 r_2 x_1 a => legal_auto r.tape.wire J_1)) (hB := by exact fun I_1 => plot_fun fun J r_1 x a_1 => Plot.app (legal_w J) (Plot.app (ha J) ‹Plot x›))
      (hU := by exact fun I_1 => plot_fun fun J r_1 x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_pi J) (Plot.app (legal_J J) (Plot.app (ha J) ‹Plot x›))) (plot_proof fun i => reelSmall)) (plot_fun fun J_1 r_2 x_1 a =>
                  legal_auto r.tape.wire J_1)) (plot_fun fun J_1 r_2 x_1 a => legal_auto Z J_1)) (hf := by exact fun I_1 => plot_fun fun J r_1 x a_1 => Plot.app (legal_plug J) (Plot.app (ha J) ‹Plot x›))
      (hy := by exact fun I_1 => Plot.app (Plot.app (Plot.app (Plot.app (Pin.legal_eval I_1) (legal_auto I I_1)) (plot_proof fun i => r.K.arity)) (plot_fun fun J r_1 x a_1 => Plot.app (legal_w J) (Plot.app (ha J) ‹Plot x›)))
                  (legal_auto y I_1)) (fun i => Zone.pi (fun _ => Z))
      (fun i => (a i).plug) y.eval h
    let read i j := (x i).eval (icast _ _ (strips_eq a ha i) j)
    let z (p : fabric a ha) := read (ISigma.fst p) (ISigma.snd p)
    have hz : Legal z := by unfold z read fabric strips; (set_option backward.isDefEq.respectTransparency false in
                                                          rename_i qi1
                                                          let q5 := opack fun i => (a i).J
                                                          let q6 := ISigma q5
                                                          have q10 := instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Type))))
                                                          let q42 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 = ρ.2
                                                          have q55 := @Subtype.property ((_ : (_ : PUnit.{1}) × Type) × Type) q42
                                                          have q56 := @strips_eq _ _ _ qi1 ha
                                                          exact fun (q1 : Probe) => have q69 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q6) (q7 : Plot q4) => have q9 := (fun
                                                            (q8 : NSA.Obj.El q2.obj) => @ISigma.fst._proof_1 I q5 (q4 q8) :); have q11 := (@legal_auto _ _ _ q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Type) (Arr I
                                                            (fixed Type)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) q5) q2 :); have q12 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                            Sigma ρ.2) q11 q7 :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ (ha q2) (fun i => ISigma.fst (q4 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q9 q12) :); have q14 := (Plot.app
                                                            (@Pin.legal_eval r.G r.K r.C ⊤ q2) (Plot.app (@legal_J r q2) q13) :); have q17 := (fun (q15 : NSA.Obj.El q2.obj) => have q16 := (@reelSmall _ _ (@small r (a (ISigma.fst
                                                            (q4 q15)))) :); (@Sig.arity _ r.K _ q16 :) :); have q18 := (@Plot.app _ _ _ _ _ _ _ _ q14 q17 (@plot_proof q2 _ q17) :); have q24 := (fun (q19 : Probe) (q20 : NSA.Obj.El
                                                            (Arr q19.obj q2.obj)) (q21 : (j : NSA.Obj.El q19.obj) → NSA.Obj.El (a (ISigma.fst (q4 (ieval q20 j)))).J) (q22 : Plot q21) => @legal_auto _ _ _
                                                            (Knobs.allWire r.K.toKnobs) r.tape.wire q19 :); have q25 := (@plot_fun q2 (fun i => NSA.Obj.El (a (ISigma.fst (q4 i))).J) (fun i x => r.K.Wire) (internalSpace Dyn)
                                                            (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn (a (ISigma.fst (q4 i))).J) (fun i x => r.K.wireLaw) (fun i x => r.tape.wire) q24 :); have q26 := (@Plot.app _ _ _ _ _ _ _ _
                                                            (hx q2) (fun i => ISigma.fst (q4 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q9 q12) :);
                                                            have q57 : (∀ (q27 : NSA.Obj.El q2.obj), Transfer.Prog.Fits ((ρ : Subtype q42) × ρ.val.fst.snd) (fun ρ => ρ.fst.val.snd) (fun ρ => cast (q55 ρ.fst) ρ.snd) (Transfer.Prog.push
                                                              (Subtype q42) (fun ρ => ρ.val.fst.snd) (ieval q5 (ISigma.fst (q4 q27))) (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Type) × Type) q42 (ieval q5 (ISigma.fst (q4 q27)) = (a
                                                              (ISigma.fst (q4 q27))).J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                              (GermKit.U.standard Type) Transfer.Prog.empty (ieval q5 (ISigma.fst (q4 q27)))) (a (ISigma.fst (q4 q27))).J) (q56 (ISigma.fst (q4 q27)))) (ISigma.snd (q4 q27))) (a (ISigma.fst
                                                              (q4 q27))).J) := (fun (q27 : NSA.Obj.El q2.obj) => let q31 := (ieval q5 (ISigma.fst (q4 q27)) :); let q34 := ((a (ISigma.fst (q4 q27))).J :); have q54 := (fun
                                                            (q28 : ShelfModel.Stage) => have q52 := (fun (q29 : ShelfModel.Sample → Type) (q30 : Rep q28 q31 q29) => have q50 := (fun (q32 : ShelfModel.Sample → Type)
                                                            (q33 : Rep q28 q34 q32) => have q48 := (fun (q35 : Reidx q28) (q36 : ∀ (i : ShelfModel.Sample), q29 (q35.run i) = q32 (q35.run i)) => have q46 := (fun (q37 : Reidx q35.stage)
                                                            (q38 : (i : ShelfModel.Sample) → (fun i => q29 (q35.run i)) (q37.run i)) (q39 : Rep q37.stage (ISigma.snd (q4 q27)) q38) => have q41 := (fun (q40 : ShelfModel.Sample) => q36
                                                            (q37.run q40) :); have q43 := (@Transfer.Prog.models_assumeProof q37.stage ((_ : (_ : PUnit.{1}) × Type) × Type) q42 (q31 = q34) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                                            (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q31) q34) (@strips_eq _ _ _ qi1 ha (ISigma.fst
                                                            (q4 q27))) (fun i => ⟨⟨PUnit.unit, (fun i => (fun i => q29 (q35.run i)) (q37.run i)) i⟩, (fun i => (fun i => q32 (q35.run i)) (q37.run i)) i⟩) q41
                                                            (@Transfer.Prog.models_push _ _ _ _ _ q34 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q31 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ q31 _
                                                            (Rep.reidx q30 q35) q37)) (@Rep.reidx _ _ _ q34 _ (@Rep.reidx q28 _ _ q34 q32 q33 q35) q37)) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q31 _ (ISigma.snd
                                                            (q4 q27)) _ q38 q43 q39 :); have q45 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => cast ρ.1.2 ρ.2) _ q34 _ q44 (Rep.reidx (Rep.reidx q33 q35) q37) :);
                                                            (Transfer.doneBase q37.stage _ q45 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q30 q35) q46 :) :); (Transfer.dischargeProof _ _ _ (@strips_eq _ _ _ qi1 ha (ISigma.fst
                                                            (q4 q27))) _ (Transfer.tr_eq _ _ _ _ _ _ q30 q33) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type 1) Type) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                            (@Transfer.tr_std q28 (Type 1) Type) q52 :) :); (Transfer.doneClose _ _ q54 :) :); have q59 := (fun (q58 : NSA.Obj.El q2.obj) => @strips_eq _ _ _ qi1 ha (ISigma.fst (q4 q58)) :);
                                                            have q60 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q2 :); have q61 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_ieval_const I (fixed Type) q5 q2)
                                                            (fun i => ISigma.fst (q4 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q9 q12) :); have q62 := (Transfer.Prog.plot_push _ (fun ρ => Type) q60 q61 :);
                                                            have q63 := (Transfer.Prog.plot_push _ (fun ρ => Type) q62 (Plot.app (@legal_J r q2) q13) :); have q64 := (@Transfer.Prog.plot_assumeProof _ _ q42 _ _ q59 q63 :); have q66 := (fun
                                                            (q65 : NSA.Obj.El q2.obj) => @ISigma.snd._proof_1 I q5 (q4 q65) :); have q67 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i => ISigma.snd (q4 i)) q64
                                                            (@Transfer.Prog.plot_read _ _ _ _ _ _ q66 q12) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q18 q25) q26) (fun i => icast (ieval q5 (ISigma.fst (q4 i))) (a (ISigma.fst
                                                            (q4 i))).J (q56 (ISigma.fst (q4 i))) (ISigma.snd (q4 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q57 q67) :) :);
                                                            (@plot_fun q1 (fun i => NSA.Obj.El q6) (fun i x => r.C.Pin ⊤ r.tape.wire) (internalSpace Dyn) (r.C.pinSpace ⊤) (fun i => instLawElInternalSpaceDyn q6) (fun i x =>
                                                               r.C.pinLaw ⊤ r.tape.wire) (fun i p => Pin.eval (x (ISigma.fst p)) (icast (ieval q5 (ISigma.fst p)) (a (ISigma.fst p)).J (q56 (ISigma.fst p)) (ISigma.snd p))) q69 :))
    refine ⟨Pin.pi z,?_,?_⟩
    · rw [Zone.mem_pi (hW := by exact fun I_1 => plot_fun fun J r_1 x a => legal_auto r.tape.wire J) (hU := by exact fun I_1 => plot_fun fun J r_1 x a => legal_auto Z J)]
      intro k
      rw [Pin.eval_pi (hW := by exact fun I_1 => plot_fun fun J r_1 x a => legal_auto r.tape.wire J) (hp := by exact fun I => hz I)]
      exact Zone.eval_mem (b _).1 _
    · refine Pin.pi_ext (hW := by exact fun I_1 => plot_fun fun J r_1 x a_1 => Plot.app (legal_w J) (Plot.app (ha J) ‹Plot x›)) ?_
      intro i
      rw [Pin.eval_act_tuple (hW := by exact fun I_1 => plot_fun fun J r_1 x a_1 => Plot.app (legal_w J) (Plot.app (ha J) ‹Plot x›))
        (hf := by exact fun I_1 => plot_fun fun J r_1 x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_comp J) (legal_auto (Knobs.pi fun x => r.tape.wire) J)) (Plot.app (Plot.app (Plot.app
                    (Knobs.Coherent.legal_pi J) (Plot.app (legal_J J) (Plot.app (ha J) ‹Plot x›))) (plot_proof fun i => r.K.arity)) (plot_fun fun J_1 r_2 x_1 a => legal_auto r.tape.wire J_1))) (Plot.app (legal_w J) (Plot.app
                    (ha J) ‹Plot x›))) (Plot.app (legal_plug J) (Plot.app (ha J) ‹Plot x›))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comb J) (legal_auto I J)) (ha J)) (plot_proof fun i => ‹Scale.Small r.L I›)) (plot_proof
        fun i => ha)) ‹Plot x›)), HX.act_comp, ← (b i).2]
      congr 1
      refine Pin.pi_ext (hW := by exact fun I => plot_fun fun J r_1 x a => legal_auto r.tape.wire J) ?_
      intro j
      rw [comb,Pin.eval_act_tuple (hW := by exact fun I => plot_fun fun J r_1 x a => legal_auto r.tape.wire J)
        (hf := by exact fun I_1 => plot_fun fun J r_1 x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_eval J) (legal_auto (fabric a ha) J)) (plot_proof fun i => r.K.arity)) (plot_fun fun J_1 r_2 x a =>
                    legal_auto r.tape.wire J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_locate J) (legal_auto I J)) (ha J)) (plot_proof fun i => ‹Scale.Small r.L I›)) (plot_proof fun i => ha))
        (legal_auto i J)) ‹Plot x›)),Pin.act_eval,Pin.eval_pi (hW := by exact fun I_1 => plot_fun fun J r_1 x a => legal_auto r.tape.wire J) (hp := by exact fun I => hz I)]
      unfold z locate
      rw [ISigma.apply_mk read]
      exact congrArg (x i).eval (icast_back (strips_eq a ha i).symm _)

end Valid

open Classical in
def draft : Cable r :=
  if h : r.L.Small I ∧ Legal a then
    letI := h.1
    stitched a h.2
  else ⟨Knobs.pi (fun i => (a i).w),fixed Unit,0⟩

theorem draft_w : (draft a).w = Knobs.pi (fun i => (a i).w) := by
  unfold draft; split <;> rfl

def pi : Cable r :=
  (draft a).force _ (draft_w a)

theorem pi_eq [r.L.Small I] (ha : Legal a) :
    pi a = stitched a ha := by
  rw [pi,force_eq,draft,dif_pos ⟨inferInstance,ha⟩]

theorem legal_pi : Legal (fun I [r.L.Small I] => @pi r I) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Obj), Plot x → ∀ (x_1 : ∀ (i : NSA.Obj.El ↑I), Scale.Small r.L (x i)), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → NSA.Obj.El (x i) → Cable r), Plot x_2 → Plot fun i => pi (x_2 i) from
    fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun fun J_2 r_3 x_2 a => h J_2 (fun j => x (ieval r_2 (ieval r_3 j))) (Plot.reindex (Plot.reindex ‹Plot x› r_2) r_3) (fun j => x_1 (ieval r_3 j))
    (Plot.reindex ‹Plot x_1› r_3) x_2 ‹Plot x_2›
  refine fun P I hI hsm _hsm a ha => (?_ : Plot fun i => pi (a i))
  simp only [pi_eq _ (ha.legal _)]
  exact Plot.app (Plot.app (Plot.app (Plot.app (legal_stitched P) hI) ha) (plot_proof fun i => hsm i))
          (plot_proof fun i => Plot.legal ha i)

/-- Compare edges avoiding casts along definitionally equal wires. -/
theorem edge_congr (x y : Cable r) (e : x = y) (Z) :
    HEq (x.edge Z) (y.edge Z) := by cases e; rfl

theorem pi_edge [r.L.Small I] (ha : Legal a) (Z) :
    (pi a).edge Z = Zone.pi (fun i => (a i).edge Z) :=
  (eq_of_heq (edge_congr _ _ (pi_eq a ha) Z)).trans (stitched_edge a ha Z)

end Cable
