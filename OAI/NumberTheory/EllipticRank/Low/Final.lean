-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Low.Curtain
public import OAI.NumberTheory.RankCircuits.Rectangle.Solvent

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Booth

variable (b : Booth) {a c : b.W}

theorem warm : b.H.Wealth := inferInstance

variable {I : NSA.Obj.{3}} {A : I → b.W} {u : ∀ i, b.C.Zone (A i)}

theorem penalty_ht' (h : Petit A) (k : Richly u) :
    Penalty (fun i => b.ht (u i)) := by
  obtain ⟨_,g,A',hA,rfl⟩ := h.factor
  exact b.penalty_ht _ _ (rich_zone_iff.mp k).2 (by (set_option backward.isDefEq.respectTransparency false in
                                                     rename_i qi1
                                                     have q46 := fun (q1 : ShelfModel.Stage) => have q44 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                       (GermKit.U.standard (Type 3)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q42 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 qi1.obj q4) =>
                                                       have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qi1.obj _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                       ρ.1.2 → ρ.2) _ _ q7 :); have q40 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i)) (q11 : Rep q9.stage g q10) =>
                                                       have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
                                                       have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qi1.obj _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :);
                                                       have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q34 := (fun (q15 : NSA.Obj.El (Arr I qi1.obj)) (q16 : Reidx q9.stage)
                                                       (q17 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run i)) → q4 (q9.run (q16.run i))) (q18 : Rep q16.stage q15 q17) => have q32 := (fun (q19 : NSA.Obj.El I) (q20 : Reidx q16.stage)
                                                       (q21 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run (q20.run i)))) (q22 : Rep q20.stage q19 q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                       (Type 3)) _ I _ (fun i => q2 (q9.run (q16.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q20) :);
                                                       have q24 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qi1.obj _ (fun i => q4 (q9.run (q16.run (q20.run i)))) q23 (Rep.reidx (Rep.reidx
                                                       (Rep.reidx q5 q9) q16) q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I qi1.obj) _ g _ (fun i => q10 (q16.run (q20.run i))) q24 (Rep.reidx
                                                       (Rep.reidx q11 q16) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q19 _ q21 q25 q22 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
                                                       (@ieval._proof_1 I qi1.obj g q19) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I qi1.obj) _ q15 _ (fun i => q17 (q20.run i)) q24
                                                       (@Rep.reidx _ _ _ q15 q17 q18 q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q19 _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
                                                       (@ieval._proof_1 I qi1.obj q15 q19) _ q29 :); (Transfer.tr_eq _ _ (ieval g q19) (ieval q15 q19) _ _ q27 q30 :) :); (Transfer.tr_all _ _ (fun i => ieval g i = ieval q15 i) (fun i i_1 =>
                                                       q10 (q16.run i) i_1 = q17 i i_1) (Rep.reidx (Rep.reidx q3 q9) q16) q32 :) :); have q35 := (@Transfer.tr_ex q9.stage (Arr I qi1.obj) (fun i => q2 (q9.run i) → q4 (q9.run i)) (fun g_1 =>
                                                       ∀ (i : NSA.Obj.El I), ieval g i = ieval g_1 i) (fun i g => ∀ (i_1 : q2 (q9.run i)), q10 i i_1 = g i_1) q14 q34 :); have q38 := (fun (q36 : ShelfModel.Sample) => @AutoInt.solve (q2
                                                       (q9.run q36)) (q4 (q9.run q36)) (q10 q36) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q35 q38) :) :); (Transfer.discharge _ _ (Arr I qi1.obj) _ _ q8 q40 :) :);
                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q44 :)
                                                     exact AutoInt.of_spec (Transfer.doneClose _ _ q46))) hA

theorem rich_red' {p : I → b.P} (h : Petit A) (k : Richly u) (hp : Petit p) :
    Richly (fun i => b.red (p i) (u i)) := by
  refine rich_zone_iff.mpr ⟨h,?_⟩
  have : ∃ P : Probe, ∃ g : I ⟶ᵢ P, ∃ A' : P → b.W, ∃ p' : P → b.P,
      Legal A' ∧ Legal p' ∧ (A = fun i => A' (g i)) ∧ p = fun i => p' (g i) :=
    let ⟨_,f,g,e⟩ := (h.small.and hp.small).factor
    ⟨_,g,_,_,(h.pull (hf := by (set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     have q46 := fun (q1 : ShelfModel.Stage) => have q44 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 qi1.obj q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                       (Type 3)) _ qi1.obj _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q42 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 I q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                       (Type 3)) _ I _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q40 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i))
                       (q11 : Rep q9.stage f q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qi1.obj _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
                       have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                       ρ.1.2 → ρ.2) _ _ q13 :); have q34 := (fun (q15 : NSA.Obj.El (Arr qi1.obj I)) (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run i)) → q4 (q9.run (q16.run i))) (q18 : Rep q16.stage q15 q17) =>
                       have q32 := (fun (q19 : NSA.Obj.El qi1.obj) (q20 : Reidx q16.stage) (q21 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run (q20.run i)))) (q22 : Rep q20.stage q19 q21) => have q23 := (Transfer.Prog.models_push _
                       (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qi1.obj _ (fun i => q2 (q9.run (q16.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q20) :);
                       have q24 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q4 (q9.run (q16.run (q20.run i)))) q23 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q16) q20) :);
                       have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr qi1.obj I) _ f _ (fun i => q10 (q16.run (q20.run i))) q24 (Rep.reidx (Rep.reidx q11 q16) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
                       ρ.1.1.2) qi1.obj _ q19 _ q21 q25 q22 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qi1.obj I f q19) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                       (Arr qi1.obj I) _ q15 _ (fun i => q17 (q20.run i)) q24 (@Rep.reidx _ _ _ q15 q17 q18 q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qi1.obj _ q19 _ q21 q28 q22 :);
                       have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qi1.obj I q15 q19) _ q29 :); (Transfer.tr_eq _ _ (ieval f q19) (ieval q15 q19) _ _ q27 q30 :) :); (Transfer.tr_all _ _ (fun i => ieval f i = ieval q15 i)
                       (fun i i_1 => q10 (q16.run i) i_1 = q17 i i_1) (Rep.reidx (Rep.reidx q3 q9) q16) q32 :) :); have q35 := (@Transfer.tr_ex q9.stage (Arr qi1.obj I) (fun i => q2 (q9.run i) → q4 (q9.run i)) (fun g =>
                       ∀ (i : NSA.Obj.El qi1.obj), ieval f i = ieval g i) (fun i g => ∀ (i_1 : q2 (q9.run i)), q10 i i_1 = g i_1) q14 q34 :); have q38 := (fun (q36 : ShelfModel.Sample) => @AutoInt.solve (q2 (q9.run q36)) (q4 (q9.run q36))
                       (q10 q36) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q35 q38) :) :); (Transfer.discharge _ _ (Arr qi1.obj I) _ _ q8 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4)
                       (Type 3)) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q44 :)
                     exact AutoInt.of_spec (Transfer.doneClose _ _ q46))) f).legal,(hp.pull (hf := by (set_option backward.isDefEq.respectTransparency false in
                                                                                            rename_i qi1
                                                                                            have q46 := fun (q1 : ShelfModel.Stage) => have q44 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 qi1.obj q2) =>
                                                                                              have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qi1.obj _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                              have q42 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 I q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                                                              (GermKit.U.standard (Type 3)) _ I _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q40 := (fun
                                                                                              (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i)) (q11 : Rep q9.stage f q10) =>
                                                                                              have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qi1.obj _ (fun i => q2 (q9.run i))
                                                                                              (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                                                              (Type 3)) _ I _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :);
                                                                                              have q34 := (fun (q15 : NSA.Obj.El (Arr qi1.obj I)) (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run i)) → q4 (q9.run
                                                                                              (q16.run i))) (q18 : Rep q16.stage q15 q17) => have q32 := (fun (q19 : NSA.Obj.El qi1.obj) (q20 : Reidx q16.stage)
                                                                                              (q21 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run (q20.run i)))) (q22 : Rep q20.stage q19 q21) => have q23 := (Transfer.Prog.models_push _
                                                                                              (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qi1.obj _ (fun i => q2 (q9.run (q16.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage)
                                                                                              (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                                                              (Type 3)) _ I _ (fun i => q4 (q9.run (q16.run (q20.run i)))) q23 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q16) q20) :);
                                                                                              have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr qi1.obj I) _ f _ (fun i => q10 (q16.run (q20.run i))) q24 (Rep.reidx
                                                                                              (Rep.reidx q11 q16) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qi1.obj _ q19 _ q21 q25 q22 :);
                                                                                              have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qi1.obj I f q19) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                              ρ.1.2 → ρ.2) (Arr qi1.obj I) _ q15 _ (fun i => q17 (q20.run i)) q24 (@Rep.reidx _ _ _ q15 q17 q18 q20) :);
                                                                                              have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qi1.obj _ q19 _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                              (@ieval._proof_1 qi1.obj I q15 q19) _ q29 :); (Transfer.tr_eq _ _ (ieval f q19) (ieval q15 q19) _ _ q27 q30 :) :); (Transfer.tr_all _ _ (fun i =>
                                                                                              ieval f i = ieval q15 i) (fun i i_1 => q10 (q16.run i) i_1 = q17 i i_1) (Rep.reidx (Rep.reidx q3 q9) q16) q32 :) :);
                                                                                              have q35 := (@Transfer.tr_ex q9.stage (Arr qi1.obj I) (fun i => q2 (q9.run i) → q4 (q9.run i)) (fun g =>
                                                                                              ∀ (i : NSA.Obj.El qi1.obj), ieval f i = ieval g i) (fun i g => ∀ (i_1 : q2 (q9.run i)), q10 i i_1 = g i_1) q14 q34 :); have q38 := (fun
                                                                                              (q36 : ShelfModel.Sample) => @AutoInt.solve (q2 (q9.run q36)) (q4 (q9.run q36)) (q10 q36) :); (Transfer.doneBase q9.stage _
                                                                                              (Transfer.finish _ _ q35 q38) :) :); (Transfer.discharge _ _ (Arr qi1.obj I) _ _ q8 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                              (@Transfer.tr_std q1 (Type 4) (Type 3)) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q44 :)
                                                                                            exact AutoInt.of_spec (Transfer.doneClose _ _ q46))) f).legal,
      funext fun i => (eq_of_heq (e i).1).symm, funext fun i => (eq_of_heq (e i).2).symm⟩
  obtain ⟨_,_,_,_,hA,lp,rfl,rfl⟩ := this
  exact b.rich_red _ _ _ (by (set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 qi2 _ _
                              have q46 := fun (q1 : ShelfModel.Stage) => have q44 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                (Type 3)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q42 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 qi1.obj q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                (GermKit.U.standard (Type 3)) _ qi1.obj _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q40 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2
                                (q9.run i) → q4 (q9.run i)) (q11 : Rep q9.stage qi2 q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q2 (q9.run i))
                                (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qi1.obj _ (fun i => q4 (q9.run i)) q12
                                (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q34 := (fun (q15 : NSA.Obj.El (Arr I qi1.obj)) (q16 : Reidx q9.stage)
                                (q17 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run i)) → q4 (q9.run (q16.run i))) (q18 : Rep q16.stage q15 q17) => have q32 := (fun (q19 : NSA.Obj.El I) (q20 : Reidx q16.stage)
                                (q21 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run (q20.run i)))) (q22 : Rep q20.stage q19 q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q2
                                (q9.run (q16.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                (Type 3)) _ qi1.obj _ (fun i => q4 (q9.run (q16.run (q20.run i)))) q23 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q16) q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                                (Arr I qi1.obj) _ qi2 _ (fun i => q10 (q16.run (q20.run i))) q24 (Rep.reidx (Rep.reidx q11 q16) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q19 _ q21 q25 q22 :);
                                have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qi1.obj qi2 q19) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I qi1.obj) _ q15 _ (fun i => q17
                                (q20.run i)) q24 (@Rep.reidx _ _ _ q15 q17 q18 q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q19 _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
                                (@ieval._proof_1 I qi1.obj q15 q19) _ q29 :); (Transfer.tr_eq _ _ (ieval qi2 q19) (ieval q15 q19) _ _ q27 q30 :) :); (Transfer.tr_all _ _ (fun i => ieval qi2 i = ieval q15 i) (fun i i_1 => q10
                                (q16.run i) i_1 = q17 i i_1) (Rep.reidx (Rep.reidx q3 q9) q16) q32 :) :); have q35 := (@Transfer.tr_ex q9.stage (Arr I qi1.obj) (fun i => q2 (q9.run i) → q4 (q9.run i)) (fun g =>
                                ∀ (i : NSA.Obj.El I), ieval qi2 i = ieval g i) (fun i g => ∀ (i_1 : q2 (q9.run i)), q10 i i_1 = g i_1) q14 q34 :); have q38 := (fun (q36 : ShelfModel.Sample) => @AutoInt.solve (q2 (q9.run q36)) (q4
                                (q9.run q36)) (q10 q36) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q35 q38) :) :); (Transfer.discharge _ _ (Arr I qi1.obj) _ _ q8 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                (Type 4) (Type 3)) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q44 :)
                              exact AutoInt.of_spec (Transfer.doneClose _ _ q46))) hA lp (rich_zone_iff.mp k).2

end Booth

open OAI.NumberTheory.RankCircuits.Square

/-- Low station existence, with portals and preservation laws. -/
theorem solve {z : Plates false} {r : Scope z.toParams} (a : Ask z r) :
    ∃ o : Outcome a, o.b.out.Solvent :=
  ⟨a.win, {
    stock := inferInstanceAs a.b.C.FullStock
    warm := a.b.warm
    height := a.b.penalty_ht'
    red₂ := a.b.rich_red'
  }⟩
