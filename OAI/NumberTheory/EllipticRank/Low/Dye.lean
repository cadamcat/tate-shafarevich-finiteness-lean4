-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Emit

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Booth

variable (b : Booth) {a c : b.reel.sig.Wire}

def paint (p) {X : b.Q.C.Obj} (U : X.Sub) : (b.oven p X).Sub :=
  ⟨b.Q.red p U.zone,b.Q.red_mono p U.lo,b.Q.red_mono p U.hi⟩

theorem legal_paint : Legal (@paint b) := by unfold paint; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → NSA.Obj.El b.P) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El
                                               (↑J_1 ⟶ᵢ ↑J)) (x_1 : NSA.Obj.El ↑J_1 → HX.Obj b.Q.C) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : (j : NSA.Obj.El ↑J_2) → Obj.Sub (x_1 (ieval r_1 j)))
                                               (a : Plot x_2) => Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_mk J_2) (Plot.app (Plot.app (legal_oven b J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2)
                                               (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app
                                               (b.Q.legal_red J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (legal_wire J_2) (Plot.app
                                               (Plot.app (legal_oven b J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app
                                               (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (Sub.legal_zone J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
                                               (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›))) (plot_proof fun (i : NSA.Obj.El ↑J_2) => (fun (b : Booth) (p : NSA.Obj.El b.P) {X : HX.Obj b.Q.C} (U : Obj.Sub X) =>
                                               QBar.red_mono b.Q.toQBar p U.lo) b (x (ieval r (ieval r_1 i))) (x_2 i))) (plot_proof fun (i : NSA.Obj.El ↑J_2) => (fun (b : Booth) (p : NSA.Obj.El b.P) {X : HX.Obj b.Q.C} (U : Obj.Sub X) =>
  QBar.red_mono b.Q.toQBar p U.hi) b (x (ieval r (ieval r_1 i))) (x_2 i))

theorem paint_free {p} (hp : p ∈ b.labels) {X : b.Q.C.Obj} (U : X.Sub) :
    (b.paint p U).Free b.D U.dim :=
  Sub.free_obj.mp (b.oven_free hp U.obj)

def dye (p : b.P) (U : Film b.cold a) : Film b.hot a :=
  b.emit p (fun j => b.paint p (U.still j)) (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (legal_paint b J) (legal_auto p J)) (legal_auto (bay a) J)) (Plot.app (Plot.app (Plot.app (Film.legal_still_fn J)
    (legal_auto a J)) (legal_auto U J)) ‹Plot x›))

theorem legal_dye : Legal (@dye b) := by unfold dye; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_emit b (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2)
                                           (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))) (plot_fun fun J_3 r_2 x_3 a => Plot.app
  (Plot.app (Plot.app (legal_paint b J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (legal_bay J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3)
  (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (Plot.app (Plot.app (Plot.app (Film.legal_still_fn J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
  (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›))

open Classical in
theorem frame_dye (p) (U : Film b.cold a) (k) :
    (b.dye p U).frame k =
      if p = b.label k then b.Q.red p (U.frame (isnd k)) else (b.hot.room a k).den :=
  b.frame_emit _ k

@[simp] theorem dye_bot (p) : b.dye p (⊥ : Film b.cold a) = ⊥ := by
  refine Film.byFrame fun k => ?_
  rw [frame_dye]; split
  · subst p; rfl
  · rfl

theorem dye_off {p} (hp : p ∉ b.labels) (U : Film b.cold a) : b.dye p U = ⊥ := by
  refine Film.byFrame fun k => ?_
  rw [frame_dye,if_neg (fun (e : p = b.label k) => hp (e.symm ▸ b.active k))]; rfl

def draft (p) (U : Film b.cold a) : (b.tune.film (b.lane a p)).Sub :=
  Sub.pi fun j => b.paint p (U.still j)

theorem draft_zone (p) (U : Film b.cold a) :
    (b.draft p U).zone = b.Q.red p U.montage.zone := by
  rw [draft,Sub.zone_pi (hA := by exact fun I => plot_fun fun J r x a_1 => legal_auto (lane b a p) J)
    (hU := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (legal_paint b J) (legal_auto p J)) (legal_auto (bay a) J)) (Plot.app (Plot.app (Plot.app (Film.legal_still_fn J) (legal_auto a J))
    (legal_auto U J)) ‹Plot x›)),Film.montage_zone,b.Q.red_pi (hW := by exact fun I => plot_fun fun J r x a_1 => legal_auto (core a) J)
    (hU := by exact fun I => Plot.app (Plot.app (Film.legal_frame I) (legal_auto a I)) (legal_auto U I)) p U.frame]; rfl

theorem montage_dye (p) (U : Film b.cold a) :
    (b.dye p U).montage = (b.pad a p).image (b.draft p U) :=
  b.montage_emit _

theorem dye_free {p} (hp : p ∈ b.labels) (U : Film b.cold a) :
    (b.dye p U).montage.Free b.D U.montage.dim := by
  rw [montage_dye, Sub.free_image_iff (b.mono_pad ..), Film.montage,Sub.dim_pi (hA := by exact fun I => Plot.app (Hall.legal_room (cold b) I) (legal_auto a I))
    (hU := by exact fun I => Plot.app (Plot.app (Film.legal_still_fn I) (legal_auto a I)) (legal_auto U I)) U.still]
  exact Sub.free_pi (ha := by exact fun I => plot_fun fun J r x a_1 => legal_auto (lane b a p) J)
    (hw := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (legal_paint b J) (legal_auto p J)) (legal_auto (bay a) J)) (Plot.app (Plot.app (Plot.app (Film.legal_still_fn J) (legal_auto a J))
    (legal_auto U J)) ‹Plot x›)) (hr := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Sub.legal_dim J) (Plot.app (Plot.app (Hall.legal_room (cold b) J) (legal_auto a J)) ‹Plot x›)) (Plot.app (Plot.app (Plot.app
    (Film.legal_still_fn J) (legal_auto a J)) (legal_auto U J)) ‹Plot x›)) b.Q.depth_nonneg (fun j => b.paint_free hp (U.still j))

theorem stock_dye {I : NSA.Obj.{3}} {P : Probe} (g : I → P)
    (A : P → b.W) (p : P → b.P)
    {U : ∀ i, Film b.cold (A (g i))}
    (hg : IsInternal g) (hA : Legal A) (hp : Legal p)
    (hU : b.s.spool.Stock U) :
    (Hot.spool (h := b.hot) b.q).Stock (fun i => b.dye (p (g i)) (U i)) := by
  refine ⟨fun _ => trivial, ?_⟩
  intro K u hu k hk
  have push := b.pair.reduce (a := fun i => core (A i)) _ p (hg.comp hu) (by exact fun I => plot_fun fun J r x a => Plot.app (legal_core J) (Plot.app (hA J) ‹Plot x›)) hp
    (hU.rush _ hu (fun i => isnd (k i)) ((by (set_option backward.isDefEq.respectTransparency false in
                                              let q4 := GermKit.U.standard Type
                                              have q10 := high b
                                              let q17 := (Shoot.hall (s b)).J
                                              let q22 := ProdObj (Booth.I b) q17
                                              let q27 := Arr q22 q17
                                              have q72 := fun (q1 : ShelfModel.Stage) => have q70 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 b.P q2) => have q68 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Finset (q2
                                                (q5.run i))) (q7 : Rep q5.stage b.labels q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ b.P _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage)
                                                (Rep.reidx q3 q5) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset b.P) _ b.labels _ q6 q11 q7 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
                                                (@HFinset.pred._proof_1 b.P b.labels) _ q12 :); have q14 := (@Transfer.Prog.models_push q5.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred b.P)
                                                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty b.P) (HFinset.pred b.labels) (fun i => ⟨PUnit.unit, q2 (q5.run i)⟩) (fun i i_1 => i_1 ∈ q6 i) q11 q13 :);
                                                have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Booth.I b) _ (fun i => ↥(q6 i))
                                                (@Transfer.Prog.models_empty q5.stage) q15 :); have q66 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q5.stage (s b).n q8) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                ((s b).n) _ q8 (@Transfer.Prog.models_empty q5.stage) q9 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                                                Type) q4 _ q17 _ (fun i => Fin (q8 i)) q16 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
                                                Type) q4 _ q22 _ (fun i => ↥(q6 i) × Fin (q8 i)) (@Transfer.Prog.models_empty q5.stage) q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => Fin
                                                (q8 i)) q23 q19 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q60 := (fun (q26 : NSA.Obj.El q27) (q28 : Reidx q5.stage)
                                                (q29 : (i : ShelfModel.Sample) → ↥(q6 (q28.run i)) × Fin (q8 (q28.run i)) → Fin (q8 (q28.run i))) (q30 : Rep q28.stage q26 q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ =>
                                                Type) q4 _ b.P _ (fun i => q2 (q5.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q3 q5) q28) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
                                                (@HFinset.pred._proof_1 b.P b.labels) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q31 (@Rep.reidx _ _ _ b.labels q6 q7 q28)) :); have q33 := (@Transfer.Prog.models_push q28.stage
                                                ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred b.P) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty b.P) (HFinset.pred b.labels) (fun i => ⟨PUnit.unit, q2 (q5.run
                                                (q28.run i))⟩) (fun i i_1 => i_1 ∈ q6 (q28.run i)) q31 q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ =>
                                                Type) q4 _ (Booth.I b) _ (fun i => ↥(q6 (q28.run i))) (@Transfer.Prog.models_empty q28.stage) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => Fin (q8
                                                (q28.run i))) q35 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ _ _ _ q8 q9 q28))) :);
                                                have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q36 :); have q58 := (fun (q38 : NSA.Obj.El q22) (q39 : Reidx q28.stage) (q40 : (i : ShelfModel.Sample) → ↥(q6 (q28.run
                                                (q39.run i))) × Fin (q8 (q28.run (q39.run i)))) (q41 : Rep q39.stage q38 q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ b.P _ (fun i => q2 (q5.run (q28.run
                                                (q39.run i)))) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q28) q39) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _
                                                (@HFinset.pred._proof_1 b.P b.labels) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q42 (@Rep.reidx _ _ _ b.labels _ (@Rep.reidx _ _ _ b.labels q6 q7 q28) q39)) :);
                                                have q44 := (@Transfer.Prog.models_push q39.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred b.P) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty b.P)
                                                (HFinset.pred b.labels) (fun i => ⟨PUnit.unit, q2 (q5.run (q28.run (q39.run i)))⟩) (fun i i_1 => i_1 ∈ q6 (q28.run (q39.run i))) q42 q43 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                Subtype ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Booth.I b) _ (fun i => ↥(q6 (q28.run (q39.run i)))) (@Transfer.Prog.models_empty q39.stage) q45 :);
                                                have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((s b).n) _ (fun i => q8 (q28.run (q39.run i))) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx q9 q28) q39) :);
                                                have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => Fin (q8 (q28.run
                                                (q39.run i)))) q46 q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) q22 _ q38 _ q40 q49 q41 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1
                                                (Booth.I b) q17 q38) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q22 _ (fun i => ↥(q6 (q28.run (q39.run i))) × Fin (q8 (q28.run (q39.run i))))
                                                (@Transfer.Prog.models_empty q39.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q49) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => Fin (q8 (q28.run
                                                (q39.run i)))) q52 q48 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q27 _ q26 _ (fun i => q29 (q39.run i)) q53 (Rep.reidx q30 q39) :);
                                                have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q22 _ q38 _ q40 q54 q41 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q22 q17 q26 q38) _ q55 :);
                                                (Transfer.tr_eq _ _ (isnd q38) (ieval q26 q38) _ _ q51 q56 :) :); (@Transfer.tr_all q28.stage q22 (fun i => ↥(q6 (q28.run i)) × Fin (q8 (q28.run i))) (fun i => isnd i = ieval q26 i)
                                                (fun i i_1 => i_1.2 = q29 i i_1) q37 q58 :) :); have q61 := (@Transfer.tr_ex q5.stage q27 (fun i => ↥(q6 i) × Fin (q8 i) → Fin (q8 i)) (fun g => ∀ (i : NSA.Obj.El q22), isnd i = ieval g i)
                                                (fun i g => ∀ (i_1 : ↥(q6 i) × Fin (q8 i)), i_1.2 = g i_1) q25 q60 :); have q64 := (fun (q62 : ShelfModel.Sample) => @AutoInt.solve (↥(q6 q62) × Fin (q8 q62)) (Fin (q8 q62)) Prod.snd :);
                                                (Transfer.doneBase q5.stage _ (Transfer.finish _ _ q61 q64) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage Type ℕ) q66 :) :); (Transfer.discharge _ _ (HFinset b.P) _ _
                                                (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ b.P _ q2 (@Transfer.Prog.models_empty q1) q3)) q68 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q70 :)
                                              exact AutoInt.of_spec (Transfer.doneClose _ _ q72)) : IsInternal isnd).comp hk))
  refine b.pair.hot.piece (fun i => p (g (u i)) = b.label (k i)) ?_ ?_ ?_
    push (((Hot.spool (h := b.hot) b.q).wall hA).1 _ (hg.comp hu) _ hk)
  · have w := hp.internal.comp (hg.comp hu)
    have y := b.legal_label.internal.comp hk
    obtain ⟨_,e⟩ := w
    obtain ⟨_,d⟩ := y
    simp only [congrFun e _,congrFun d _]; (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1 qi2
                                            have q59 := fun (q1 : ShelfModel.Stage) => have q57 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 K q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                              (Type 3)) _ K _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q55 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 b.P q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                              (GermKit.U.standard Type) _ b.P _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q54 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2
                                              (q9.run i) → q4 (q9.run i)) (q11 : Rep q9.stage qi1 q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ K _ (fun i => q2 (q9.run i))
                                              (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ b.P _ (fun i => q4 (q9.run i)) q12
                                              (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q53 := (fun (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → q2 (q9.run
                                              (q15.run i)) → q4 (q9.run (q15.run i))) (q17 : Rep q15.stage qi2 q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ K _ (fun i => q2 (q9.run
                                              (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q9) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
                                              (fun i => Prop) q18 (@Transfer.tr_std q15.stage Type Prop) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q47 := (fun (q21 : NSA.Obj.El (Arr K
                                              (fixed Prop))) (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → q2 (q9.run (q15.run (q22.run i))) → Prop) (q24 : Rep q22.stage q21 q23) => have q45 := (fun (q25 : NSA.Obj.El K)
                                              (q26 : Reidx q22.stage) (q27 : (i : ShelfModel.Sample) → q2 (q9.run (q15.run (q22.run (q26.run i))))) (q28 : Rep q26.stage q25 q27) => have q29 := (Rep.reidx (Rep.reidx (Rep.reidx
                                              (Rep.reidx q5 q9) q15) q22) q26 :); have q30 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q15) q22) q26 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                              (GermKit.U.standard (Type 3)) _ K _ (fun i => q2 (q9.run (q15.run (q22.run (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
                                              Type) (GermKit.U.standard Type) _ b.P _ (fun i => q4 (q9.run (q15.run (q22.run (q26.run i))))) q31 q29 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr K b.P) _ qi1 _
                                              (fun i => q10 (q15.run (q22.run (q26.run i)))) q32 (@Rep.reidx _ _ _ qi1 _ (@Rep.reidx _ _ _ qi1 _ (@Rep.reidx _ _ _ qi1 q10 q11 q15) q22) q26) :); have q34 := (Transfer.Prog.models_push _
                                              (fun ρ => ρ.1.1.2) K _ q25 _ q27 q33 q28 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 K b.P qi1 q25) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
                                              ρ.1.2 → ρ.2) (Arr K b.P) _ qi2 _ (fun i => q16 (q22.run (q26.run i))) q32 (@Rep.reidx _ _ _ qi2 _ (@Rep.reidx _ _ _ qi2 q16 q17 q22) q26) :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
                                              ρ.1.1.2) K _ q25 _ q27 q36 q28 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 K b.P qi2 q25) _ q37 :); have q39 := (Transfer.tr_eq _ _ (ieval qi1 q25)
                                              (ieval qi2 q25) _ _ q35 q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q31 (@Transfer.tr_std q26.stage Type Prop) :);
                                              have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr K (fixed Prop)) _ q21 _ (fun i => q23 (q26.run i)) q40 (Rep.reidx q24 q26) :); have q42 := (Transfer.Prog.models_push _
                                              (fun ρ => ρ.1.1.2) K _ q25 _ q27 q41 q28 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 K (fixed Prop) q21 q25) _ q42 :); (Transfer.tr_eq _ _ _ (ieval q21 q25) _ _
                                              (Transfer.rep_truthData _ _ q39) q43 :) :); (Transfer.tr_all _ _ (fun i => truthData (ieval qi1 i = ieval qi2 i) = ieval q21 i) (fun i i_1 => (q10 (q15.run (q22.run i)) i_1 = q16
                                              (q22.run i) i_1) = q23 i i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q15) q22) q45 :) :); have q48 := (@Transfer.tr_ex q15.stage (Arr K (fixed Prop)) (fun i => q2 (q9.run (q15.run i)) → Prop)
                                              (fun g => ∀ (i : NSA.Obj.El K), truthData (ieval qi1 i = ieval qi2 i) = ieval g i) (fun i g => ∀ (i_1 : q2 (q9.run (q15.run i))), (q10 (q15.run i) i_1 = q16 i i_1) = g i_1) q20 q47 :);
                                              have q51 := (fun (q49 : ShelfModel.Sample) => @AutoInt.solve (q2 (q9.run (q15.run q49))) Prop (fun i => q10 (q15.run q49) i = q16 q49 i) :); (Transfer.doneBase q15.stage _
                                              (Transfer.finish _ _ q48 q51) :) :); (Transfer.discharge _ _ (Arr K b.P) _ _ q14 q53 :) :); (Transfer.discharge _ _ (Arr K b.P) _ _ q8 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                              (@Transfer.tr_std q1 (Type 1) Type) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q57 :)
                                            exact AutoInt.of_pred (AutoInt.of_spec (Transfer.doneClose _ _ q59)))
  · intro i h; exact ⟨by rw [frame_dye,if_pos h], le_rfl⟩
  · intro i h; exact ⟨by rw [frame_dye,if_neg h]; rfl, le_rfl⟩

end Booth
