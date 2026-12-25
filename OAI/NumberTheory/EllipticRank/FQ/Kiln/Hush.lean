-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Red

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

open Classical HX

namespace Batch
variable (x : Batch a) (p : z.P) {r : z.Voices a}

def cloak (h : x.Clear r) (t : z.Cmd r) (ht : z.Valid t) : Plan a :=
  (x.pan p h.1).both (x.smelt h.sings t ht)

set_option maxRecDepth 100000 in
theorem legal_cloak : Legal (@cloak z) := by unfold cloak; (set_option backward.isDefEq.respectTransparency false in
                                                                     let q5 := (Input.sig z).toKnobs
                                                                     let q7 := internalSpace Dyn
                                                                     have q60 := fun {q56 : q5.Wire} (q57 : Batch q56) {q58 : NSA.Obj.El (Input.Voices z q56)} (q59 : Clear q57 q58) => And.left q59
                                                                     have q61 := @Clear.sings z
                                                                     let q66 := Space.hom q7 (Space.hom (trivialSpace Unit) Card.space)
                                                                     let q69 := Space.hom (trivialSpace Unit) q66
                                                                     let q72 := Space.hom q7 q69
                                                                     let q75 := Space.hom (internalSpace Dyn) q72
                                                                     exact fun (q1 : Probe) => have q77 := (fun (q2 : Probe) (q3 : NSA.Obj.El (NSA.Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → q5.Wire) (q6 : Plot q4) => have q74 := (fun
                                                                       (q8 : Probe) (q9 : NSA.Obj.El (NSA.Arr q8.obj q2.obj)) (q10 : (j : NSA.Obj.El q8.obj) → Batch (q4 (ieval q9 j))) (q11 : Plot q10) => have q71 := (fun (q12 : Probe)
                                                                       (q13 : NSA.Obj.El (NSA.Arr q12.obj q8.obj)) (q14 : NSA.Obj.El q12.obj → NSA.Obj.El (Input.P z)) (q15 : Plot q14) => have q68 := (fun (q16 : Probe) (q17 : NSA.Obj.El
                                                                       (NSA.Arr q16.obj q12.obj)) (q18 : (j : NSA.Obj.El q16.obj) → NSA.Obj.El (Input.Voices z (q4 (ieval q9 (ieval q13 (ieval q17 j)))))) (q19 : Plot q18) => have q65 := (fun
                                                                       (q20 : Probe) (q21 : NSA.Obj.El (NSA.Arr q20.obj q16.obj)) (q22 : ∀ (j : NSA.Obj.El q20.obj), Clear (q10 (ieval q13 (ieval q17 (ieval q21 j)))) (q18 (ieval q21 j)))
                                                                       (q23 : Plot q22) => have q63 := (fun (q24 : Probe) (q25 : NSA.Obj.El (NSA.Arr q24.obj q20.obj)) (q26 : (j : NSA.Obj.El q24.obj) → NSA.Obj.El (Input.Cmd z (q18 (ieval q21
                                                                       (ieval q25 j))))) (q27 : Plot q26) => have q55 := (fun (q28 : Probe) (q29 : NSA.Obj.El (NSA.Arr q28.obj q24.obj)) (q30 : ∀ (j : NSA.Obj.El q28.obj), Input.Valid z (q26
                                                                       (ieval q29 j))) (q31 : Plot q30) => have q32 := (Plot.app (@legal_ieval_const q28.obj q24.obj q29 q28) (plot_id q28) :); have q33 := (Plot.app
                                                                       (@legal_ieval_const q24.obj q20.obj q25 q28) q32 :); have q34 := (Plot.app (@legal_ieval_const q20.obj q16.obj q21 q28) q33 :); have q35 := (Plot.app
                                                                       (@legal_ieval_const q16.obj q12.obj q17 q28) q34 :); have q36 := (Plot.app (@legal_ieval_const q12.obj q8.obj q13 q28) q35 :); have q37 := (Plot.app
                                                                       (@legal_ieval_const q8.obj q2.obj q9 q28) q36 :); have q38 := (Plot.app (@Plan.legal_both z q28) (Plot.app (Plot.asLegal q6 q28) q37) :); have q39 := (Plot.app
                                                                       (@legal_pan z q28) (Plot.app (Plot.asLegal q6 q28) q37) :); have q40 := (Plot.app q39 (Plot.app (Plot.asLegal q11 q28) q36) :); have q41 := (Plot.app q40 (Plot.app
                                                                       (Plot.asLegal q15 q28) q35) :); have q43 := (fun (q42 : NSA.Obj.El q28.obj) => And.left (q22 (ieval q25 (ieval q29 q42))) :);
                                                                       have q44 := (@Plot.app _ _ _ _ _ _ _ _ q41 q43 (@plot_proof q28 _ q43) :); have q45 := (Plot.app (@legal_smelt z q28) (Plot.app (Plot.asLegal q6 q28) q37) :);
                                                                       have q46 := (Plot.app q45 (Plot.app (Plot.asLegal q11 q28) q36) :); have q47 := (Plot.app q46 (Plot.app (Plot.asLegal q19 q28) q34) :); have q49 := (fun
                                                                       (q48 : NSA.Obj.El q28.obj) => Clear.sings (q22 (ieval q25 (ieval q29 q48))) :); have q50 := (@Plot.app _ _ _ _ _ _ _ _ q47 q49 (@plot_proof q28 _ q49) :);
                                                                       have q51 := (Plot.app q50 (Plot.app (Plot.asLegal q27 q28) q32) :); have q53 := (plot_proof (fun (q52 : NSA.Obj.El q28.obj) => q30 q52) :);
                                                                       have q54 := (@Plot.app _ _ _ _ _ _ _ _ q51 (fun (q52 : NSA.Obj.El q28.obj) => q30 q52) q53 :); (Plot.app (Plot.app q38 q44) q54 :) :); (@plot_fun q24 (fun i =>
                                                                       Input.Valid z (q26 i)) (fun i x => Plan (q4 (ieval q9 (ieval q13 (ieval q17 (ieval q21 (ieval q25 i))))))) (trivialSpace Unit) Card.space (fun i =>
                                                                       instLawTrivialSpaceUnit (Input.Valid z (q26 i))) (fun i x => Card.instLawSpace) (fun i ht => Plan.both (pan (q10 (ieval q13 (ieval q17 (ieval q21 (ieval q25 i))))) (q14
                                                                       (ieval q17 (ieval q21 (ieval q25 i)))) (q60 (q10 (ieval q13 (ieval q17 (ieval q21 (ieval q25 i))))) (q22 (ieval q25 i)))) (smelt (q10 (ieval q13 (ieval q17 (ieval q21
                                                                       (ieval q25 i))))) (q61 (q22 (ieval q25 i))) (q26 i) ht)) q55 :) :); (@plot_fun q20 (fun i => NSA.Obj.El (Input.Cmd z (q18 (ieval q21 i)))) (fun i x =>
                                                                       Input.Valid z x → Plan (q4 (ieval q9 (ieval q13 (ieval q17 (ieval q21 i)))))) q7 (Space.hom (trivialSpace Unit) Card.space) (fun i => instLawElInternalSpaceDyn
                                                                       (Input.Cmd z (q18 (ieval q21 i)))) (fun i x => instLawForallHom) (fun i t ht => Plan.both (pan (q10 (ieval q13 (ieval q17 (ieval q21 i)))) (q14 (ieval q17
                                                                       (ieval q21 i))) (q60 (q10 (ieval q13 (ieval q17 (ieval q21 i)))) (q22 i))) (smelt (q10 (ieval q13 (ieval q17 (ieval q21 i)))) (q61 (q22 i)) t ht)) q63 :) :);
                                                                       (@plot_fun q16 (fun i => Clear (q10 (ieval q13 (ieval q17 i))) (q18 i)) (fun i x => (t : NSA.Obj.El (Input.Cmd z (q18 i))) → Input.Valid z t → Plan (q4 (ieval q9
                                                                       (ieval q13 (ieval q17 i))))) (trivialSpace Unit) q66 (fun i => instLawTrivialSpaceUnit (Clear (q10 (ieval q13 (ieval q17 i))) (q18 i))) (fun i x => instLawForallHom)
                                                                       (fun i h t ht => Plan.both (pan (q10 (ieval q13 (ieval q17 i))) (q14 (ieval q17 i)) (q60 (q10 (ieval q13 (ieval q17 i))) h)) (smelt (q10 (ieval q13 (ieval q17 i)))
                                                                       (q61 h) t ht)) q65 :) :); (@plot_fun q12 (fun i => NSA.Obj.El (Input.Voices z (q4 (ieval q9 (ieval q13 i))))) (fun i x => Clear (q10 (ieval q13 i)) x → (t : NSA.Obj.El
                                                                       (Input.Cmd z x)) → Input.Valid z t → Plan (q4 (ieval q9 (ieval q13 i)))) q7 q69 (fun i => instLawElInternalSpaceDyn (Input.Voices z (q4 (ieval q9 (ieval q13 i)))))
                                                                       (fun i x => instLawForallHom) (fun i {r} h t ht => Plan.both (pan (q10 (ieval q13 i)) (q14 i) (q60 (q10 (ieval q13 i)) h)) (smelt (q10 (ieval q13 i))
                                                                       (q61 h) t ht)) q68 :) :); (@plot_fun q8 (fun i => NSA.Obj.El (Input.P z)) (fun i x => {r : NSA.Obj.El (Input.Voices z (q4 (ieval q9 i)))} → Clear
                                                                       (q10 i) r → (t : NSA.Obj.El (Input.Cmd z r)) → Input.Valid z t → Plan (q4 (ieval q9 i))) (internalSpace Dyn) q72 (fun i => instLawElInternalSpaceDyn (Input.P z))
                                                                       (fun i x => instLawForallHom) (fun i p {r} h t ht => Plan.both (pan (q10 i) p (q60 (q10 i) h)) (smelt (q10 i) (q61 h) t ht)) q71 :) :); (@plot_fun q2 (fun i => Batch
                                                                       (q4 i)) (fun i x => NSA.Obj.El (Input.P z) → {r : NSA.Obj.El (Input.Voices z (q4 i))} → Clear x r → (t : NSA.Obj.El (Input.Cmd z r)) → Input.Valid z t → Plan
                                                                       (q4 i)) q7 q75 (fun i => instLawElInternalSpaceDyn (batches (q4 i))) (fun i x => instLawForallHom) (fun i x p {r} h t ht => Plan.both (pan x p (q60 x h)) (smelt x
                                                                       (q61 h) t ht)) q74 :) :); (@plot_fun q1 (fun i => q5.Wire) (fun i x => (x_1 : Batch x) → NSA.Obj.El
                                                                                                    (Input.P z) → {r : NSA.Obj.El (Input.Voices z x)} → Clear x_1 r → (t : NSA.Obj.El (Input.Cmd z r)) → Input.Valid z t → Plan x) q7
                                                                                                    (Space.hom q7 q75) (fun i => instLawSubtype fun a => Input.Active z a) (fun i x => instLawForallHom) (fun i {a} x p {r} h t ht => Plan.both
                                                                                                    (pan x p (q60 x h)) (smelt x (q61 h) t ht)) q77 :))

@[simp] theorem cloak_local (h : x.Clear r) {t : z.Cmd r} (ht : z.Valid t) (i : z.loc) :
    (localAt i).zone (x.cloak p h t ht) =
      if Inside p i then x.molten Oracle.master i h.sings t ht else ⊥ := by
  rw [cloak,Lab.zone_both,pan_local]
  split_ifs
  · exact inf_eq_right.mpr (x.molten_sub _ _ h ht)
  · exact bot_inf_eq _

/-- Batch mute in integrated hot. Laws by checking locally. -/
def hush (h : x.Clear r) (t : z.Cmd r) (ht : z.Valid t) : (H z).Zone a :=
  (ambient z).zone (x.cloak p h t ht)

theorem legal_hush : Legal (@hush z) := by unfold hush; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                             fun J_5 r_4 x_5 a => plot_fun fun J_6 r_5 x_6 a => Plot.app (Plot.app (Lab.legal_zone (ambient z) J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app
                                             (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6)
                                             (plot_id J_6))))))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_cloak J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app
  (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (Plot.app
  (Plot.asLegal ‹Plot x_1› J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6)
  (plot_id J_6)))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))))
  (Plot.app (Plot.asLegal ‹Plot x_3› J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))) (plot_proof fun i => x_4 (ieval r_4 (ieval r_5 i)))) (Plot.app
  (Plot.asLegal ‹Plot x_5› J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))) (plot_proof fun i => x_6 i))

variable (h : x.Clear r) {t : z.Cmd r}

theorem hush_le (ht : z.Valid t) :
    x.hush p h t ht ≤ red p (x.zone h.1) := by
  rw [hush,cloak,Lab.zone_both,red_eq]; exact inf_le_left

theorem hush_zero :
    x.hush p h 0 Input.valid_zero = red p (x.zone h.1) := by
  rw [red_eq]
  apply ambient_eq; intro i
  rw [cloak_local,pan_local,molten_empty _ _ _ h _ (by (suffices q0 : ∀ (capture : Frame), ∀ (x9 : capture.K.V), ∀ (x10 : Shape capture.g), ∀ {x11 : Voice x10}, @Eq (Test (capture.K.hot x9) x11.Band) (@OfNat.ofNat (Frame.Cmd capture x11)
                                                          (nat_lit 0) _ x9) 0 from (by
                                                           set_option backward.isDefEq.respectTransparency false in
                                                           have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q31 := (fun (q4 : Reidx q1)
                                                             (q5 : (i : ShelfModel.Sample) → (q2 (q4.run i)).K.V) (q6 : Rep q4.stage i q5) => have q29 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Shape (q2 (q4.run
                                                             (q7.run i))).g) (q9 : Rep q7.stage a.val q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i)))
                                                             (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
                                                             (Input.shapes z) _ a.val _ q8 q10 q9 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q11 :); have q27 := (fun (q13 : Reidx q7.stage)
                                                             (q14 : (i : ShelfModel.Sample) → Voice (q8 (q13.run i))) (q15 : Rep q13.stage r q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i =>
                                                             q2 (q4.run (q7.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
                                                             ρ.2.K.V) (Input.loc z) _ i _ (fun i => q5 (q7.run (q13.run i))) q16 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q5 q6 q7) q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
                                                             Shape ρ.1.2.g) (Input.shapes z) _ a.val _ (fun i => q8 (q13.run i)) q17 (Rep.reidx q9 q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2)
                                                             (Input.Voices z a) _ r _ q14 q18 q15 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.instZeroElCmd._proof_1 z a r) _ (@Transfer.Prog.models_push _ _ _ _ _ r _ q14
                                                             (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q16 (Rep.reidx q9 q13)) q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.1.2 ρ.2) (Input.Cmd z r) _ 0 _
                                                             (fun i => 0) q19 q20 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ρ.1.1.1.2 = 0) _ _ q21 :); have q25 := (fun (q23 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run
                                                             (q13.run q23)))) (q5 (q7.run (q13.run q23))) (q8 (q13.run q23)) (q14 q23) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q22 q25) :) :); (Transfer.discharge _ _
                                                             (Input.Voices z a) _ _ q12 q27 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
                                                             (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q29 :) :); (Transfer.discharge _ _ (Input.loc z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                             (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q31 :) :);
                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q33 :)
                                                           exact Transfer.doneClose _ _ q35); clear r h hush_zero i; intro capture i capture r); rfl)]

theorem hush_add {u : z.Cmd r} (ht : z.Valid t) (hu : z.Valid u) :
    x.hush p h (t+u) (ht.add hu) = x.hush p h t ht ⊓ x.hush p h u hu := by
  unfold hush
  rw [← Lab.zone_both]
  apply ambient_eq; intro i
  by_cases e : Inside p i
  · simpa [e] using! x.molten_add Oracle.master i h.sings ht hu
  · simp [e]

theorem hush_stereo {s : z.Voices b} {y : Batch b}
    (k : y.Clear s) {u : z.Cmd s} (ht : z.Valid t) (hu : z.Valid u) :
    (x.pair y).hush p (h.pair k) _ (ht.stereo hu) =
      (x.hush p h t ht).prod (y.hush p k u hu) := by
  unfold hush
  rw [← Lab.zone_pair]
  apply ambient_eq; intro i
  rw [Lab.zone_pair,cloak_local,cloak_local,cloak_local]
  split_ifs
  · exact x.molten_stereo _ _ h k ht hu
  · symm; apply Zone.dim_eq_zero.mp; simp

theorem hush_wait (ht : z.Valid t) (d : Tick z.G) :
    x.hush p h _ (ht.waitCmd d.nonneg) =
      (red p (x.zone h.1)).rollPre (z.G.res d.val) (x.hush p h t ht) := by
  unfold hush
  rw [red_eq,← Lab.zone_pre]
  apply ambient_eq; intro i
  rw [Lab.zone_pre,pan_local,cloak_local,cloak_local]
  split_ifs
  · exact x.molten_wait _ _ h ht d
  · symm; apply bot_unique; intro _ _ m; exact (Zone.mem_rollPre.mp m).1

theorem hush_tap (f : z.sig.Arr a b) :
    x.hush p h _ (Input.valid_tap f) = (red p (x.zone h.1)).ker f := by
  rw [red_eq,← Lab.zone_ker]
  apply ambient_eq; intro i
  rw [Lab.zone_ker,pan_local,cloak_local]
  split_ifs
  · exact x.molten_exact _ _ h _ f (by (suffices q0 : ∀ (capture : Frame) (i : capture.K.V) (capture_1 : Shape capture.g) {r : Voice capture_1} (capture_2 : Shape capture.g)
                                          (f : Shape.Hom capture_1 capture_2), Frame.tap capture r f i = Frame.tap capture r f i from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           let q10 := Input.shapes z
                                           have q60 := fun (q1 : ShelfModel.Stage) => have q58 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q56 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2
                                             (q4.run i)).K.V) (q6 : Rep q4.stage i q5) => have q54 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q7.run i))).g) (q9 : Rep q7.stage a.val q8) =>
                                             have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :);
                                             have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q12 :); have q52 := (fun
                                             (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → Voice (q8 (q14.run i))) (q16 : Rep q14.stage r q15) => have q50 := (fun (q17 : Reidx q14.stage) (q18 : (i : ShelfModel.Sample) → Shape (q2
                                             (q4.run (q7.run (q14.run (q17.run i))))).g) (q19 : Rep q17.stage b.val q18) => have q20 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) q17 :);
                                             have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q14.run (q17.run i))))) (@Transfer.Prog.models_empty q17.stage) q20 :);
                                             have q22 := (Rep.reidx (@Rep.reidx _ q10 _ a.val q8 q9 q14) q17 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q14.run (q17.run i))) q21 q22 :);
                                             have q24 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ b.val _ q18 q23 q19 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q24 :);
                                             have q48 := (fun (q26 : Reidx q17.stage) (q27 : (i : ShelfModel.Sample) → Shape.Hom (q8 (q14.run (q17.run (q26.run i)))) (q18 (q26.run i))) (q28 : Rep q26.stage f q27) => have q29 := (Rep.reidx
                                             (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q5 q6 q7) q14) q17) q26 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
                                             (q7.run (q14.run (q17.run (q26.run i)))))) (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ _ _ z.f _ q20 q26) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K.V)
                                             (Input.loc z) _ i _ (fun i => q5 (q7.run (q14.run (q17.run (q26.run i))))) q30 q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ a.val _ (fun i => q8 (q14.run
                                             (q17.run (q26.run i)))) q31 (@Rep.reidx _ q10 _ a.val _ q22 q26) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Input.Voices z a) _ r _ (fun i => q15 (q17.run
                                             (q26.run i))) q32 (Rep.reidx (Rep.reidx q16 q17) q26) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q14.run (q17.run (q26.run i)))) q30
                                             (@Rep.reidx _ q10 _ a.val _ q22 q26) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ b.val _ (fun i => q18 (q26.run i)) q34 (Rep.reidx q19 q26) :);
                                             have q36 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Input.Voices z a) _ r _ (fun i => q15 (q17.run (q26.run i))) q35 (Rep.reidx (Rep.reidx q16 q17) q26) :);
                                             have q37 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (Input.Map z a b) _ f _ q27 q36 q28 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _
                                             (@Input.tap._proof_1 z a b r f) _ q37 :); have q39 := (@Transfer.Prog.models_push q26.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × ρ.2.K.V) × Shape ρ.1.2.g) × Voice ρ.2) (fun ρ =>
                                             Frame.Cmd ρ.1.1.1.2 ρ.2) (Input.Cmd z r) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Voice ρ.2) (Input.Voices z a) (Transfer.Prog.push
                                             ((ρ : (_ : PUnit.{1}) × Frame) × ρ.2.K.V) (fun ρ => Shape ρ.1.2.g) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => ρ.2.K.V) (Input.loc z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                             Frame) (fixed Frame) Transfer.Prog.empty z.f) i) a.val) r) (Input.tap z r f) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q14.run (q17.run (q26.run i)))))⟩, q5 (q7.run (q14.run (q17.run
                                             (q26.run i))))⟩, q8 (q14.run (q17.run (q26.run i)))⟩, q15 (q17.run (q26.run i))⟩) (fun i => Frame.tap (q2 (q4.run (q7.run (q14.run (q17.run (q26.run i)))))) (q15 (q17.run (q26.run i)))
                                             (q27 i)) q33 q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.1.1.2.g) q10 _ b.val _ (fun i => q18 (q26.run i)) q39 (Rep.reidx q19 q26) :);
                                             have q41 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.2) (Input.Map z a b) _ f _ q27 q40 q28 :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                             ρ.1.1.2 ρ.1.1.1.1.1.2 = Frame.tap ρ.1.1.1.1.1.1.2 ρ.1.1.1.2 ρ.2 ρ.1.1.1.1.1.2) _ _ q41 :);
                                             have q46 : (∀ (q43 : ShelfModel.Sample), Frame.tap (q2 (q4.run (q7.run (q14.run (q17.run (q26.run q43)))))) (q15 (q17.run (q26.run q43))) (q27 q43) (q5 (q7.run (q14.run (q17.run
                                               (q26.run q43))))) = Frame.tap (q2 (q4.run (q7.run (q14.run (q17.run (q26.run q43)))))) (q15 (q17.run (q26.run q43))) (q27 q43) (q5 (q7.run (q14.run (q17.run (q26.run q43)))))) := (fun
                                             (q43 : ShelfModel.Sample) => let q44 := (q14.run (q17.run (q26.run q43)) :); (@q0 (q2 (q4.run (q7.run q44))) (q5 (q7.run q44)) (q8 q44) (q15 (q17.run (q26.run q43))) (q18 (q26.run q43))
                                             (q27 q43) :) :); (Transfer.doneBase q26.stage _ (Transfer.finish _ _ q42 q46) :) :); (Transfer.discharge _ _ (Input.Map z a b) _ _ q25 q48 :) :); (Transfer.discharge _ _ q10 _ _
                                             (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx
                                             (Rep.reidx q3 q4) q7) q14))) q50 :) :); (Transfer.discharge _ _ (Input.Voices z a) _ _ q13 q52 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                             (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q54 :) :); (Transfer.discharge _ _ (Input.loc z) _ _
                                             (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q56 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q58 :)
                                           exact Transfer.doneClose _ _ q60); rename_i qc0; clear r h hush_tap f i qc0; intro capture i capture r capture f); rfl)
  · rw [Zone.ker_bot]

/-- Any subzone splits along masks. Check equality locally
(phrased with `W ⊓ red ...` on right since hypothesis needn't localize). -/
theorem hush_split (mask : IPred z.loc) (W : (H z).Zone a)
    (hw : W ≤ red p (x.zone h.1)) :
    (W ⊓ x.hush p h _ (Input.valid_blind mask)) ⊔
      (W ⊓ x.hush p h _ (Input.valid_blind (z.flip mask))) = W := by
  refine Eq.trans ?_ (inf_eq_left.mpr hw)
  obtain ⟨E,rfl⟩ := (ambient z).rep W
  unfold hush
  rw [red_eq,← Lab.zone_both,← Lab.zone_both,← Lab.zone_either,← Lab.zone_both]
  apply ambient_eq; intro i
  have e : i ∈ z.flip mask ↔ ¬ i ∈ mask := by (suffices q0 : ∀ (capture : Frame) (mask : capture.K.V → Prop) (i : capture.K.V), (fun v => ¬mask v) i ↔ ¬mask i from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  have q15 := @ieval._proof_1 (Input.loc z) (fixed Prop) (Input.flip z mask) i
                                                  have q25 := @ieval._proof_1 (Input.loc z) (fixed Prop) mask i
                                                  have q41 := fun (q1 : ShelfModel.Stage) => have q39 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                    (fixed Frame) _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ =>
                                                    Type) (GermKit.U.standard Type) _ (Input.loc z) _ (fun i => (q2 i).K.V) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                    (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q6 (@Transfer.tr_std q1 Type Prop) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :);
                                                    have q37 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → (q2 (q9.run i)).K.V → Prop) (q11 : Rep q9.stage mask q10) => have q35 := (fun (q12 : Reidx q9.stage)
                                                    (q13 : (i : ShelfModel.Sample) → (q2 (q9.run (q12.run i))).K.V) (q14 : Rep q12.stage i q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
                                                    (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q9) q12) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q16 :);
                                                    have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.loc z) _ (fun i => (q2 (q9.run (q12.run i))).K.V)
                                                    (@Transfer.Prog.models_empty q12.stage) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q18
                                                    (@Transfer.tr_std q12.stage Type Prop) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.flip._proof_1 z mask) _ (@Transfer.Prog.models_push _ _ _ _ _ mask _ _ q16
                                                    (@Rep.reidx _ _ _ mask q10 q11 q12)) :); have q21 := (@Transfer.Prog.models_push q12.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr (Input.loc z) (fixed Prop))
                                                    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty
                                                    (Input.loc z)) (fixed Prop)) (Input.flip z mask) (fun i => ⟨⟨PUnit.unit, (q2 (q9.run (q12.run i))).K.V⟩, Prop⟩) (fun i v => ¬q10 (q12.run i) v) q19 q20 :);
                                                    have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Input.loc z) _ i _ q13 q21 q14 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval
                                                    (Input.flip z mask) i) _ (fun i => ¬q10 (q12.run i) (q13 i)) (@Transfer.Prog.models_empty q12.stage) (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q22) :);
                                                    have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr (Input.loc z) (fixed Prop)) _ mask _ (fun i =>
                                                    q10 (q12.run i)) q19 (@Rep.reidx _ _ _ mask q10 q11 q12) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Input.loc z) _ i _ q13 q26 q14 :);
                                                    have q28 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval mask i) _ (fun i => q10 (q12.run i) (q13 i)) (@Transfer.Prog.models_empty q12.stage)
                                                    (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q27) :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q28 :); have q30 := (Transfer.tr_iff (i ∈ Input.flip z mask) _ _ _ q24
                                                    (Transfer.tr_not (i ∈ mask) _ q29) :); have q33 := (fun (q31 : ShelfModel.Sample) => q0 (q2 (q9.run (q12.run q31))) (q10 (q12.run q31)) (q13 q31) :); (Transfer.doneBase q12.stage _
                                                    (Transfer.finish _ _ q30 q33) :) :); (Transfer.discharge _ _ (Input.loc z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
                                                    (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q9))) q35 :) :); (Transfer.discharge _ _ (IPred (Input.loc z)) _ _ q8 q37 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q39 :)
                                                  exact Transfer.doneClose _ _ q41); clear mask i; intro capture mask i); rfl
  simp only [Lab.zone_either,Lab.zone_both,cloak_local,pan_local,x.molten_blind _ _ h,e]
  split_ifs <;> simp
