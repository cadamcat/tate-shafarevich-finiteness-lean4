-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.FQ.Voice
public import OAI.NumberTheory.EllipticRank.FQ.Qualified

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank
open Gems OAI.NumberTheory.RankCircuits Flow NSA
set_option synthInstance.maxSize 4096

namespace FQ.Frame.Valid

variable {F : Frame} {a b : Shape F.g} {r : Voice a}

theorem zero : F.Valid (0 : F.Cmd r) := by intro v; simp

theorem add {t u : F.Cmd r} (h : F.Valid t) (k : F.Valid u) : F.Valid (t+u) :=
  fun v => ⟨(h v).1.add (k v).1,
    Test.bounded_add.mpr ⟨(h v).2.1,(k v).2.1⟩,
    (h v).2.2.add (k v).2.2⟩

theorem shift {t : F.Cmd r} (h : F.Valid t) {d} (hd : 0 ≤ d) :
    F.Valid (r := r) (fun v => (t v).shift (-d)) :=
  fun v => ⟨(h v).1.shift _,((h v).2.1.shift _).mono (by simpa using hd), (h v).2.2.shift⟩

theorem tap (f : a.Hom b) : F.Valid (F.tap r f) :=
  fun _ => ⟨Test.additive_exact _ ((f.compLeft F.g.Rep).toAddMonoidHom.comp r.cast),
    Test.bounded_exact.mpr le_rfl,Qualified.exact⟩

theorem blind (mask) : F.Valid (F.blind r mask) := by
  intro v
  unfold Frame.blind
  split
  · exact ⟨Test.additive_exact _ r.cast,Test.bounded_exact.mpr le_rfl,Qualified.exact⟩
  · simp

theorem stereo {s : Voice b} {t : F.Cmd r} {u : F.Cmd s} (h : F.Valid t) (k : F.Valid u) :
    F.Valid (F.stereo t u) :=
  fun v => ⟨((h v).1.pull (AddMonoidHom.fst r.Band s.Band)).add
      ((k v).1.pull (AddMonoidHom.snd r.Band s.Band)),
    Test.bounded_add.mpr
      ⟨Test.bounded_pull.mpr (h v).2.1, Test.bounded_pull.mpr (k v).2.1⟩,
    (h v).2.2.pull.add (k v).2.2.pull⟩

end FQ.Frame.Valid

namespace FQ.Input
variable {z : Input} {a b : z.Reg} {r : z.Voices a}

theorem valid_zero : z.Valid (0 : z.Cmd r) := by (suffices q0 : ∀ (capture : Frame), ∀ (x5 : Shape capture.g), ∀ {x6 : Voice x5}, @Frame.Valid capture x5 x6 0 from (by
                                                     set_option backward.isDefEq.respectTransparency false in
                                                     have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q24 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape
                                                       (q2 (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i))
                                                       (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ q5 q7 q6 :);
                                                       have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q8 :); have q23 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Voice (q5 (q10.run i)))
                                                       (q12 : Rep q10.stage r q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage)
                                                       (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q5 (q10.run i)) q13
                                                       (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Voices z a) _ r _ q11 q14 q12 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
                                                       (@instZeroElCmd._proof_1 z a r) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) (Cmd z r) _ 0 _ (fun i => 0) q15 q16 :);
                                                       have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => Frame.Valid ρ.1.1.1.2 ρ.2) _ _ q17 :); have q21 := (fun (q19 : ShelfModel.Sample) => @q0 (q2 (q4.run (q10.run q19))) (q5
                                                       (q10.run q19)) (q11 q19) :); (Transfer.doneBase q10.stage _ (Transfer.finish (@Valid z a r 0) _ q18 q21) :) :); (Transfer.discharge _ _ (Voices z a) _ _ q9 q23 :) :);
                                                       (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q24 :) :);
                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q26 :)
                                                     exact Transfer.doneClose _ _ q28); clear r valid_zero; intro capture capture r); exact Frame.Valid.zero

theorem Valid.add {t u : z.Cmd r} (h : z.Valid t) (k : z.Valid u) : z.Valid (t+u) := by
  (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) {r : Voice capture_1} {t : Frame.Cmd capture r}, Frame.Valid capture t → ∀ {u : Frame.Cmd capture r}, Frame.Valid capture u → Frame.Valid capture (t + u) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q13 := Voices z a
      let q21 := Cmd z r
      have q66 := fun (q1 : ShelfModel.Stage) => have q64 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q62 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
        (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q8 :); have q61 := (fun (q10 : Reidx q4.stage)
        (q11 : (i : ShelfModel.Sample) → Voice (q5 (q10.run i))) (q12 : Rep q10.stage r q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i)))
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q5 (q10.run i)) q14 (@Rep.reidx _ _ _ a.val q5 q6 q10) :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q13 _ r _ q11 q15 q12 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q16 :); have q60 := (fun (q18 : Reidx q10.stage)
        (q19 : (i : ShelfModel.Sample) → Frame.Cmd (q2 (q4.run (q10.run (q18.run i)))) (q11 (q18.run i))) (q20 : Rep q18.stage t q19) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
        (q10.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q5 (q10.run
        (q18.run i))) q22 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q10) q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q13 _ r _ (fun i => q11 (q18.run i)) q23 (Rep.reidx q12 q18) :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) q21 _ t _ q19 q24 q20 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => Frame.Valid ρ.1.1.1.2 ρ.2) _ _ q25 :); have q59 := (fun (q27 : Reidx q18.stage)
        (q28 : ∀ (i : ShelfModel.Sample), Frame.Valid (q2 (q4.run (q10.run (q18.run (q27.run i))))) (q19 (q27.run i))) => have q29 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q18) q27 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q18.run (q27.run i))))) (@Transfer.Prog.models_empty q27.stage) q29 :); have q31 := (Rep.reidx (@Rep.reidx _ _ _ a.val _
        (@Rep.reidx _ _ _ a.val q5 q6 q10) q18) q27 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q5 (q10.run (q18.run (q27.run i)))) q30 q31 :); have q33 := (Transfer.Prog.models_push _
        (fun ρ => Voice ρ.2) q13 _ r _ (fun i => q11 (q18.run (q27.run i))) q32 (Rep.reidx (Rep.reidx q12 q18) q27) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q33 :); have q58 := (fun
        (q35 : Reidx q27.stage) (q36 : (i : ShelfModel.Sample) → Frame.Cmd (q2 (q4.run (q10.run (q18.run (q27.run (q35.run i)))))) (q11 (q18.run (q27.run (q35.run i))))) (q37 : Rep q35.stage u q36) =>
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q18.run (q27.run (q35.run i)))))) (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ _ _ z.f _ q29 q35) :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q5 (q10.run (q18.run (q27.run (q35.run i))))) q38 (Rep.reidx q31 q35) :); have q40 := (Rep.reidx (Rep.reidx
        (Rep.reidx q12 q18) q27) q35 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q13 _ r _ (fun i => q11 (q18.run (q27.run (q35.run i)))) q39 q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame.Cmd ρ.1.1.2 ρ.2) q21 _ u _ q36 q41 q37 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => Frame.Valid ρ.1.1.1.2 ρ.2) _ _ q42 :); have q57 := (fun (q44 : Reidx q35.stage) (q45 : ∀ (i : ShelfModel.Sample), Frame.Valid (q2
        (q4.run (q10.run (q18.run (q27.run (q35.run (q44.run i))))))) (q36 (q44.run i))) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q18.run (q27.run (q35.run
        (q44.run i))))))) (@Transfer.Prog.models_empty q44.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q29 q35) q44) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q5 (q10.run
        (q18.run (q27.run (q35.run (q44.run i)))))) q46 (Rep.reidx (Rep.reidx q31 q35) q44) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q13 _ r _ (fun i => q11 (q18.run (q27.run (q35.run (q44.run i))))) q47
        (@Rep.reidx _ q13 _ r _ q40 q44) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) q21 _ t _ (fun i => q19 (q27.run (q35.run (q44.run i)))) q48 (@Rep.reidx _ q21 _ t _ (@Rep.reidx _ q21 _ t _
        (@Rep.reidx _ q21 _ t q19 q20 q27) q35) q44) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.1.2 ρ.1.2) q21 _ u _ (fun i => q36 (q44.run i)) q49 (@Rep.reidx _ q21 _ u q36 q37 q44) :);
        have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddElCmd._proof_1 z a r t u) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) q21 _ (t + u) _ (fun i => q19 (q27.run (q35.run (q44.run i))) + q36
        (q44.run i)) q48 q51 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => Frame.Valid ρ.1.1.1.2 ρ.2) _ _ q52 :); have q55 := (fun (q54 : ShelfModel.Sample) => q0 _ _ (q28 (q35.run (q44.run q54))) (q45 q54) :);
        (Transfer.doneBase q44.stage _ (Transfer.finish (Valid z (t + u)) _ q53 q55) :) :); (Transfer.dischargeProof _ _ _ k _ q43 q57 :) :); (Transfer.discharge _ _ q21 _ _ q34 q58 :) :); (Transfer.dischargeProof _ _ _ h _ q26 q59 :) :);
        (Transfer.discharge _ _ q21 _ _ q17 q60 :) :); (Transfer.discharge _ _ q13 _ _ q9 q61 :) :); (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
        (@Transfer.Prog.models_empty q1) q3)) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q64 :)
      exact Transfer.doneClose _ _ q66); clear r add t u h k; intro capture capture r t h u k); exact h.add k

theorem Valid.waitCmd {t : z.Cmd r} (h : z.Valid t) {d} (hd : 0 ≤ d) :
    z.Valid (z.waitCmd t d) := by (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) {r : Voice capture_1} {t : Frame.Cmd capture r}, Frame.Valid capture t → ∀ {d : ℝ}, 0 ≤ d → Frame.Valid capture fun v => Test.shift (t v)
                                     (-d) from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      have q38 := @_root_.OAI.NumberTheory.EllipticRank.FQ.Input.waitCmd._proof_1 z a r t d
                                      have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q52 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2
                                        (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                        (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q8 :);
                                        have q51 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Voice (q5 (q10.run i))) (q12 : Rep q10.stage r q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                        (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
                                        (shapes z) _ a.val _ (fun i => q5 (q10.run i)) q13 (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Voices z a) _ r _ q11 q14 q12 :);
                                        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q15 :); have q50 := (fun (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → Frame.Cmd (q2 (q4.run (q10.run
                                        (q17.run i)))) (q11 (q17.run i))) (q19 : Rep q17.stage t q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q17.run i))))
                                        (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q5 (q10.run
                                        (q17.run i))) q20 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q10) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Voices z a) _ r _ (fun i => q11 (q17.run i)) q21
                                        (Rep.reidx q12 q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) (Cmd z r) _ t _ q18 q22 q19 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                        Frame.Valid ρ.1.1.1.2 ρ.2) _ _ q23 :); have q49 := (fun (q25 : Reidx q17.stage) (q26 : ∀ (i : ShelfModel.Sample), Frame.Valid (q2 (q4.run (q10.run (q17.run (q25.run i))))) (q18 (q25.run i))) =>
                                        have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std q25.stage ℝ 0) :); have q47 := (fun
                                        (q27 : ShelfModel.Sample → ℝ) (q28 : Rep q25.stage d q27) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q27 q29 q28 :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                        ρ.1.2 ≤ ρ.2) _ _ q30 :); have q46 := (fun (q32 : Reidx q25.stage) (q33 : ∀ (i : ShelfModel.Sample), 0 ≤ q27 (q32.run i)) => have q34 := (Rep.reidx (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val _
                                        (@Rep.reidx _ _ _ a.val q5 q6 q10) q17) q25) q32 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q17.run (q25.run (q32.run i))))))
                                        (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) q25) q32) :); have q36 := (Transfer.Prog.models_push _
                                        (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q5 (q10.run (q17.run (q25.run (q32.run i))))) q35 q34 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Voices z a) _ r _
                                        (fun i => q11 (q17.run (q25.run (q32.run i)))) q36 (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _ (Rep.reidx q12 q17) q25) q32) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
                                        Frame.Cmd ρ.1.1.2 ρ.2) (Cmd z r) _ t _ (fun i => q18 (q25.run (q32.run i))) q37 (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t q18 q19 q25) q32) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                        (fixed ℝ) _ d _ (fun i => q27 (q32.run i)) q39 (Rep.reidx q28 q32) :); have q41 := (@Transfer.Prog.models_push q32.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) (fun ρ =>
                                        Frame.Cmd ρ.1.1.2 ρ.2) (Cmd z r) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2) (Voices z a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
                                        Shape ρ.2.g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) r) (Input.waitCmd z t d) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q17.run
                                        (q25.run (q32.run i)))))⟩, q5 (q10.run (q17.run (q25.run (q32.run i))))⟩, q11 (q17.run (q25.run (q32.run i)))⟩) (fun i v => Test.shift (q18 (q25.run (q32.run i)) v) (-q27 (q32.run i))) q37
                                        (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q40) :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => Frame.Valid ρ.1.1.1.2 ρ.2) _ _ q41 :); have q44 := (fun (q43 : ShelfModel.Sample) => q0 _ _ (q26
                                        (q32.run q43)) (q33 q43) :); have q45 := (Transfer.finish (Valid z (Input.waitCmd z t d)) _ q42 q44 :); (Transfer.doneBase q32.stage _ q45 :) :); (Transfer.dischargeProof _ _ _ hd _ q31 q46 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25.stage Type ℝ) q47 :) :); (Transfer.dischargeProof _ _ _ h _ q24 q49 :) :); (Transfer.discharge _ _ (Cmd z r) _ _ q16 q50 :) :);
                                        (Transfer.discharge _ _ (Voices z a) _ _ q9 q51 :) :); (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                        (@Transfer.Prog.models_empty q1) q3)) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q54 :)
                                      exact Transfer.doneClose _ _ q56); clear r waitCmd t h d hd; intro capture capture r t h d hd); exact h.shift hd

set_option allowUnsafeReducibility true in
attribute [local reducible] Input.pair Input.pairShape in
theorem Valid.stereo {s : z.Voices b} {t : z.Cmd r} {u : z.Cmd s}
    (h : z.Valid t) (k : z.Valid u) : z.Valid (z.stereo t u) := by
  (suffices q0 : ∀ (capture : Frame)
     (capture_1 : Shape capture.g) {r : Voice capture_1} {t : Frame.Cmd capture r}, Frame.Valid capture t → ∀ (capture_2 : Shape capture.g) {s : Voice capture_2} {u : Frame.Cmd capture s}, Frame.Valid capture u → Frame.Valid capture
     (Frame.stereo capture t u) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := shapes z
      have q67 := @_root_.OAI.NumberTheory.EllipticRank.FQ.Input.stereo._proof_1 z a b r s t u
      have q89 := fun (q1 : ShelfModel.Stage) => have q87 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q85 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
        (q6 : Rep q4.stage a.val q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q9 :); have q84 := (fun (q11 : Reidx q4.stage)
        (q12 : (i : ShelfModel.Sample) → Voice (q5 (q11.run i))) (q13 : Rep q11.stage r q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run i)))
        (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q11.run i)) q14 (@Rep.reidx _ q7 _ a.val q5 q6 q11) :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Voices z a) _ r _ q12 q15 q13 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q16 :); have q83 := (fun (q18 : Reidx q11.stage)
        (q19 : (i : ShelfModel.Sample) → Frame.Cmd (q2 (q4.run (q11.run (q18.run i)))) (q12 (q18.run i))) (q20 : Rep q18.stage t q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
        (q11.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q11.run
        (q18.run i))) q21 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q11) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Voices z a) _ r _ (fun i => q12 (q18.run i)) q22 (Rep.reidx q13 q18) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) (Cmd z r) _ t _ q19 q23 q20 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => Frame.Valid ρ.1.1.1.2 ρ.2) _ _ q24 :); have q82 := (fun
        (q26 : Reidx q18.stage) (q27 : ∀ (i : ShelfModel.Sample), Frame.Valid (q2 (q4.run (q11.run (q18.run (q26.run i))))) (q19 (q26.run i))) => have q80 := (fun (q28 : Reidx q26.stage) (q29 : (i : ShelfModel.Sample) → Shape (q2 (q4.run
        (q11.run (q18.run (q26.run (q28.run i)))))).g) (q30 : Rep q28.stage b.val q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run (q18.run (q26.run (q28.run i))))))
        (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q18) q26) q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q7 _ b.val _ q29 q31 q30 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q32 :); have q52 := (Rep.reidx (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val _
        (@Rep.reidx _ q7 _ a.val q5 q6 q11) q18) q26) q28 :); have q79 := (fun (q34 : Reidx q28.stage) (q35 : (i : ShelfModel.Sample) → Voice (q29 (q34.run i))) (q36 : Rep q34.stage s q35) => have q37 := (Transfer.Prog.models_push _
        (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run (q18.run (q26.run (q28.run (q34.run i))))))) (@Transfer.Prog.models_empty q34.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q18) q26) q28) q34) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ (fun i => q29 (q34.run i)) q37 (@Rep.reidx _ q7 _ b.val q29 q30 q34) :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Voices z b) _ s _ q35 q38 q36 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q39 :); have q78 := (fun (q41 : Reidx q34.stage)
        (q42 : (i : ShelfModel.Sample) → Frame.Cmd (q2 (q4.run (q11.run (q18.run (q26.run (q28.run (q34.run (q41.run i)))))))) (q35 (q41.run i))) (q43 : Rep q41.stage u q42) => have q44 := (Rep.reidx (@Rep.reidx _ _ _ z.f _
        (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q18) q26) q28) q34) q41 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run
        (q18.run (q26.run (q28.run (q34.run (q41.run i)))))))) (@Transfer.Prog.models_empty q41.stage) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ (fun i => q29 (q34.run (q41.run i))) q45
        (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val q29 q30 q34) q41) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Voices z b) _ s _ (fun i => q35 (q41.run i)) q46 (Rep.reidx q36 q41) :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) (Cmd z s) _ u _ q42 q47 q43 :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => Frame.Valid ρ.1.1.1.2 ρ.2) _ _ q48 :); have q62 := (Rep.reidx
        (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _ (Rep.reidx q13 q18) q26) q28) q34) q41 :); have q68 := (Rep.reidx (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t q19 q20 q26) q28) q34) q41 :);
        have q77 := (fun (q50 : Reidx q41.stage) (q51 : ∀ (i : ShelfModel.Sample), Frame.Valid (q2 (q4.run (q11.run (q18.run (q26.run (q28.run (q34.run (q41.run (q50.run i))))))))) (q42 (q50.run i))) => have q53 := (Rep.reidx (Rep.reidx
        (Rep.reidx q52 q34) q41) q50 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run (q18.run (q26.run (q28.run (q34.run (q41.run (q50.run i)))))))))
        (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx _ _ _ z.f _ q44 q50) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q11.run (q18.run (q26.run (q28.run (q34.run (q41.run
        (q50.run i)))))))) q54 q53 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q29 (q34.run (q41.run (q50.run i)))) q55 (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val _
        (@Rep.reidx _ q7 _ b.val q29 q30 q34) q41) q50) :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (pairShape._proof_1 z a.val b.val) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ ((pair z a b).val) _
        (fun i => Shape.prod (q5 (q11.run (q18.run (q26.run (q28.run (q34.run (q41.run (q50.run i)))))))) (q29 (q34.run (q41.run (q50.run i))))) q54 q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _
        (fun i => q5 (q11.run (q18.run (q26.run (q28.run (q34.run (q41.run (q50.run i)))))))) q54 q53 :); have q60 := (Rep.reidx (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val q29 q30 q34) q41) q50 :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q29 (q34.run (q41.run (q50.run i)))) q59 q60 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Voices z a) _ r _ (fun i =>
        q12 (q18.run (q26.run (q28.run (q34.run (q41.run (q50.run i))))))) q61 (Rep.reidx q62 q50) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Voices z b) _ s _ (fun i => q35 (q41.run (q50.run i))) q63 (Rep.reidx
        (Rep.reidx q36 q41) q50) :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@prodVoice._proof_2 z a b r s) _ q64 :); have q66 := (@Transfer.Prog.models_push q50.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
        Voice ρ.2) (Voices z (pair z a b)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (pair z a b).val) (prodVoice z r s)
        (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q18.run (q26.run (q28.run (q34.run (q41.run (q50.run i))))))))⟩, Shape.prod (q5 (q11.run (q18.run (q26.run (q28.run (q34.run (q41.run (q50.run i)))))))) (q29 (q34.run (q41.run
        (q50.run i))))⟩) (fun i => Voice.prod (q12 (q18.run (q26.run (q28.run (q34.run (q41.run (q50.run i))))))) (q35 (q41.run (q50.run i)))) q58 q65 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.1.1.2 ρ.1.2)
        (Cmd z r) _ t _ (fun i => q19 (q26.run (q28.run (q34.run (q41.run (q50.run i)))))) q64 (Rep.reidx q68 q50) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.1.1.1.2 ρ.1.2) (Cmd z s) _ u _ (fun i => q42
        (q50.run i)) q69 (@Rep.reidx _ _ _ u q42 q43 q50) :); have q71 := (@Transfer.Prog.models_push q50.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) (Cmd z (prodVoice z r s))
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2) (Voices z (pair z a b)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
        (fixed Frame) Transfer.Prog.empty z.f) (pair z a b).val) (prodVoice z r s)) (Input.stereo z t u) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q18.run (q26.run (q28.run (q34.run (q41.run (q50.run i))))))))⟩, Shape.prod (q5 (q11.run
        (q18.run (q26.run (q28.run (q34.run (q41.run (q50.run i)))))))) (q29 (q34.run (q41.run (q50.run i))))⟩, Voice.prod (q12 (q18.run (q26.run (q28.run (q34.run (q41.run (q50.run i))))))) (q35 (q41.run (q50.run i)))⟩) (fun i =>
        Frame.stereo (q2 (q4.run (q11.run (q18.run (q26.run (q28.run (q34.run (q41.run (q50.run i))))))))) (q19 (q26.run (q28.run (q34.run (q41.run (q50.run i)))))) (q42 (q50.run i))) q66 (Transfer.Prog.rep_read _ _ _ _ _ q67 _ q70) :);
        have q72 := (Transfer.Prog.tr_readProp _ (fun ρ => Frame.Valid ρ.1.1.1.2 ρ.2) _ _ q71 :); have q75 := (fun (q73 : ShelfModel.Sample) => q0 _ _ (q27 (q28.run (q34.run (q41.run (q50.run q73))))) _ (q51 q73) :);
        have q76 := (Transfer.finish (Valid z (Input.stereo z t u)) _ q72 q75 :); (Transfer.doneBase q50.stage _ q76 :) :); (Transfer.dischargeProof _ _ _ k _ q49 q77 :) :); (Transfer.discharge _ _ (Cmd z s) _ _ q40 q78 :) :);
        (Transfer.discharge _ _ (Voices z b) _ _ q33 q79 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q18) q26))) q80 :) :); (Transfer.dischargeProof _ _ _ h _ q25 q82 :) :); (Transfer.discharge _ _ (Cmd z r) _ _ q17 q83 :) :); (Transfer.discharge _ _
        (Voices z a) _ _ q10 q84 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q85 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q87 :)
      exact Transfer.doneClose _ _ q89); clear r stereo s t u h k; intro capture capture r t h capture s u k); exact h.stereo k

theorem valid_tap (f : z.Map a b) : z.Valid (z.tap r f) := by
  (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) {r : Voice capture_1} (capture_2 : Shape capture.g) (f : Shape.Hom capture_1 capture_2), Frame.Valid capture (Frame.tap capture r f) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q46 := fun (q1 : ShelfModel.Stage) => have q44 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q42 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
        (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q8 :); have q41 := (fun (q10 : Reidx q4.stage)
        (q11 : (i : ShelfModel.Sample) → Voice (q5 (q10.run i))) (q12 : Rep q10.stage r q11) => have q39 := (fun (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q10.run (q13.run i)))).g)
        (q15 : Rep q13.stage b.val q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q10) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q5 (q10.run (q13.run i))) q16 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q10) q13) :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (shapes z) _ b.val _ q14 q17 q15 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q18 :); have q38 := (fun (q20 : Reidx q13.stage)
        (q21 : (i : ShelfModel.Sample) → Shape.Hom (q5 (q10.run (q13.run (q20.run i)))) (q14 (q20.run i))) (q22 : Rep q20.stage f q21) => have q23 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q13) q20 :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q13.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q23 :); have q25 := (Rep.reidx (@Rep.reidx _ _ _ a.val _
        (@Rep.reidx _ _ _ a.val q5 q6 q10) q13) q20 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q5 (q10.run (q13.run (q20.run i)))) q24 q25 :); have q27 := (Transfer.Prog.models_push _
        (fun ρ => Voice ρ.2) (Voices z a) _ r _ (fun i => q11 (q13.run (q20.run i))) q26 (Rep.reidx (Rep.reidx q12 q13) q20) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (shapes z) _ b.val _ (fun i => q14
        (q20.run i)) q26 (@Rep.reidx _ _ _ b.val q14 q15 q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Voices z a) _ r _ (fun i => q11 (q13.run (q20.run i))) q28 (Rep.reidx (Rep.reidx q12 q13) q20) :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (Map z a b) _ f _ q21 q29 q22 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@tap._proof_1 z a b r f) _ q30 :);
        have q32 := (@Transfer.Prog.models_push q20.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) (Cmd z r) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
        Voice ρ.2) (Voices z a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) r) (tap z r f) (fun i =>
        ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q13.run (q20.run i))))⟩, q5 (q10.run (q13.run (q20.run i)))⟩, q11 (q13.run (q20.run i))⟩) (fun i => Frame.tap (q2 (q4.run (q10.run (q13.run (q20.run i))))) (q11 (q13.run (q20.run i)))
        (q21 i)) q27 q31 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => Frame.Valid ρ.1.1.1.2 ρ.2) _ _ q32 :); have q36 := (fun (q34 : ShelfModel.Sample) => @q0 (q2 (q4.run (q10.run (q13.run (q20.run q34))))) (q5 (q10.run (q13.run
        (q20.run q34)))) (q11 (q13.run (q20.run q34))) (q14 (q20.run q34)) (q21 q34) :); (Transfer.doneBase q20.stage _ (Transfer.finish (Valid z (tap z r f)) _ q33 q36) :) :); (Transfer.discharge _ _ (Map z a b) _ _ q19 q38 :) :);
        (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q4) q10))) q39 :) :);
        (Transfer.discharge _ _ (Voices z a) _ _ q9 q41 :) :); (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
        (@Transfer.Prog.models_empty q1) q3)) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q44 :)
      exact Transfer.doneClose _ _ q46); clear r valid_tap f; intro capture capture r capture f); exact Frame.Valid.tap _

theorem valid_blind (mask) : z.Valid (z.blind r mask) := by
  (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) {r : Voice capture_1} (mask : capture.K.V → Prop), Frame.Valid capture (Frame.blind capture r mask) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q32 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
        (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q8 :); have q31 := (fun (q10 : Reidx q4.stage)
        (q11 : (i : ShelfModel.Sample) → Voice (q5 (q10.run i))) (q12 : Rep q10.stage r q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (loc z) _ (fun i => (q2 (q4.run (q10.run i))).K.V)
        (@Transfer.Prog.models_empty q10.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q10.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q4) q10))) :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q13 (@Transfer.tr_std q10.stage Type Prop) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q14 :); have q29 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → (q2 (q4.run (q10.run (q16.run i)))).K.V → Prop) (q18 : Rep q16.stage mask q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
        (shapes z) _ a.val _ (fun i => q5 (q10.run (q16.run i))) q19 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q10) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Voices z a) _ r _ (fun i => q11
        (q16.run i)) q20 (Rep.reidx q12 q16) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@blind._proof_1 z a r mask) _ (@Transfer.Prog.models_push _ _ _ _ _ mask _ q17 q21 q18) :); have q23 := (@Transfer.Prog.models_push q16.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) (Cmd z r) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2) (Voices z a) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) r) (blind z r mask) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run
        (q16.run i)))⟩, q5 (q10.run (q16.run i))⟩, q11 (q16.run i)⟩) (fun i => Frame.blind (q2 (q4.run (q10.run (q16.run i)))) (q11 (q16.run i)) (q17 i)) q21 q22 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Frame.Valid ρ.1.1.1.2 ρ.2) _ _ q23 :); have q27 := (fun (q25 : ShelfModel.Sample) => @q0 (q2 (q4.run (q10.run (q16.run q25)))) (q5 (q10.run (q16.run q25))) (q11 (q16.run q25)) (q17 q25) :); have q28 := (Transfer.finish (Valid z
        (blind z r mask)) _ q24 q27 :); (Transfer.doneBase q16.stage _ q28 :) :); (Transfer.discharge _ _ (IPred (loc z)) _ _ q15 q29 :) :); (Transfer.discharge _ _ (Voices z a) _ _ q9 q31 :) :); (Transfer.discharge _ _ (shapes z) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q34 :)
      exact Transfer.doneClose _ _ q36); clear r valid_blind mask; intro capture capture r mask); exact Frame.Valid.blind _
