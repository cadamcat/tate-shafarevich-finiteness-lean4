-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Particle.Observe

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical

namespace Run
open ShelfModel Oracle

def lost (f : Read) : Event :=
  Transfer.Prog.read ((_ : (_ : PUnit.{1}) × (Oracle.World → ℝ)) × Clock) (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) (fun ρ x => ¬(1 < x (delta% (delta% ρ.1).2) ∧ x (delta% (delta% ρ.1).2) < (delta% ρ.2).M)) (Transfer.Prog.push
    ((_ : PUnit.{1}) × (Oracle.World → ℝ)) (fun ρ => Clock) (fixed Clock) (Transfer.Prog.push PUnit.{1} (fun ρ => Oracle.World → ℝ) Read Transfer.Prog.empty f) dial) Event (by
      (set_option backward.isDefEq.respectTransparency false in
       have q18 := fun (q1 : Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Oracle.World) :);
         have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q4 (@Transfer.tr_std q1 Type ℝ) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :);
         have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _
         (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) q6) (@Transfer.tr_std q1 Type ℝ))) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q9 (@Transfer.tr_std q1 Type Prop) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q16 := (fun (q2 : Sample → Clock)
         (q3 : Rep q1 dial q2) => have q15 := (fun (q7 : Sample → Oracle.World → ℝ) (q8 : Rep q1 f q7) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Read _ f _ q7 (@Transfer.Prog.models_empty q1) q8 :);
         have q13 := (Transfer.Prog.models_push _ (fun ρ => Clock) (fixed Clock) _ dial _ q2 q12 q3 :); have q14 := (Transfer.Prog.fits _ (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) (fun ρ x =>
         ¬(1 < x ρ.1.2 ∧ x ρ.1.2 < ρ.2.M)) _ Event _ q13 q11 :); (Transfer.doneBase q1 _ q14 :) :); (Transfer.dischargeFixed _ _ Read _ _ q6 q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Clock) q16 :)
       exact Transfer.doneClose _ _ q18))

def won (a f : Read) : Event :=
  Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × (Oracle.World → ℝ)) × Clock) × (Oracle.World → ℝ)) (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) (fun ρ x => x (delta% (delta% (delta% ρ.1).1).2) ≤ (1 + (delta% (delta% ρ.1).2).e) * x
    (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × (Oracle.World → ℝ)) × Clock) (fun ρ => Oracle.World → ℝ) Read (Transfer.Prog.push ((_ : PUnit.{1}) × (Oracle.World → ℝ)) (fun ρ => Clock) (fixed Clock)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Oracle.World → ℝ) Read Transfer.Prog.empty a) dial) f) Event (by
      (set_option backward.isDefEq.respectTransparency false in
       have q22 := fun (q1 : Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Oracle.World) :);
         have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q4 (@Transfer.tr_std q1 Type ℝ) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :);
         have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _
         (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) q6) (@Transfer.tr_std q1 Type ℝ))) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q11 (@Transfer.tr_std q1 Type Prop) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q20 := (fun (q2 : Sample → Clock)
         (q3 : Rep q1 dial q2) => have q19 := (fun (q7 : Sample → Oracle.World → ℝ) (q8 : Rep q1 a q7) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Read _ a _ q7 (@Transfer.Prog.models_empty q1) q8 :);
         have q15 := (Transfer.Prog.models_push _ (fun ρ => Clock) (fixed Clock) _ dial _ q2 q14 q3 :); have q18 := (fun (q9 : Sample → Oracle.World → ℝ) (q10 : Rep q1 f q9) => have q16 := (Transfer.Prog.models_push _ (fun ρ =>
         Oracle.World → ℝ) Read _ f _ q9 q15 q10 :); have q17 := (Transfer.Prog.fits _ (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) (fun ρ x => x ρ.1.1.2 ≤ (1 + ρ.1.2.e) * x ρ.2) _ Event _ q16 q13 :); (Transfer.doneBase q1 _ q17 :) :);
         (Transfer.dischargeFixed _ _ Read _ _ q6 q18 :) :); (Transfer.dischargeFixed _ _ Read _ _ q6 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Clock) q20 :)
       exact Transfer.doneClose _ _ q22))

namespace Trail

variable {r} {t : Trail r} {a f : Read}

theorem loses (h : t.Knows (lost f)) : ¬Box (t.observer.eval f) := by
  obtain ⟨x,e,b⟩ := consistent (t.exactCost f) h
  unfold lost dial at b
  unfold Box ceiling
  rw [show precision - t.observer.eval f = t.residual f from sub_sub_cancel ..]
  (suffices q0 : ∀ {f : Oracle.World → ℝ} (capture : ℝ) (x : (Oracle.World → ℝ) → ℝ), x f = capture → ∀ (capture_1 : ℝ)
     (capture_2 : ℕ), ¬(1 < x f ∧ x f < (schedule capture_1 capture_2).M) → ¬(1 < capture ∧ capture < Real.exp capture_1) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q11 := fixed Prop
      let q12 := atCost f (residual t f)
      let q27 := fixed Clock
      let q28 := Transfer.Prog.push PUnit.{1} (fun ρ => Oracle.World → ℝ) Read Transfer.Prog.empty f
      let q29 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × ℕ) (fun ρ => Clock) (fun ρ => schedule ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ)
        (fixed ℝ) Transfer.Prog.empty precision) size) q27 dial._proof_1
      let q30 := Transfer.Prog.push ((_ : PUnit.{1}) × (Oracle.World → ℝ)) (fun ρ => Clock) q27 q28 q29
      have q48 := fun (q31 : Stage) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q31) (@Transfer.tr_std q31 Type Oracle.World) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q34 (@Transfer.tr_std q31 Type ℝ) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty q31) (@Transfer.Prog.rep_readType q31 _ _ _ _
        (@Transfer.Prog.models_push q31 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q31 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q31) q36) (@Transfer.tr_std q31 Type ℝ))) :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ q11 _ (fun i => Prop) q41 (@Transfer.tr_std q31 Type Prop) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :); have q46 := (fun (q32 : Sample → Clock)
        (q33 : Rep q31 dial q32) => have q45 := (fun (q37 : Sample → Oracle.World → ℝ) (q38 : Rep q31 f q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Read _ f _ q37 (@Transfer.Prog.models_empty q31) q38 :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Clock) q27 _ dial _ q32 q39 q33 :); have q44 := (Transfer.Prog.fits _ (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) (fun ρ x => ¬(1 < x ρ.1.2 ∧ x ρ.1.2 < ρ.2.M)) _ Event _ q40 q43 :);
        (Transfer.doneBase q31 _ q44 :) :); (Transfer.dischargeFixed _ _ Read _ _ q36 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type Clock) q46 :)
      have q49 := Transfer.doneClose _ _ q48
      let q50 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × (Oracle.World → ℝ)) × Clock) (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) (fun ρ x => ¬(1 < x ρ.1.2 ∧ x ρ.1.2 < ρ.2.M)) q30 Event q49
      have q91 := fun (q1 : Stage) => have q2 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Oracle.World) :);
        have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q2 (@Transfer.tr_std q1 Type ℝ) :); have q4 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q3 :);
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) q4) (@Transfer.tr_std q1 Type ℝ))) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q11 _ (fun i => Prop) q13 (@Transfer.tr_std q1 Type Prop) :); have q90 := (fun (q5 : Sample → Oracle.World → ℝ) (q6 : Rep q1 f q5) => have q88 := (fun (q7 : Sample → ℝ) (q8 : Rep q1 (residual t f) q7) =>
        have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (atCost._proof_1 f (residual t f)) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q7 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ f _ q5 (@Transfer.Prog.models_empty q1) q6) q8) :);
        have q16 := (@Transfer.Prog.models_push q1 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Vector q11) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Vector) q11) q12 (fun i => ⟨⟨PUnit.unit, (Oracle.World → ℝ) → ℝ⟩, Prop⟩) (fun i x => x (q5 i) = q7 i) q14 q15 :); have q86 := (fun
        (q9 : Sample → (Oracle.World → ℝ) → ℝ) (q10 : Rep q1 x q9) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Vector _ x _ q9 q16 q10 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 Vector q11 q12 x) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Prop) q11 _ (ieval q12 x) _ (fun i => q9 i (q5 i) = q7 i) (@Transfer.Prog.models_empty q1) q18 :);
        have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q19 :); have q85 := (fun (q21 : Reidx q1) (q22 : ∀ (i : Sample), q9 (q21.run i) (q5 (q21.run i)) = q7 (q21.run i)) => have q51 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q21.stage) (@Transfer.tr_std q21.stage Type Oracle.World) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q51 (@Transfer.tr_std q21.stage Type ℝ) :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ Read _ (fun i => Oracle.World → ℝ) (@Transfer.Prog.models_empty q21.stage) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q54
        (@Transfer.tr_std q21.stage Type ℝ) :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Vector _ (fun i =>
        (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty q21.stage) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q11 _ (fun i => Prop) q57 (@Transfer.tr_std q21.stage Type Prop) :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Read _ f _ (fun i => q5 (q21.run i)) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q6 q21) :); have q83 := (fun (q23 : Sample → ℝ)
        (q24 : Rep q21.stage precision q23) => have q81 := (fun (q25 : Sample → ℕ) (q26 : Rep q21.stage size q25) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Clock) q27 _ q29 _ (fun i => schedule (q23 i) (q25 i)) q59
        (@Transfer.Prog.rep_read _ _ _ _ _ q27 dial._proof_1 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ q25 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ q23 (@Transfer.Prog.models_empty q21.stage) q24) q26)) :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Vector q11) _ q50 _ (fun i x => ¬(1 < x (q5 (q21.run i)) ∧ x (q5 (q21.run i)) < (schedule (q23 i) (q25 i)).M)) q58
        (Transfer.Prog.rep_read _ _ _ q30 _ q49 _ q60) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Vector _ x _ (fun i => q9 (q21.run i)) q61 (Rep.reidx q10 q21) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 Vector q11 q50 x) _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Prop) q11 _ (ieval q50 x) _ (fun i => ¬(1 < q9 (q21.run i) (q5 (q21.run i)) ∧ q9 (q21.run i) (q5 (q21.run i)) < (schedule (q23 i)
        (q25 i)).M)) (@Transfer.Prog.models_empty q21.stage) q63 :); have q65 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q64 :); have q80 := (fun (q66 : Reidx q21.stage) (q67 : ∀ (i : Sample), ¬(1 < q9 (q21.run (q66.run i)) (q5
        (q21.run (q66.run i))) ∧ q9 (q21.run (q66.run i)) (q5 (q21.run (q66.run i))) < (schedule (q23 (q66.run i)) (q25 (q66.run i))).M)) => have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1)
        (@Transfer.Prog.models_empty q66.stage) (@Transfer.tr_std q66.stage ℝ 1) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (residual t f) _ (fun i => q7 (q21.run (q66.run i))) q68 (Rep.reidx
        (Rep.reidx q8 q21) q66) :); have q70 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (residual t f) _ (fun i => q7 (q21.run (q66.run i)))
        (@Transfer.Prog.models_empty q66.stage) (Rep.reidx (Rep.reidx q8 q21) q66) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ precision _ (fun i => q23 (q66.run i)) (@Transfer.Prog.models_empty q66.stage)
        (Rep.reidx q24 q66) :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 precision) _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp precision) _ (fun i => Real.exp (q23
        (q66.run i))) q71 q73 :); have q75 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q74 :); have q76 := (Transfer.tr_not _ _ (Transfer.tr_and _ _ _ _ q70 q75) :); have q78 := (fun (q77 : Sample) => q0 _ _ (q22
        (q66.run q77)) _ _ (q67 q77) :); (Transfer.doneBase q66.stage _ (Transfer.finish _ _ q76 q78) :) :); (Transfer.dischargeProof _ _ _ b _ q65 q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21.stage Type ℕ) q81 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21.stage Type ℝ) q83 :) :); (Transfer.dischargeProof _ _ _ e _ q20 q85 :) :); (Transfer.dischargeFixed _ _ Vector _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) q4) (@Transfer.tr_std q1 Type ℝ))) q86 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q88 :) :); (Transfer.dischargeFixed _ _ Read _ _ q4 q90 :)
      exact Transfer.doneClose _ _ q91); clear f loses h x e b; intro f capture x e capture capture b)
  rw [←e]; exact b

theorem wins (h : t.Knows (won a f)) : Wins (t.observer.eval a) (t.observer.eval f) := by
  obtain ⟨x,e,g,b⟩ := consistent3 (t.exactCost a) (t.exactCost f) h
  unfold won dial at b
  have eq (x) : precision - t.observer.eval x = t.residual x := sub_sub_cancel ..
  unfold Wins
  rw [eq,eq]
  (suffices q0 : ∀ {a : Oracle.World → ℝ} (capture : ℝ) (x : (Oracle.World → ℝ) → ℝ), x a = capture → ∀ {f : Oracle.World → ℝ} (capture_1 : ℝ), x f = capture_1 → ∀ (capture_2 : ℝ)
     (capture_3 : ℕ), x a ≤ (1 + (schedule capture_2 capture_3).e) * x f → capture ≤ (1 + 1 / capture_2 ^ 2) * capture_1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q2 := GermKit.U.standard Type
      let q4 := fixed ℝ
      let q13 := fixed Prop
      let q14 := atCost a (residual t a)
      let q32 := residual t f
      let q33 := atCost f q32
      let q48 := fixed Clock
      let q49 := Transfer.Prog.push PUnit.{1} (fun ρ => Oracle.World → ℝ) Read Transfer.Prog.empty a
      let q50 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × ℕ) (fun ρ => Clock) (fun ρ => schedule ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        ℝ) q4 Transfer.Prog.empty precision) size) q48 dial._proof_1
      let q51 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × (Oracle.World → ℝ)) × Clock) (fun ρ => Oracle.World → ℝ) Read (Transfer.Prog.push ((_ : PUnit.{1}) × (Oracle.World → ℝ)) (fun ρ => Clock) q48 q49 q50) f
      have q73 := fun (q52 : Stage) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q52) (@Transfer.tr_std q52 Type Oracle.World) :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ q4 _ (fun i => ℝ) q55 (@Transfer.tr_std q52 Type ℝ) :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q56 :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty q52) (@Transfer.Prog.rep_readType q52 _ _ _ _ (@Transfer.Prog.models_push q52 _ _ q2 _ q4 _ _
        (@Transfer.Prog.models_push q52 (PUnit.{1}) _ q2 _ _ _ _ (@Transfer.Prog.models_empty q52) q57) (@Transfer.tr_std q52 Type ℝ))) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ q13 _ (fun i => Prop) q62
        (@Transfer.tr_std q52 Type Prop) :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q63 :); have q71 := (fun (q53 : Sample → Clock) (q54 : Rep q52 dial q53) => have q70 := (fun (q58 : Sample → Oracle.World → ℝ)
        (q59 : Rep q52 a q58) => have q65 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Read _ a _ q58 (@Transfer.Prog.models_empty q52) q59 :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
        Clock) q48 _ dial _ q53 q65 q54 :); have q69 := (fun (q60 : Sample → Oracle.World → ℝ) (q61 : Rep q52 f q60) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Read _ f _ q60 q66 q61 :);
        have q68 := (Transfer.Prog.fits _ (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) (fun ρ x => x ρ.1.1.2 ≤ (1 + ρ.1.2.e) * x ρ.2) _ Event _ q67 q64 :); (Transfer.doneBase q52 _ q68 :) :);
        (Transfer.dischargeFixed _ _ Read _ _ q57 q69 :) :); (Transfer.dischargeFixed _ _ Read _ _ q57 q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 Type Clock) q71 :)
      have q74 := Transfer.doneClose _ _ q73
      let q75 := Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × (Oracle.World → ℝ)) × Clock) × (Oracle.World → ℝ)) (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) (fun ρ x => x ρ.1.1.2 ≤ (1 + ρ.1.2.e) * x ρ.2) q51 Event q74
      let q96 := precision ^ 2
      let q97 := 1 / q96
      let q98 := 1 + q97
      have q100 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 1 q96
      have q101 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 precision
      have q130 := fun (q1 : Stage) => have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Oracle.World) :);
        have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ q4 _ (fun i => ℝ) q3 (@Transfer.tr_std q1 Type ℝ) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q15 := (Transfer.Prog.models_push _
        (fun ρ => Type) q2 _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ q2 _ q4 _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q2 _ _ _ _ (@Transfer.Prog.models_empty q1) q6) (@Transfer.tr_std q1 Type ℝ))) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ q13 _ (fun i => Prop) q15 (@Transfer.tr_std q1 Type Prop) :);
        have q129 := (fun (q7 : Sample → Oracle.World → ℝ) (q8 : Rep q1 a q7) => have q127 := (fun (q9 : Sample → ℝ) (q10 : Rep q1 (residual t a) q9) => have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (atCost._proof_1 a (residual t a)) _
        (@Transfer.Prog.models_push q1 _ _ q4 _ _ _ q9 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ a _ q7 (@Transfer.Prog.models_empty q1) q8) q10) :); have q18 := (@Transfer.Prog.models_push q1 ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 → ρ.2) (Arr Vector q13) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q2 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q2 Transfer.Prog.empty Vector) q13) q14 (fun i =>
        ⟨⟨PUnit.unit, (Oracle.World → ℝ) → ℝ⟩, Prop⟩) (fun i x => x (q7 i) = q9 i) q16 q17 :); have q125 := (fun (q11 : Sample → (Oracle.World → ℝ) → ℝ) (q12 : Rep q1 x q11) => have q19 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) Vector _ x _ q11 q18 q12 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Vector q13 q14 x) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Prop) q13 _ (ieval q14 x) _ (fun i => q11 i
        (q7 i) = q9 i) (@Transfer.Prog.models_empty q1) q20 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q21 :); have q124 := (fun (q23 : Reidx q1) (q24 : ∀ (i : Sample), q11 (q23.run i) (q7 (q23.run i)) = q9
        (q23.run i)) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q23.stage) (@Transfer.tr_std q23.stage Type Oracle.World) :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ q4 _ (fun i => ℝ) q25 (@Transfer.tr_std q23.stage Type ℝ) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty q23.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q2 _ q4 _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q2 _ _ _ _ (@Transfer.Prog.models_empty q23.stage) q27) (@Transfer.tr_std q23.stage Type ℝ))) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ q13 _ (fun i => Prop) q34
        (@Transfer.tr_std q23.stage Type Prop) :); have q123 := (fun (q28 : Sample → Oracle.World → ℝ) (q29 : Rep q23.stage f q28) => have q121 := (fun (q30 : Sample → ℝ) (q31 : Rep q23.stage q32 q30) =>
        have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (atCost._proof_1 f q32) _ (@Transfer.Prog.models_push _ _ _ q4 _ q32 _ q30 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ f _ q28 (@Transfer.Prog.models_empty q23.stage) q29) q31) :);
        have q37 := (@Transfer.Prog.models_push q23.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Vector q13) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q2 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q2 Transfer.Prog.empty Vector) q13) q33 (fun i => ⟨⟨PUnit.unit, (Oracle.World → ℝ) → ℝ⟩, Prop⟩) (fun i x => x (q28 i) = q30 i) q35 q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Vector _ x _ (fun i => q11
        (q23.run i)) q37 (Rep.reidx q12 q23) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Vector q13 q33 x) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Prop) q13 _ (ieval q33 x) _ (fun i => q11
        (q23.run i) (q28 i) = q30 i) (@Transfer.Prog.models_empty q23.stage) q39 :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q40 :); have q120 := (fun (q42 : Reidx q23.stage) (q43 : ∀ (i : Sample), q11 (q23.run
        (q42.run i)) (q28 (q42.run i)) = q30 (q42.run i)) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q42.stage)
        (@Transfer.tr_std q42.stage Type Oracle.World) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ q4 _ (fun i => ℝ) q76 (@Transfer.tr_std q42.stage Type ℝ) :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ Read _ (fun i => Oracle.World → ℝ) (@Transfer.Prog.models_empty q42.stage) q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q2 _ q4 _ (fun i => ℝ) q79 (@Transfer.tr_std q42.stage Type ℝ) :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ Vector _ (fun i =>
        (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty q42.stage) q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ q13 _ (fun i => Prop) q82 (@Transfer.tr_std q42.stage Type Prop) :);
        have q84 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Read _ a _ (fun i => q7 (q23.run (q42.run i))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx q8 q23) q42) :); have q118 := (fun (q44 : Sample → ℝ)
        (q45 : Rep q42.stage precision q44) => have q116 := (fun (q46 : Sample → ℕ) (q47 : Rep q42.stage size q46) => have q85 := (Transfer.Prog.models_push _ (fun ρ => Clock) q48 _ q50 _ (fun i => schedule (q44 i) (q46 i)) q84
        (@Transfer.Prog.rep_read _ _ _ _ _ q48 dial._proof_1 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ q46 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ q44 (@Transfer.Prog.models_empty q42.stage) q45) q47)) :);
        have q86 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Read _ f _ (fun i => q28 (q42.run i)) q85 (Rep.reidx q29 q42) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Vector q13) _ q75 _
        (fun i x => x (q7 (q23.run (q42.run i))) ≤ (1 + (schedule (q44 i) (q46 i)).e) * x (q28 (q42.run i))) q83 (Transfer.Prog.rep_read _ _ _ q51 _ q74 _ q86) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Vector _ x _
        (fun i => q11 (q23.run (q42.run i))) q87 (Rep.reidx (Rep.reidx q12 q23) q42) :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Vector q13 q75 x) _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ =>
        Prop) q13 _ (ieval q75 x) _ (fun i => q11 (q23.run (q42.run i)) (q7 (q23.run (q42.run i))) ≤ (1 + (schedule (q44 i) (q46 i)).e) * q11 (q23.run (q42.run i)) (q28 (q42.run i))) (@Transfer.Prog.models_empty q42.stage) q89 :);
        have q91 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q90 :); have q115 := (fun (q92 : Reidx q42.stage) (q93 : ∀ (i : Sample), q11 (q23.run (q42.run (q92.run i))) (q7 (q23.run (q42.run (q92.run i)))) ≤ (1 + (schedule (q44
        (q92.run i)) (q46 (q92.run i))).e) * q11 (q23.run (q42.run (q92.run i))) (q28 (q42.run (q92.run i)))) => have q94 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q23) q42) q92 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _
        (residual t a) _ (fun i => q9 (q23.run (q42.run (q92.run i)))) (@Transfer.Prog.models_empty q92.stage) q94 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q92.stage)
        (@Transfer.tr_std q92.stage ℝ 1) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ precision _ (fun i => q44 (q92.run i)) (@Transfer.Prog.models_empty q92.stage) (Rep.reidx q45 q92) :);
        have q103 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q96 _ (fun i => q44 (q92.run i) ^ 2 :) q99 (Transfer.Prog.rep_read _ _ _ _ _ q101 _ q102) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q97 _ (fun i =>
        1 / q44 (q92.run i) ^ 2 :) q99 (Transfer.Prog.rep_read _ _ _ _ _ q100 _ q103) :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd 1 q97) _ q104 :); have q106 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q4 _ q98 _ (fun i => 1 + 1 / q44 (q92.run i) ^ 2 :) (@Transfer.Prog.models_empty q92.stage) q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q32 _ (fun i => q30 (q42.run (q92.run i))) q106 (Rep.reidx
        (Rep.reidx q31 q42) q92) :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q98 q32) _ q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q98 * q32) _ (fun i => (1 + 1 / q44
        (q92.run i) ^ 2) * q30 (q42.run (q92.run i)) :) q95 q108 :); have q110 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q109 :); have q113 := (fun (q111 : Sample) => q0 _ _ (q24 (q42.run (q92.run q111))) _ (q43
        (q92.run q111)) _ _ (q93 q111) :); (Transfer.doneBase q92.stage _ (Transfer.finish _ _ q110 q113) :) :); (Transfer.dischargeProof _ _ _ b _ q91 q115 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q42.stage Type ℕ) q116 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42.stage Type ℝ) q118 :) :); (Transfer.dischargeProof _ _ _ g _ q41 q120 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q23.stage Type ℝ) q121 :) :); (Transfer.dischargeFixed _ _ Read _ _ q27 q123 :) :); (Transfer.dischargeProof _ _ _ e _ q22 q124 :) :); (Transfer.dischargeFixed _ _ Vector _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 _ _ q2 _ q4 _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q2 _ _ _ _ (@Transfer.Prog.models_empty q1) q6) (@Transfer.tr_std q1 Type ℝ))) q125 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q127 :) :); (Transfer.dischargeFixed _ _ Read _ _ q6 q129 :)
      exact Transfer.doneClose _ _ q130); clear a f wins h x e g b; intro a capture x e f capture g capture capture b)
  rw [←e,←g]; exact b

end Trail

def Won (A : Book) (m : Menu) (a : Read) :=
  a ∈ m ∧ ∀ f ∈ m, ded A (won a f)

def Escape (r : ℕˢ) (s : Anchor) (v : Vector) (m : Menu) :=
  ∃ B : Book, incl origin B ∧ viable B (cost r) ∧ ded B (pin s v) ∧
    ∃ f ∈ m, ded B (lost f)

theorem reply {s : Anchor} {q : Calls} {A : Book} {r}
    (h : response A r ((Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Finset Reader) × Finset (Reader → Prop)) (fun ρ => Finset Reader × Finset (Reader → Prop)) (fun ρ => ((delta% (delta% ρ.1).2), (delta% ρ.2))) (Transfer.Prog.push
      ((_ : PUnit.{1}) × Finset Reader) (fun ρ => Finset (Reader → Prop)) (fixed (Finset (Reader → Prop))) (Transfer.Prog.push PUnit.{1} (fun ρ => Finset Reader) (fixed (Finset Reader)) Transfer.Prog.empty s) q) (fixed Request) (by
                           (set_option backward.isDefEq.respectTransparency false in
                            have qq13 := fun (qq1 : Stage) => have qq4 := (@Transfer.tr_std qq1 Type (Finset (Reader → Prop)) :); have qq11 := (fun (qq2 : Sample → Finset Reader) (qq3 : Rep qq1 s qq2) =>
                              have qq7 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) (fixed (Finset Reader)) _ s _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq10 := (fun (qq5 : Sample → Finset (Reader → Prop))
                              (qq6 : Rep qq1 q qq5) => have qq8 := (Transfer.Prog.models_push _ (fun ρ => Finset (Reader → Prop)) (fixed (Finset (Reader → Prop))) _ q _ qq5 qq7 qq6 :); have qq9 := (Transfer.Prog.fits _ (fun ρ =>
                              Finset Reader × Finset (Reader → Prop)) (fun ρ => (ρ.1.2, ρ.2)) _ (fixed Request) _ qq8 (@Transfer.tr_std qq1 Type Request) :); (Transfer.doneBase qq1 _ qq9 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ qq4 qq10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type (Finset Reader)) qq11 :)
                            exact Transfer.doneClose _ _ qq13))))) :
    ∃ v, ded A (pin s v) ∧
      ∀ m : Menu, (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Finset (Reader → Prop)) × ((Oracle.World → ℝ) → Prop)) (fun ρ => (delta% ρ.2) ∈ (delta% (delta% ρ.1).2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Finset (Reader → Prop))
        (fun ρ => (Oracle.World → ℝ) → Prop) Menu (Transfer.Prog.push PUnit.{1} (fun ρ => Finset (Reader → Prop)) (fixed (Finset (Reader → Prop))) Transfer.Prog.empty q) m)) → (∃ f, f ∈ m) →
        (∃ a, Won A m a) ∨ Escape r s v m := by
  (suffices qqq0 : ∀ (capture : Desk Reader), ∀ (x7 : Clock), ∀ (x8 : Ledger Reader), ∀ {x9 : Ledger Reader}, ∀ {x10 : ℕ}, ∀ {x11 : Finset Reader}, ∀ {x12 : Finset (Reader → Prop)}, (Desk.Response capture x7 x8 x9 x10 (x11, x12)) → @Exists
     ((Oracle.World → ℝ) → ℝ) (fun (v : (Oracle.World → ℝ) → ℝ) => @And (Desk.Ded capture x9 (OfNat.ofNat (nat_lit 1)) fun (x : (Oracle.World → ℝ) → ℝ) => ∀ f ∈ x11, x f = v f)
     (∀ (m : (Oracle.World → ℝ) → Prop), m ∈ x12 → (∃ (f : Oracle.World → ℝ), m f) → (∃ (a : Oracle.World → ℝ), m a ∧ ∀ (f : Oracle.World → ℝ), m f → Desk.Ded capture x9 (OfNat.ofNat (nat_lit 1)) fun (x : (Oracle.World → ℝ) → ℝ) =>
     x a ≤ (OfNat.ofNat (nat_lit 1) + x7.e) * x f) ∨ ∃ (B : Ledger Reader), x8 ⊆ B ∧ Desk.Viable capture B (Clock.span x7 x10) ∧ (Desk.Ded capture B (OfNat.ofNat (nat_lit 1)) fun (x : (Oracle.World → ℝ) → ℝ) =>
     ∀ f ∈ x11, x f = v f) ∧ ∃ (f : Oracle.World → ℝ), m f ∧ Desk.Ded capture B (OfNat.ofNat (nat_lit 1)) fun (x : (Oracle.World → ℝ) → ℝ) => ¬(OfNat.ofNat (nat_lit 1) < x f ∧ x f < x7.M))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let qq8 := fixed (Ledger Reader)
      let qq18 := fixed (Finset (Reader → Prop))
      have qq36 := fun (qq24 : Stage) => have qq27 := (@Transfer.tr_std qq24 Type (Finset (Reader → Prop)) :); have qq34 := (fun (qq25 : Sample → Finset Reader) (qq26 : Rep qq24 s qq25) => have qq30 := (Transfer.Prog.models_push _ (fun ρ =>
        Finset Reader) (fixed (Finset Reader)) _ s _ qq25 (@Transfer.Prog.models_empty qq24) qq26 :); have qq33 := (fun (qq28 : Sample → Finset (Reader → Prop)) (qq29 : Rep qq24 q qq28) => have qq31 := (Transfer.Prog.models_push _ (fun ρ =>
        Finset (Reader → Prop)) qq18 _ q _ qq28 qq30 qq29 :); have qq32 := (Transfer.Prog.fits _ (fun ρ => Finset Reader × Finset (Reader → Prop)) (fun ρ => (ρ.1.2, ρ.2)) _ (fixed Request) _ qq31 (@Transfer.tr_std qq24 Type Request) :);
        (Transfer.doneBase qq24 _ qq32 :) :); (Transfer.dischargeFixed _ _ _ _ _ qq27 qq33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq24 Type (Finset Reader)) qq34 :)
      let qq40 := Transfer.Prog.push ((_ : PUnit.{1}) × Finset Reader) (fun ρ => Finset (Reader → Prop)) qq18 (Transfer.Prog.push PUnit.{1} (fun ρ => Finset Reader) (fixed (Finset Reader)) Transfer.Prog.empty s) q
      have qq41 := Transfer.doneClose _ _ qq36
      let qq46 := GermKit.U.standard Type
      let qq68 := fixed Prop
      let qq91 := Arr Read qq68
      have qq257 := fun (qq1 : Stage) => have qq15 := (@Transfer.tr_std qq1 Type (Finset (Reader → Prop)) :); have qq255 := (fun (qq2 : Sample → Desk Reader) (qq3 : Rep qq1 desk qq2) => have qq19 := (Transfer.Prog.models_push _ (fun ρ =>
        Desk Reader) (fixed (Desk Reader)) _ desk _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq253 := (fun (qq4 : Sample → Clock) (qq5 : Rep qq1 dial qq4) => have qq20 := (Transfer.Prog.models_push _ (fun ρ => Clock)
        (fixed Clock) _ dial _ qq4 qq19 qq5 :); have qq251 := (fun (qq6 : Sample → Ledger Reader) (qq7 : Rep qq1 origin qq6) => have qq21 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) qq8 _ origin _ qq6 qq20 qq7 :);
        have qq249 := (fun (qq9 : Sample → Ledger Reader) (qq10 : Rep qq1 A qq9) => have qq22 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) qq8 _ A _ qq9 qq21 qq10 :); have qq247 := (fun (qq11 : Sample → ℕ)
        (qq12 : Rep qq1 r qq11) => have qq23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ r _ qq11 qq22 qq12 :); have qq245 := (fun (qq13 : Sample → Finset Reader) (qq14 : Rep qq1 s qq13) =>
        have qq37 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) (fixed (Finset Reader)) _ s _ qq13 (@Transfer.Prog.models_empty qq1) qq14 :); have qq244 := (fun (qq16 : Sample → Finset (Reader → Prop)) (qq17 : Rep qq1 q qq16) =>
        have qq38 := (Transfer.Prog.models_push _ (fun ρ => Finset (Reader → Prop)) qq18 _ q _ qq16 qq37 qq17 :); have qq39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq36) _ qq38 :);
        have qq42 := (Transfer.Prog.models_push _ (fun ρ => Request) (fixed Request) _ (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Finset Reader) × Finset (Reader → Prop)) (fun ρ => Finset Reader × Finset (Reader → Prop)) (fun ρ =>
        (ρ.1.2, ρ.2)) qq40 (fixed Request) qq41) _ (fun i => (qq13 i, qq16 i)) qq23 qq39 :); have qq43 := (Transfer.Prog.tr_readProp _ (fun ρ => Desk.Response ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ qq42 :);
        have qq243 := (fun (qq44 : Reidx qq1) (qq45 : ∀ (i : Sample), Desk.Response (qq2 (qq44.run i)) (qq4 (qq44.run i)) (qq6 (qq44.run i)) (qq9 (qq44.run i)) (qq11 (qq44.run i)) (qq13 (qq44.run i), qq16 (qq44.run i))) =>
        have qq47 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty qq44.stage) (@Transfer.tr_std qq44.stage Type Oracle.World) :); have qq48 := (Transfer.Prog.models_push _
        (fun ρ => Type) qq46 _ (fixed ℝ) _ (fun i => ℝ) qq47 (@Transfer.tr_std qq44.stage Type ℝ) :); have qq49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq48 :); have qq50 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) qq46 _ Read _ (fun i => Oracle.World → ℝ) (@Transfer.Prog.models_empty qq44.stage) qq49 :); have qq51 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ (fixed ℝ) _ (fun i => ℝ) qq50
        (@Transfer.tr_std qq44.stage Type ℝ) :); have qq52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq51 :); have qq239 := (fun (qq53 : Obj.El Vector) (qq54 : Reidx qq44.stage) (qq55 : Sample → (Oracle.World → ℝ) → ℝ)
        (qq56 : Rep qq54.stage qq53 qq55) => have qq57 := (Transfer.Prog.models_push _ (fun ρ => Desk Reader) (fixed (Desk Reader)) _ desk _ (fun i => qq2 (qq44.run (qq54.run i))) (@Transfer.Prog.models_empty qq54.stage) (Rep.reidx
        (Rep.reidx qq3 qq44) qq54) :); have qq58 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) qq8 _ A _ (fun i => qq9 (qq44.run (qq54.run i))) qq57 (Rep.reidx (Rep.reidx qq10 qq44) qq54) :);
        have qq59 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) (fixed (Finset Reader)) _ s _ (fun i => qq13 (qq44.run (qq54.run i))) (@Transfer.Prog.models_empty qq54.stage) (Rep.reidx (Rep.reidx qq14 qq44) qq54) :);
        have qq60 := (Transfer.Prog.models_push _ (fun ρ => (Oracle.World → ℝ) → ℝ) Vector _ qq53 _ qq55 qq59 qq56 :); have qq61 := (Transfer.Prog.rep_read _ _ _ _ _ (pin._proof_1 s qq53) _ qq60 :); have qq62 := (Transfer.Prog.models_push _
        (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) Event _ (pin s qq53) _ (fun i x => ∀ f ∈ qq13 (qq44.run (qq54.run i)), x f = qq55 i f) qq58 qq61 :); have qq63 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Desk.Ded ρ.1.1.2 ρ.1.2 1 ρ.2) _ _ qq62 :); have qq64 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty qq54.stage)
        (@Transfer.tr_std qq54.stage Type Oracle.World) :); have qq65 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ (fixed ℝ) _ (fun i => ℝ) qq64 (@Transfer.tr_std qq54.stage Type ℝ) :); have qq66 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ qq65 :); have qq67 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ Read _ (fun i => Oracle.World → ℝ) (@Transfer.Prog.models_empty qq54.stage) qq66 :); have qq69 := (Transfer.Prog.models_push _
        (fun ρ => Type) qq46 _ qq68 _ (fun i => Prop) qq67 (@Transfer.tr_std qq54.stage Type Prop) :); have qq70 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq69 :); have qq236 := (fun (qq71 : Obj.El Menu)
        (qq72 : Reidx qq54.stage) (qq73 : Sample → (Oracle.World → ℝ) → Prop) (qq74 : Rep qq72.stage qq71 qq73) => have qq75 := (Rep.reidx (Rep.reidx (Rep.reidx qq17 qq44) qq54) qq72 :); have qq76 := (Transfer.Prog.models_push _ (fun ρ =>
        Finset (Reader → Prop)) qq18 _ q _ (fun i => qq16 (qq44.run (qq54.run (qq72.run i)))) (@Transfer.Prog.models_empty qq72.stage) qq75 :); have qq77 := (Transfer.Prog.models_push _ (fun ρ =>
        (Oracle.World → ℝ) → Prop) Menu _ qq71 _ qq73 qq76 qq74 :); have qq78 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ qq77 :); have qq79 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ Worlds _ (fun i =>
        Oracle.World) (@Transfer.Prog.models_empty qq72.stage) (@Transfer.tr_std qq72.stage Type Oracle.World) :); have qq80 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ (fixed ℝ) _ (fun i => ℝ) qq79
        (@Transfer.tr_std qq72.stage Type ℝ) :); have qq81 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq80 :); have qq97 := (fun (qq82 : Obj.El Read) (qq83 : Reidx qq72.stage) (qq84 : Sample → Oracle.World → ℝ)
        (qq85 : Rep qq83.stage qq82 qq84) => have qq86 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty qq83.stage) (@Transfer.tr_std qq83.stage Type Oracle.World) :);
        have qq87 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ (fixed ℝ) _ (fun i => ℝ) qq86 (@Transfer.tr_std qq83.stage Type ℝ) :); have qq88 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq87 :);
        have qq89 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ Read _ (fun i => Oracle.World → ℝ) (@Transfer.Prog.models_empty qq83.stage) qq88 :); have qq90 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ qq68 _ (fun i =>
        Prop) qq89 (@Transfer.tr_std qq83.stage Type Prop) :); have qq92 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq91 _ qq71 _ (fun i => qq73 (qq83.run i)) qq90 (Rep.reidx qq74 qq83) :);
        have qq93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Read _ qq82 _ qq84 qq92 qq85 :); have qq94 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Read qq68 qq71 qq82) _ qq93 :); have qq95 := (Transfer.Prog.models_push _
        (fun ρ => Prop) qq68 _ (ieval qq71 qq82) _ (fun i => qq73 (qq83.run i) (qq84 i)) (@Transfer.Prog.models_empty qq83.stage) qq94 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq95 :) :); have qq98 := (Transfer.tr_ex Read _
        (fun f => f ∈ qq71) _ qq81 qq97 :); have qq152 := (Rep.reidx (Rep.reidx (Rep.reidx qq5 qq44) qq54) qq72 :); have qq161 := (fun (qq99 : Obj.El Read) (qq100 : Reidx qq72.stage) (qq101 : Sample → Oracle.World → ℝ)
        (qq102 : Rep qq100.stage qq99 qq101) => have qq103 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty qq100.stage)
        (@Transfer.tr_std qq100.stage Type Oracle.World) :); have qq104 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ (fixed ℝ) _ (fun i => ℝ) qq103 (@Transfer.tr_std qq100.stage Type ℝ) :);
        have qq105 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq104 :); have qq106 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ Read _ (fun i => Oracle.World → ℝ)
        (@Transfer.Prog.models_empty qq100.stage) qq105 :); have qq107 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ qq68 _ (fun i => Prop) qq106 (@Transfer.tr_std qq100.stage Type Prop) :);
        have qq108 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq91 _ qq71 _ (fun i => qq73 (qq100.run i)) qq107 (Rep.reidx qq74 qq100) :); have qq109 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) Read _ qq99 _ qq101 qq108 qq102 :); have qq110 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Read qq68 qq71 qq99) _ qq109 :); have qq111 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq68 _ (ieval qq71 qq99) _
        (fun i => qq73 (qq100.run i) (qq101 i)) (@Transfer.Prog.models_empty qq100.stage) qq110 :); have qq112 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq111 :); have qq159 := (fun (qq113 : Obj.El Read) (qq114 : Reidx qq100.stage)
        (qq115 : Sample → Oracle.World → ℝ) (qq116 : Rep qq114.stage qq113 qq115) => have qq117 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty qq114.stage)
        (@Transfer.tr_std qq114.stage Type Oracle.World) :); have qq118 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ (fixed ℝ) _ (fun i => ℝ) qq117 (@Transfer.tr_std qq114.stage Type ℝ) :);
        have qq119 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq118 :); have qq120 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ Read _ (fun i => Oracle.World → ℝ)
        (@Transfer.Prog.models_empty qq114.stage) qq119 :); have qq121 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ qq68 _ (fun i => Prop) qq120 (@Transfer.tr_std qq114.stage Type Prop) :);
        have qq122 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq91 _ qq71 _ (fun i => qq73 (qq100.run (qq114.run i))) qq121 (Rep.reidx (Rep.reidx qq74 qq100) qq114) :); have qq123 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) Read _ qq113 _ qq115 qq122 qq116 :); have qq124 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Read qq68 qq71 qq113) _ qq123 :); have qq125 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq68 _ (ieval qq71 qq113) _
        (fun i => qq73 (qq100.run (qq114.run i)) (qq115 i)) (@Transfer.Prog.models_empty qq114.stage) qq124 :); have qq126 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq125 :); have qq127 := (Transfer.Prog.models_push _ (fun ρ =>
        Desk Reader) (fixed (Desk Reader)) _ desk _ (fun i => qq2 (qq44.run (qq54.run (qq72.run (qq100.run (qq114.run i)))))) (@Transfer.Prog.models_empty qq114.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (Rep.reidx (Rep.reidx qq3 qq44) qq54) qq72) qq100) qq114) :); have qq128 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) qq8 _ A _ (fun i => qq9 (qq44.run (qq54.run (qq72.run (qq100.run (qq114.run i)))))) qq127
        (@Rep.reidx _ qq8 _ A _ (@Rep.reidx _ qq8 _ A _ (@Rep.reidx _ qq8 _ A _ (Rep.reidx (Rep.reidx qq10 qq44) qq54) qq72) qq100) qq114) :); have qq150 := (fun (qq129 : Stage) => have qq132 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) qq46 _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty qq129) (@Transfer.tr_std qq129 Type Oracle.World) :); have qq133 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ (fixed ℝ) _ (fun i => ℝ) qq132
        (@Transfer.tr_std qq129 Type ℝ) :); have qq134 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq133 :); have qq139 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ)
        (@Transfer.Prog.models_empty qq129) (@Transfer.Prog.rep_readType qq129 _ _ _ _ (@Transfer.Prog.models_push qq129 _ _ qq46 _ _ _ _ (@Transfer.Prog.models_push qq129 (PUnit.{1}) _ qq46 _ _ _ _
        (@Transfer.Prog.models_empty qq129) qq134) (@Transfer.tr_std qq129 Type ℝ))) :); have qq140 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ qq68 _ (fun i => Prop) qq139 (@Transfer.tr_std qq129 Type Prop) :);
        have qq141 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq140 :); have qq148 := (fun (qq130 : Sample → Clock) (qq131 : Rep qq129 dial qq130) => have qq147 := (fun (qq135 : Sample → Oracle.World → ℝ)
        (qq136 : Rep qq129 qq99 qq135) => have qq142 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Read _ qq99 _ qq135 (@Transfer.Prog.models_empty qq129) qq136 :); have qq143 := (Transfer.Prog.models_push _ (fun ρ => Clock)
        (fixed Clock) _ dial _ qq130 qq142 qq131 :); have qq146 := (fun (qq137 : Sample → Oracle.World → ℝ) (qq138 : Rep qq129 qq113 qq137) => have qq144 := (Transfer.Prog.models_push _ (fun ρ =>
        Oracle.World → ℝ) Read _ qq113 _ qq137 qq143 qq138 :); have qq145 := (Transfer.Prog.fits _ (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) (fun ρ x => x ρ.1.1.2 ≤ (1 + ρ.1.2.e) * x ρ.2) _ Event _ qq144 qq141 :);
        (Transfer.doneBase qq129 _ qq145 :) :); (Transfer.dischargeFixed _ _ Read _ _ qq134 qq146 :) :); (Transfer.dischargeFixed _ _ Read _ _ qq134 qq147 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std qq129 Type Clock) qq148 :) :); have qq151 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Read _ qq99 _ (fun i => qq101 (qq114.run i)) (@Transfer.Prog.models_empty qq114.stage)
        (Rep.reidx qq102 qq114) :); have qq153 := (Transfer.Prog.models_push _ (fun ρ => Clock) (fixed Clock) _ dial _ (fun i => qq4 (qq44.run (qq54.run (qq72.run (qq100.run (qq114.run i)))))) qq151 (Rep.reidx
        (Rep.reidx qq152 qq100) qq114) :); have qq154 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Read _ qq113 _ qq115 qq153 qq116 :); have qq155 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ qq150) _ qq154 :); have qq156 := (Transfer.Prog.models_push _ (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) Event _ (won qq99 qq113) _ (fun i x => x (qq101 (qq114.run i)) ≤ (1 + (qq4 (qq44.run (qq54.run
        (qq72.run (qq100.run (qq114.run i)))))).e) * x (qq115 i)) qq128 qq155 :); have qq157 := (Transfer.Prog.tr_readProp _ (fun ρ => Desk.Ded ρ.1.1.2 ρ.1.2 1 ρ.2) _ _ qq156 :); (Transfer.tr_arrow (qq113 ∈ qq71) (ded A
        (won qq99 qq113)) _ _ qq126 qq157 :) :); have qq160 := (Transfer.tr_all Read _ (fun f => f ∈ qq71 → ded A (won qq99 f)) (fun i f => qq73 (qq100.run i) f → Desk.Ded (qq2 (qq44.run (qq54.run (qq72.run (qq100.run i))))) (qq9 (qq44.run
        (qq54.run (qq72.run (qq100.run i))))) 1 fun x => x (qq101 i) ≤ (1 + (qq4 (qq44.run (qq54.run (qq72.run (qq100.run i))))).e) * x f) qq105 qq159 :); (Transfer.tr_and (qq99 ∈ qq71) _ _ _ qq112 qq160 :) :);
        have qq162 := (Transfer.tr_ex Read _ (fun a => Won A qq71 a) (fun i a => qq73 i a ∧ ∀ (f : Oracle.World → ℝ), qq73 i f → Desk.Ded (qq2 (qq44.run (qq54.run (qq72.run i)))) (qq9 (qq44.run (qq54.run (qq72.run i)))) 1 fun x =>
        x a ≤ (1 + (qq4 (qq44.run (qq54.run (qq72.run i)))).e) * x f) qq81 qq161 :); have qq167 := (Rep.reidx (Rep.reidx (Rep.reidx qq7 qq44) qq54) qq72 :); have qq171 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq44) qq54) qq72 :);
        have qq174 := (Rep.reidx (Rep.reidx (Rep.reidx qq12 qq44) qq54) qq72 :); have qq180 := (Rep.reidx (Rep.reidx (Rep.reidx qq14 qq44) qq54) qq72 :); have qq232 := (fun (qq163 : Book) (qq164 : Reidx qq72.stage)
        (qq165 : Sample → Ledger Reader) (qq166 : Rep qq164.stage qq163 qq165) => have qq168 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) qq8 _ origin _ (fun i => qq6 (qq44.run (qq54.run (qq72.run (qq164.run i)))))
        (@Transfer.Prog.models_empty qq164.stage) (Rep.reidx qq167 qq164) :); have qq169 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) qq8 _ qq163 _ qq165 qq168 qq166 :); have qq170 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ⊆ ρ.2) _ _ qq169 :); have qq172 := (Transfer.Prog.models_push _ (fun ρ => Desk Reader) (fixed (Desk Reader)) _ desk _ (fun i => qq2 (qq44.run (qq54.run (qq72.run (qq164.run i))))) (@Transfer.Prog.models_empty qq164.stage)
        (Rep.reidx qq171 qq164) :); have qq173 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) qq8 _ qq163 _ qq165 qq172 qq166 :); have qq175 := (Transfer.Prog.models_push _ (fun ρ => Clock) (fixed Clock) _ dial _ (fun i => qq4
        (qq44.run (qq54.run (qq72.run (qq164.run i))))) (@Transfer.Prog.models_empty qq164.stage) (Rep.reidx qq152 qq164) :); have qq176 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ r _ (fun i => qq11 (qq44.run (qq54.run
        (qq72.run (qq164.run i))))) qq175 (Rep.reidx qq174 qq164) :); have qq177 := (Transfer.Prog.rep_read _ _ _ _ _ (cost._proof_1 r) _ qq176 :); have qq178 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (cost r) _ (fun i =>
        Clock.span (qq4 (qq44.run (qq54.run (qq72.run (qq164.run i))))) (qq11 (qq44.run (qq54.run (qq72.run (qq164.run i)))))) qq173 qq177 :); have qq179 := (Transfer.Prog.tr_readProp _ (fun ρ => Desk.Viable ρ.1.1.2 ρ.1.2 ρ.2) _ _ qq178 :);
        have qq181 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) (fixed (Finset Reader)) _ s _ (fun i => qq13 (qq44.run (qq54.run (qq72.run (qq164.run i))))) (@Transfer.Prog.models_empty qq164.stage) (Rep.reidx qq180 qq164) :);
        have qq182 := (Transfer.Prog.models_push _ (fun ρ => (Oracle.World → ℝ) → ℝ) Vector _ qq53 _ (fun i => qq55 (qq72.run (qq164.run i))) qq181 (Rep.reidx (Rep.reidx qq56 qq72) qq164) :); have qq183 := (Transfer.Prog.rep_read _ _ _ _ _
        (pin._proof_1 s qq53) _ qq182 :); have qq184 := (Transfer.Prog.models_push _ (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) Event _ (pin s qq53) _ (fun i x => ∀ f ∈ qq13 (qq44.run (qq54.run (qq72.run (qq164.run i)))), x f = qq55
        (qq72.run (qq164.run i)) f) qq173 qq183 :); have qq185 := (Transfer.Prog.tr_readProp _ (fun ρ => Desk.Ded ρ.1.1.2 ρ.1.2 1 ρ.2) _ _ qq184 :); have qq186 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ Worlds _ (fun i =>
        Oracle.World) (@Transfer.Prog.models_empty qq164.stage) (@Transfer.tr_std qq164.stage Type Oracle.World) :); have qq187 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ (fixed ℝ) _ (fun i => ℝ) qq186
        (@Transfer.tr_std qq164.stage Type ℝ) :); have qq188 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq187 :); have qq227 := (fun (qq189 : Obj.El Read) (qq190 : Reidx qq164.stage) (qq191 : Sample → Oracle.World → ℝ)
        (qq192 : Rep qq190.stage qq189 qq191) => have qq193 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty qq190.stage)
        (@Transfer.tr_std qq190.stage Type Oracle.World) :); have qq194 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ (fixed ℝ) _ (fun i => ℝ) qq193 (@Transfer.tr_std qq190.stage Type ℝ) :);
        have qq195 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq194 :); have qq196 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ Read _ (fun i => Oracle.World → ℝ)
        (@Transfer.Prog.models_empty qq190.stage) qq195 :); have qq197 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ qq68 _ (fun i => Prop) qq196 (@Transfer.tr_std qq190.stage Type Prop) :);
        have qq198 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq91 _ qq71 _ (fun i => qq73 (qq164.run (qq190.run i))) qq197 (Rep.reidx (Rep.reidx qq74 qq164) qq190) :); have qq199 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) Read _ qq189 _ qq191 qq198 qq192 :); have qq200 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Read qq68 qq71 qq189) _ qq199 :); have qq201 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq68 _ (ieval qq71 qq189) _
        (fun i => qq73 (qq164.run (qq190.run i)) (qq191 i)) (@Transfer.Prog.models_empty qq190.stage) qq200 :); have qq202 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq201 :); have qq220 := (fun (qq203 : Stage) =>
        have qq206 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty qq203) (@Transfer.tr_std qq203 Type Oracle.World) :); have qq207 := (Transfer.Prog.models_push _
        (fun ρ => Type) qq46 _ (fixed ℝ) _ (fun i => ℝ) qq206 (@Transfer.tr_std qq203 Type ℝ) :); have qq208 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq207 :); have qq211 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) qq46 _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty qq203) (@Transfer.Prog.rep_readType qq203 _ _ _ _ (@Transfer.Prog.models_push qq203 _ _ qq46 _ _ _ _ (@Transfer.Prog.models_push qq203
        (PUnit.{1}) _ qq46 _ _ _ _ (@Transfer.Prog.models_empty qq203) qq208) (@Transfer.tr_std qq203 Type ℝ))) :); have qq212 := (Transfer.Prog.models_push _ (fun ρ => Type) qq46 _ qq68 _ (fun i => Prop) qq211
        (@Transfer.tr_std qq203 Type Prop) :); have qq213 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq212 :); have qq218 := (fun (qq204 : Sample → Clock) (qq205 : Rep qq203 dial qq204) => have qq217 := (fun
        (qq209 : Sample → Oracle.World → ℝ) (qq210 : Rep qq203 qq189 qq209) => have qq214 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Read _ qq189 _ qq209 (@Transfer.Prog.models_empty qq203) qq210 :);
        have qq215 := (Transfer.Prog.models_push _ (fun ρ => Clock) (fixed Clock) _ dial _ qq204 qq214 qq205 :); have qq216 := (Transfer.Prog.fits _ (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) (fun ρ x =>
        ¬(1 < x ρ.1.2 ∧ x ρ.1.2 < ρ.2.M)) _ Event _ qq215 qq213 :); (Transfer.doneBase qq203 _ qq216 :) :); (Transfer.dischargeFixed _ _ Read _ _ qq208 qq217 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std qq203 Type Clock) qq218 :) :); have qq221 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq220) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ qq189 _ qq191 (@Transfer.Prog.models_empty qq190.stage) qq192) (@Rep.reidx _ _ _ _ _ (Rep.reidx qq152 qq164) qq190)) :); have qq222 := (Transfer.Prog.models_push _ (fun ρ => Desk Reader) (fixed
        (Desk Reader)) _ desk _ (fun i => qq2 (qq44.run (qq54.run (qq72.run (qq164.run (qq190.run i)))))) (@Transfer.Prog.models_empty qq190.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx qq171 qq164) qq190) :);
        have qq223 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) qq8 _ qq163 _ (fun i => qq165 (qq190.run i)) qq222 (Rep.reidx qq166 qq190) :); have qq224 := (Transfer.Prog.models_push _ (fun ρ =>
        ((Oracle.World → ℝ) → ℝ) → Prop) Event _ (lost qq189) _ (fun i x => ¬(1 < x (qq191 i) ∧ x (qq191 i) < (qq4 (qq44.run (qq54.run (qq72.run (qq164.run (qq190.run i)))))).M)) qq223 qq221 :); have qq225 := (Transfer.Prog.tr_readProp _
        (fun ρ => Desk.Ded ρ.1.1.2 ρ.1.2 1 ρ.2) _ _ qq224 :); (Transfer.tr_and (qq189 ∈ qq71) (ded qq163 (lost qq189)) _ _ qq202 qq225 :) :); have qq228 := (@Transfer.tr_ex qq164.stage Read (fun i => Oracle.World → ℝ) (fun f =>
        f ∈ qq71 ∧ ded qq163 (lost f)) (fun i f => qq73 (qq164.run i) f ∧ Desk.Ded (qq2 (qq44.run (qq54.run (qq72.run (qq164.run i))))) (qq165 i) 1 fun x => ¬(1 < x f ∧ x f < (qq4 (qq44.run (qq54.run (qq72.run
        (qq164.run i))))).M)) qq188 qq227 :); have qq229 := (Transfer.tr_and (ded qq163 (pin s qq53)) _ _ _ qq185 qq228 :); have qq230 := (Transfer.tr_and (viable qq163 (cost r)) _ _ _ qq179 qq229 :); (Transfer.tr_and
        (incl origin qq163) _ _ _ qq170 qq230 :) :); have qq233 := (@Transfer.tr_ex qq72.stage qq8 (fun i => Ledger Reader) (fun B => incl origin B ∧ viable B (cost r) ∧ ded B (pin s qq53) ∧ ∃ f ∈ qq71, ded B (lost f)) (fun i B => qq6
        (qq44.run (qq54.run (qq72.run i))) ⊆ B ∧ Desk.Viable (qq2 (qq44.run (qq54.run (qq72.run i)))) B (Clock.span (qq4 (qq44.run (qq54.run (qq72.run i)))) (qq11 (qq44.run (qq54.run (qq72.run i))))) ∧ (Desk.Ded (qq2 (qq44.run (qq54.run
        (qq72.run i)))) B 1 fun x => ∀ f ∈ qq13 (qq44.run (qq54.run (qq72.run i))), x f = qq55 (qq72.run i) f) ∧ ∃ f, qq73 i f ∧ Desk.Ded (qq2 (qq44.run (qq54.run (qq72.run i)))) B 1 fun x => ¬(1 < x f ∧ x f < (qq4 (qq44.run (qq54.run
        (qq72.run i)))).M)) (@Transfer.tr_std qq72.stage Type (Ledger Reader)) qq232 :); have qq234 := (Transfer.tr_or _ (Escape r s qq53 qq71) _ _ qq162 qq233 :); (Transfer.tr_arrow _ _ _ _ qq78
        (Transfer.tr_arrow _ _ _ _ qq98 qq234) :) :); have qq237 := (Transfer.tr_all Menu _ (fun m => Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Finset (Reader → Prop)) × ((Oracle.World → ℝ) → Prop)) (fun ρ => ρ.2 ∈ ρ.1.2)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Finset (Reader → Prop)) (fun ρ => (Oracle.World → ℝ) → Prop) Menu (Transfer.Prog.push PUnit.{1} (fun ρ => Finset
        (Reader → Prop)) qq18 Transfer.Prog.empty q) m) → (∃ f, f ∈ m) → (∃ a, Won A m a) ∨ Escape r s qq53 m) (fun i m => m ∈ qq16 (qq44.run (qq54.run i)) → (∃ f, m f) → (∃ a, m a ∧ ∀ (f : Oracle.World → ℝ), m f → Desk.Ded (qq2 (qq44.run
        (qq54.run i))) (qq9 (qq44.run (qq54.run i))) 1 fun x => x a ≤ (1 + (qq4 (qq44.run (qq54.run i))).e) * x f) ∨ ∃ B, qq6 (qq44.run (qq54.run i)) ⊆ B ∧ Desk.Viable (qq2 (qq44.run (qq54.run i))) B (Clock.span (qq4 (qq44.run
        (qq54.run i))) (qq11 (qq44.run (qq54.run i)))) ∧ (Desk.Ded (qq2 (qq44.run (qq54.run i))) B 1 fun x => ∀ f ∈ qq13 (qq44.run (qq54.run i)), x f = qq55 i f) ∧ ∃ f, m f ∧ Desk.Ded (qq2 (qq44.run (qq54.run i))) B 1 fun x =>
        ¬(1 < x f ∧ x f < (qq4 (qq44.run (qq54.run i))).M)) qq70 qq236 :); (Transfer.tr_and (ded A (pin s qq53)) _ _ _ qq63 qq237 :) :); have qq240 := (@Transfer.tr_ex qq44.stage Vector (fun i => (Oracle.World → ℝ) → ℝ) (fun v => ded A
        (pin s v) ∧ ∀ (m : Obj.El Menu), Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Finset (Reader → Prop)) × ((Oracle.World → ℝ) → Prop)) (fun ρ => ρ.2 ∈ ρ.1.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Finset (Reader → Prop)) (fun ρ =>
        (Oracle.World → ℝ) → Prop) Menu (Transfer.Prog.push PUnit.{1} (fun ρ => Finset (Reader → Prop)) qq18 Transfer.Prog.empty q) m) → (∃ f, f ∈ m) → (∃ a, Won A m a) ∨ Escape r s v m) (fun i v => (Desk.Ded (qq2 (qq44.run i)) (qq9
        (qq44.run i)) 1 fun x => ∀ f ∈ qq13 (qq44.run i), x f = v f) ∧ ∀ m ∈ qq16 (qq44.run i), (∃ f, m f) → (∃ a, m a ∧ ∀ (f : Oracle.World → ℝ), m f → Desk.Ded (qq2 (qq44.run i)) (qq9 (qq44.run i)) 1 fun x => x a ≤ (1 + (qq4
        (qq44.run i)).e) * x f) ∨ ∃ B, qq6 (qq44.run i) ⊆ B ∧ Desk.Viable (qq2 (qq44.run i)) B (Clock.span (qq4 (qq44.run i)) (qq11 (qq44.run i))) ∧ (Desk.Ded (qq2 (qq44.run i)) B 1 fun x => ∀ f ∈ qq13
        (qq44.run i), x f = v f) ∧ ∃ f, m f ∧ Desk.Ded (qq2 (qq44.run i)) B 1 fun x => ¬(1 < x f ∧ x f < (qq4 (qq44.run i)).M)) qq52 qq239 :); have qq242 := (Transfer.finish _ _ qq240 (fun (qq241 : Sample) => qqq0 _ _ _ (qq45 qq241)) :);
        (Transfer.doneBase qq44.stage _ qq242 :) :); (Transfer.dischargeProof _ _ _ h _ qq43 qq243 :) :); (Transfer.dischargeFixed _ _ _ _ _ qq15 qq244 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type
        (Finset Reader)) qq245 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq247 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type (Ledger Reader)) qq249 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type (Ledger Reader)) qq251 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type Clock) qq253 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type (Desk Reader)) qq255 :)
      exact Transfer.doneClose _ _ qq257); clear s q A r h; intro capture capture capture A r s q h); exact h

theorem witness {s v m} (e : Escape capacity s v m) :
    ∃ u : Observer True, (∀ f : Read, (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Finset Reader) × (Oracle.World → ℝ)) (fun ρ => (delta% ρ.2) ∈ (delta% (delta% ρ.1).2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Finset Reader) (fun ρ =>
      Oracle.World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Finset Reader) (fixed (Finset Reader)) Transfer.Prog.empty s) f)) → u.eval f = precision - v f) ∧
      ∃ a ∈ m, ¬Box (u.eval a) := by
  obtain ⟨B,b,g,p,f,hf,l⟩ := e
  obtain ⟨t,lift⟩ := trail 0 B b (by simpa)
  refine ⟨_,?_,f,hf,Trail.loses (Trail.learns lift l)⟩
  intro a ha
  exact congrArg (precision - ·) (t.at_pin (Trail.learns lift p) a ha)

theorem Trail.spec (t : Trail capacity) : Spec t.observer where
  opt q hq h := by
    obtain ⟨s,hs,guard⟩ := h
    obtain ⟨i,g⟩ := t.query hs hq
    obtain ⟨v,p,b⟩ := reply g

    have all (m : Menu) (hm : (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Finset (Reader → Prop)) × ((Oracle.World → ℝ) → Prop)) (fun ρ => (delta% ρ.2) ∈ (delta% (delta% ρ.1).2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Finset
      (Reader → Prop)) (fun ρ => (Oracle.World → ℝ) → Prop) Menu (Transfer.Prog.push PUnit.{1} (fun ρ => Finset (Reader → Prop)) (fixed (Finset (Reader → Prop))) Transfer.Prog.empty q) m))) : ∃ a, Won (t.stage i) m a := by
      apply (b m hm (guard t.observer (fun _ _ => rfl) m hm).1).resolve_right
      intro e
      obtain ⟨u,r,a,ha,no⟩ := witness e
      refine no ((guard u ?_ m hm).2 a ha)
      intro f hf
      rw [r f hf, ← t.at_pin ⟨i,p⟩ f hf]; rfl

    obtain ⟨pick,w⟩ : ∃ pick : Menu ⟶ᵢ Read,
        ∀ m : Menu, (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Finset (Reader → Prop)) × ((Oracle.World → ℝ) → Prop)) (fun ρ => (delta% ρ.2) ∈ (delta% (delta% ρ.1).2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Finset (Reader → Prop))
          (fun ρ => (Oracle.World → ℝ) → Prop) Menu (Transfer.Prog.push PUnit.{1} (fun ρ => Finset (Reader → Prop)) (fixed (Finset (Reader → Prop))) Transfer.Prog.empty q) m)) → Won (t.stage i) m (pick m) := by
      (suffices qqq0 : ∀ (x13 : Finset (Reader → Prop)), ∀ (capture : Desk Reader), ∀ (x15 : Ledger Reader), ∀ (x16 : Clock), (∀ (m : (Oracle.World → ℝ) → Prop), m ∈ x13 → ∃ (a : Oracle.World → ℝ), m a ∧ ∀ (f : Oracle.World → ℝ), m f → Desk.Ded capture x15
         (OfNat.ofNat (nat_lit 1)) fun (x : (Oracle.World → ℝ) → ℝ) => x a ≤ (OfNat.ofNat (nat_lit 1) + x16.e) * x f) → @Exists (((Oracle.World → ℝ) → Prop) → Oracle.World → ℝ) (fun (pick : ((Oracle.World → ℝ) → Prop) → Oracle.World → ℝ) =>
         ∀ (m : (Oracle.World → ℝ) → Prop), m ∈ x13 → m (pick m) ∧ ∀ (f : Oracle.World → ℝ), m f → Desk.Ded capture x15 (OfNat.ofNat (nat_lit 1)) fun (x : (Oracle.World → ℝ) → ℝ) => x (pick m) ≤ (OfNat.ofNat (nat_lit 1) + x16.e) * x f) from
         (by
          set_option backward.isDefEq.respectTransparency false in
          let qq11 := GermKit.U.standard Type
          let qq16 := fixed Prop
          let qq38 := Arr Read qq16
          let qq110 := Arr Menu Read
          have qq216 := fun (qq1 : Stage) => have qq2 := (@Transfer.tr_std qq1 Type (Finset (Reader → Prop)) :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ Worlds _ (fun i => Oracle.World)
            (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 Type Oracle.World) :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ (fixed ℝ) _ (fun i => ℝ) qq12 (@Transfer.tr_std qq1 Type ℝ) :);
            have qq14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq13 :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ Read _ (fun i => Oracle.World → ℝ) (@Transfer.Prog.models_empty qq1) qq14 :);
            have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ qq16 _ (fun i => Prop) qq15 (@Transfer.tr_std qq1 Type Prop) :); have qq18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq17 :); have qq215 := (fun
            (qq3 : Sample → Finset (Reader → Prop)) (qq4 : Rep qq1 q qq3) => have qq213 := (fun (qq5 : Sample → Desk Reader) (qq6 : Rep qq1 desk qq5) => have qq211 := (fun (qq7 : Sample → Ledger Reader) (qq8 : Rep qq1 (t.stage i) qq7) =>
            have qq209 := (fun (qq9 : Sample → Clock) (qq10 : Rep qq1 dial qq9) => have qq96 := (fun (qq19 : Obj.El Menu) (qq20 : Reidx qq1) (qq21 : Sample → (Oracle.World → ℝ) → Prop) (qq22 : Rep qq20.stage qq19 qq21) =>
            have qq23 := (Transfer.Prog.models_push _ (fun ρ => Finset (Reader → Prop)) (fixed (Finset (Reader → Prop))) _ q _ (fun i => qq3 (qq20.run i)) (@Transfer.Prog.models_empty qq20.stage) (Rep.reidx qq4 qq20) :);
            have qq24 := (Transfer.Prog.models_push _ (fun ρ => (Oracle.World → ℝ) → Prop) Menu _ qq19 _ qq21 qq23 qq22 :); have qq25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ qq24 :);
            have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty qq20.stage) (@Transfer.tr_std qq20.stage Type Oracle.World) :);
            have qq27 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ (fixed ℝ) _ (fun i => ℝ) qq26 (@Transfer.tr_std qq20.stage Type ℝ) :); have qq28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq27 :);
            have qq94 := (fun (qq29 : Obj.El Read) (qq30 : Reidx qq20.stage) (qq31 : Sample → Oracle.World → ℝ) (qq32 : Rep qq30.stage qq29 qq31) => have qq33 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ Worlds _ (fun i =>
            Oracle.World) (@Transfer.Prog.models_empty qq30.stage) (@Transfer.tr_std qq30.stage Type Oracle.World) :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ (fixed ℝ) _ (fun i => ℝ) qq33
            (@Transfer.tr_std qq30.stage Type ℝ) :); have qq35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq34 :); have qq36 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ Read _ (fun i => Oracle.World → ℝ)
            (@Transfer.Prog.models_empty qq30.stage) qq35 :); have qq37 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ qq16 _ (fun i => Prop) qq36 (@Transfer.tr_std qq30.stage Type Prop) :); have qq39 := (Transfer.Prog.models_push _
            (fun ρ => ρ.1.2 → ρ.2) qq38 _ qq19 _ (fun i => qq21 (qq30.run i)) qq37 (Rep.reidx qq22 qq30) :); have qq40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Read _ qq29 _ qq31 qq39 qq32 :);
            have qq41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Read qq16 qq19 qq29) _ qq40 :); have qq42 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq16 _ (ieval qq19 qq29) _ (fun i => qq21 (qq30.run i) (qq31 i))
            (@Transfer.Prog.models_empty qq30.stage) qq41 :); have qq43 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq42 :); have qq92 := (fun (qq44 : Obj.El Read) (qq45 : Reidx qq30.stage) (qq46 : Sample → Oracle.World → ℝ)
            (qq47 : Rep qq45.stage qq44 qq46) => have qq48 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty qq45.stage) (@Transfer.tr_std qq45.stage Type Oracle.World) :);
            have qq49 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ (fixed ℝ) _ (fun i => ℝ) qq48 (@Transfer.tr_std qq45.stage Type ℝ) :); have qq50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq49 :);
            have qq51 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ Read _ (fun i => Oracle.World → ℝ) (@Transfer.Prog.models_empty qq45.stage) qq50 :); have qq52 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ qq16 _
            (fun i => Prop) qq51 (@Transfer.tr_std qq45.stage Type Prop) :); have qq53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq38 _ qq19 _ (fun i => qq21 (qq30.run (qq45.run i))) qq52 (Rep.reidx
            (Rep.reidx qq22 qq30) qq45) :); have qq54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Read _ qq44 _ qq46 qq53 qq47 :); have qq55 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Read qq16 qq19 qq44) _ qq54 :);
            have qq56 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq16 _ (ieval qq19 qq44) _ (fun i => qq21 (qq30.run (qq45.run i)) (qq46 i)) (@Transfer.Prog.models_empty qq45.stage) qq55 :); have qq57 := (Transfer.Prog.tr_readProp _
            (fun ρ => ρ.2) _ _ qq56 :); have qq58 := (Rep.reidx (Rep.reidx (Rep.reidx qq6 qq20) qq30) qq45 :); have qq59 := (Transfer.Prog.models_push _ (fun ρ => Desk Reader) (fixed (Desk Reader)) _ desk _ (fun i => qq5 (qq20.run (qq30.run
            (qq45.run i)))) (@Transfer.Prog.models_empty qq45.stage) qq58 :); have qq60 := (Rep.reidx (Rep.reidx (Rep.reidx qq8 qq20) qq30) qq45 :); have qq61 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) (fixed
            (Ledger Reader)) _ (t.stage i) _ (fun i => qq7 (qq20.run (qq30.run (qq45.run i)))) qq59 qq60 :); have qq83 := (fun (qq62 : Stage) => have qq65 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ Worlds _ (fun i =>
            Oracle.World) (@Transfer.Prog.models_empty qq62) (@Transfer.tr_std qq62 Type Oracle.World) :); have qq66 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ (fixed ℝ) _ (fun i => ℝ) qq65 (@Transfer.tr_std qq62 Type ℝ) :);
            have qq67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq66 :); have qq72 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty qq62)
            (@Transfer.Prog.rep_readType qq62 _ _ _ _ (@Transfer.Prog.models_push qq62 _ _ qq11 _ _ _ _ (@Transfer.Prog.models_push qq62 (PUnit.{1}) _ qq11 _ _ _ _ (@Transfer.Prog.models_empty qq62) qq67)
            (@Transfer.tr_std qq62 Type ℝ))) :); have qq73 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ qq16 _ (fun i => Prop) qq72 (@Transfer.tr_std qq62 Type Prop) :); have qq74 := (Transfer.Prog.rep_readType _ (fun ρ =>
            ρ.1.2 → ρ.2) _ _ qq73 :); have qq81 := (fun (qq63 : Sample → Clock) (qq64 : Rep qq62 dial qq63) => have qq80 := (fun (qq68 : Sample → Oracle.World → ℝ) (qq69 : Rep qq62 qq29 qq68) => have qq75 := (Transfer.Prog.models_push _
            (fun ρ => Oracle.World → ℝ) Read _ qq29 _ qq68 (@Transfer.Prog.models_empty qq62) qq69 :); have qq76 := (Transfer.Prog.models_push _ (fun ρ => Clock) (fixed Clock) _ dial _ qq63 qq75 qq64 :); have qq79 := (fun
            (qq70 : Sample → Oracle.World → ℝ) (qq71 : Rep qq62 qq44 qq70) => have qq77 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Read _ qq44 _ qq70 qq76 qq71 :); have qq78 := (Transfer.Prog.fits _ (fun ρ =>
            ((Oracle.World → ℝ) → ℝ) → Prop) (fun ρ x => x ρ.1.1.2 ≤ (1 + ρ.1.2.e) * x ρ.2) _ Event _ qq77 qq74 :); (Transfer.doneBase qq62 _ qq78 :) :); (Transfer.dischargeFixed _ _ Read _ _ qq67 qq79 :) :);
            (Transfer.dischargeFixed _ _ Read _ _ qq67 qq80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq62 Type Clock) qq81 :) :); have qq84 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Read _ qq29 _
            (fun i => qq31 (qq45.run i)) (@Transfer.Prog.models_empty qq45.stage) (Rep.reidx qq32 qq45) :); have qq85 := (Rep.reidx (Rep.reidx (Rep.reidx qq10 qq20) qq30) qq45 :); have qq86 := (Transfer.Prog.models_push _ (fun ρ => Clock)
            (fixed Clock) _ dial _ (fun i => qq9 (qq20.run (qq30.run (qq45.run i)))) qq84 qq85 :); have qq87 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Read _ qq44 _ qq46 qq86 qq47 :);
            have qq88 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq83) _ qq87 :); have qq89 := (Transfer.Prog.models_push _ (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) Event _ (won qq29 qq44) _ (fun i x => x (qq31
            (qq45.run i)) ≤ (1 + (qq9 (qq20.run (qq30.run (qq45.run i)))).e) * x (qq46 i)) qq61 qq88 :); have qq90 := (Transfer.Prog.tr_readProp _ (fun ρ => Desk.Ded ρ.1.1.2 ρ.1.2 1 ρ.2) _ _ qq89 :); (Transfer.tr_arrow (qq44 ∈ qq19) (ded
            (t.stage i) (won qq29 qq44)) _ _ qq57 qq90 :) :); have qq93 := (Transfer.tr_all Read _ (fun f => f ∈ qq19 → ded (t.stage i) (won qq29 f)) (fun i f => qq21 (qq30.run i) f → Desk.Ded (qq5 (qq20.run (qq30.run i))) (qq7 (qq20.run
            (qq30.run i))) 1 fun x => x (qq31 i) ≤ (1 + (qq9 (qq20.run (qq30.run i))).e) * x f) qq35 qq92 :); (Transfer.tr_and (qq29 ∈ qq19) _ _ _ qq43 qq93 :) :); have qq95 := (Transfer.tr_ex Read _ (fun a => Won (t.stage i) qq19 a)
            (fun i a => qq21 i a ∧ ∀ (f : Oracle.World → ℝ), qq21 i f → Desk.Ded (qq5 (qq20.run i)) (qq7 (qq20.run i)) 1 fun x => x a ≤ (1 + (qq9 (qq20.run i)).e) * x f) qq28 qq94 :); (Transfer.tr_arrow _ _ _ _ qq25 qq95 :) :);
            have qq97 := (Transfer.tr_all Menu _ (fun m => Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Finset (Reader → Prop)) × ((Oracle.World → ℝ) → Prop)) (fun ρ => ρ.2 ∈ ρ.1.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Finset
            (Reader → Prop)) (fun ρ => (Oracle.World → ℝ) → Prop) Menu (Transfer.Prog.push PUnit.{1} (fun ρ => Finset (Reader → Prop)) (fixed (Finset (Reader → Prop))) Transfer.Prog.empty q) m) → ∃ a, Won (t.stage i) m a) (fun i m =>
            m ∈ qq3 i → ∃ a, m a ∧ ∀ (f : Oracle.World → ℝ), m f → Desk.Ded (qq5 i) (qq7 i) 1 fun x => x a ≤ (1 + (qq9 i).e) * x f) qq18 qq96 :); have qq208 := (fun (qq98 : Reidx qq1) (qq99 : ∀ (i : Sample), ∀ m ∈ qq3
            (qq98.run i), ∃ a, m a ∧ ∀ (f : Oracle.World → ℝ), m f → Desk.Ded (qq5 (qq98.run i)) (qq7 (qq98.run i)) 1 fun x => x a ≤ (1 + (qq9 (qq98.run i)).e) * x f) => have qq100 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) qq11 _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty qq98.stage) (@Transfer.tr_std qq98.stage Type Oracle.World) :); have qq101 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ (fixed ℝ) _ (fun i =>
            ℝ) qq100 (@Transfer.tr_std qq98.stage Type ℝ) :); have qq102 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq101 :); have qq103 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ Read _ (fun i =>
            Oracle.World → ℝ) (@Transfer.Prog.models_empty qq98.stage) qq102 :); have qq104 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ qq16 _ (fun i => Prop) qq103 (@Transfer.tr_std qq98.stage Type Prop) :);
            have qq105 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq104 :); have qq106 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ Menu _ (fun i => (Oracle.World → ℝ) → Prop)
            (@Transfer.Prog.models_empty qq98.stage) qq105 :); have qq107 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ Read _ (fun i => Oracle.World → ℝ) qq106 qq102 :); have qq108 := (Transfer.Prog.rep_readType _ (fun ρ =>
            ρ.1.2 → ρ.2) _ _ qq107 :); have qq203 := (fun (qq109 : Obj.El qq110) (qq111 : Reidx qq98.stage) (qq112 : Sample → ((Oracle.World → ℝ) → Prop) → Oracle.World → ℝ) (qq113 : Rep qq111.stage qq109 qq112) =>
            have qq114 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty qq111.stage) (@Transfer.tr_std qq111.stage Type Oracle.World) :);
            have qq115 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ (fixed ℝ) _ (fun i => ℝ) qq114 (@Transfer.tr_std qq111.stage Type ℝ) :); have qq116 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq115 :);
            have qq117 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ Read _ (fun i => Oracle.World → ℝ) (@Transfer.Prog.models_empty qq111.stage) qq116 :); have qq118 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ qq16 _
            (fun i => Prop) qq117 (@Transfer.tr_std qq111.stage Type Prop) :); have qq119 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq118 :);
            have qq201 : (∀ (qq120 : Obj.El Menu) (qq121 : Reidx qq111.stage) (qq122 : Sample → (Oracle.World → ℝ) → Prop), Rep qq121.stage (α := fun (i : Sample) => (Oracle.World → ℝ) → Prop) qq120 qq122 → Transfer.Tr qq121.stage
              (Transfer.Prog.readProp ((_ : (_ : Unit) × Finset (Reader → Prop)) × ((Oracle.World → ℝ) → Prop)) (fun (ρ : (_ : (_ : Unit) × Finset (Reader → Prop)) × ((Oracle.World → ℝ) → Prop)) => ρ.snd (β := fun (ρ : (_ : Unit) × Finset
              (Reader → Prop)) => (Oracle.World → ℝ) → Prop) ∈ ρ.fst (β := fun (ρ : (_ : Unit) × Finset (Reader → Prop)) => (Oracle.World → ℝ) → Prop).snd (β := fun (ρ : Unit) => Finset (Reader → Prop))) (Transfer.Prog.push
              ((_ : Unit) × Finset (Reader → Prop)) (fun (ρ : (_ : Unit) × Finset (Reader → Prop)) => (Oracle.World → ℝ) → Prop) Menu (Transfer.Prog.push Unit (fun (ρ : Unit) => Finset (Reader → Prop)) (fixed (Finset
              (Reader → Prop))) Transfer.Prog.empty q) qq120) → Won (t.stage i) qq120 (ieval qq109 qq120)) fun (i : Sample) => Membership.mem (α := (Oracle.World → ℝ) → Prop) (γ := Finset (Reader → Prop)) (Sigma.snd (β := fun (ρ : Unit) =>
              Finset (Reader → Prop)) (Sigma.fst (β := fun (ρ : (_ : Unit) × Finset (Reader → Prop)) => (Oracle.World → ℝ) → Prop) (Sigma.mk (β := fun (ρ : (_ : Unit) × Finset (Reader → Prop)) => (Oracle.World → ℝ) → Prop) (Sigma.mk
              (β := fun (ρ : Unit) => Finset (Reader → Prop)) () (qq3 (qq98.run (qq111.run (qq121.run i))))) (qq122 i))) : Finset (Reader → Prop)) (Sigma.snd (β := fun (ρ : (_ : Unit) × Finset (Reader → Prop)) => (Oracle.World → ℝ) → Prop)
              (Sigma.mk (β := fun (ρ : (_ : Unit) × Finset (Reader → Prop)) => (Oracle.World → ℝ) → Prop) (Sigma.mk (β := fun (ρ : Unit) => Finset (Reader → Prop)) () (qq3 (qq98.run (qq111.run (qq121.run i)))))
              (qq122 i)) : (Oracle.World → ℝ) → Prop) → Sigma.snd (β := fun (ρ : Unit) => Prop) (Sigma.mk (β := fun (ρ : Unit) => Prop) () (qq122 i (qq112 (qq121.run i) (qq122 i)))) ∧ ∀ (y : Oracle.World → ℝ), qq122 i y → Desk.Ded (qq5
              (qq98.run (qq111.run (qq121.run i)))) (qq7 (qq98.run (qq111.run (qq121.run i)))) (OfNat.ofNat (nat_lit 1)) fun (x : Point Reader) => x (qq112 (qq121.run i) (qq122 i)) ≤ (OfNat.ofNat (nat_lit 1) + (qq9 (qq98.run (qq111.run
              (qq121.run i)))).e) * x y) := (fun (qq120 : Obj.El Menu) (qq121 : Reidx qq111.stage) (qq122 : Sample → (Oracle.World → ℝ) → Prop) (qq123 : Rep qq121.stage qq120 qq122) => have qq124 := (Rep.reidx (Rep.reidx
            (Rep.reidx qq4 qq98) qq111) qq121 :); have qq125 := (Transfer.Prog.models_push _ (fun ρ => Finset (Reader → Prop)) (fixed (Finset (Reader → Prop))) _ q _ (fun i => qq3 (qq98.run (qq111.run (qq121.run i))))
            (@Transfer.Prog.models_empty qq121.stage) qq124 :); have qq126 := (Transfer.Prog.models_push _ (fun ρ => (Oracle.World → ℝ) → Prop) Menu _ qq120 _ qq122 qq125 qq123 :); have qq127 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            ρ.2 ∈ ρ.1.2) _ _ qq126 :); let qq128 := (ieval qq109 qq120 :); have qq129 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty qq121.stage)
            (@Transfer.tr_std qq121.stage Type Oracle.World) :); have qq130 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ (fixed ℝ) _ (fun i => ℝ) qq129 (@Transfer.tr_std qq121.stage Type ℝ) :);
            have qq131 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq130 :); have qq132 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ Read _ (fun i => Oracle.World → ℝ)
            (@Transfer.Prog.models_empty qq121.stage) qq131 :); have qq133 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ qq16 _ (fun i => Prop) qq132 (@Transfer.tr_std qq121.stage Type Prop) :);
            have qq134 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq38 _ qq120 _ qq122 qq133 qq123 :); have qq135 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ Menu _ (fun i => (Oracle.World → ℝ) → Prop)
            (@Transfer.Prog.models_empty qq121.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ qq133) :); have qq136 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ Read _ (fun i => Oracle.World → ℝ) qq135 qq131 :);
            have qq137 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq110 _ qq109 _ (fun i => qq112 (qq121.run i)) qq136 (Rep.reidx qq113 qq121) :); have qq138 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.1.1.2) Menu _ qq120 _ qq122 qq137 qq123 :); have qq139 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Menu Read qq109 qq120) _ qq138 :); have qq140 := (@Transfer.Prog.models_push qq121.stage
            ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) Read (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) qq38 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
            Type) qq11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq11 Transfer.Prog.empty Read) qq16) qq120) qq128 (fun i => ⟨⟨⟨PUnit.unit, Oracle.World → ℝ⟩, Prop⟩, qq122 i⟩) (fun i => qq112 (qq121.run i) (qq122 i)) qq134 qq139 :);
            have qq141 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Read qq16 qq120 qq128) _ qq140 :); have qq142 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq16 _ (ieval qq120 qq128) _ (fun i => qq122 i (qq112 (qq121.run i)
            (qq122 i))) (@Transfer.Prog.models_empty qq121.stage) qq141 :); have qq143 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq142 :); have qq158 := (Rep.reidx (Rep.reidx (Rep.reidx qq6 qq98) qq111) qq121 :);
            have qq160 := (Rep.reidx (Rep.reidx (Rep.reidx qq8 qq98) qq111) qq121 :); have qq190 := (Rep.reidx (Rep.reidx (Rep.reidx qq10 qq98) qq111) qq121 :); have qq197 := (fun (qq144 : Obj.El Read) (qq145 : Reidx qq121.stage)
            (qq146 : Sample → Oracle.World → ℝ) (qq147 : Rep qq145.stage qq144 qq146) => have qq148 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty qq145.stage)
            (@Transfer.tr_std qq145.stage Type Oracle.World) :); have qq149 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ (fixed ℝ) _ (fun i => ℝ) qq148 (@Transfer.tr_std qq145.stage Type ℝ) :);
            have qq150 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq149 :); have qq151 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ Read _ (fun i => Oracle.World → ℝ)
            (@Transfer.Prog.models_empty qq145.stage) qq150 :); have qq152 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ qq16 _ (fun i => Prop) qq151 (@Transfer.tr_std qq145.stage Type Prop) :);
            have qq153 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq38 _ qq120 _ (fun i => qq122 (qq145.run i)) qq152 (Rep.reidx qq123 qq145) :); have qq154 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.1.1.2) Read _ qq144 _ qq146 qq153 qq147 :); have qq155 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Read qq16 qq120 qq144) _ qq154 :); have qq156 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq16 _
            (ieval qq120 qq144) _ (fun i => qq122 (qq145.run i) (qq146 i)) (@Transfer.Prog.models_empty qq145.stage) qq155 :); have qq157 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq156 :);
            have qq159 := (Transfer.Prog.models_push _ (fun ρ => Desk Reader) (fixed (Desk Reader)) _ desk _ (fun i => qq5 (qq98.run (qq111.run (qq121.run (qq145.run i))))) (@Transfer.Prog.models_empty qq145.stage)
            (Rep.reidx qq158 qq145) :); have qq161 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) (fixed (Ledger Reader)) _ (t.stage i) _ (fun i => qq7 (qq98.run (qq111.run (qq121.run (qq145.run i))))) qq159
            (Rep.reidx qq160 qq145) :); have qq183 := (fun (qq162 : Stage) => have qq165 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty qq162)
            (@Transfer.tr_std qq162 Type Oracle.World) :); have qq166 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ (fixed ℝ) _ (fun i => ℝ) qq165 (@Transfer.tr_std qq162 Type ℝ) :); have qq167 := (Transfer.Prog.rep_readType _
            (fun ρ => ρ.1.2 → ρ.2) _ _ qq166 :); have qq172 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty qq162) (@Transfer.Prog.rep_readType qq162 _ _ _ _
            (@Transfer.Prog.models_push qq162 _ _ qq11 _ _ _ _ (@Transfer.Prog.models_push qq162 (PUnit.{1}) _ qq11 _ _ _ _ (@Transfer.Prog.models_empty qq162) qq167) (@Transfer.tr_std qq162 Type ℝ))) :);
            have qq173 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ qq16 _ (fun i => Prop) qq172 (@Transfer.tr_std qq162 Type Prop) :); have qq174 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq173 :);
            have qq181 := (fun (qq163 : Sample → Clock) (qq164 : Rep qq162 dial qq163) => have qq180 := (fun (qq168 : Sample → Oracle.World → ℝ) (qq169 : Rep qq162 qq128 qq168) => have qq175 := (Transfer.Prog.models_push _ (fun ρ =>
            Oracle.World → ℝ) Read _ qq128 _ qq168 (@Transfer.Prog.models_empty qq162) qq169 :); have qq176 := (Transfer.Prog.models_push _ (fun ρ => Clock) (fixed Clock) _ dial _ qq163 qq175 qq164 :); have qq179 := (fun
            (qq170 : Sample → Oracle.World → ℝ) (qq171 : Rep qq162 qq144 qq170) => have qq177 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Read _ qq144 _ qq170 qq176 qq171 :); have qq178 := (Transfer.Prog.fits _ (fun ρ =>
            ((Oracle.World → ℝ) → ℝ) → Prop) (fun ρ x => x ρ.1.1.2 ≤ (1 + ρ.1.2.e) * x ρ.2) _ Event _ qq177 qq174 :); (Transfer.doneBase qq162 _ qq178 :) :); (Transfer.dischargeFixed _ _ Read _ _ qq167 qq179 :) :);
            (Transfer.dischargeFixed _ _ Read _ _ qq167 qq180 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq162 Type Clock) qq181 :) :); have qq184 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ Menu _ (fun i =>
            (Oracle.World → ℝ) → Prop) (@Transfer.Prog.models_empty qq145.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ qq152) :); have qq185 := (Transfer.Prog.models_push _ (fun ρ => Type) qq11 _ Read _ (fun i =>
            Oracle.World → ℝ) qq184 qq150 :); have qq186 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq110 _ qq109 _ (fun i => qq112 (qq121.run (qq145.run i))) qq185 (Rep.reidx (Rep.reidx qq113 qq121) qq145) :);
            have qq187 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Menu _ qq120 _ (fun i => qq122 (qq145.run i)) qq186 (Rep.reidx qq123 qq145) :); have qq188 := (Transfer.Prog.rep_read _ _ _ _ _
            (@ieval._proof_1 Menu Read qq109 qq120) _ qq187 :); have qq189 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Read _ qq128 _ (fun i => qq112 (qq121.run (qq145.run i)) (qq122 (qq145.run i)))
            (@Transfer.Prog.models_empty qq145.stage) qq188 :); have qq191 := (Transfer.Prog.models_push _ (fun ρ => Clock) (fixed Clock) _ dial _ (fun i => qq9 (qq98.run (qq111.run (qq121.run (qq145.run i))))) qq189
            (Rep.reidx qq190 qq145) :); have qq192 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Read _ qq144 _ qq146 qq191 qq147 :); have qq193 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq183) _ qq192 :);
            have qq194 := (Transfer.Prog.models_push _ (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) Event _ (won qq128 qq144) _ (fun i x => x (qq112 (qq121.run (qq145.run i)) (qq122 (qq145.run i))) ≤ (1 + (qq9 (qq98.run (qq111.run (qq121.run
            (qq145.run i))))).e) * x (qq146 i)) qq161 qq193 :); have qq195 := (Transfer.Prog.tr_readProp _ (fun ρ => Desk.Ded ρ.1.1.2 ρ.1.2 1 ρ.2) _ _ qq194 :); (Transfer.tr_arrow (qq144 ∈ qq120) (ded (t.stage i)
            (won qq128 qq144)) _ _ qq157 qq195 :) :); have qq198 := (Transfer.tr_all Read _ (fun f => f ∈ qq120 → ded (t.stage i) (won qq128 f)) (fun i f => qq122 i f → Desk.Ded (qq5 (qq98.run (qq111.run (qq121.run i)))) (qq7 (qq98.run
            (qq111.run (qq121.run i)))) 1 fun x => x (qq112 (qq121.run i) (qq122 i)) ≤ (1 + (qq9 (qq98.run (qq111.run (qq121.run i)))).e) * x f) qq131 qq197 :); have qq199 := (Transfer.tr_and (qq128 ∈ qq120) _ _ _ qq143 qq198 :);
            (Transfer.tr_arrow _ (Won (t.stage i) qq120 qq128) _ _ qq127 qq199 :) :); (Transfer.tr_all Menu _ (fun m => Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Finset (Reader → Prop)) × ((Oracle.World → ℝ) → Prop)) (fun ρ =>
            ρ.2 ∈ ρ.1.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Finset (Reader → Prop)) (fun ρ => (Oracle.World → ℝ) → Prop) Menu (Transfer.Prog.push PUnit.{1} (fun ρ => Finset (Reader → Prop)) (fixed (Finset
            (Reader → Prop))) Transfer.Prog.empty q) m) → Won (t.stage i) m (ieval qq109 m)) (fun i m => m ∈ qq3 (qq98.run (qq111.run i)) → m (qq112 i m) ∧ ∀ (f : Oracle.World → ℝ), m f → Desk.Ded (qq5 (qq98.run (qq111.run i))) (qq7
            (qq98.run (qq111.run i))) 1 fun x => x (qq112 i m) ≤ (1 + (qq9 (qq98.run (qq111.run i))).e) * x f) qq119 qq201 :) :); have qq204 := (@Transfer.tr_ex qq98.stage qq110 (fun i => ((Oracle.World → ℝ) → Prop) → Oracle.World → ℝ)
            (fun pick => ∀ (m : Obj.El Menu), Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Finset (Reader → Prop)) × ((Oracle.World → ℝ) → Prop)) (fun ρ => ρ.2 ∈ ρ.1.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Finset (Reader → Prop))
            (fun ρ => (Oracle.World → ℝ) → Prop) Menu (Transfer.Prog.push PUnit.{1} (fun ρ => Finset (Reader → Prop)) (fixed (Finset (Reader → Prop))) Transfer.Prog.empty q) m) → Won (t.stage i) m (ieval pick m)) (fun i pick => ∀ m ∈ qq3
            (qq98.run i), m (pick m) ∧ ∀ (f : Oracle.World → ℝ), m f → Desk.Ded (qq5 (qq98.run i)) (qq7 (qq98.run i)) 1 fun x => x (pick m) ≤ (1 + (qq9 (qq98.run i)).e) * x f) qq108 qq203 :); have qq206 := (fun (qq205 : Sample) =>
            qqq0 _ _ _ _ (qq99 qq205) :); (Transfer.doneBase qq98.stage _ (Transfer.finish _ _ qq204 qq206) :) :); (Transfer.dischargeProof _ _ _ all _ qq97 qq208 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std qq1 Type Clock) qq209 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type (Ledger Reader)) qq211 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type (Desk Reader)) qq213 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ qq2 qq215 :)
          exact Transfer.doneClose _ _ qq216); clear q hq guard g b all; intro q capture capture capture all)
      choose! f hf using all; exact ⟨f,hf⟩
    exact ⟨pick,fun m hm => ⟨(w m hm).1,fun f hf =>
      Trail.wins ⟨i,(w m hm).2 f hf⟩⟩⟩

/-- Sparse particle oracle. -/
theorem _root_.OAI.NumberTheory.RankCircuits.NSA.Oracle.ready : Ready :=
  let ⟨t⟩ := Run.first; ⟨t.observer,t.spec⟩
