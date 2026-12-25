-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Particle.Trail

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical

namespace Run
open ShelfModel Oracle

abbrev Vector := Read ⟶ᵢ ℝˢ
abbrev Event := IPred Vector
abbrev Anchor := Hy (Finset Reader)
abbrev Calls := Hy (Finset (Reader → Prop))

def ded (A : Book) (P : Event) : Prop := Transfer.Prog.readProp ((_ : (_ : (_ : PUnit.{1}) × Desk Reader) × Ledger Reader) × (((Oracle.World → ℝ) → ℝ) → Prop)) (fun ρ => Desk.Ded (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) 1
  (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Desk Reader) × Ledger Reader) (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) Event (Transfer.Prog.push ((_ : PUnit.{1}) × Desk Reader) (fun ρ => Ledger Reader) (fixed (Ledger Reader))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Desk Reader) (fixed (Desk Reader)) Transfer.Prog.empty desk) A) P)

def pin (s : Anchor) (v : Vector) : Event :=
  Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Finset Reader) × ((Oracle.World → ℝ) → ℝ)) (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) (fun ρ x => ∀ f ∈ (delta% (delta% ρ.1).2), x f = (delta% ρ.2) f) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Finset Reader) (fun ρ => (Oracle.World → ℝ) → ℝ) Vector (Transfer.Prog.push PUnit.{1} (fun ρ => Finset Reader) (fixed (Finset Reader)) Transfer.Prog.empty s) v) Event (by
      (set_option backward.isDefEq.respectTransparency false in
       have q21 := fun (q1 : Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Oracle.World) :);
         have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q4 (@Transfer.tr_std q1 Type ℝ) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :);
         have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => Oracle.World → ℝ) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q7 (@Transfer.tr_std q1 Type ℝ) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty q1) q9 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q14
         (@Transfer.tr_std q1 Type Prop) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q19 := (fun (q2 : Sample → Finset Reader) (q3 : Rep q1 s q2) => have q12 := (Transfer.Prog.models_push _
         (fun ρ => Finset Reader) (fixed (Finset Reader)) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q18 := (fun (q10 : Sample → (Oracle.World → ℝ) → ℝ) (q11 : Rep q1 v q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
         (Oracle.World → ℝ) → ℝ) Vector _ v _ q10 q12 q11 :); have q17 := (Transfer.Prog.fits _ (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) (fun ρ x => ∀ f ∈ ρ.1.2, x f = ρ.2 f) _ Event _ q13 q16 :); (Transfer.doneBase q1 _ q17 :) :);
         (Transfer.dischargeFixed _ _ Vector _ _ q9 q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Finset Reader)) q19 :)
       exact Transfer.doneClose _ _ q21))

namespace Trail
variable {r : ℕˢ} (t : Trail r)

def Knows (P : Event) := ∃ i, ded (t.stage i) P

theorem query {s : Anchor} {q : Calls} (hs : Fits s) (hq : Fits q) :
    ∃ i, response (t.stage i) r ((Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Finset Reader) × Finset (Reader → Prop)) (fun ρ => Finset Reader × Finset (Reader → Prop)) (fun ρ => ((delta% (delta% ρ.1).2), (delta% ρ.2))) (Transfer.Prog.push
      ((_ : PUnit.{1}) × Finset Reader) (fun ρ => Finset (Reader → Prop)) (fixed (Finset (Reader → Prop))) (Transfer.Prog.push PUnit.{1} (fun ρ => Finset Reader) (fixed (Finset Reader)) Transfer.Prog.empty s) q) (fixed Request) (by
                                     (set_option backward.isDefEq.respectTransparency false in
                                      have qq13 := fun (qq1 : Stage) => have qq4 := (@Transfer.tr_std qq1 Type (Finset (Reader → Prop)) :); have qq11 := (fun (qq2 : Sample → Finset Reader) (qq3 : Rep qq1 s qq2) =>
                                        have qq7 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) (fixed (Finset Reader)) _ s _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq10 := (fun (qq5 : Sample → Finset (Reader → Prop))
                                        (qq6 : Rep qq1 q qq5) => have qq8 := (Transfer.Prog.models_push _ (fun ρ => Finset (Reader → Prop)) (fixed (Finset (Reader → Prop))) _ q _ qq5 qq7 qq6 :); have qq9 := (Transfer.Prog.fits _ (fun ρ =>
                                        Finset Reader × Finset (Reader → Prop)) (fun ρ => (ρ.1.2, ρ.2)) _ (fixed Request) _ qq8 (@Transfer.tr_std qq1 Type Request) :); (Transfer.doneBase qq1 _ qq9 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ qq4 qq10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type (Finset Reader)) qq11 :)
                                      exact Transfer.doneClose _ _ qq13)))) := by
  apply t.hit
  have a := size_bound hs
  have b := size_bound hq
  (suffices qqq0 : ∀ {s : Finset Reader} (capture : ℕ), #s ≤ capture → ∀ {q : Finset (Reader → Prop)}, #q ≤ capture → Query.Below (s, q) capture from (by
      set_option backward.isDefEq.respectTransparency false in
      let qq14 := fixed (Finset (Reader → Prop))
      have qq32 := fun (qq20 : Stage) => have qq23 := (@Transfer.tr_std qq20 Type (Finset (Reader → Prop)) :); have qq30 := (fun (qq21 : Sample → Finset Reader) (qq22 : Rep qq20 s qq21) => have qq26 := (Transfer.Prog.models_push _ (fun ρ =>
        Finset Reader) (fixed (Finset Reader)) _ s _ qq21 (@Transfer.Prog.models_empty qq20) qq22 :); have qq29 := (fun (qq24 : Sample → Finset (Reader → Prop)) (qq25 : Rep qq20 q qq24) => have qq27 := (Transfer.Prog.models_push _ (fun ρ =>
        Finset (Reader → Prop)) qq14 _ q _ qq24 qq26 qq25 :); have qq28 := (Transfer.Prog.fits _ (fun ρ => Finset Reader × Finset (Reader → Prop)) (fun ρ => (ρ.1.2, ρ.2)) _ (fixed Request) _ qq27 (@Transfer.tr_std qq20 Type Request) :);
        (Transfer.doneBase qq20 _ qq28 :) :); (Transfer.dischargeFixed _ _ _ _ _ qq23 qq29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq20 Type (Finset Reader)) qq30 :)
      let qq36 := Transfer.Prog.push ((_ : PUnit.{1}) × Finset Reader) (fun ρ => Finset (Reader → Prop)) qq14 (Transfer.Prog.push PUnit.{1} (fun ρ => Finset Reader) (fixed (Finset Reader)) Transfer.Prog.empty s) q
      have qq37 := Transfer.doneClose _ _ qq32
      have qq51 := fun (qq1 : Stage) => have qq49 := (fun (qq2 : Sample → Finset Reader) (qq3 : Rep qq1 s qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) (fixed (Finset Reader)) _ s _ qq2
        (@Transfer.Prog.models_empty qq1) qq3 :); have qq47 := (fun (qq4 : Sample → ℕ) (qq5 : Rep qq1 size qq4) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ size _ qq4 qq6 qq5 :);
        have qq8 := (Transfer.Prog.tr_readProp _ (fun ρ => #ρ.1.2 ≤ ρ.2) _ _ qq7 :); have qq46 := (fun (qq9 : Reidx qq1) (qq10 : ∀ (i : Sample), #(qq2 (qq9.run i)) ≤ qq4 (qq9.run i)) => have qq11 := (@Transfer.tr_std qq9.stage Type (Finset
        (Reader → Prop)) :); have qq45 := (fun (qq12 : Sample → Finset (Reader → Prop)) (qq13 : Rep qq9.stage q qq12) => have qq15 := (Transfer.Prog.models_push _ (fun ρ => Finset (Reader → Prop)) qq14 _ q _ qq12
        (@Transfer.Prog.models_empty qq9.stage) qq13 :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ size _ (fun i => qq4 (qq9.run i)) qq15 (Rep.reidx qq5 qq9) :); have qq17 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        #ρ.1.2 ≤ ρ.2) _ _ qq16 :); have qq44 := (fun (qq18 : Reidx qq9.stage) (qq19 : ∀ (i : Sample), #(qq12 (qq18.run i)) ≤ qq4 (qq9.run (qq18.run i))) => have qq33 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) (fixed
        (Finset Reader)) _ s _ (fun i => qq2 (qq9.run (qq18.run i))) (@Transfer.Prog.models_empty qq18.stage) (Rep.reidx (Rep.reidx qq3 qq9) qq18) :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => Finset (Reader → Prop)) qq14 _ q _
        (fun i => qq12 (qq18.run i)) qq33 (Rep.reidx qq13 qq18) :); have qq35 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq32) _ qq34 :); have qq38 := (Transfer.Prog.models_push _ (fun ρ => Request) (fixed Request) _
        (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Finset Reader) × Finset (Reader → Prop)) (fun ρ => Finset Reader × Finset (Reader → Prop)) (fun ρ => (ρ.1.2, ρ.2)) qq36 (fixed Request) qq37) _ (fun i => (qq2 (qq9.run (qq18.run i)), qq12
        (qq18.run i))) (@Transfer.Prog.models_empty qq18.stage) qq35 :); have qq39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ size _ (fun i => qq4 (qq9.run (qq18.run i))) qq38 (Rep.reidx (Rep.reidx qq5 qq9) qq18) :);
        have qq40 := (Transfer.Prog.tr_readProp _ (fun ρ => Query.Below ρ.1.2 ρ.2) _ _ qq39 :); have qq42 := (fun (qq41 : Sample) => qqq0 _ (qq10 (qq18.run qq41)) (qq19 qq41) :); (Transfer.doneBase qq18.stage _
        (Transfer.finish _ _ qq40 qq42) :) :); (Transfer.dischargeProof _ _ _ b _ qq17 qq44 :) :); (Transfer.dischargeFixed _ _ _ _ _ qq11 qq45 :) :); (Transfer.dischargeProof _ _ _ a _ qq8 qq46 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std qq1 Type ℕ) qq47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type (Finset Reader)) qq49 :)
      exact Transfer.doneClose _ _ qq51); clear s q hs hq a b; intro s capture a q b); exact ⟨a,b⟩

theorem pinned {s : Anchor} (hs : Fits s) : ∃ v, t.Knows (pin s v) := by
  obtain ⟨i,h⟩ := t.query hs fits_empty
  obtain ⟨v,p⟩ : ∃ v, ded (t.stage i) (pin s v) := by
    (suffices q0 : ∀ (capture : Desk Reader) (capture_1 : Clock) (capture_2 capture_3 : Ledger Reader) {r : ℕ} {s : Finset Reader}, Desk.Response capture capture_1 capture_2 capture_3 r
       (s, ∅) → ∃ (v : (Oracle.World → ℝ) → ℝ), Desk.Ded capture capture_3 (OfNat.ofNat (nat_lit 1)) fun (x : (Oracle.World → ℝ) → ℝ) => ∀ f ∈ s, x f = v f from (by
        set_option backward.isDefEq.respectTransparency false in
        let q8 := fixed (Ledger Reader)
        let q26 : (Hy (Finset (Reader → Prop))) := std ∅
        have q33 := fun (q20 : Stage) => have q23 := (@Transfer.tr_std q20 Type (Finset (Reader → Prop)) :); have q31 := (fun (q21 : Sample → Finset Reader) (q22 : Rep q20 s q21) => have q27 := (Transfer.Prog.models_push _ (fun ρ =>
          Finset Reader) (fixed (Finset Reader)) _ s _ q21 (@Transfer.Prog.models_empty q20) q22 :); have q30 := (fun (q24 : Sample → Finset (Reader → Prop)) (q25 : Rep q20 q26 q24) => have q28 := (Transfer.Prog.models_push _ (fun ρ =>
          Finset (Reader → Prop)) (fixed (Finset (Reader → Prop))) _ q26 _ q24 q27 q25 :); have q29 := (Transfer.Prog.fits _ (fun ρ => Finset Reader × Finset (Reader → Prop)) (fun ρ => (ρ.1.2, ρ.2)) _ (fixed Request) _ q28
          (@Transfer.tr_std q20 Type Request) :); (Transfer.doneBase q20 _ q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ q23 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type (Finset Reader)) q31 :)
        let q35 := Transfer.Prog.push ((_ : PUnit.{1}) × Finset Reader) (fun ρ => Finset (Reader → Prop)) (fixed (Finset (Reader → Prop))) (Transfer.Prog.push PUnit.{1} (fun ρ => Finset Reader) (fixed
          (Finset Reader)) Transfer.Prog.empty s) q26
        have q36 := Transfer.doneClose _ _ q33
        have q96 := fun (q1 : Stage) => have q94 := (fun (q2 : Sample → Desk Reader) (q3 : Rep q1 desk q2) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Desk Reader) (fixed (Desk Reader)) _ desk _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q92 := (fun (q4 : Sample → Clock) (q5 : Rep q1 dial q4) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Clock) (fixed Clock) _ dial _ q4 q15 q5 :); have q90 := (fun
          (q6 : Sample → Ledger Reader) (q7 : Rep q1 origin q6) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) q8 _ origin _ q6 q16 q7 :); have q88 := (fun (q9 : Sample → Ledger Reader) (q10 : Rep q1 (t.stage i) q9) =>
          have q18 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) q8 _ (t.stage i) _ q9 q17 q10 :); have q86 := (fun (q11 : Sample → ℕ) (q12 : Rep q1 r q11) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ r _ q11 q18 q12 :); have q84 := (fun (q13 : Sample → Finset Reader) (q14 : Rep q1 s q13) => have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ (@Transfer.Prog.models_push q1 _ _ _ _ q26 _ _
          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q13 (@Transfer.Prog.models_empty q1) q14) (@Transfer.tr_std q1 _ _)) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Request) (fixed Request) _ (Transfer.Prog.read
          ((_ : (_ : PUnit.{1}) × Finset Reader) × Finset (Reader → Prop)) (fun ρ => Finset Reader × Finset (Reader → Prop)) (fun ρ => (ρ.1.2, ρ.2)) q35 (fixed Request) q36) _ (fun i => (q13 i, ∅)) q19 q34 :);
          have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => Desk.Response ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q37 :); have q83 := (fun (q39 : Reidx q1) (q40 : ∀ (i : Sample), Desk.Response (q2 (q39.run i)) (q4
          (q39.run i)) (q6 (q39.run i)) (q9 (q39.run i)) (q11 (q39.run i)) (q13 (q39.run i), ∅)) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => Oracle.World)
          (@Transfer.Prog.models_empty q39.stage) (@Transfer.tr_std q39.stage Type Oracle.World) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q41
          (@Transfer.tr_std q39.stage Type ℝ) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i =>
          Oracle.World → ℝ) (@Transfer.Prog.models_empty q39.stage) q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q44 (@Transfer.tr_std q39.stage Type ℝ) :);
          have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q45 :); have q79 := (fun (q47 : Obj.El Vector) (q48 : Reidx q39.stage) (q49 : Sample → (Oracle.World → ℝ) → ℝ) (q50 : Rep q48.stage q47 q49) =>
          have q51 := (Transfer.Prog.models_push _ (fun ρ => Desk Reader) (fixed (Desk Reader)) _ desk _ (fun i => q2 (q39.run (q48.run i))) (@Transfer.Prog.models_empty q48.stage) (Rep.reidx (Rep.reidx q3 q39) q48) :);
          have q52 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) q8 _ (t.stage i) _ (fun i => q9 (q39.run (q48.run i))) q51 (Rep.reidx (Rep.reidx q10 q39) q48) :); have q73 := (fun (q53 : Stage) =>
          have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q53) (@Transfer.tr_std q53 Type Oracle.World) :);
          have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q56 (@Transfer.tr_std q53 Type ℝ) :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q57 :);
          have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => Oracle.World → ℝ) (@Transfer.Prog.models_empty q53) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q59 (@Transfer.tr_std q53 Type ℝ) :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q60 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty q53) q61 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i =>
          Prop) q66 (@Transfer.tr_std q53 Type Prop) :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q67 :); have q71 := (fun (q54 : Sample → Finset Reader) (q55 : Rep q53 s q54) =>
          have q64 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) (fixed (Finset Reader)) _ s _ q54 (@Transfer.Prog.models_empty q53) q55 :); have q70 := (fun (q62 : Sample → (Oracle.World → ℝ) → ℝ) (q63 : Rep q53 q47 q62) =>
          have q65 := (Transfer.Prog.models_push _ (fun ρ => (Oracle.World → ℝ) → ℝ) Vector _ q47 _ q62 q64 q63 :); have q69 := (Transfer.Prog.fits _ (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) (fun ρ x =>
          ∀ f ∈ ρ.1.2, x f = ρ.2 f) _ Event _ q65 q68 :); (Transfer.doneBase q53 _ q69 :) :); (Transfer.dischargeFixed _ _ Vector _ _ q61 q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53 Type (Finset Reader)) q71 :) :);
          have q74 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) (fixed (Finset Reader)) _ s _ (fun i => q13 (q39.run (q48.run i))) (@Transfer.Prog.models_empty q48.stage) (Rep.reidx (Rep.reidx q14 q39) q48) :);
          have q75 := (Transfer.Prog.models_push _ (fun ρ => (Oracle.World → ℝ) → ℝ) Vector _ q47 _ q49 q74 q50 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q73) _ q75 :);
          have q77 := (Transfer.Prog.models_push _ (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) Event _ (pin s q47) _ (fun i x => ∀ f ∈ q13 (q39.run (q48.run i)), x f = q49 i f) q52 q76 :); (Transfer.Prog.tr_readProp _ (fun ρ =>
          Desk.Ded ρ.1.1.2 ρ.1.2 1 ρ.2) _ _ q77 :) :); have q80 := (@Transfer.tr_ex q39.stage Vector (fun i => (Oracle.World → ℝ) → ℝ) (fun v => ded (t.stage i) (pin s v)) (fun i v => Desk.Ded (q2 (q39.run i)) (q9 (q39.run i)) 1 fun x =>
          ∀ f ∈ q13 (q39.run i), x f = v f) q46 q79 :); have q82 := (Transfer.finish _ _ q80 (fun (q81 : Sample) => q0 _ _ _ _ (q40 q81)) :); (Transfer.doneBase q39.stage _ q82 :) :); (Transfer.dischargeProof _ _ _ h _ q38 q83 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Finset Reader)) q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type
          (Ledger Reader)) q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Ledger Reader)) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Clock) q92 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Desk Reader)) q94 :)
        exact Transfer.doneClose _ _ q96); clear r t pinned s hs h; intro capture capture capture capture r s h); exact let ⟨_,e,_⟩ := h; ⟨_,e⟩
  exact ⟨v,i,p⟩

variable {t} {P Q R : Event}

theorem learns {A i} (h : incl A (t.stage i)) (p : ded A P) : t.Knows P := by
  refine ⟨i,?_⟩
  (suffices q0 : ∀ {A : Ledger Reader} (capture : Ledger Reader), A ⊆ capture → ∀ (capture_1 : Desk Reader) {P : ((Oracle.World → ℝ) → ℝ) → Prop}, Desk.Ded capture_1 A 1 P → Desk.Ded capture_1 capture 1 P from (by
      set_option backward.isDefEq.respectTransparency false in
      have q46 := fun (q1 : Stage) => have q44 := (fun (q2 : Sample → Ledger Reader) (q3 : Rep q1 A q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) (fixed (Ledger Reader)) _ A _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q42 := (fun (q4 : Sample → Ledger Reader) (q5 : Rep q1 (t.stage i) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) (fixed (Ledger Reader)) _
        (t.stage i) _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ⊆ ρ.2) _ _ q7 :); have q41 := (fun (q9 : Reidx q1) (q10 : ∀ (i : Sample), q2 (q9.run i) ⊆ q4 (q9.run i)) => have q13 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage Type Oracle.World) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q13 (@Transfer.tr_std q9.stage Type ℝ) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ Read _ (fun i => Oracle.World → ℝ) (@Transfer.Prog.models_empty q9.stage) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q16
        (@Transfer.tr_std q9.stage Type ℝ) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Vector _ (fun i =>
        (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty q9.stage) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q19 (@Transfer.tr_std q9.stage Type Prop) :);
        have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q39 := (fun (q11 : Sample → Desk Reader) (q12 : Rep q9.stage desk q11) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Desk Reader) (fixed
        (Desk Reader)) _ desk _ q11 (@Transfer.Prog.models_empty q9.stage) q12 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) (fixed (Ledger Reader)) _ A _ (fun i => q2 (q9.run i)) q24 (Rep.reidx q3 q9) :);
        have q38 := (fun (q22 : Sample → ((Oracle.World → ℝ) → ℝ) → Prop) (q23 : Rep q9.stage P q22) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) Event _ P _ q22 q25 q23 :);
        have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => Desk.Ded ρ.1.1.2 ρ.1.2 1 ρ.2) _ _ q26 :); have q37 := (fun (q28 : Reidx q9.stage) (q29 : ∀ (i : Sample), Desk.Ded (q11 (q28.run i)) (q2 (q9.run (q28.run i))) 1 (q22 (q28.run i))) =>
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Desk Reader) (fixed (Desk Reader)) _ desk _ (fun i => q11 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q12 q28) :); have q31 := (Transfer.Prog.models_push _
        (fun ρ => Ledger Reader) (fixed (Ledger Reader)) _ (t.stage i) _ (fun i => q4 (q9.run (q28.run i))) q30 (Rep.reidx (Rep.reidx q5 q9) q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
        ((Oracle.World → ℝ) → ℝ) → Prop) Event _ P _ (fun i => q22 (q28.run i)) q31 (Rep.reidx q23 q28) :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => Desk.Ded ρ.1.1.2 ρ.1.2 1 ρ.2) _ _ q32 :); have q35 := (fun (q34 : Sample) => q0 _
        (q10 (q28.run q34)) _ (q29 q34) :); (Transfer.doneBase q28.stage _ (Transfer.finish (ded (t.stage i) P) _ q33 q35) :) :); (Transfer.dischargeProof _ _ _ p _ q27 q37 :) :); (Transfer.dischargeFixed _ _ Event _ _ q21 q38 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type (Desk Reader)) q39 :) :); (Transfer.dischargeProof _ _ _ h _ q8 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Ledger Reader)) q42 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Ledger Reader)) q44 :)
      exact Transfer.doneClose _ _ q46); clear P learns A h p; intro A capture h capture P p); exact p.mono h

theorem consistent3 (p : t.Knows P) (q : t.Knows Q) (b : t.Knows R) :
    ∃ x, x ∈ P ∧ x ∈ Q ∧ x ∈ R := by
  obtain ⟨i,p⟩ := p
  obtain ⟨j,q⟩ := q
  obtain ⟨k,b⟩ := b
  let l := i.joint (j.joint k)
  have vi := t.live l
  have il := t.mono (show i ≤ l from i.le_joint_left _)
  have jl := t.mono (show j ≤ l from (j.le_joint_left _).trans (i.le_joint_right _))
  have kl := t.mono (show k ≤ l from (j.le_joint_right _).trans (i.le_joint_right _))
  (suffices qqq0 : ∀ (capture : Desk Reader) (capture_1 : Ledger Reader), Desk.Viable capture capture_1 (Nat.cast
     (nat_lit 3)) → ∀ capture_2 ⊆ capture_1, ∀ capture_3 ⊆ capture_1, ∀ capture_4 ⊆ capture_1, ∀ {P : ((Oracle.World → ℝ) → ℝ) → Prop}, Desk.Ded capture capture_2 (OfNat.ofNat
     (nat_lit 1)) P → ∀ {Q : ((Oracle.World → ℝ) → ℝ) → Prop}, Desk.Ded capture capture_3 (OfNat.ofNat (nat_lit 1)) Q → ∀ {R : ((Oracle.World → ℝ) → ℝ) → Prop}, Desk.Ded capture capture_4 (OfNat.ofNat
     (nat_lit 1)) R → ∃ (x : (Oracle.World → ℝ) → ℝ), P x ∧ Q x ∧ R x from (by
      set_option backward.isDefEq.respectTransparency false in
      let qq6 := fixed (Ledger Reader)
      have qq7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
      let qq36 := GermKit.U.standard Type
      let qq44 := fixed Prop
      have qq157 := fun (qq1 : Stage) => have qq155 := (fun (qq2 : Sample → Desk Reader) (qq3 : Rep qq1 desk qq2) => have qq8 := (Transfer.Prog.models_push _ (fun ρ => Desk Reader) (fixed (Desk Reader)) _ desk _ qq2
        (@Transfer.Prog.models_empty qq1) qq3 :); have qq153 := (fun (qq4 : Sample → Ledger Reader) (qq5 : Rep qq1 (t.stage l) qq4) => have qq9 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) qq6 _ (t.stage l) _ qq4 qq8 qq5 :);
        have qq10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 3 _ (fun i => Nat.cast 3) qq9 (@Transfer.tr_std qq1 ℕ (Nat.cast 3)) :); have qq11 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Desk.Viable ρ.1.1.2 ρ.1.2 ρ.2) _ _ qq10 :); have qq152 := (fun (qq12 : Reidx qq1) (qq13 : ∀ (i : Sample), Desk.Viable (qq2 (qq12.run i)) (qq4 (qq12.run i)) (Nat.cast 3)) => have qq150 := (fun (qq14 : Sample → Ledger Reader)
        (qq15 : Rep qq12.stage (t.stage i) qq14) => have qq16 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) qq6 _ (t.stage i) _ qq14 (@Transfer.Prog.models_empty qq12.stage) qq15 :); have qq17 := (Transfer.Prog.models_push _
        (fun ρ => Ledger Reader) qq6 _ (t.stage l) _ (fun i => qq4 (qq12.run i)) qq16 (Rep.reidx qq5 qq12) :); have qq18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ⊆ ρ.2) _ _ qq17 :); have qq149 := (fun (qq19 : Reidx qq12.stage)
        (qq20 : ∀ (i : Sample), qq14 (qq19.run i) ⊆ qq4 (qq12.run (qq19.run i))) => have qq147 := (fun (qq21 : Sample → Ledger Reader) (qq22 : Rep qq19.stage (t.stage j) qq21) => have qq23 := (Transfer.Prog.models_push _ (fun ρ =>
        Ledger Reader) qq6 _ (t.stage j) _ qq21 (@Transfer.Prog.models_empty qq19.stage) qq22 :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) qq6 _ (t.stage l) _ (fun i => qq4 (qq12.run (qq19.run i))) qq23 (Rep.reidx
        (Rep.reidx qq5 qq12) qq19) :); have qq25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ⊆ ρ.2) _ _ qq24 :); have qq146 := (fun (qq26 : Reidx qq19.stage) (qq27 : ∀ (i : Sample), qq21 (qq26.run i) ⊆ qq4 (qq12.run (qq19.run
        (qq26.run i)))) => have qq31 := (Rep.reidx (Rep.reidx (Rep.reidx qq5 qq12) qq19) qq26 :); have qq49 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq12) qq19) qq26 :); have qq144 := (fun (qq28 : Sample → Ledger Reader)
        (qq29 : Rep qq26.stage (t.stage k) qq28) => have qq30 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) qq6 _ (t.stage k) _ qq28 (@Transfer.Prog.models_empty qq26.stage) qq29 :); have qq32 := (Transfer.Prog.models_push _
        (fun ρ => Ledger Reader) qq6 _ (t.stage l) _ (fun i => qq4 (qq12.run (qq19.run (qq26.run i)))) qq30 qq31 :); have qq33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ⊆ ρ.2) _ _ qq32 :); have qq143 := (fun (qq34 : Reidx qq26.stage)
        (qq35 : ∀ (i : Sample), qq28 (qq34.run i) ⊆ qq4 (qq12.run (qq19.run (qq26.run (qq34.run i))))) => have qq37 := (Transfer.Prog.models_push _ (fun ρ => Type) qq36 _ Worlds _ (fun i => Oracle.World)
        (@Transfer.Prog.models_empty qq34.stage) (@Transfer.tr_std qq34.stage Type Oracle.World) :); have qq38 := (Transfer.Prog.models_push _ (fun ρ => Type) qq36 _ (fixed ℝ) _ (fun i => ℝ) qq37 (@Transfer.tr_std qq34.stage Type ℝ) :);
        have qq39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq38 :); have qq40 := (Transfer.Prog.models_push _ (fun ρ => Type) qq36 _ Read _ (fun i => Oracle.World → ℝ) (@Transfer.Prog.models_empty qq34.stage) qq39 :);
        have qq41 := (Transfer.Prog.models_push _ (fun ρ => Type) qq36 _ (fixed ℝ) _ (fun i => ℝ) qq40 (@Transfer.tr_std qq34.stage Type ℝ) :); have qq42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq41 :);
        have qq43 := (Transfer.Prog.models_push _ (fun ρ => Type) qq36 _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty qq34.stage) qq42 :); have qq45 := (Transfer.Prog.models_push _ (fun ρ => Type) qq36 _ qq44 _
        (fun i => Prop) qq43 (@Transfer.tr_std qq34.stage Type Prop) :); have qq46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq45 :); have qq50 := (Transfer.Prog.models_push _ (fun ρ => Desk Reader) (fixed
        (Desk Reader)) _ desk _ (fun i => qq2 (qq12.run (qq19.run (qq26.run (qq34.run i))))) (@Transfer.Prog.models_empty qq34.stage) (Rep.reidx qq49 qq34) :); have qq51 := (Rep.reidx (Rep.reidx (Rep.reidx qq15 qq19) qq26) qq34 :);
        have qq52 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) qq6 _ (t.stage i) _ (fun i => qq14 (qq19.run (qq26.run (qq34.run i)))) qq50 qq51 :); have qq142 := (fun (qq47 : Sample → ((Oracle.World → ℝ) → ℝ) → Prop)
        (qq48 : Rep qq34.stage P qq47) => have qq53 := (Transfer.Prog.models_push _ (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) Event _ P _ qq47 qq52 qq48 :); have qq54 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Desk.Ded ρ.1.1.2 ρ.1.2 1 ρ.2) _ _ qq53 :); have qq141 := (fun (qq55 : Reidx qq34.stage) (qq56 : ∀ (i : Sample), Desk.Ded (qq2 (qq12.run (qq19.run (qq26.run (qq34.run (qq55.run i)))))) (qq14 (qq19.run (qq26.run (qq34.run
        (qq55.run i))))) 1 (qq47 (qq55.run i))) => have qq57 := (Transfer.Prog.models_push _ (fun ρ => Type) qq36 _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty qq55.stage)
        (@Transfer.tr_std qq55.stage Type Oracle.World) :); have qq58 := (Transfer.Prog.models_push _ (fun ρ => Type) qq36 _ (fixed ℝ) _ (fun i => ℝ) qq57 (@Transfer.tr_std qq55.stage Type ℝ) :); have qq59 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ qq58 :); have qq60 := (Transfer.Prog.models_push _ (fun ρ => Type) qq36 _ Read _ (fun i => Oracle.World → ℝ) (@Transfer.Prog.models_empty qq55.stage) qq59 :); have qq61 := (Transfer.Prog.models_push _
        (fun ρ => Type) qq36 _ (fixed ℝ) _ (fun i => ℝ) qq60 (@Transfer.tr_std qq55.stage Type ℝ) :); have qq62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq61 :); have qq63 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) qq36 _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty qq55.stage) qq62 :); have qq64 := (Transfer.Prog.models_push _ (fun ρ => Type) qq36 _ qq44 _ (fun i => Prop) qq63
        (@Transfer.tr_std qq55.stage Type Prop) :); have qq65 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq64 :); have qq68 := (Rep.reidx (Rep.reidx (Rep.reidx qq22 qq26) qq34) qq55 :);
        have qq69 := (Transfer.Prog.models_push _ (fun ρ => Desk Reader) (fixed (Desk Reader)) _ desk _ (fun i => qq2 (qq12.run (qq19.run (qq26.run (qq34.run (qq55.run i)))))) (@Transfer.Prog.models_empty qq55.stage) (@Rep.reidx _ _ _ _ _
        (Rep.reidx qq49 qq34) qq55) :); have qq70 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) qq6 _ (t.stage j) _ (fun i => qq21 (qq26.run (qq34.run (qq55.run i)))) qq69 qq68 :); have qq140 := (fun
        (qq66 : Sample → ((Oracle.World → ℝ) → ℝ) → Prop) (qq67 : Rep qq55.stage Q qq66) => have qq71 := (Transfer.Prog.models_push _ (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) Event _ Q _ qq66 qq70 qq67 :);
        have qq72 := (Transfer.Prog.tr_readProp _ (fun ρ => Desk.Ded ρ.1.1.2 ρ.1.2 1 ρ.2) _ _ qq71 :); have qq139 := (fun (qq73 : Reidx qq55.stage) (qq74 : ∀ (i : Sample), Desk.Ded (qq2 (qq12.run (qq19.run (qq26.run (qq34.run (qq55.run
        (qq73.run i))))))) (qq21 (qq26.run (qq34.run (qq55.run (qq73.run i))))) 1 (qq66 (qq73.run i))) => have qq75 := (Transfer.Prog.models_push _ (fun ρ => Type) qq36 _ Worlds _ (fun i => Oracle.World)
        (@Transfer.Prog.models_empty qq73.stage) (@Transfer.tr_std qq73.stage Type Oracle.World) :); have qq76 := (Transfer.Prog.models_push _ (fun ρ => Type) qq36 _ (fixed ℝ) _ (fun i => ℝ) qq75 (@Transfer.tr_std qq73.stage Type ℝ) :);
        have qq77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq76 :); have qq78 := (Transfer.Prog.models_push _ (fun ρ => Type) qq36 _ Read _ (fun i => Oracle.World → ℝ) (@Transfer.Prog.models_empty qq73.stage) qq77 :);
        have qq79 := (Transfer.Prog.models_push _ (fun ρ => Type) qq36 _ (fixed ℝ) _ (fun i => ℝ) qq78 (@Transfer.tr_std qq73.stage Type ℝ) :); have qq80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq79 :);
        have qq81 := (Transfer.Prog.models_push _ (fun ρ => Type) qq36 _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty qq73.stage) qq80 :); have qq82 := (Transfer.Prog.models_push _ (fun ρ => Type) qq36 _ qq44 _
        (fun i => Prop) qq81 (@Transfer.tr_std qq73.stage Type Prop) :); have qq83 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq82 :); have qq86 := (Rep.reidx (Rep.reidx (Rep.reidx qq29 qq34) qq55) qq73 :);
        have qq87 := (Transfer.Prog.models_push _ (fun ρ => Desk Reader) (fixed (Desk Reader)) _ desk _ (fun i => qq2 (qq12.run (qq19.run (qq26.run (qq34.run (qq55.run (qq73.run i))))))) (@Transfer.Prog.models_empty qq73.stage)
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx qq49 qq34) qq55) qq73) :); have qq88 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) qq6 _ (t.stage k) _ (fun i => qq28 (qq34.run (qq55.run
        (qq73.run i)))) qq87 qq86 :); have qq138 := (fun (qq84 : Sample → ((Oracle.World → ℝ) → ℝ) → Prop) (qq85 : Rep qq73.stage R qq84) => have qq89 := (Transfer.Prog.models_push _ (fun ρ =>
        ((Oracle.World → ℝ) → ℝ) → Prop) Event _ R _ qq84 qq88 qq85 :); have qq90 := (Transfer.Prog.tr_readProp _ (fun ρ => Desk.Ded ρ.1.1.2 ρ.1.2 1 ρ.2) _ _ qq89 :); have qq137 := (fun (qq91 : Reidx qq73.stage)
        (qq92 : ∀ (i : Sample), Desk.Ded (qq2 (qq12.run (qq19.run (qq26.run (qq34.run (qq55.run (qq73.run (qq91.run i)))))))) (qq28 (qq34.run (qq55.run (qq73.run (qq91.run i))))) 1 (qq84 (qq91.run i))) =>
        have qq93 := (Transfer.Prog.models_push _ (fun ρ => Type) qq36 _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty qq91.stage) (@Transfer.tr_std qq91.stage Type Oracle.World) :); have qq94 := (Transfer.Prog.models_push _
        (fun ρ => Type) qq36 _ (fixed ℝ) _ (fun i => ℝ) qq93 (@Transfer.tr_std qq91.stage Type ℝ) :); have qq95 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq94 :); have qq96 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) qq36 _ Read _ (fun i => Oracle.World → ℝ) (@Transfer.Prog.models_empty qq91.stage) qq95 :); have qq97 := (Transfer.Prog.models_push _ (fun ρ => Type) qq36 _ (fixed ℝ) _ (fun i => ℝ) qq96
        (@Transfer.tr_std qq91.stage Type ℝ) :); have qq98 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq97 :); have qq111 := (Rep.reidx (Rep.reidx (Rep.reidx qq48 qq55) qq73) qq91 :); have qq129 := (fun
        (qq99 : Obj.El Vector) (qq100 : Reidx qq91.stage) (qq101 : Sample → (Oracle.World → ℝ) → ℝ) (qq102 : Rep qq100.stage qq99 qq101) => have qq103 := (Transfer.Prog.models_push _ (fun ρ => Type) qq36 _ Worlds _ (fun i => Oracle.World)
        (@Transfer.Prog.models_empty qq100.stage) (@Transfer.tr_std qq100.stage Type Oracle.World) :); have qq104 := (Transfer.Prog.models_push _ (fun ρ => Type) qq36 _ (fixed ℝ) _ (fun i => ℝ) qq103
        (@Transfer.tr_std qq100.stage Type ℝ) :); have qq105 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq104 :); have qq106 := (Transfer.Prog.models_push _ (fun ρ => Type) qq36 _ Read _ (fun i => Oracle.World → ℝ)
        (@Transfer.Prog.models_empty qq100.stage) qq105 :); have qq107 := (Transfer.Prog.models_push _ (fun ρ => Type) qq36 _ (fixed ℝ) _ (fun i => ℝ) qq106 (@Transfer.tr_std qq100.stage Type ℝ) :);
        have qq108 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq107 :); have qq109 := (Transfer.Prog.models_push _ (fun ρ => Type) qq36 _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ)
        (@Transfer.Prog.models_empty qq100.stage) qq108 :); have qq110 := (Transfer.Prog.models_push _ (fun ρ => Type) qq36 _ qq44 _ (fun i => Prop) qq109 (@Transfer.tr_std qq100.stage Type Prop) :);
        have qq112 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Vector qq44) _ P _ (fun i => qq47 (qq55.run (qq73.run (qq91.run (qq100.run i))))) qq110 (Rep.reidx qq111 qq100) :); have qq113 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) Vector _ qq99 _ qq101 qq112 qq102 :); have qq114 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Vector qq44 P qq99) _ qq113 :); have qq115 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq44 _
        (ieval P qq99) _ (fun i => qq47 (qq55.run (qq73.run (qq91.run (qq100.run i)))) (qq101 i)) (@Transfer.Prog.models_empty qq100.stage) qq114 :); have qq116 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq115 :);
        have qq117 := (Rep.reidx (Rep.reidx (Rep.reidx qq67 qq73) qq91) qq100 :); have qq118 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Vector qq44) _ Q _ (fun i => qq66 (qq73.run (qq91.run (qq100.run i)))) qq110 qq117 :);
        have qq119 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Vector _ qq99 _ qq101 qq118 qq102 :); have qq120 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Vector qq44 Q qq99) _ qq119 :);
        have qq121 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq44 _ (ieval Q qq99) _ (fun i => qq66 (qq73.run (qq91.run (qq100.run i))) (qq101 i)) (@Transfer.Prog.models_empty qq100.stage) qq120 :);
        have qq122 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq121 :); have qq123 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Vector qq44) _ R _ (fun i => qq84 (qq91.run (qq100.run i))) qq110 (Rep.reidx
        (Rep.reidx qq85 qq91) qq100) :); have qq124 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Vector _ qq99 _ qq101 qq123 qq102 :); have qq125 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Vector qq44 R qq99) _ qq124 :);
        have qq126 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq44 _ (ieval R qq99) _ (fun i => qq84 (qq91.run (qq100.run i)) (qq101 i)) (@Transfer.Prog.models_empty qq100.stage) qq125 :); have qq127 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.2) _ _ qq126 :); have qq128 := (Transfer.tr_and (qq99 ∈ Q) (qq99 ∈ R) _ _ qq122 qq127 :); (Transfer.tr_and (qq99 ∈ P) _ _ _ qq116 qq128 :) :); have qq130 := (Transfer.tr_ex Vector _ (fun x => x ∈ P ∧ x ∈ Q ∧ x ∈ R)
        (fun i x => qq47 (qq55.run (qq73.run (qq91.run i))) x ∧ qq66 (qq73.run (qq91.run i)) x ∧ qq84 (qq91.run i) x) qq98 qq129 :);
        have qq135 : (∀ (qq131 : Sample), ∃ x, qq47 (qq55.run (qq73.run (qq91.run qq131))) x ∧ qq66 (qq73.run (qq91.run qq131)) x ∧ qq84 (qq91.run qq131) x) := (fun (qq131 : Sample) => let qq132 := (qq55.run (qq73.run (qq91.run qq131)) :);
        let qq133 := (qq26.run (qq34.run qq132) :); (qqq0 _ _ (qq13 (qq19.run qq133)) _ (qq20 qq133) _ (qq27 (qq34.run qq132)) _ (qq35 qq132) (qq56 (qq73.run (qq91.run qq131))) (qq74 (qq91.run qq131)) (qq92 qq131) :) :);
        (Transfer.doneBase qq91.stage _ (Transfer.finish _ _ qq130 qq135) :) :); (Transfer.dischargeProof _ _ _ b _ qq90 qq137 :) :); (Transfer.dischargeFixed _ _ Event _ _ qq83 qq138 :) :);
        (Transfer.dischargeProof _ _ _ q _ qq72 qq139 :) :); (Transfer.dischargeFixed _ _ Event _ _ qq65 qq140 :) :); (Transfer.dischargeProof _ _ _ p _ qq54 qq141 :) :); (Transfer.dischargeFixed _ _ Event _ _ qq46 qq142 :) :);
        (Transfer.dischargeProof _ _ _ kl _ qq33 qq143 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq26.stage Type (Ledger Reader)) qq144 :) :); (Transfer.dischargeProof _ _ _ jl _ qq25 qq146 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq19.stage Type (Ledger Reader)) qq147 :) :); (Transfer.dischargeProof _ _ _ il _ qq18 qq149 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq12.stage Type
        (Ledger Reader)) qq150 :) :); (Transfer.dischargeProof _ _ _ vi _ qq11 qq152 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type (Ledger Reader)) qq153 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type (Desk Reader)) qq155 :)
      exact Transfer.doneClose _ _ qq157); clear P Q R consistent3 p q b vi il jl kl; intro capture capture vi capture il capture jl capture kl P p Q q R b)
  exact vi.witness ((p.mono il).pair ((q.mono jl).pair (b.mono kl))) le_rfl

theorem consistent (p : t.Knows P) (q : t.Knows Q) :
    ∃ x, x ∈ P ∧ x ∈ Q :=
  let ⟨_,a,b,_⟩ := consistent3 p q q; ⟨_,a,b⟩

def atCost (f : Read) (a : ℝˢ) : Event := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × (Oracle.World → ℝ)) × ℝ) (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) (fun ρ x => x (delta% (delta% ρ.1).2) = (delta% ρ.2)) (Transfer.Prog.push
  ((_ : PUnit.{1}) × (Oracle.World → ℝ)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Oracle.World → ℝ) Read Transfer.Prog.empty f) a) Event (by
                                              (set_option backward.isDefEq.respectTransparency false in
                                               have q18 := fun (q1 : Stage) => have q2 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q1)
                                                 (@Transfer.tr_std q1 Type Oracle.World) :); have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q2 (@Transfer.tr_std q1 Type ℝ) :);
                                                 have q4 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q3 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Vector _ (fun i =>
                                                 (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1
                                                 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) q4) (@Transfer.tr_std q1 Type ℝ))) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                 (fixed Prop) _ (fun i => Prop) q9 (@Transfer.tr_std q1 Type Prop) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q17 := (fun
                                                 (q5 : Sample → Oracle.World → ℝ) (q6 : Rep q1 f q5) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Read _ f _ q5 (@Transfer.Prog.models_empty q1) q6 :);
                                                 have q15 := (fun (q7 : Sample → ℝ) (q8 : Rep q1 a q7) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ q7 q12 q8 :); have q14 := (Transfer.Prog.fits _ (fun ρ =>
                                                 ((Oracle.World → ℝ) → ℝ) → Prop) (fun ρ x => x ρ.1.2 = ρ.2) _ Event _ q13 q11 :); (Transfer.doneBase q1 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q15 :) :);
                                                 (Transfer.dischargeFixed _ _ Read _ _ q4 q17 :)
                                               exact Transfer.doneClose _ _ q18))

variable (t)

theorem atExists (f : Read) : ∃ a, t.Knows (atCost f a) := by
  obtain ⟨v,i,h⟩ := t.pinned (fits_singleton ((Transfer.Prog.read ((_ : PUnit.{1}) × (Oracle.World → ℝ)) (fun ρ => Oracle.World → ℝ) (fun ρ => (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
    Oracle.World → ℝ) Read Transfer.Prog.empty f) (fixed Reader) (by
                                                  (set_option backward.isDefEq.respectTransparency false in
                                                   have q10 := fun (q1 : Stage) => have q2 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q1)
                                                     (@Transfer.tr_std q1 Type Oracle.World) :); have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q2
                                                     (@Transfer.tr_std q1 Type ℝ) :); have q4 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q3 :); have q9 := (fun (q5 : Sample → Oracle.World → ℝ) (q6 : Rep q1 f q5) =>
                                                     have q7 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Read _ f _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ)
                                                     (fun ρ => ρ.2) _ (fixed Reader) _ q7 (@Transfer.tr_std q1 Type Reader) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ Read _ _ q4 q9 :)
                                                   exact Transfer.doneClose _ _ q10))) : Hy Reader))
  refine ⟨v f,i,?_⟩
  (suffices q0 : ∀ (capture : Desk Reader) (capture_1 : Ledger Reader) (f : Oracle.World → ℝ) (v : (Oracle.World → ℝ) → ℝ), (Desk.Ded capture capture_1 (OfNat.ofNat (nat_lit 1)) fun (x : (Oracle.World → ℝ) → ℝ) =>
     ∀ (f_1 : Reader), Membership.mem (γ := Finset Reader) {f} f_1 → x f_1 = v f_1) → Desk.Ded capture capture_1 (OfNat.ofNat (nat_lit 1)) fun (x : (Oracle.World → ℝ) → ℝ) => x f = v f from (by
      set_option backward.isDefEq.respectTransparency false in
      let q16 := Transfer.Prog.push PUnit.{1} (fun ρ => Oracle.World → ℝ) Read Transfer.Prog.empty f
      have q26 := fun (q17 : Stage) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q17) (@Transfer.tr_std q17 Type Oracle.World) :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q18 (@Transfer.tr_std q17 Type ℝ) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :);
        have q25 := (fun (q21 : Sample → Oracle.World → ℝ) (q22 : Rep q17 f q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Read _ f _ q21 (@Transfer.Prog.models_empty q17) q22 :);
        have q24 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ => ρ.2) _ (fixed Reader) _ q23 (@Transfer.tr_std q17 Type Reader) :); (Transfer.doneBase q17 _ q24 :) :); (Transfer.dischargeFixed _ _ Read _ _ q20 q25 :)
      have q27 := Transfer.doneClose _ _ q26
      let q28 := Transfer.Prog.read ((_ : PUnit.{1}) × (Oracle.World → ℝ)) (fun ρ => Oracle.World → ℝ) (fun ρ => ρ.2) q16 (fixed Reader) q27
      let q29 := Transfer.Prog.push PUnit.{1} (fun ρ => Reader) (fixed Reader) Transfer.Prog.empty q28
      have q37 := fun (q30 : Stage) => have q35 := (fun (q31 : Sample → Reader) (q32 : Rep q30 q28 q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Reader) (fixed Reader) _ q28 _ q31 (@Transfer.Prog.models_empty q30) q32 :);
        have q34 := (Transfer.Prog.fits _ (fun ρ => Finset Reader) (fun ρ => {ρ.2}) _ (fixed (Finset Reader)) _ q33 (@Transfer.tr_std q30 Type (Finset Reader)) :); (Transfer.doneBase q30 _ q34 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 Type Reader) q35 :)
      have q38 := Transfer.doneClose _ _ q37
      let q39 := Transfer.Prog.read ((_ : PUnit.{1}) × Reader) (fun ρ => Finset Reader) (fun ρ => {ρ.2}) q29 (fixed (Finset Reader)) q38
      have q57 := fun (q13 : Stage) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q13) (@Transfer.tr_std q13 Type Oracle.World) :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q40 (@Transfer.tr_std q13 Type ℝ) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => Oracle.World → ℝ) (@Transfer.Prog.models_empty q13) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q43 (@Transfer.tr_std q13 Type ℝ) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q44 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty q13) q45 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q50
        (@Transfer.tr_std q13 Type Prop) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q51 :); have q55 := (fun (q14 : Sample → Finset Reader) (q15 : Rep q13 q39 q14) => have q48 := (Transfer.Prog.models_push _
        (fun ρ => Finset Reader) (fixed (Finset Reader)) _ q39 _ q14 (@Transfer.Prog.models_empty q13) q15 :); have q54 := (fun (q46 : Sample → (Oracle.World → ℝ) → ℝ) (q47 : Rep q13 v q46) => have q49 := (Transfer.Prog.models_push _
        (fun ρ => (Oracle.World → ℝ) → ℝ) Vector _ v _ q46 q48 q47 :); have q53 := (Transfer.Prog.fits _ (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) (fun ρ x => ∀ f ∈ ρ.1.2, x f = ρ.2 f) _ Event _ q49 q52 :);
        (Transfer.doneBase q13 _ q53 :) :); (Transfer.dischargeFixed _ _ Vector _ _ q45 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type (Finset Reader)) q55 :)
      have q86 := fun (q69 : Stage) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q69) (@Transfer.tr_std q69 Type Oracle.World) :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q70 (@Transfer.tr_std q69 Type ℝ) :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q71 :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty q69) (@Transfer.Prog.rep_readType q69 _ _ _ _
        (@Transfer.Prog.models_push q69 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q69 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q69) q72) (@Transfer.tr_std q69 Type ℝ))) :); have q80 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q79 (@Transfer.tr_std q69 Type Prop) :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q80 :); have q85 := (fun
        (q73 : Sample → Oracle.World → ℝ) (q74 : Rep q69 f q73) => have q77 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Read _ f _ q73 (@Transfer.Prog.models_empty q69) q74 :); have q83 := (fun (q75 : Sample → ℝ)
        (q76 : Rep q69 (ieval v f) q75) => have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval v f) _ q75 q77 q76 :); have q82 := (Transfer.Prog.fits _ (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) (fun ρ x =>
        x ρ.1.2 = ρ.2) _ Event _ q78 q81 :); (Transfer.doneBase q69 _ q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q69 Type ℝ) q83 :) :); (Transfer.dischargeFixed _ _ Read _ _ q72 q85 :)
      have q112 := fun (q1 : Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Oracle.World) :);
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q6 (@Transfer.tr_std q1 Type ℝ) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :);
        have q110 := (fun (q2 : Sample → Desk Reader) (q3 : Rep q1 desk q2) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Desk Reader) (fixed (Desk Reader)) _ desk _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q108 := (fun
        (q4 : Sample → Ledger Reader) (q5 : Rep q1 (t.stage i) q4) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) (fixed (Ledger Reader)) _ (t.stage i) _ q4 q63 q5 :); have q107 := (fun (q9 : Sample → Oracle.World → ℝ)
        (q10 : Rep q1 f q9) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Read _ f _ q9 (@Transfer.Prog.models_empty q1) q10 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Reader) (fixed Reader) _ q28 _
        (fun i => q9 i) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q58) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) (fixed (Finset Reader)) _ q39 _ (fun i => {q9 i})
        (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q59) :); have q105 := (fun (q11 : Sample → (Oracle.World → ℝ) → ℝ) (q12 : Rep q1 v q11) => have q61 := (Transfer.Prog.models_push _ (fun ρ =>
        (Oracle.World → ℝ) → ℝ) Vector _ v _ q11 q60 q12 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ q61 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) Event _
        (pin q39 v) _ (fun (i : Sample) (x : (Oracle.World → ℝ) → ℝ) => ∀ (f : Reader), Membership.mem (γ := Finset Reader) {q9 i} f → x f = q11 i f) q64 q62 :); have q66 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Desk.Ded ρ.1.1.2 ρ.1.2 1 ρ.2) _ _ q65 :); have q104 := (fun (q67 : Reidx q1) (q68 : ∀ (i : Sample), Desk.Ded (q2 (q67.run i)) (q4 (q67.run i)) (OfNat.ofNat (nat_lit 1)) fun (x : (Oracle.World → ℝ) → ℝ) =>
        ∀ (f : Reader), Membership.mem (γ := Finset Reader) {q9 (q67.run i)} f → x f = q11 (q67.run i) f) => have q87 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Read _ f _ (fun i => q9 (q67.run i))
        (@Transfer.Prog.models_empty q67.stage) (Rep.reidx q10 q67) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q67.stage)
        (@Transfer.tr_std q67.stage Type Oracle.World) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q88 (@Transfer.tr_std q67.stage Type ℝ) :);
        have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => Oracle.World → ℝ)
        (@Transfer.Prog.models_empty q67.stage) q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q91 (@Transfer.tr_std q67.stage Type ℝ) :);
        have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Read (fixed ℝ)) _ v _ (fun i => q11 (q67.run i)) q92 (Rep.reidx q12 q67) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Read _ f _ (fun i => q9
        (q67.run i)) q93 (Rep.reidx q10 q67) :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Read (fixed ℝ) v f) _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval v f) _ (fun i => q11
        (q67.run i) (q9 (q67.run i))) q87 q95 :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q86) _ q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Desk Reader) (fixed (Desk Reader)) _ desk _ (fun i =>
        q2 (q67.run i)) (@Transfer.Prog.models_empty q67.stage) (Rep.reidx q3 q67) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) (fixed (Ledger Reader)) _ (t.stage i) _ (fun i => q4 (q67.run i)) q98
        (Rep.reidx q5 q67) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) Event _ (atCost f (ieval v f)) _ (fun i x => x (q9 (q67.run i)) = q11 (q67.run i) (q9 (q67.run i))) q99 q97 :);
        have q101 := (Transfer.Prog.tr_readProp _ (fun ρ => Desk.Ded ρ.1.1.2 ρ.1.2 1 ρ.2) _ _ q100 :); have q103 := (Transfer.finish (ded (t.stage i) (atCost f (ieval v f))) _ q101 (fun (q102 : Sample) => q0 _ _ _ _ (q68 q102)) :);
        (Transfer.doneBase q67.stage _ q103 :) :); (Transfer.dischargeProof _ _ _ h _ q66 q104 :) :); (Transfer.dischargeFixed _ _ Vector _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) q8) (@Transfer.tr_std q1 Type ℝ))) q105 :) :); (Transfer.dischargeFixed _ _ Read _ _ q8 q107 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type (Ledger Reader)) q108 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Desk Reader)) q110 :)
      exact Transfer.doneClose _ _ q112); clear f v h; intro capture capture f v h); exact h.implies fun _ e => e _ (mem_singleton_self _)

def residual (f : Read) := (t.atExists f).choose

theorem exactCost (f) : t.Knows (atCost f (t.residual f)) := (t.atExists f).choose_spec

theorem at_pin {s v} (p : t.Knows (pin s v)) (f : Read) (hf : (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Finset Reader) × (Oracle.World → ℝ)) (fun ρ => (delta% ρ.2) ∈ (delta% (delta% ρ.1).2)) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Finset Reader) (fun ρ => Oracle.World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Finset Reader) (fixed (Finset Reader)) Transfer.Prog.empty s) f))) :
    t.residual f = v f := by
  obtain ⟨x,a,b⟩ := consistent p (t.exactCost f)
  (suffices q0 : ∀ {s : Finset Reader} {v : (Oracle.World → ℝ) → ℝ} (x : (Oracle.World → ℝ) → ℝ), (∀ f ∈ s, x f = v f) → ∀ (f : Oracle.World → ℝ) (capture : ℝ), x f = capture → f ∈ s → capture = v f from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q15 := fixed Prop
      have q36 := fun (q16 : Stage) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q16) (@Transfer.tr_std q16 Type Oracle.World) :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q19 (@Transfer.tr_std q16 Type ℝ) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Read _ (fun i => Oracle.World → ℝ) (@Transfer.Prog.models_empty q16) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q22
        (@Transfer.tr_std q16 Type ℝ) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ)
        (@Transfer.Prog.models_empty q16) q24 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q15 _ (fun i => Prop) q29 (@Transfer.tr_std q16 Type Prop) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q30 :); have q34 := (fun (q17 : Sample → Finset Reader) (q18 : Rep q16 s q17) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) (fixed (Finset Reader)) _ s _ q17
        (@Transfer.Prog.models_empty q16) q18 :); have q33 := (fun (q25 : Sample → (Oracle.World → ℝ) → ℝ) (q26 : Rep q16 v q25) => have q28 := (Transfer.Prog.models_push _ (fun ρ => (Oracle.World → ℝ) → ℝ) Vector _ v _ q25 q27 q26 :);
        have q32 := (Transfer.Prog.fits _ (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) (fun ρ x => ∀ f ∈ ρ.1.2, x f = ρ.2 f) _ Event _ q28 q31 :); (Transfer.doneBase q16 _ q32 :) :); (Transfer.dischargeFixed _ _ Vector _ _ q24 q33 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type (Finset Reader)) q34 :)
      let q54 := atCost f (residual t f)
      have q74 := fun (q57 : Stage) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q57) (@Transfer.tr_std q57 Type Oracle.World) :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q58 (@Transfer.tr_std q57 Type ℝ) :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty q57) (@Transfer.Prog.rep_readType q57 _ _ _ _ (@Transfer.Prog.models_push q57 _ _ q4 _ _ _ _
        (@Transfer.Prog.models_push q57 (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q57) q60) (@Transfer.tr_std q57 Type ℝ))) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q15 _ (fun i => Prop) q65
        (@Transfer.tr_std q57 Type Prop) :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q66 :); have q73 := (fun (q61 : Sample → Oracle.World → ℝ) (q62 : Rep q57 f q61) => have q68 := (Transfer.Prog.models_push _
        (fun ρ => Oracle.World → ℝ) Read _ f _ q61 (@Transfer.Prog.models_empty q57) q62 :); have q71 := (fun (q63 : Sample → ℝ) (q64 : Rep q57 (residual t f) q63) => have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (residual t f) _ q63 q68 q64 :); have q70 := (Transfer.Prog.fits _ (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) (fun ρ x => x ρ.1.2 = ρ.2) _ Event _ q69 q67 :); (Transfer.doneBase q57 _ q70 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q57 Type ℝ) q71 :) :); (Transfer.dischargeFixed _ _ Read _ _ q60 q73 :)
      have q112 := fun (q1 : Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Oracle.World) :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q5 (@Transfer.tr_std q1 Type ℝ) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :);
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Read _ (fun i => Oracle.World → ℝ) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q8
        (@Transfer.tr_std q1 Type ℝ) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ)
        (@Transfer.Prog.models_empty q1) q10 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q15 _ (fun i => Prop) q38 (@Transfer.tr_std q1 Type Prop) :); have q110 := (fun (q2 : Sample → Finset Reader)
        (q3 : Rep q1 s q2) => have q109 := (fun (q11 : Sample → (Oracle.World → ℝ) → ℝ) (q12 : Rep q1 v q11) => have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ (@Transfer.Prog.models_push q1 _ _ _ _ v _ q11
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3) q12) :); have q40 := (@Transfer.Prog.models_push q1 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Vector q15)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty Vector) q15) (pin s v) (fun i => ⟨⟨PUnit.unit, (Oracle.World → ℝ) → ℝ⟩, Prop⟩) (fun i x =>
        ∀ f ∈ q2 i, x f = q11 i f) q39 q37 :); have q108 := (fun (q13 : Sample → (Oracle.World → ℝ) → ℝ) (q14 : Rep q1 x q13) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Vector _ x _ q13 q40 q14 :);
        have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Vector q15 (pin s v) x) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Prop) q15 _ (ieval (pin s v) x) _ (fun i => ∀ f ∈ q2 i, q13 i f = q11 i f)
        (@Transfer.Prog.models_empty q1) q42 :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q43 :); have q107 := (fun (q45 : Reidx q1) (q46 : ∀ (i : Sample), ∀ f ∈ q2 (q45.run i), q13 (q45.run i) f = q11 (q45.run i) f) =>
        have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q45.stage) (@Transfer.tr_std q45.stage Type Oracle.World) :); have q48 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q47 (@Transfer.tr_std q45.stage Type ℝ) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q48 :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty q45.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q45.stage) q49) (@Transfer.tr_std q45.stage Type ℝ))) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q15 _ (fun i => Prop) q55 (@Transfer.tr_std q45.stage Type Prop) :);
        have q106 := (fun (q50 : Sample → Oracle.World → ℝ) (q51 : Rep q45.stage f q50) => have q104 := (fun (q52 : Sample → ℝ) (q53 : Rep q45.stage (residual t f) q52) => have q75 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q74) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ q52 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ f _ q50 (@Transfer.Prog.models_empty q45.stage) q51) q53) :);
        have q76 := (@Transfer.Prog.models_push q45.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Vector q15) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty Vector) q15) q54 (fun i => ⟨⟨PUnit.unit, (Oracle.World → ℝ) → ℝ⟩, Prop⟩) (fun i x => x (q50 i) = q52 i) q56 q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Vector _ x _ (fun i => q13
        (q45.run i)) q76 (Rep.reidx q14 q45) :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Vector q15 q54 x) _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Prop) q15 _ (ieval q54 x) _ (fun i => q13
        (q45.run i) (q50 i) = q52 i) (@Transfer.Prog.models_empty q45.stage) q78 :); have q80 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q79 :); have q103 := (fun (q81 : Reidx q45.stage) (q82 : ∀ (i : Sample), q13 (q45.run
        (q81.run i)) (q50 (q81.run i)) = q52 (q81.run i)) => have q83 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) (fixed (Finset Reader)) _ s _ (fun i => q2 (q45.run (q81.run i))) (@Transfer.Prog.models_empty q81.stage)
        (Rep.reidx (Rep.reidx q3 q45) q81) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Read _ f _ (fun i => q50 (q81.run i)) q83 (Rep.reidx q51 q81) :); have q85 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2 ∈ ρ.1.2) _ _ q84 :); have q102 := (fun (q86 : Reidx q81.stage) (q87 : ∀ (i : Sample), q50 (q81.run (q86.run i)) ∈ q2 (q45.run (q81.run (q86.run i)))) => have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Worlds _
        (fun i => Oracle.World) (@Transfer.Prog.models_empty q86.stage) (@Transfer.tr_std q86.stage Type Oracle.World) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q88
        (@Transfer.tr_std q86.stage Type ℝ) :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Read _ (fun i => Oracle.World → ℝ)
        (@Transfer.Prog.models_empty q86.stage) q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q91 (@Transfer.tr_std q86.stage Type ℝ) :); have q93 := (Rep.reidx (Rep.reidx
        (Rep.reidx q12 q45) q81) q86 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Read (fixed ℝ)) _ v _ (fun i => q11 (q45.run (q81.run (q86.run i)))) q92 q93 :); have q95 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) Read _ f _ (fun i => q50 (q81.run (q86.run i))) q94 (Rep.reidx (Rep.reidx q51 q81) q86) :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Read (fixed ℝ) v f) _ q95 :);
        have q97 := (Transfer.tr_eq _ _ _ (ieval v f) _ _ (Rep.reidx (Rep.reidx q53 q81) q86) q96 :); have q100 := (fun (q98 : Sample) => q0 _ (q46 (q81.run (q86.run q98))) _ _ (q82 (q86.run q98)) (q87 q98) :);
        (Transfer.doneBase q86.stage _ (Transfer.finish _ _ q97 q100) :) :); (Transfer.dischargeProof _ _ _ hf _ q85 q102 :) :); (Transfer.dischargeProof _ _ _ b _ q80 q103 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q45.stage Type ℝ) q104 :) :); (Transfer.dischargeFixed _ _ Read _ _ q49 q106 :) :); (Transfer.dischargeProof _ _ _ a _ q44 q107 :) :); (Transfer.dischargeFixed _ _ Vector _ _ q10 q108 :) :);
        (Transfer.dischargeFixed _ _ Vector _ _ q10 q109 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Finset Reader)) q110 :)
      exact Transfer.doneClose _ _ q112); clear s v p f hf x a b; intro s v x a f capture b hf)
  exact b.symm.trans (a _ hf)

def observer : Observer True where
  eval f := precision - t.residual f
  realize s w hs hw := by
    obtain ⟨v,p⟩ := t.pinned hs
    let T : Event :=
      Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × ℝ) × Oracle.World) × ℝ) (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) (fun ρ x => ∃ σ, (Supports σ fun u =>
        Nat.cast #u ≤ (delta% (delta% (delta% ρ.1).1).2) ∧ (delta% (delta% ρ.1).2) ⊆ u) ∧ ∀ (f : Reader), DFunLike.coe σ f = (delta% ρ.2) - x f) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℝ) × Oracle.World) (fun ρ => ℝ) (fixed ℝ)
        (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => Oracle.World) Worlds (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty width) w) precision) Event (by
          (set_option backward.isDefEq.respectTransparency false in
           have q24 := fun (q1 : Stage) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => Oracle.World → ℝ) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _
             (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Oracle.World)) (@Transfer.tr_std q1 Type ℝ))) :);
             have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q11 (@Transfer.tr_std q1 Type ℝ) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :);
             have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
             (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q14 (@Transfer.tr_std q1 Type Prop) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q22 := (fun (q2 : Sample → ℝ)
             (q3 : Rep q1 precision q2) => have q20 := (fun (q4 : Sample → ℝ) (q5 : Rep q1 width q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ width _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q18 := (fun
             (q6 : Sample → Oracle.World) (q7 : Rep q1 w q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Worlds _ w _ q6 q8 q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
             (fixed ℝ) _ precision _ q2 q9 q3 :); have q17 := (Transfer.Prog.fits _ (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) (fun ρ x => ∃ σ, (Supports σ fun u =>
             Nat.cast #u ≤ ρ.1.1.2 ∧ ρ.1.2 ⊆ u) ∧ ∀ (f : Reader), DFunLike.coe σ f = ρ.2 - x f) _ Event _ q10 q16 :); (Transfer.doneBase q1 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Oracle.World) q18 :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q22 :)
           exact Transfer.doneClose _ _ q24))
    have k : t.Knows T := by
      apply learns (t.low .first)
      have nw := size_bound hw
      unfold T ded desk origin
      (suffices q0 : ∀ (w : Oracle.World) (capture : ℕ), #w ≤ capture → ∀ (capture_1 capture_2 : ℝ), Desk.Ded (Tickets.desk capture_1) (Tickets.base capture_1 capture_2 capture) (OfNat.ofNat (nat_lit 1)) fun (x : (Oracle.World → ℝ) → ℝ) =>
         ∃ (σ : Form), (Supports σ fun (u : Oracle.World) => Nat.cast #u ≤ capture_2 ∧ w ⊆ u) ∧ ∀ (f : Reader), DFunLike.coe σ f = capture_1 - x f from (by
          set_option backward.isDefEq.respectTransparency false in
          let q13 := fixed ℝ
          let q16 := Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q13 Transfer.Prog.empty precision
          have q43 := fun (q20 : Stage) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => Oracle.World → ℝ) (@Transfer.Prog.models_empty q20) (@Transfer.Prog.rep_readType q20 _ _ _ _
            (@Transfer.Prog.models_push q20 _ _ _ _ q13 _ _ (@Transfer.Prog.models_push q20 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q20) (@Transfer.tr_std q20 Type Oracle.World)) (@Transfer.tr_std q20 Type ℝ))) :);
            have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ (fun i => ℝ) q30 (@Transfer.tr_std q20 Type ℝ) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :);
            have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty q20) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type)
            (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q33 (@Transfer.tr_std q20 Type Prop) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q41 := (fun (q21 : Sample → ℝ)
            (q22 : Rep q20 precision q21) => have q39 := (fun (q23 : Sample → ℝ) (q24 : Rep q20 width q23) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ width _ q23 (@Transfer.Prog.models_empty q20) q24 :); have q37 := (fun
            (q25 : Sample → Oracle.World) (q26 : Rep q20 w q25) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Worlds _ w _ q25 q27 q26 :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
            ℝ) q13 _ precision _ q21 q28 q22 :); have q36 := (Transfer.Prog.fits _ (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) (fun ρ x => ∃ σ, (Supports σ fun u =>
            Nat.cast #u ≤ ρ.1.1.2 ∧ ρ.1.2 ⊆ u) ∧ ∀ (f : Reader), DFunLike.coe σ f = ρ.2 - x f) _ Event _ q29 q35 :); (Transfer.doneBase q20 _ q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type Oracle.World) q37 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type ℝ) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type ℝ) q41 :)
          let q45 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℝ) × Oracle.World) (fun ρ => ℝ) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => Oracle.World) Worlds (Transfer.Prog.push PUnit.{1} (fun ρ =>
            ℝ) q13 Transfer.Prog.empty width) w) precision
          have q46 := Transfer.doneClose _ _ q43
          have q61 := fun (q1 : Stage) => have q59 := (fun (q2 : Sample → Oracle.World) (q3 : Rep q1 w q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Finset Ticket) (fixed (Finset Ticket)) _ w _ q2
            (@Transfer.Prog.models_empty q1) q3 :); have q57 := (fun (q4 : Sample → ℕ) (q5 : Rep q1 size q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ size _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _
            (fun ρ => #ρ.1.2 ≤ ρ.2) _ _ q7 :); have q56 := (fun (q9 : Reidx q1) (q10 : ∀ (i : Sample), #(q2 (q9.run i)) ≤ q4 (q9.run i)) => have q54 := (fun (q11 : Sample → ℝ) (q12 : Rep q9.stage precision q11) =>
            have q17 := (Transfer.Prog.models_push _ (fun ρ => Desk Reader) (fixed (Desk Reader)) _ (Transfer.Prog.read ((_ : PUnit.{1}) × ℝ) (fun ρ => Desk Reader) (fun ρ => Tickets.desk ρ.2) q16 (fixed (Desk Reader)) desk._proof_1) _
            (fun i => Tickets.desk (q11 i)) (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ desk._proof_1 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q13 _ _ _ q11
            (@Transfer.Prog.models_empty q9.stage) q12)) :); have q52 := (fun (q14 : Sample → ℝ) (q15 : Rep q9.stage width q14) => have q18 := (Transfer.Prog.rep_read _ _ _ _ _ origin._proof_1 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
            (@Transfer.Prog.models_push _ _ _ q13 q16 _ _ q14 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q13 _ _ _ q11 (@Transfer.Prog.models_empty q9.stage) q12) q15) (@Rep.reidx q1 _ _ _ q4 q5 q9)) :);
            have q19 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) (fixed (Ledger Reader)) _ (Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℕ) (fun ρ => Ledger Reader) (fun ρ => Tickets.base ρ.1.1.2 ρ.1.2 ρ.2)
            (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) q13 q16 width) size) (fixed (Ledger Reader)) origin._proof_1) _ (fun i => Tickets.base (q11 i)
            (q14 i) (q4 (q9.run i))) q17 q18 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q43) _ (@Transfer.Prog.models_push _ _ _ q13 _ _ _ q11 (@Transfer.Prog.models_push _ _ _ _ _ w _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ q13 _ _ _ q14 (@Transfer.Prog.models_empty q9.stage) q15) (@Rep.reidx q1 _ _ w q2 q3 q9)) q12) :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
            ((Oracle.World → ℝ) → ℝ) → Prop) Event _ (Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × ℝ) × Oracle.World) × ℝ) (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) (fun ρ x => ∃ σ, (Supports σ fun u =>
            Nat.cast #u ≤ ρ.1.1.2 ∧ ρ.1.2 ⊆ u) ∧ ∀ (f : Reader), DFunLike.coe σ f = ρ.2 - x f) q45 Event q46) _ (fun i x => ∃ σ, (Supports σ fun u => Nat.cast #u ≤ q14 i ∧ q2
            (q9.run i) ⊆ u) ∧ ∀ (f : Reader), DFunLike.coe σ f = q11 i - x f) q19 q44 :); have q48 := (Transfer.Prog.tr_readProp _ (fun ρ => Desk.Ded ρ.1.1.2 ρ.1.2 1 ρ.2) _ _ q47 :); have q50 := (fun (q49 : Sample) => q0 _ _ (q10 q49)
            (q11 q49) (q14 q49) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q48 q50) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℝ) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q9.stage Type ℝ) q54 :) :); (Transfer.dischargeProof _ _ _ nw _ q8 q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q57 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Oracle.World) q59 :)
          exact Transfer.doneClose _ _ q61); clear w hw T nw; intro w capture nw capture capture)
      exact Tickets.honored _ _ _ (by rfl) w nw
    obtain ⟨x,hx,g⟩ := consistent p k
    unfold T at g
    obtain ⟨σ,h,e⟩ :
        ∃ σ : Hy Form,
          (Transfer.Prog.readProp ((_ : (_ : (_ : PUnit.{1}) × Form) × ℝ) × Oracle.World) (fun ρ => Supports (delta% (delta% (delta% ρ.1).1).2) fun u => Nat.cast #u ≤ (delta% (delta% ρ.1).2) ∧ (delta% ρ.2) ⊆ u) (Transfer.Prog.push
            ((_ : (_ : PUnit.{1}) × Form) × ℝ) (fun ρ => Oracle.World) Worlds (Transfer.Prog.push ((_ : PUnit.{1}) × Form) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty σ) width) w)) ∧
          ∀ f : Read, (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Form) × (Oracle.World → ℝ)) (fun ρ => ℝ) (fun ρ => DFunLike.coe (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Form) (fun ρ =>
            Oracle.World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty σ) f) (fixed ℝ) (by
                          (set_option backward.isDefEq.respectTransparency false in
                           have q15 := fun (q1 : Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q1)
                             (@Transfer.tr_std q1 Type Oracle.World) :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q4 (@Transfer.tr_std q1 Type ℝ) :);
                             have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q13 := (fun (q2 : Sample → Form) (q3 : Rep q1 σ q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Form)
                             (fixed Form) _ σ _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (fun (q7 : Sample → Oracle.World → ℝ) (q8 : Rep q1 f q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                             Oracle.World → ℝ) Read _ f _ q7 q9 q8 :); have q11 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) _ (fixed ℝ) _ q10 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q11 :) :);
                             (Transfer.dischargeFixed _ _ Read _ _ q6 q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Form) q13 :)
                           exact Transfer.doneClose _ _ q15))) = precision - x f := by (suffices q0 : ∀ (capture : ℝ) (w : Oracle.World) (capture_1 : ℝ) (x : (Oracle.World → ℝ) → ℝ), (∃ σ, (Supports σ fun u => Nat.cast #u ≤ capture ∧ w ⊆ u) ∧ ∀ (f : Reader), DFunLike.coe σ f = capture_1 - x f) → ∃ σ, (Supports σ fun u => Nat.cast #u ≤ capture ∧ w ⊆ u) ∧ ∀ (f : Oracle.World → ℝ), DFunLike.coe σ f = capture_1 - x f from (by
                                                                                           set_option backward.isDefEq.respectTransparency false in
                                                                                           let q4 := fixed ℝ
                                                                                           let q9 := GermKit.U.standard Type
                                                                                           let q15 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℝ) × Oracle.World) (fun ρ => ℝ) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ =>
                                                                                             Oracle.World) Worlds (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q4 Transfer.Prog.empty width) w) precision
                                                                                           have q39 := fun (q16 : Stage) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Read _ (fun i => Oracle.World → ℝ)
                                                                                             (@Transfer.Prog.models_empty q16) (@Transfer.Prog.rep_readType q16 _ _ _ _ (@Transfer.Prog.models_push q16 _ _ q9 _ q4 _ _
                                                                                             (@Transfer.Prog.models_push q16 (PUnit.{1}) _ q9 _ _ _ _ (@Transfer.Prog.models_empty q16) (@Transfer.tr_std q16 Type Oracle.World))
                                                                                             (@Transfer.tr_std q16 Type ℝ))) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q4 _ (fun i => ℝ) q26
                                                                                             (@Transfer.tr_std q16 Type ℝ) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :);
                                                                                             have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty q16) q28 :);
                                                                                             have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ (fixed Prop) _ (fun i => Prop) q29 (@Transfer.tr_std q16 Type Prop) :);
                                                                                             have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q37 := (fun (q17 : Sample → ℝ) (q18 : Rep q16 precision q17) =>
                                                                                             have q35 := (fun (q19 : Sample → ℝ) (q20 : Rep q16 width q19) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ width _ q19
                                                                                             (@Transfer.Prog.models_empty q16) q20 :); have q33 := (fun (q21 : Sample → Oracle.World) (q22 : Rep q16 w q21) =>
                                                                                             have q24 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Worlds _ w _ q21 q23 q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                             ℝ) q4 _ precision _ q17 q24 q18 :); have q32 := (Transfer.Prog.fits _ (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) (fun ρ x => ∃ σ, (Supports σ
                                                                                             fun u => Nat.cast #u ≤ ρ.1.1.2 ∧ ρ.1.2 ⊆ u) ∧ ∀ (f : Reader), DFunLike.coe σ f = ρ.2 - x f) _ Event _ q25 q31 :);
                                                                                             (Transfer.doneBase q16 _ q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type Oracle.World) q33 :) :);
                                                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type ℝ) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type ℝ) q37 :)
                                                                                           have q40 := Transfer.doneClose _ _ q39
                                                                                           let q41 := Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × ℝ) × Oracle.World) × ℝ) (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) (fun ρ x =>
                                                                                             ∃ σ, (Supports σ fun u => Nat.cast #u ≤ ρ.1.1.2 ∧ ρ.1.2 ⊆ u) ∧ ∀ (f : Reader), DFunLike.coe σ f = ρ.2 - x f) q15 Event q40
                                                                                           have q112 := fun (q1 : Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Read _ (fun i => Oracle.World → ℝ)
                                                                                             (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ _ _ q4 _ _
                                                                                             (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Oracle.World))
                                                                                             (@Transfer.tr_std q1 Type ℝ))) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q4 _ (fun i => ℝ) q10
                                                                                             (@Transfer.tr_std q1 Type ℝ) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :);
                                                                                             have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty q1) q12 :);
                                                                                             have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ (fixed Prop) _ (fun i => Prop) q45 (@Transfer.tr_std q1 Type Prop) :);
                                                                                             have q110 := (fun (q2 : Sample → ℝ) (q3 : Rep q1 width q2) => have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ width _ q2
                                                                                             (@Transfer.Prog.models_empty q1) q3 :); have q108 := (fun (q5 : Sample → Oracle.World) (q6 : Rep q1 w q5) =>
                                                                                             have q43 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Worlds _ w _ q5 q42 q6 :); have q106 := (fun (q7 : Sample → ℝ)
                                                                                             (q8 : Rep q1 precision q7) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ precision _ q7 q43 q8 :);
                                                                                             have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Vector (fixed Prop)) _ q41 _ (fun i x => ∃ σ, (Supports σ fun u =>
                                                                                             Nat.cast #u ≤ q2 i ∧ q5 i ⊆ u) ∧ ∀ (f : Reader), DFunLike.coe σ f = q7 i - x f) q46 (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q44) :);
                                                                                             have q105 := (fun (q13 : Sample → (Oracle.World → ℝ) → ℝ) (q14 : Rep q1 x q13) => have q48 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                             ρ.1.1.2) Vector _ x _ q13 q47 q14 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Vector (fixed Prop) q41 x) _ q48 :);
                                                                                             have q50 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval q41 x) _ (fun i => ∃ σ, (Supports σ fun u =>
                                                                                             Nat.cast #u ≤ q2 i ∧ q5 i ⊆ u) ∧ ∀ (f : Reader), DFunLike.coe σ f = q7 i - q13 i f) (@Transfer.Prog.models_empty q1) q49 :);
                                                                                             have q51 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q50 :); have q104 := (fun (q52 : Reidx q1) (q53 : ∀ (i : Sample), ∃ σ, (Supports σ
                                                                                             fun u => Nat.cast #u ≤ q2 (q52.run i) ∧ q5 (q52.run i) ⊆ u) ∧ ∀ (f : Reader), DFunLike.coe σ f = q7 (q52.run i) - q13 (q52.run i) f) =>
                                                                                             have q100 := (fun (q54 : Hy Form) (q55 : Reidx q52.stage) (q56 : Sample → Form) (q57 : Rep q55.stage q54 q56) =>
                                                                                             have q58 := (Transfer.Prog.models_push _ (fun ρ => Form) (fixed Form) _ q54 _ q56 (@Transfer.Prog.models_empty q55.stage) q57 :);
                                                                                             have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ width _ (fun i => q2 (q52.run (q55.run i))) q58 (Rep.reidx (Rep.reidx q3 q52) q55) :);
                                                                                             have q60 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Worlds _ w _ (fun i => q5 (q52.run (q55.run i))) q59 (Rep.reidx
                                                                                             (Rep.reidx q6 q52) q55) :); have q61 := (Transfer.Prog.tr_readProp _ (fun ρ => Supports ρ.1.1.2 fun u => Nat.cast #u ≤ ρ.1.2 ∧ ρ.2 ⊆ u) _ _ q60 :);
                                                                                             have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q55.stage)
                                                                                             (@Transfer.tr_std q55.stage Type Oracle.World) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q4 _ (fun i => ℝ) q62
                                                                                             (@Transfer.tr_std q55.stage Type ℝ) :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q63 :); have q98 := (fun
                                                                                             (q65 : Obj.El Read) (q66 : Reidx q55.stage) (q67 : Sample → Oracle.World → ℝ) (q68 : Rep q66.stage q65 q67) => have q83 := (fun (q69 : Stage) =>
                                                                                             have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q69)
                                                                                             (@Transfer.tr_std q69 Type Oracle.World) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q4 _ (fun i => ℝ) q72
                                                                                             (@Transfer.tr_std q69 Type ℝ) :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q73 :); have q81 := (fun
                                                                                             (q70 : Sample → Form) (q71 : Rep q69 q54 q70) => have q77 := (Transfer.Prog.models_push _ (fun ρ => Form) (fixed Form) _ q54 _ q70
                                                                                             (@Transfer.Prog.models_empty q69) q71 :); have q80 := (fun (q75 : Sample → Oracle.World → ℝ) (q76 : Rep q69 q65 q75) =>
                                                                                             have q78 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Read _ q65 _ q75 q77 q76 :); have q79 := (Transfer.Prog.fits _ (fun ρ => ℝ)
                                                                                             (fun ρ => DFunLike.coe ρ.1.2 ρ.2) _ q4 _ q78 (@Transfer.tr_std q69 Type ℝ) :); (Transfer.doneBase q69 _ q79 :) :);
                                                                                             (Transfer.dischargeFixed _ _ Read _ _ q74 q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q69 Type Form) q81 :) :);
                                                                                             have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q83) _ (@Transfer.Prog.models_push _ _ _ _ _ q65 _ q67
                                                                                             (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q54 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ q54 q56 q57 q66)) q68) :);
                                                                                             have q85 := (@instSubHy._proof_1 ℝ Real.instSub precision (ieval x q65) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ precision _
                                                                                             (fun i => q7 (q52.run (q55.run (q66.run i)))) (@Transfer.Prog.models_empty q66.stage) (Rep.reidx (Rep.reidx (Rep.reidx q8 q52) q55) q66) :);
                                                                                             have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q66.stage)
                                                                                             (@Transfer.tr_std q66.stage Type Oracle.World) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q4 _ (fun i => ℝ) q87
                                                                                             (@Transfer.tr_std q66.stage Type ℝ) :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q88 :);
                                                                                             have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Read _ (fun i => Oracle.World → ℝ) (@Transfer.Prog.models_empty q66.stage) q89 :);
                                                                                             have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q4 _ (fun i => ℝ) q90 (@Transfer.tr_std q66.stage Type ℝ) :); have q92 := (Rep.reidx
                                                                                             (Rep.reidx (Rep.reidx q14 q52) q55) q66 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Read q4) _ x _ (fun i => q13
                                                                                             (q52.run (q55.run (q66.run i)))) q91 q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Read _ q65 _ q67 q93 q68 :);
                                                                                             have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Read q4 x q65) _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _
                                                                                             (ieval x q65) _ (fun i => q13 (q52.run (q55.run (q66.run i))) (q67 i)) q86 q95 :); (Transfer.tr_eq _ _ _ _ _ _ q84
                                                                                             (Transfer.Prog.rep_read _ _ _ _ _ q85 _ q96) :) :); have q99 := (@Transfer.tr_all q55.stage Read (fun i => Oracle.World → ℝ) (fun f =>
                                                                                             Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Form) × (Oracle.World → ℝ)) (fun ρ => ℝ) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                                             ((_ : PUnit.{1}) × Form) (fun ρ => Oracle.World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty q54) f) q4
                                                                                             (Transfer.doneClose (Transfer.charge (Transfer.charge Stage.first Read f) (fixed Form) q54) (Transfer.Prog.Fits
                                                                                             ((_ : (_ : PUnit.{1}) × Form) × (Oracle.World → ℝ)) (fun ρ => ℝ) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Form)
                                                                                             (fun ρ => Oracle.World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty q54) f) q4) fun j =>
                                                                                             Transfer.dischargeFixed (Transfer.charge Stage.first Read f) (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × Form) × (Oracle.World → ℝ)) (fun ρ => ℝ)
                                                                                             (fun ρ => DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Form) (fun ρ => Oracle.World → ℝ) Read
                                                                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty q54) f) q4) (fixed Form) q54 Form (Transfer.tr_std Type Form)
                                                                                             fun y h => Transfer.dischargeFixed Stage.first (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × Form) × (Oracle.World → ℝ)) (fun ρ => ℝ) (fun ρ =>
                                                                                             DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Form) (fun ρ => Oracle.World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Form)
                                                                                             (fixed Form) Transfer.Prog.empty q54) f) q4) Read f (Oracle.World → ℝ) (Transfer.Prog.rep_readType ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                                                             ρ.1.2 → ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q9 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                                             Type) q9 Transfer.Prog.empty Worlds) q4) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (Transfer.Prog.models_push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                                                             Type) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q9 Transfer.Prog.empty Worlds) q4 (fun i => ⟨PUnit.unit, Oracle.World⟩) (fun i => ℝ)
                                                                                             (Transfer.Prog.models_push PUnit.{1} (fun ρ => Type) q9 Transfer.Prog.empty Worlds (fun i => PUnit.unit) (fun i =>
                                                                                             Oracle.World) Transfer.Prog.models_empty (Transfer.tr_std Type Oracle.World)) (Transfer.tr_std Type ℝ))) fun y_1 h_1 => Transfer.doneBase j
                                                                                             (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × Form) × (Oracle.World → ℝ)) (fun ρ => ℝ) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                                             ((_ : PUnit.{1}) × Form) (fun ρ => Oracle.World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Form)
                                                                                             (fixed Form) Transfer.Prog.empty q54) f) q4) (Transfer.Prog.fits ((_ : (_ : PUnit.{1}) × Form) × (Oracle.World → ℝ)) (fun ρ => ℝ) (fun ρ =>
                                                                                             DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Form) (fun ρ => Oracle.World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Form)
                                                                                             (fixed Form) Transfer.Prog.empty q54) f) q4 (fun i => ⟨⟨PUnit.unit, y i⟩, y_1 i⟩) (Transfer.Prog.models_push ((_ : PUnit.{1}) × Form) (fun ρ =>
                                                                                             Oracle.World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty q54) f (fun i => ⟨PUnit.unit, y i⟩) y_1
                                                                                             (Transfer.Prog.models_push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty q54 (fun i =>
                                                                                             PUnit.unit) y Transfer.Prog.models_empty h) h_1) (Transfer.tr_std Type ℝ))) = precision - ieval x f) (fun i f => DFunLike.coe (q56 i) f = q7
                                                                                             (q52.run (q55.run i)) - q13 (q52.run (q55.run i)) f) q64 q98 :); (Transfer.tr_and _ _ _ _ q61 q99 :) :); have q101 := (Transfer.tr_ex _ _ (fun σ =>
                                                                                             Transfer.Prog.readProp ((_ : (_ : (_ : PUnit.{1}) × Form) × ℝ) × Oracle.World) (fun ρ => Supports ρ.1.1.2 fun u => Nat.cast #u ≤ ρ.1.2 ∧ ρ.2 ⊆ u)
                                                                                             (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Form) × ℝ) (fun ρ => Oracle.World) Worlds (Transfer.Prog.push ((_ : PUnit.{1}) × Form) (fun ρ => ℝ) q4
                                                                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty σ) width) w) ∧ ∀ (f : Obj.El Read), Transfer.Prog.read
                                                                                             ((_ : (_ : PUnit.{1}) × Form) × (Oracle.World → ℝ)) (fun ρ => ℝ) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Form)
                                                                                             (fun ρ => Oracle.World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty σ) f) q4 (Transfer.doneClose
                                                                                             (Transfer.charge (Transfer.charge Stage.first Read f) (fixed Form) σ) (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × Form) × (Oracle.World → ℝ))
                                                                                             (fun ρ => ℝ) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Form) (fun ρ => Oracle.World → ℝ) Read
                                                                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty σ) f) q4) fun j => Transfer.dischargeFixed
                                                                                             (Transfer.charge Stage.first Read f) (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × Form) × (Oracle.World → ℝ)) (fun ρ => ℝ) (fun ρ =>
                                                                                             DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Form) (fun ρ => Oracle.World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Form)
                                                                                             (fixed Form) Transfer.Prog.empty σ) f) q4) (fixed Form) σ Form (Transfer.tr_std Type Form) fun y h => Transfer.dischargeFixed Stage.first
                                                                                             (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × Form) × (Oracle.World → ℝ)) (fun ρ => ℝ) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                                             ((_ : PUnit.{1}) × Form) (fun ρ => Oracle.World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Form)
                                                                                             (fixed Form) Transfer.Prog.empty σ) f) q4) Read f (Oracle.World → ℝ) (Transfer.Prog.rep_readType ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                                                             ρ.1.2 → ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q9 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                                             Type) q9 Transfer.Prog.empty Worlds) q4) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (Transfer.Prog.models_push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                                                             Type) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q9 Transfer.Prog.empty Worlds) q4 (fun i => ⟨PUnit.unit, Oracle.World⟩) (fun i => ℝ)
                                                                                             (Transfer.Prog.models_push PUnit.{1} (fun ρ => Type) q9 Transfer.Prog.empty Worlds (fun i => PUnit.unit) (fun i =>
                                                                                             Oracle.World) Transfer.Prog.models_empty (Transfer.tr_std Type Oracle.World)) (Transfer.tr_std Type ℝ))) fun y_1 h_1 => Transfer.doneBase j
                                                                                             (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × Form) × (Oracle.World → ℝ)) (fun ρ => ℝ) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                                             ((_ : PUnit.{1}) × Form) (fun ρ => Oracle.World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty σ) f) q4)
                                                                                             (Transfer.Prog.fits ((_ : (_ : PUnit.{1}) × Form) × (Oracle.World → ℝ)) (fun ρ => ℝ) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                                             ((_ : PUnit.{1}) × Form) (fun ρ => Oracle.World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty σ) f) q4
                                                                                             (fun i => ⟨⟨PUnit.unit, y i⟩, y_1 i⟩) (Transfer.Prog.models_push ((_ : PUnit.{1}) × Form) (fun ρ => Oracle.World → ℝ) Read
                                                                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty σ) f (fun i => ⟨PUnit.unit, y i⟩) y_1
                                                                                             (Transfer.Prog.models_push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty σ (fun i => PUnit.unit) y Transfer.Prog.models_empty h) h_1)
                                                                                             (Transfer.tr_std Type ℝ))) = precision - ieval x f) (fun i σ => (Supports σ fun u => Nat.cast #u ≤ q2 (q52.run i) ∧ q5
                                                                                             (q52.run i) ⊆ u) ∧ ∀ (f : Oracle.World → ℝ), DFunLike.coe σ f = q7 (q52.run i) - q13 (q52.run i) f) (@Transfer.tr_std q52.stage Type Form) q100 :);
                                                                                             have q103 := (Transfer.finish _ _ q101 (fun (q102 : Sample) => q0 _ _ _ _ (q53 q102)) :); (Transfer.doneBase q52.stage _ q103 :) :);
                                                                                             (Transfer.dischargeProof _ _ _ g _ q51 q104 :) :); (Transfer.dischargeFixed _ _ Vector _ _ q12 q105 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                             (@Transfer.tr_std q1 Type ℝ) q106 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Oracle.World) q108 :) :);
                                                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q110 :)
                                                                                           exact Transfer.doneClose _ _ q112); clear w hw T k x hx g; intro capture w capture x g); exact g
    refine ⟨σ,?_,fun _ => h,?_⟩
    · (suffices q0 : ∀ (σ : Form) (capture : ℝ) (w : Oracle.World), (Supports σ fun u => Nat.cast #u ≤ capture ∧ w ⊆ u) → Supports σ fun x => True from (by
          set_option backward.isDefEq.respectTransparency false in
          have q25 := fun (q1 : Stage) => have q23 := (fun (q2 : Sample → Form) (q3 : Rep q1 σ q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Form) (fixed Form) _ σ _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q21 := (fun
            (q4 : Sample → ℝ) (q5 : Rep q1 width q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ width _ q4 q8 q5 :); have q19 := (fun (q6 : Sample → Oracle.World) (q7 : Rep q1 w q6) =>
            have q10 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Worlds _ w _ q6 q9 q7 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => Supports ρ.1.1.2 fun u => Nat.cast #u ≤ ρ.1.2 ∧ ρ.2 ⊆ u) _ _ q10 :); have q18 := (fun
            (q12 : Reidx q1) (q13 : ∀ (i : Sample), Supports (q2 (q12.run i)) fun u => Nat.cast #u ≤ q4 (q12.run i) ∧ q6 (q12.run i) ⊆ u) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Form) (fixed Form) _ σ _ (fun i => q2
            (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => Supports ρ.2 fun x => True) _ _ q15 :); have q17 := (Transfer.finish _ _ q16 (fun (q14 : Sample) =>
            q0 _ _ _ (q13 q14)) :); (Transfer.doneBase q12.stage _ q17 :) :); (Transfer.dischargeProof _ _ _ h _ q11 q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Oracle.World) q19 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Form) q23 :)
          exact Transfer.doneClose _ _ q25); clear w hw T k g σ h e; intro σ capture w h); exact h.mono (by simp)
    · intro f hf
      rw [e,t.at_pin p f hf]
      (suffices q0 : ∀ (x22 : Finset Reader), ∀ (x23 : (Oracle.World → ℝ) → ℝ), ∀ (x24 : (Oracle.World → ℝ) → ℝ), (∀ f ∈ x22, x24 f = x23 f) → ∀ (x26 : Oracle.World → ℝ), x26 ∈ x22 → ∀ (capture : ℝ), capture - x23 x26 = capture - x24 x26 from
         (by
          set_option backward.isDefEq.respectTransparency false in
          let q5 := fixed ℝ
          have q35 := fun (q15 : Stage) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q15) (@Transfer.tr_std q15 Type Oracle.World) :);
            have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q18 (@Transfer.tr_std q15 Type ℝ) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :);
            have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => Oracle.World → ℝ) (@Transfer.Prog.models_empty q15) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type)
            (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q21 (@Transfer.tr_std q15 Type ℝ) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type)
            (GermKit.U.standard Type) _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty q15) q23 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i =>
            Prop) q28 (@Transfer.tr_std q15 Type Prop) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q33 := (fun (q16 : Sample → Finset Reader) (q17 : Rep q15 s q16) =>
            have q26 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) (fixed (Finset Reader)) _ s _ q16 (@Transfer.Prog.models_empty q15) q17 :); have q32 := (fun (q24 : Sample → (Oracle.World → ℝ) → ℝ) (q25 : Rep q15 v q24) =>
            have q27 := (Transfer.Prog.models_push _ (fun ρ => (Oracle.World → ℝ) → ℝ) Vector _ v _ q24 q26 q25 :); have q31 := (Transfer.Prog.fits _ (fun ρ => ((Oracle.World → ℝ) → ℝ) → Prop) (fun ρ x =>
            ∀ f ∈ ρ.1.2, x f = ρ.2 f) _ Event _ q27 q30 :); (Transfer.doneBase q15 _ q31 :) :); (Transfer.dischargeFixed _ _ Vector _ _ q23 q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type (Finset Reader)) q33 :)
          have q58 := @instSubHy._proof_1 ℝ Real.instSub precision (ieval v f)
          have q69 := @instSubHy._proof_1 ℝ Real.instSub precision (ieval x f)
          have q88 := fun (q1 : Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Oracle.World) :);
            have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q4 (@Transfer.tr_std q1 Type ℝ) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :);
            have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => Oracle.World → ℝ) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type)
            (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q8 (@Transfer.tr_std q1 Type ℝ) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type)
            (GermKit.U.standard Type) _ Vector _ (fun i => (Oracle.World → ℝ) → ℝ) (@Transfer.Prog.models_empty q1) q10 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i =>
            Prop) q37 (@Transfer.tr_std q1 Type Prop) :); have q86 := (fun (q2 : Sample → Finset Reader) (q3 : Rep q1 s q2) => have q85 := (fun (q11 : Sample → (Oracle.World → ℝ) → ℝ) (q12 : Rep q1 v q11) =>
            have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ (@Transfer.Prog.models_push q1 _ _ _ _ v _ q11 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3) q12) :);
            have q39 := (@Transfer.Prog.models_push q1 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Vector (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Vector) (fixed Prop)) (pin s v) (fun i => ⟨⟨PUnit.unit, (Oracle.World → ℝ) → ℝ⟩, Prop⟩) (fun i x =>
            ∀ f ∈ q2 i, x f = q11 i f) q38 q36 :); have q84 := (fun (q13 : Sample → (Oracle.World → ℝ) → ℝ) (q14 : Rep q1 x q13) => have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Vector _ x _ q13 q39 q14 :);
            have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Vector (fixed Prop) (pin s v) x) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval (pin s v) x) _ (fun i =>
            ∀ f ∈ q2 i, q13 i f = q11 i f) (@Transfer.Prog.models_empty q1) q41 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q42 :); have q83 := (fun (q44 : Reidx q1) (q45 : ∀ (i : Sample), ∀ f ∈ q2 (q44.run i), q13
            (q44.run i) f = q11 (q44.run i) f) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q44.stage)
            (@Transfer.tr_std q44.stage Type Oracle.World) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q46 (@Transfer.tr_std q44.stage Type ℝ) :);
            have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q47 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) (fixed (Finset Reader)) _ s _ (fun i => q2 (q44.run i))
            (@Transfer.Prog.models_empty q44.stage) (Rep.reidx q3 q44) :); have q82 := (fun (q49 : Sample → Oracle.World → ℝ) (q50 : Rep q44.stage f q49) => have q52 := (Transfer.Prog.models_push _ (fun ρ =>
            Oracle.World → ℝ) Read _ f _ q49 q51 q50 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q52 :); have q81 := (fun (q54 : Reidx q44.stage) (q55 : ∀ (i : Sample), q49 (q54.run i) ∈ q2 (q44.run
            (q54.run i))) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q54.stage) (@Transfer.tr_std q54.stage Type Oracle.World) :);
            have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q60 (@Transfer.tr_std q54.stage Type ℝ) :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q61 :);
            have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => Oracle.World → ℝ) (@Transfer.Prog.models_empty q54.stage) q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type)
            (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q63 (@Transfer.tr_std q54.stage Type ℝ) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Read q5) _ v _ (fun i => q11 (q44.run (q54.run i))) q64 (Rep.reidx
            (Rep.reidx q12 q44) q54) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Read _ f _ (fun i => q49 (q54.run i)) q65 (Rep.reidx q50 q54) :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _
            (@ieval._proof_1 Read q5 v f) _ q66 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Read q5) _ x _ (fun i => q13 (q44.run (q54.run i))) q64 (Rep.reidx (Rep.reidx q14 q44) q54) :);
            have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Read _ f _ (fun i => q49 (q54.run i)) q70 (Rep.reidx q50 q54) :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Read q5 x f) _ q71 :); have q79 := (fun
            (q56 : Sample → ℝ) (q57 : Rep q54.stage precision q56) => have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ precision _ q56 (@Transfer.Prog.models_empty q54.stage) q57 :); have q68 := (Transfer.Prog.models_push _
            (fun ρ => ℝ) q5 _ (ieval v f) _ (fun i => q11 (q44.run (q54.run i)) (q49 (q54.run i))) q59 q67 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (ieval x f) _ (fun i => q13 (q44.run (q54.run i)) (q49
            (q54.run i))) q59 q72 :); have q74 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q58 _ q68) (Transfer.Prog.rep_read _ _ _ _ _ q69 _ q73) :); have q77 := (fun (q75 : Sample) => q0 _ _ _ (q45 (q54.run q75)) _
            (q55 q75) (q56 q75) :); (Transfer.doneBase q54.stage _ (Transfer.finish _ _ q74 q77) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q54.stage Type ℝ) q79 :) :); (Transfer.dischargeProof _ _ _ hf _ q53 q81 :) :);
            (Transfer.dischargeFixed _ _ Read _ _ q48 q82 :) :); (Transfer.dischargeProof _ _ _ hx _ q43 q83 :) :); (Transfer.dischargeFixed _ _ Vector _ _ q10 q84 :) :); (Transfer.dischargeFixed _ _ Vector _ _ q10 q85 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Finset Reader)) q86 :)
          exact Transfer.doneClose _ _ q88); clear s hs v p x hx g e f hf; intro s v x hx f hf capture)
      rw [hx f hf]
