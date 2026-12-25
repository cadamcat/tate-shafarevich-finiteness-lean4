-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Particle.Params
public import OAI.NumberTheory.EllipticRank.Particle.Tree
public import OAI.NumberTheory.EllipticRank.Particle.Scroll

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical

namespace Run
open ShelfModel Oracle

abbrev Book := Hy (Ledger Reader)

def incl (A B : Book) := Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Ledger Reader) × Ledger Reader) (fun ρ => (delta% (delta% ρ.1).2) ⊆ (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Ledger Reader) (fun ρ => Ledger Reader) (fixed
  (Ledger Reader)) (Transfer.Prog.push PUnit.{1} (fun ρ => Ledger Reader) (fixed (Ledger Reader)) Transfer.Prog.empty A) B)

def origin : Book :=
  Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℕ) (fun ρ => Ledger Reader) (fun ρ => Tickets.base (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℝ) × ℝ)
    (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty precision) width) size) (fixed (Ledger Reader)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q18 := fun (q1 : Stage) => have q16 := (fun (q2 : Sample → ℝ) (q3 : Rep q1 precision q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ precision _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q14 := (fun
         (q4 : Sample → ℝ) (q5 : Rep q1 width q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ width _ q4 q8 q5 :); have q12 := (fun (q6 : Sample → ℕ) (q7 : Rep q1 size q6) => have q10 := (Transfer.Prog.models_push _
         (fun ρ => ℕ) (fixed ℕ) _ size _ q6 q9 q7 :); have q11 := (Transfer.Prog.fits _ (fun ρ => Ledger Reader) (fun ρ => Tickets.base ρ.1.1.2 ρ.1.2 ρ.2) _ (fixed (Ledger Reader)) _ q10 (@Transfer.tr_std q1 Type (Ledger Reader)) :);
         (Transfer.doneBase q1 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q14 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q16 :)
       exact Transfer.doneClose _ _ q18))

def desk : Hy (Desk Reader) :=
  Transfer.Prog.read ((_ : PUnit.{1}) × ℝ) (fun ρ => Desk Reader) (fun ρ => Tickets.desk (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty precision) (fixed (Desk Reader)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q8 := fun (q1 : Stage) => have q6 := (fun (q2 : Sample → ℝ) (q3 : Rep q1 precision q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ precision _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q5 := (Transfer.Prog.fits _ (fun ρ => Desk Reader) (fun ρ => Tickets.desk ρ.2) _ (fixed (Desk Reader)) _ q4 (@Transfer.tr_std q1 Type (Desk Reader)) :); (Transfer.doneBase q1 _ q5 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q6 :)
       exact Transfer.doneClose _ _ q8))

def viable (A : Book) (n : ℕˢ) : Prop :=
  Transfer.Prog.readProp ((_ : (_ : (_ : PUnit.{1}) × Desk Reader) × Ledger Reader) × ℕ) (fun ρ => Desk.Viable (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × Desk Reader) × Ledger Reader) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Desk Reader) (fun ρ => Ledger Reader) (fixed (Ledger Reader)) (Transfer.Prog.push PUnit.{1} (fun ρ => Desk Reader)
    (fixed (Desk Reader)) Transfer.Prog.empty desk) A) n)

def cost (n : ℕˢ) : ℕˢ :=
  Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Clock) × ℕ) (fun ρ => ℕ) (fun ρ => Clock.span (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Clock) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
    Clock) (fixed Clock) Transfer.Prog.empty dial) n) (fixed ℕ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q13 := fun (q1 : Stage) => have q11 := (fun (q2 : Sample → Clock) (q3 : Rep q1 dial q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Clock) (fixed Clock) _ dial _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q9 := (fun (q4 : Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Clock.span ρ.1.2 ρ.2) _
         (fixed ℕ) _ q7 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Clock) q11 :)
       exact Transfer.doneClose _ _ q13))

def response (A : Book) (k : ℕˢ) (q : Hy Request) : Prop :=
  Transfer.Prog.readProp ((_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × Desk Reader) × Clock) × Ledger Reader) × Ledger Reader) × ℕ) × Request) (fun ρ => Desk.Response (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
    ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × Desk Reader) × Clock) × Ledger Reader) × Ledger Reader) × ℕ) (fun ρ => Request) (fixed Request) (Transfer.Prog.push
    ((_ : (_ : (_ : (_ : PUnit.{1}) × Desk Reader) × Clock) × Ledger Reader) × Ledger Reader) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Desk Reader) × Clock) × Ledger Reader) (fun ρ => Ledger Reader) (fixed
    (Ledger Reader)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Desk Reader) × Clock) (fun ρ => Ledger Reader) (fixed (Ledger Reader)) (Transfer.Prog.push ((_ : PUnit.{1}) × Desk Reader) (fun ρ => Clock) (fixed Clock)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Desk Reader) (fixed (Desk Reader)) Transfer.Prog.empty desk) dial) origin) A) k) q)

structure Trail (reserve : ℕˢ) where
  stage : Plane.Stage → Book
  mono {i j} (h : i ≤ j) : incl (stage i) (stage j)
  low j : incl origin (stage j)
  live j : viable (stage j) 3
  hit (q : Hy Request) (small : (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Request) × ℕ) (fun ρ => Query.Below (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Request) (fun ρ => ℕ) (fixed ℕ)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Request) (fixed Request) Transfer.Prog.empty q) size))) :
    ∃ j, response (stage j) reserve q

private def messages (l : Hy (List Scroll)) : Hy (List Request) :=
  Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × List Scroll) (fun ρ => List Request) (fun ρ => List.map (bundle (delta% (delta% ρ.1).2)) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => List Scroll) (fixed (List Scroll))
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty size) l) (fixed (List Request)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q13 := fun (q1 : Stage) => have q11 := (fun (q2 : Sample → ℕ) (q3 : Rep q1 size q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ size _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun
         (q4 : Sample → List Scroll) (q5 : Rep q1 l q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => List Scroll) (fixed (List Scroll)) _ l _ q4 q6 q5 :); have q8 := (Transfer.Prog.fits _ (fun ρ => List Request) (fun ρ => List.map
         (bundle ρ.1.2) ρ.2) _ (fixed (List Request)) _ q7 (@Transfer.tr_std q1 Type (List Request)) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (List Scroll)) q9 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
       exact Transfer.doneClose _ _ q13))

theorem trail (r : ℕˢ) (A : Book) (b : incl origin A) (v : viable A (cost (r+capacity))) :
    ∃ t : Trail r, incl A (t.stage Plane.Stage.first) := by
  have ok := window.1
  obtain ⟨f,lo,m,h⟩ :
      ∃ f : fixed (List Request) ⟶ᵢ fixed (Ledger Reader),
        (∀ l, incl A (f l)) ∧
        (∀ a b : Hy (List Request), (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × List Request) × List Request) (fun ρ => (delta% (delta% ρ.1).2) <+: (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × List Request) (fun ρ =>
           List Request) (fixed (List Request)) (Transfer.Prog.push PUnit.{1} (fun ρ => List Request) (fixed (List Request)) Transfer.Prog.empty a) b)) → incl (f a) (f b)) ∧
        ∀ l : Hy (List Request), (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × List Request) × ℕ) (fun ρ => List.length (delta% (delta% ρ.1).2) ≤ (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × List Request) (fun ρ => ℕ) (fixed ℕ)
          (Transfer.Prog.push PUnit.{1} (fun ρ => List Request) (fixed (List Request)) Transfer.Prog.empty l) capacity)) →
          viable (f l) 3 ∧
          ∀ q : Hy Request, (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × List Request) × Request) (fun ρ => (delta% ρ.2) ∈ (delta% (delta% ρ.1).2)) (Transfer.Prog.push ((_ : PUnit.{1}) × List Request) (fun ρ => Request) (fixed Request)
            (Transfer.Prog.push PUnit.{1} (fun ρ => List Request) (fixed (List Request)) Transfer.Prog.empty l) q)) → 
                                       (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Request) × Clock) (fun ρ => Query.Below (delta% (delta% ρ.1).2) (delta% ρ.2).N) (Transfer.Prog.push ((_ : PUnit.{1}) × Request) (fun ρ => Clock)
                                         (fixed Clock) (Transfer.Prog.push PUnit.{1} (fun ρ => Request) (fixed Request) Transfer.Prog.empty q) dial)) →
            response (f l) r q := by
    (suffices q0 : ∀ (capture A : Ledger Reader), capture ⊆ A → ∀ (capture_1 : Desk Reader) (capture_2 : Clock) (r capture_3 : ℕ), Desk.Viable capture_1 A (Clock.span capture_2
       (r + capture_3)) → Clock.OK capture_2 → ∃ (f : List Request → Ledger Reader), (∀ (l : List Request), A ⊆ f l) ∧ (∀ (a b : List Request), a <+: b → f a ⊆ f b) ∧ ∀ (l : List Request), List.length l ≤ capture_3 → Desk.Viable capture_1
       (f l) (Nat.cast (nat_lit 3)) ∧ ∀ q ∈ l, Query.Below q capture_2.N → Desk.Response capture_1 capture_2 capture (f l) r q from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed (Ledger Reader)
        have q33 := fun (q21 : Stage) => have q31 := (fun (q22 : Sample → Clock) (q23 : Rep q21 dial q22) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Clock) (fixed Clock) _ dial _ q22 (@Transfer.Prog.models_empty q21) q23 :);
          have q29 := (fun (q24 : Sample → ℕ) (q25 : Rep q21 (r + capacity) q24) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (r + capacity) _ q24 q26 q25 :); have q28 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ =>
          Clock.span ρ.1.2 ρ.2) _ (fixed ℕ) _ q27 (@Transfer.tr_std q21 Type ℕ) :); (Transfer.doneBase q21 _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 Type ℕ) q29 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 Type Clock) q31 :)
        let q48 := fixed (List Request)
        let q53 := Arr q48 q4
        have q115 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
        have q172 := fun (q1 : Stage) => have q170 := (fun (q2 : Sample → Ledger Reader) (q3 : Rep q1 origin q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) q4 _ origin _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q168 := (fun (q5 : Sample → Ledger Reader) (q6 : Rep q1 A q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) q4 _ A _ q5 q7 q6 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ⊆ ρ.2) _ _ q8 :);
          have q167 : (∀ (q10 : Reidx q1), (∀ (i : Sample), q2 (q10.run i) ⊆ q5 (q10.run i)) → Transfer.Need q10.stage (Transfer.charge (Transfer.charge (Transfer.charge (Transfer.charge Stage.first (std ℕ) capacity) (std ℕ) r)
            (std Clock) dial) (std (Desk Reader)) desk) (∃ x, (∀ (l : Obj.El q48), incl A (ieval x l)) ∧ (∀ (a b : Hy (List Request)), Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × List Request) × List Request) (fun ρ =>
            ρ.fst.snd <+: ρ.snd) (Transfer.Prog.push ((_ : PUnit.{1}) × List Request) (fun ρ => List Request) q48 (Transfer.Prog.push PUnit.{1} (fun ρ => List Request) q48 Transfer.Prog.empty a) b) → incl (ieval x a)
            (ieval x b)) ∧ ∀ (l : Hy (List Request)), Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × List Request) × ℕ) (fun ρ => List.length ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : PUnit.{1}) × List Request) (fun ρ => ℕ) (fixed ℕ)
            (Transfer.Prog.push PUnit.{1} (fun ρ => List Request) q48 Transfer.Prog.empty l) capacity) → viable (ieval x l) 3 ∧ ∀ (q : Hy Request), Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × List Request) × Request) (fun ρ =>
            ρ.snd ∈ ρ.fst.snd) (Transfer.Prog.push ((_ : PUnit.{1}) × List Request) (fun ρ => Request) (fixed Request) (Transfer.Prog.push PUnit.{1} (fun ρ => List Request) q48 Transfer.Prog.empty l) q) → Transfer.Prog.readProp
            ((_ : (_ : PUnit.{1}) × Request) × Clock) (fun ρ => Query.Below ρ.fst.snd ρ.snd.N) (Transfer.Prog.push ((_ : PUnit.{1}) × Request) (fun ρ => Clock) (fixed Clock) (Transfer.Prog.push PUnit.{1} (fun ρ => Request)
            (fixed Request) Transfer.Prog.empty q) dial) → response (ieval x l) r q)) := (fun (q10 : Reidx q1) (q11 : ∀ (i : Sample), q2 (q10.run i) ⊆ q5 (q10.run i)) => let q12 := (q10.stage :); have q165 := (fun
          (q13 : Sample → Desk Reader) (q14 : Rep q12 desk q13) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Desk Reader) (fixed (Desk Reader)) _ desk _ q13 (@Transfer.Prog.models_empty q12) q14 :);
          have q41 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) q4 _ A _ (fun i => q5 (q10.run i)) q40 (Rep.reidx q6 q10) :); have q163 := (fun (q15 : Sample → Clock) (q16 : Rep q12 dial q15) =>
          have q34 := (Transfer.Prog.models_push _ (fun ρ => Clock) (fixed Clock) _ dial _ q15 (@Transfer.Prog.models_empty q12) q16 :); have q161 := (fun (q17 : Sample → ℕ) (q18 : Rep q12 r q17) => have q35 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ r _ q17 (@Transfer.Prog.models_empty q12) q18 :); have q159 := (fun (q19 : Sample → ℕ) (q20 : Rep q12 capacity q19) => have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ capacity _ q19 q35 q20 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat r capacity) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (r + capacity) _
          (fun i => q17 i + q19 i) q34 q37 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q38 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (cost (r + capacity)) _ (fun i =>
          Clock.span (q15 i) (q17 i + q19 i)) q41 q39 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => Desk.Viable ρ.1.1.2 ρ.1.2 ρ.2) _ _ q42 :); have q158 := (fun (q44 : Reidx q12) (q45 : ∀ (i : Sample), Desk.Viable (q13 (q44.run i))
          (q5 (q10.run (q44.run i))) (Clock.span (q15 (q44.run i)) (q17 (q44.run i) + q19 (q44.run i)))) => have q156 := (fun (q46 : Reidx q44.stage) (q47 : ∀ (i : Sample), Clock.OK (q15 (q44.run (q46.run i)))) =>
          have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q48 _ (fun i => List Request) (@Transfer.Prog.models_empty q46.stage) (@Transfer.tr_std q46.stage Type (List Request)) :);
          have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => Ledger Reader) q49 (@Transfer.tr_std q46.stage Type (Ledger Reader)) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q50 :); have q150 := (fun (q52 : Obj.El q53) (q54 : Reidx q46.stage) (q55 : Sample → List Request → Ledger Reader) (q56 : Rep q54.stage q52 q55) => have q61 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q6 q10) q44) q46) q54 :); have q70 := (fun (q57 : Obj.El q48) (q58 : Reidx q54.stage) (q59 : Sample → List Request) (q60 : Rep q58.stage q57 q59) => have q62 := (Transfer.Prog.models_push _ (fun ρ =>
          Ledger Reader) q4 _ A _ (fun i => q5 (q10.run (q44.run (q46.run (q54.run (q58.run i)))))) (@Transfer.Prog.models_empty q58.stage) (Rep.reidx q61 q58) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q48 _ (fun i => List Request) (@Transfer.Prog.models_empty q58.stage) (@Transfer.tr_std q58.stage Type (List Request)) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q4 _ (fun i => Ledger Reader) q63 (@Transfer.tr_std q58.stage Type (Ledger Reader)) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q53 _ q52 _ (fun i => q55 (q58.run i)) q64
          (Rep.reidx q56 q58) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q48 _ q57 _ q59 q65 q60 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q48 q4 q52 q57) _ q66 :);
          have q68 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) q4 _ (ieval q52 q57) _ (fun i => q55 (q58.run i) (q59 i)) q62 q67 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ⊆ ρ.2) _ _ q68 :) :);
          have q71 := (@Transfer.tr_all q54.stage q48 (fun i => List Request) (fun l => incl A (ieval q52 l)) (fun i l => q5 (q10.run (q44.run (q46.run (q54.run i)))) ⊆ q55 i l) (@Transfer.tr_std q54.stage Type (List Request)) q70 :);
          have q97 := (fun (q72 : Hy (List Request)) (q73 : Reidx q54.stage) (q74 : Sample → List Request) (q75 : Rep q73.stage q72 q74) => have q95 := (fun (q76 : Hy (List Request)) (q77 : Reidx q73.stage) (q78 : Sample → List Request)
          (q79 : Rep q77.stage q76 q78) => have q80 := (Transfer.Prog.models_push _ (fun ρ => List Request) q48 _ q72 _ (fun i => q74 (q77.run i)) (@Transfer.Prog.models_empty q77.stage) (Rep.reidx q75 q77) :);
          have q81 := (Transfer.Prog.models_push _ (fun ρ => List Request) q48 _ q76 _ q78 q80 q79 :); have q82 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 <+: ρ.2) _ _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q48 _ (fun i => List Request) (@Transfer.Prog.models_empty q77.stage) (@Transfer.tr_std q77.stage Type (List Request)) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q4 _ (fun i => Ledger Reader) q83 (@Transfer.tr_std q77.stage Type (Ledger Reader)) :); have q85 := (Rep.reidx (@Rep.reidx _ q53 _ q52 q55 q56 q73) q77 :); have q86 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.2 → ρ.2) q53 _ q52 _ (fun i => q55 (q73.run (q77.run i))) q84 q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q48 _ q72 _ (fun i => q74 (q77.run i)) q86 (Rep.reidx q75 q77) :);
          have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q48 q4 q52 q72) _ q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) q4 _ (ieval q52 q72) _ (fun i => q55 (q73.run (q77.run i)) (q74
          (q77.run i))) (@Transfer.Prog.models_empty q77.stage) q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q48 _ q76 _ q78 q86 q79 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 q48 q4 q52 q76) _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) q4 _ (ieval q52 q76) _ (fun i => q55 (q73.run (q77.run i)) (q78 i)) q89 q91 :); have q93 := (Transfer.Prog.tr_readProp _
          (fun ρ => ρ.1.2 ⊆ ρ.2) _ _ q92 :); (Transfer.tr_arrow _ (incl (ieval q52 q72) (ieval q52 q76)) _ _ q82 q93 :) :); (Transfer.tr_all _ _ (fun b => Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × List Request) × List Request)
          (fun ρ => ρ.1.2 <+: ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × List Request) (fun ρ => List Request) q48 (Transfer.Prog.push PUnit.{1} (fun ρ => List Request) q48 Transfer.Prog.empty q72) b) → incl (ieval q52 q72) (ieval q52 b))
          (fun i b => q74 i <+: b → q55 (q73.run i) (q74 i) ⊆ q55 (q73.run i) b) (@Transfer.tr_std q73.stage Type (List Request)) q95 :) :); have q98 := (Transfer.tr_all _ _ (fun a => ∀ (b : Hy (List Request)), Transfer.Prog.readProp
          ((_ : (_ : PUnit.{1}) × List Request) × List Request) (fun ρ => ρ.1.2 <+: ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × List Request) (fun ρ => List Request) q48 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          List Request) q48 Transfer.Prog.empty a) b) → incl (ieval q52 a) (ieval q52 b)) (fun i a => ∀ (b : List Request), a <+: b → q55 i a ⊆ q55 i b) (@Transfer.tr_std q54.stage Type (List Request)) q97 :); have q104 := (Rep.reidx
          (Rep.reidx (Rep.reidx q20 q44) q46) q54 :); have q107 := (Rep.reidx (Rep.reidx (Rep.reidx q14 q44) q46) q54 :); have q126 := (Rep.reidx (Rep.reidx (Rep.reidx q16 q44) q46) q54 :); have q129 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q10) q44) q46) q54 :); have q139 := (Rep.reidx (Rep.reidx (Rep.reidx q18 q44) q46) q54 :); have q147 := (fun (q99 : Hy (List Request)) (q100 : Reidx q54.stage) (q101 : Sample → List Request)
          (q102 : Rep q100.stage q99 q101) => have q103 := (Transfer.Prog.models_push _ (fun ρ => List Request) q48 _ q99 _ q101 (@Transfer.Prog.models_empty q100.stage) q102 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ capacity _ (fun i => q19 (q44.run (q46.run (q54.run (q100.run i))))) q103 (Rep.reidx q104 q100) :); have q106 := (Transfer.Prog.tr_readProp _ (fun ρ => List.length ρ.1.2 ≤ ρ.2) _ _ q105 :);
          have q108 := (Transfer.Prog.models_push _ (fun ρ => Desk Reader) (fixed (Desk Reader)) _ desk _ (fun i => q13 (q44.run (q46.run (q54.run (q100.run i))))) (@Transfer.Prog.models_empty q100.stage) (Rep.reidx q107 q100) :);
          have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q48 _ (fun i => List Request) (@Transfer.Prog.models_empty q100.stage) (@Transfer.tr_std q100.stage Type (List Request)) :);
          have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => Ledger Reader) q109 (@Transfer.tr_std q100.stage Type (Ledger Reader)) :); have q111 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) q53 _ q52 _ (fun i => q55 (q100.run i)) q110 (Rep.reidx q56 q100) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q48 _ q99 _ q101 q111 q102 :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 q48 q4 q52 q99) _ q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) q4 _ (ieval q52 q99) _ (fun i => q55 (q100.run i) (q101 i)) q108 q113 :); have q116 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ 3 _ (fun i => Nat.cast 3) q114 (@Transfer.tr_std q100.stage ℕ (Nat.cast 3)) :); have q117 := (Transfer.Prog.tr_readProp _ (fun ρ => Desk.Viable ρ.1.1.2 ρ.1.2 ρ.2) _ _ q116 :); have q144 := (fun
          (q118 : Hy Request) (q119 : Reidx q100.stage) (q120 : Sample → Request) (q121 : Rep q119.stage q118 q120) => have q122 := (Transfer.Prog.models_push _ (fun ρ => List Request) q48 _ q99 _ (fun i => q101 (q119.run i))
          (@Transfer.Prog.models_empty q119.stage) (Rep.reidx q102 q119) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Request) (fixed Request) _ q118 _ q120 q122 q121 :); have q124 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.2 ∈ ρ.1.2) _ _ q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Request) (fixed Request) _ q118 _ q120 (@Transfer.Prog.models_empty q119.stage) q121 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Clock)
          (fixed Clock) _ dial _ (fun i => q15 (q44.run (q46.run (q54.run (q100.run (q119.run i)))))) q125 (Rep.reidx (Rep.reidx q126 q100) q119) :); have q128 := (Transfer.Prog.tr_readProp _ (fun ρ => Query.Below ρ.1.2 ρ.2.N) _ _ q127 :);
          have q130 := (Transfer.Prog.models_push _ (fun ρ => Desk Reader) (fixed (Desk Reader)) _ desk _ (fun i => q13 (q44.run (q46.run (q54.run (q100.run (q119.run i)))))) (@Transfer.Prog.models_empty q119.stage) (@Rep.reidx _ _ _ _ _
          (Rep.reidx q107 q100) q119) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Clock) (fixed Clock) _ dial _ (fun i => q15 (q44.run (q46.run (q54.run (q100.run (q119.run i)))))) q130 (Rep.reidx (Rep.reidx q126 q100) q119) :);
          have q132 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) q4 _ origin _ (fun i => q2 (q10.run (q44.run (q46.run (q54.run (q100.run (q119.run i))))))) q131 (Rep.reidx (Rep.reidx q129 q100) q119) :);
          have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q48 _ (fun i => List Request) (@Transfer.Prog.models_empty q119.stage) (@Transfer.tr_std q119.stage Type (List Request)) :);
          have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => Ledger Reader) q133 (@Transfer.tr_std q119.stage Type (Ledger Reader)) :); have q135 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) q53 _ q52 _ (fun i => q55 (q100.run (q119.run i))) q134 (Rep.reidx (Rep.reidx q56 q100) q119) :); have q136 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q48 _ q99 _ (fun i => q101 (q119.run i)) q135
          (Rep.reidx q102 q119) :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q48 q4 q52 q99) _ q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) q4 _ (ieval q52 q99) _ (fun i => q55 (q100.run
          (q119.run i)) (q101 (q119.run i))) q132 q137 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ r _ (fun i => q17 (q44.run (q46.run (q54.run (q100.run (q119.run i)))))) q138 (Rep.reidx
          (Rep.reidx q139 q100) q119) :); have q141 := (Transfer.Prog.models_push _ (fun ρ => Request) (fixed Request) _ q118 _ q120 q140 q121 :); have q142 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          Desk.Response ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q141 :); have q143 := (Transfer.tr_arrow _ (response (ieval q52 q99) r q118) _ _ q128 q142 :); (Transfer.tr_arrow _ _ _ _ q124 q143 :) :);
          have q145 := (Transfer.tr_all _ _ (fun q => Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × List Request) × Request) (fun ρ => ρ.2 ∈ ρ.1.2) (Transfer.Prog.push ((_ : PUnit.{1}) × List Request) (fun ρ => Request) (fixed Request)
          (Transfer.Prog.push PUnit.{1} (fun ρ => List Request) q48 Transfer.Prog.empty q99) q) → Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Request) × Clock) (fun ρ => Query.Below ρ.1.2 ρ.2.N) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Request) (fun ρ => Clock) (fixed Clock) (Transfer.Prog.push PUnit.{1} (fun ρ => Request) (fixed Request) Transfer.Prog.empty q) dial) → response (ieval q52 q99) r q) (fun i q => q ∈ q101 i → Query.Below q (q15
          (q44.run (q46.run (q54.run (q100.run i))))).N → Desk.Response (q13 (q44.run (q46.run (q54.run (q100.run i))))) (q15 (q44.run (q46.run (q54.run (q100.run i))))) (q2 (q10.run (q44.run (q46.run (q54.run (q100.run i)))))) (q55
          (q100.run i) (q101 i)) (q17 (q44.run (q46.run (q54.run (q100.run i))))) q) (@Transfer.tr_std q100.stage Type Request) q144 :); have q146 := (Transfer.tr_and (viable (ieval q52 q99) 3) _ _ _ q117 q145 :);
          (Transfer.tr_arrow _ _ _ _ q106 q146 :) :); have q148 := (Transfer.tr_all _ _ (fun l => Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × List Request) × ℕ) (fun ρ => List.length ρ.1.2 ≤ ρ.2) (Transfer.Prog.push
          ((_ : PUnit.{1}) × List Request) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => List Request) q48 Transfer.Prog.empty l) capacity) → viable (ieval q52 l) 3 ∧ ∀ (q : Hy Request), Transfer.Prog.readProp
          ((_ : (_ : PUnit.{1}) × List Request) × Request) (fun ρ => ρ.2 ∈ ρ.1.2) (Transfer.Prog.push ((_ : PUnit.{1}) × List Request) (fun ρ => Request) (fixed Request) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          List Request) q48 Transfer.Prog.empty l) q) → Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Request) × Clock) (fun ρ => Query.Below ρ.1.2 ρ.2.N) (Transfer.Prog.push ((_ : PUnit.{1}) × Request) (fun ρ => Clock) (fixed Clock)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Request) (fixed Request) Transfer.Prog.empty q) dial) → response (ieval q52 l) r q) (fun i l => List.length l ≤ q19 (q44.run (q46.run (q54.run i))) → Desk.Viable (q13 (q44.run (q46.run
          (q54.run i)))) (q55 i l) (Nat.cast 3) ∧ ∀ q ∈ l, Query.Below q (q15 (q44.run (q46.run (q54.run i)))).N → Desk.Response (q13 (q44.run (q46.run (q54.run i)))) (q15 (q44.run (q46.run (q54.run i)))) (q2 (q10.run (q44.run (q46.run
          (q54.run i))))) (q55 i l) (q17 (q44.run (q46.run (q54.run i)))) q) (@Transfer.tr_std q54.stage Type (List Request)) q147 :); (Transfer.tr_and _ _ _ _ q71 (Transfer.tr_and _ _ _ _ q98 q148) :) :);
          have q151 := (@Transfer.tr_ex q46.stage q53 (fun i => List Request → Ledger Reader) (fun f => (∀ (l : Obj.El q48), incl A (ieval f l)) ∧ (∀ (a b : Hy (List Request)), Transfer.Prog.readProp
          ((_ : (_ : PUnit.{1}) × List Request) × List Request) (fun ρ => ρ.1.2 <+: ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × List Request) (fun ρ => List Request) q48 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          List Request) q48 Transfer.Prog.empty a) b) → incl (ieval f a) (ieval f b)) ∧ ∀ (l : Hy (List Request)), Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × List Request) × ℕ) (fun ρ => List.length ρ.1.2 ≤ ρ.2) (Transfer.Prog.push
          ((_ : PUnit.{1}) × List Request) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => List Request) q48 Transfer.Prog.empty l) capacity) → viable (ieval f l) 3 ∧ ∀ (q : Hy Request), Transfer.Prog.readProp
          ((_ : (_ : PUnit.{1}) × List Request) × Request) (fun ρ => ρ.2 ∈ ρ.1.2) (Transfer.Prog.push ((_ : PUnit.{1}) × List Request) (fun ρ => Request) (fixed Request) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          List Request) q48 Transfer.Prog.empty l) q) → Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Request) × Clock) (fun ρ => Query.Below ρ.1.2 ρ.2.N) (Transfer.Prog.push ((_ : PUnit.{1}) × Request) (fun ρ => Clock) (fixed Clock)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Request) (fixed Request) Transfer.Prog.empty q) dial) → response (ieval f l) r q) (fun i f => (∀ (l : List Request), q5 (q10.run (q44.run
          (q46.run i))) ⊆ f l) ∧ (∀ (a b : List Request), a <+: b → f a ⊆ f b) ∧ ∀ (l : List Request), List.length l ≤ q19 (q44.run (q46.run i)) → Desk.Viable (q13 (q44.run (q46.run i))) (f l) (Nat.cast 3) ∧ ∀ q ∈ l, Query.Below q (q15
          (q44.run (q46.run i))).N → Desk.Response (q13 (q44.run (q46.run i))) (q15 (q44.run (q46.run i))) (q2 (q10.run (q44.run (q46.run i)))) (f l) (q17 (q44.run (q46.run i))) q) q51 q150 :); have q154 := (fun (q152 : Sample) => q0 _ _
          (q11 (q44.run (q46.run q152))) _ _ _ _ (q45 (q46.run q152)) (q47 q152) :); (Transfer.doneBase q46.stage _ (Transfer.finish _ _ q151 q154) :) :); (Transfer.dischargeProof _ _ _ ok _ (@Transfer.Prog.tr_readProp _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q12 _ _ _ q15 q16 q44))) q156 :) :); (Transfer.dischargeProof _ _ _ v _ q43 q158 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q12 Type ℕ) q159 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type ℕ) q161 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type Clock) q163 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type (Desk Reader)) q165 :) :); (Transfer.dischargeProof _ _ _ b _ q9 q167 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Ledger Reader)) q168 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Ledger Reader)) q170 :)
        exact Transfer.doneClose _ _ q172); clear r A b v ok; intro capture A b capture capture r capture v ok)
    exact Desk.tree ok b _ _ v

  let l (j) := messages (queue j)
  have h' j := h (l j) (by
    have e := queue_short j
    unfold l
    (suffices q0 : ∀ (capture : List (List Letter)) (capture_1 : ℕ), List.length capture ≤ capture_1 → ∀ (capture_2 : ℕ), List.length (List.map (bundle capture_2) capture) ≤ capture_1 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q25 := fun (q13 : Stage) => have q23 := (fun (q14 : Sample → ℕ) (q15 : Rep q13 size q14) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ size _ q14 (@Transfer.Prog.models_empty q13) q15 :); have q21 := (fun
          (q16 : Sample → List Scroll) (q17 : Rep q13 (queue j) q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => List Scroll) (fixed (List Scroll)) _ (queue j) _ q16 q18 q17 :); have q20 := (Transfer.Prog.fits _ (fun ρ =>
          List Request) (fun ρ => List.map (bundle ρ.1.2) ρ.2) _ (fixed (List Request)) _ q19 (@Transfer.tr_std q13 Type (List Request)) :); (Transfer.doneBase q13 _ q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type
          (List Scroll)) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type ℕ) q23 :)
        have q39 := fun (q1 : Stage) => have q37 := (fun (q2 : Sample → List (List Letter)) (q3 : Rep q1 (queue j) q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => List (List Letter)) (fixed (List (List Letter))) _ (queue j) _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q35 := (fun (q4 : Sample → ℕ) (q5 : Rep q1 capacity q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ capacity _ q4 q6 q5 :);
          have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => List.length ρ.1.2 ≤ ρ.2) _ _ q7 :); have q34 := (fun (q9 : Reidx q1) (q10 : ∀ (i : Sample), List.length (q2 (q9.run i)) ≤ q4 (q9.run i)) => have q32 := (fun (q11 : Sample → ℕ)
          (q12 : Rep q9.stage size q11) => have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q25) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ q11
          (@Transfer.Prog.models_empty q9.stage) q12) (@Rep.reidx q1 _ _ _ q2 q3 q9)) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => List Request) (fixed (List Request)) _ (messages (queue j)) _ (fun i => List.map (bundle (q11 i))
          (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ capacity _ (fun i => q4 (q9.run i)) q27 (Rep.reidx q5 q9) :);
          have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => List.length ρ.1.2 ≤ ρ.2) _ _ q28 :); have q31 := (Transfer.finish _ _ q29 (fun (q30 : Sample) => q0 _ _ (q10 q30) (q11 q30)) :); (Transfer.doneBase q9.stage _ q31 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q32 :) :); (Transfer.dischargeProof _ _ _ e _ q8 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q35 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (List (List Letter))) q37 :)
        exact Transfer.doneClose _ _ q39); clear e; intro capture capture e capture)
    simpa)
  refine ⟨⟨fun j => f (l j),?_,?_,fun j => (h' j).1,?_⟩,lo _⟩
  · intro i j g
    apply m
    have e := queue_mono g
    unfold l
    (suffices q0 : ∀ (capture capture_1 : List (List Letter)), capture <+: capture_1 → ∀ (capture_2 : ℕ), List.map (bundle capture_2) capture <+: List.map (bundle capture_2) capture_1 from (by
        set_option backward.isDefEq.respectTransparency false in
        let q18 := fixed (List Request)
        have q26 := fun (q13 : Stage) => have q24 := (fun (q14 : Sample → ℕ) (q15 : Rep q13 size q14) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ size _ q14 (@Transfer.Prog.models_empty q13) q15 :); have q22 := (fun
          (q16 : Sample → List Scroll) (q17 : Rep q13 (queue i) q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => List Scroll) (fixed (List Scroll)) _ (queue i) _ q16 q19 q17 :); have q21 := (Transfer.Prog.fits _ (fun ρ =>
          List Request) (fun ρ => List.map (bundle ρ.1.2) ρ.2) _ q18 _ q20 (@Transfer.tr_std q13 Type (List Request)) :); (Transfer.doneBase q13 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type
          (List Scroll)) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type ℕ) q24 :)
        have q41 := fun (q29 : Stage) => have q39 := (fun (q30 : Sample → ℕ) (q31 : Rep q29 size q30) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ size _ q30 (@Transfer.Prog.models_empty q29) q31 :); have q37 := (fun
          (q32 : Sample → List Scroll) (q33 : Rep q29 (queue j) q32) => have q35 := (Transfer.Prog.models_push _ (fun ρ => List Scroll) (fixed (List Scroll)) _ (queue j) _ q32 q34 q33 :); have q36 := (Transfer.Prog.fits _ (fun ρ =>
          List Request) (fun ρ => List.map (bundle ρ.1.2) ρ.2) _ q18 _ q35 (@Transfer.tr_std q29 Type (List Request)) :); (Transfer.doneBase q29 _ q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 Type
          (List Scroll)) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 Type ℕ) q39 :)
        have q54 := fun (q1 : Stage) => have q52 := (fun (q2 : Sample → List (List Letter)) (q3 : Rep q1 (queue i) q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => List (List Letter)) (fixed (List (List Letter))) _ (queue i) _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q50 := (fun (q4 : Sample → List (List Letter)) (q5 : Rep q1 (queue j) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => List (List Letter)) (fixed (List (List Letter))) _
          (queue j) _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 <+: ρ.2) _ _ q7 :); have q49 := (fun (q9 : Reidx q1) (q10 : ∀ (i : Sample), q2 (q9.run i) <+: q4 (q9.run i)) => have q47 := (fun (q11 : Sample → ℕ)
          (q12 : Rep q9.stage size q11) => have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ q11
          (@Transfer.Prog.models_empty q9.stage) q12) (@Rep.reidx q1 _ _ _ q2 q3 q9)) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => List Request) q18 _ (messages (queue i)) _ (fun i => List.map (bundle (q11 i)) (q2 (q9.run i)))
          (@Transfer.Prog.models_empty q9.stage) q27 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ q11
          (@Transfer.Prog.models_empty q9.stage) q12) (@Rep.reidx q1 _ _ _ q4 q5 q9)) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => List Request) q18 _ (messages (queue j)) _ (fun i => List.map (bundle (q11 i)) (q4
          (q9.run i))) q28 q42 :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 <+: ρ.2) _ _ q43 :); have q46 := (Transfer.finish _ _ q44 (fun (q45 : Sample) => q0 _ _ (q10 q45) (q11 q45)) :);
          (Transfer.doneBase q9.stage _ q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q47 :) :); (Transfer.dischargeProof _ _ _ e _ q8 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 Type (List (List Letter))) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (List (List Letter))) q52 :)
        exact Transfer.doneClose _ _ q54); clear e; intro capture capture e capture)
    exact e.map _
  · intro j
    have e := lo (l j)
    (suffices q0 : ∀ (capture A : Ledger Reader), capture ⊆ A → ∀ (f : List Request → Ledger Reader) (capture_1 : ℕ) (capture_2 : List (List Letter)), A ⊆ f (List.map (bundle capture_1) capture_2) → capture ⊆ f (List.map
       (bundle capture_1) capture_2) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed (Ledger Reader)
        let q12 := fixed (List Request)
        let q18 := Arr q12 q4
        have q37 := fun (q25 : Stage) => have q35 := (fun (q26 : Sample → ℕ) (q27 : Rep q25 size q26) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ size _ q26 (@Transfer.Prog.models_empty q25) q27 :); have q33 := (fun
          (q28 : Sample → List Scroll) (q29 : Rep q25 (queue j) q28) => have q31 := (Transfer.Prog.models_push _ (fun ρ => List Scroll) (fixed (List Scroll)) _ (queue j) _ q28 q30 q29 :); have q32 := (Transfer.Prog.fits _ (fun ρ =>
          List Request) (fun ρ => List.map (bundle ρ.1.2) ρ.2) _ q12 _ q31 (@Transfer.tr_std q25 Type (List Request)) :); (Transfer.doneBase q25 _ q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type
          (List Scroll)) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type ℕ) q35 :)
        have q70 := fun (q1 : Stage) => have q68 := (fun (q2 : Sample → Ledger Reader) (q3 : Rep q1 origin q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) q4 _ origin _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q66 := (fun (q5 : Sample → Ledger Reader) (q6 : Rep q1 A q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) q4 _ A _ q5 q7 q6 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ⊆ ρ.2) _ _ q8 :);
          have q65 := (fun (q10 : Reidx q1) (q11 : ∀ (i : Sample), q2 (q10.run i) ⊆ q5 (q10.run i)) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => List Request)
          (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std q10.stage Type (List Request)) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => Ledger Reader) q13
          (@Transfer.tr_std q10.stage Type (Ledger Reader)) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q21 := (@Transfer.tr_std q10.stage Type (List (List Letter)) :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) q4 _ A _ (fun i => q5 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q6 q10) :); have q64 := (fun (q16 : Sample → List Request → Ledger Reader)
          (q17 : Rep q10.stage f q16) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q18 _ f _ q16 q14 q17 :); have q62 := (fun (q19 : Sample → ℕ) (q20 : Rep q10.stage size q19) =>
          have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ size _ q19 (@Transfer.Prog.models_empty q10.stage) q20 :); have q61 := (fun (q22 : Sample → List (List Letter)) (q23 : Rep q10.stage (queue j) q22) =>
          have q39 := (Transfer.Prog.models_push _ (fun ρ => List Scroll) (fixed (List Scroll)) _ (queue j) _ q22 q38 q23 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q37) _ q39 :);
          have q42 := (@Transfer.Prog.models_push q10.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q12 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q18
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q12) q4) f) (l j) (fun i =>
          ⟨⟨⟨PUnit.unit, List Request⟩, Ledger Reader⟩, q16 i⟩) (fun i => List.map (bundle (q19 i)) (q22 i)) q41 q40 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q12 q4 f (l j)) _ q42 :);
          have q44 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) q4 _ (ieval f (l j)) _ (fun i => q16 i (List.map (bundle (q19 i)) (q22 i))) q24 q43 :); have q45 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ⊆ ρ.2) _ _ q44 :);
          have q60 := (fun (q46 : Reidx q10.stage) (q47 : ∀ (i : Sample), q5 (q10.run (q46.run i)) ⊆ q16 (q46.run i) (List.map (bundle (q19 (q46.run i))) (q22 (q46.run i)))) => have q48 := (Transfer.Prog.models_push _ (fun ρ =>
          Ledger Reader) q4 _ origin _ (fun i => q2 (q10.run (q46.run i))) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx (Rep.reidx q3 q10) q46) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q12 _ (fun i => List Request) (@Transfer.Prog.models_empty q46.stage) (@Transfer.tr_std q46.stage Type (List Request)) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q4 _ (fun i => Ledger Reader) q49 (@Transfer.tr_std q46.stage Type (Ledger Reader)) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q18 _ f _ (fun i => q16 (q46.run i)) q50
          (Rep.reidx q17 q46) :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q37) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q46.stage) (@Rep.reidx _ _ _ _ q19 q20 q46)) (@Rep.reidx _ _ _ _ q22 q23 q46)) :); have q53 := (@Transfer.Prog.models_push q46.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2))
          (fun ρ => ρ.1.1.2) q12 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q12) q4) f) (l j) (fun i => ⟨⟨⟨PUnit.unit, List Request⟩, Ledger Reader⟩, q16 (q46.run i)⟩) (fun i => List.map (bundle (q19 (q46.run i)))
          (q22 (q46.run i))) q51 q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q12 q4 f (l j)) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) q4 _ (ieval f (l j)) _ (fun i => q16
          (q46.run i) (List.map (bundle (q19 (q46.run i))) (q22 (q46.run i)))) q48 q54 :); have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ⊆ ρ.2) _ _ q55 :); have q58 := (fun (q57 : Sample) => q0 _ _ (q11 (q46.run q57)) _ _ _
          (q47 q57) :); have q59 := (Transfer.finish (incl origin (ieval f (l j))) _ q56 q58 :); (Transfer.doneBase q46.stage _ q59 :) :); (Transfer.dischargeProof _ _ _ e _ q45 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ q21 q61 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type ℕ) q62 :) :); (Transfer.dischargeFixed _ _ q18 _ _ q15 q64 :) :); (Transfer.dischargeProof _ _ _ b _ q9 q65 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 Type (Ledger Reader)) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Ledger Reader)) q68 :)
        exact Transfer.doneClose _ _ q70); clear A b v f lo m h h' e; intro capture A b f capture capture e); exact b.trans e
  · intro q small
    obtain ⟨a,eq⟩ : ∃ a : Hy Letter, (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Letter) × Request) (fun ρ => decode (delta% (delta% ρ.1).2) = (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Letter) (fun ρ => Request)
      (fixed Request) (Transfer.Prog.push PUnit.{1} (fun ρ => Letter) (fixed Letter) Transfer.Prog.empty a) q)) := by 
                                                           (suffices qqq0 : ∀ (q : Request), ∃ a, decode a = q from (by
                                                               set_option backward.isDefEq.respectTransparency false in
                                                               have qq17 := fun (qq1 : Stage) => have qq15 := (fun (qq2 : Sample → Request) (qq3 : Rep qq1 q qq2) => have qq11 := (fun (qq4 : Hy Letter) (qq5 : Reidx qq1)
                                                                 (qq6 : Sample → Letter) (qq7 : Rep qq5.stage qq4 qq6) => have qq8 := (Transfer.Prog.models_push _ (fun ρ => Letter) (fixed Letter) _ qq4 _ qq6
                                                                 (@Transfer.Prog.models_empty qq5.stage) qq7 :); have qq9 := (Transfer.Prog.models_push _ (fun ρ => Request) (fixed Request) _ q _ (fun i => qq2 (qq5.run i)) qq8
                                                                 (Rep.reidx qq3 qq5) :); (Transfer.Prog.tr_readProp _ (fun ρ => decode ρ.1.2 = ρ.2) _ _ qq9 :) :); have qq12 := (@Transfer.tr_ex qq1 (fixed Letter) (fun i => Letter) (fun a =>
                                                                 Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Letter) × Request) (fun ρ => decode ρ.1.2 = ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Letter) (fun ρ => Request)
                                                                 (fixed Request) (Transfer.Prog.push PUnit.{1} (fun ρ => Letter) (fixed Letter) Transfer.Prog.empty a) q)) (fun i a => decode a = qq2 i)
                                                                 (@Transfer.tr_std qq1 Type Letter) qq11 :); have qq14 := (Transfer.finish _ _ qq12 (fun (qq13 : Sample) => qqq0 (qq2 qq13)) :); (Transfer.doneBase qq1 _ qq14 :) :);
                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type Request) qq15 :)
                                                               exact Transfer.doneClose _ _ qq17); clear q small; intro q); exact decode_onto _
    obtain ⟨j,aj⟩ := queue_hits a
    have g := (h' j).2
    have n := queue_bound j
    have u := horizon
    have tick : (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Clock) × ℕ) (fun ρ => (delta% (delta% ρ.1).2).N = (delta% ρ.2) * (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Clock) (fun ρ => ℕ) (fixed ℕ)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Clock) (fixed Clock) Transfer.Prog.empty dial) size)) := by
                                                         unfold dial; (suffices qqq0 : ∀ (capture : ℝ) (capture_1 : ℕ), (schedule capture capture_1).N = capture_1 * capture_1 from (by
                                                                          set_option backward.isDefEq.respectTransparency false in
                                                                          have qq15 := fun (qq1 : Stage) => have qq13 := (fun (qq2 : Sample → ℝ) (qq3 : Rep qq1 precision qq2) => have qq11 := (fun (qq4 : Sample → ℕ)
                                                                            (qq5 : Rep qq1 size qq4) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => Clock) (fixed Clock) _ (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × ℕ) (fun ρ =>
                                                                            Clock) (fun ρ => schedule ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ)
                                                                            (fixed ℝ) Transfer.Prog.empty precision) size) (fixed Clock) dial._proof_1) _ (fun i => schedule (qq2 i) (qq4 i)) (@Transfer.Prog.models_empty qq1)
                                                                            (@Transfer.Prog.rep_read qq1 _ _ _ _ _ dial._proof_1 _ (@Transfer.Prog.models_push qq1 _ _ _ _ _ _ qq4 (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ _ _ qq2
                                                                            (@Transfer.Prog.models_empty qq1) qq3) qq5)) :); have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ size _ qq4 qq6 qq5 :);
                                                                            have qq8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2.N = ρ.2 * ρ.2) _ _ qq7 :); have qq10 := (Transfer.finish _ _ qq8 (fun (qq9 : Sample) => qqq0 (qq2 qq9)
                                                                            (qq4 qq9)) :); (Transfer.doneBase qq1 _ qq10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq11 :) :);
                                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℝ) qq13 :)
                                                                          exact Transfer.doneClose _ _ qq15); intro capture capture); rfl
    refine ⟨j,?_⟩
    unfold l at g ⊢
    (suffices qqq0 : ∀ (capture : Clock), Clock.OK capture → ∀ (capture_1 : ℕ), capture.N = capture_1 * capture_1 → ∀ (capture_2 : List (List Letter)) (capture_3 : Desk Reader) (capture_4 : Ledger Reader) (f : List Request → Ledger Reader)
       (r : ℕ), (∀ q ∈ List.map (bundle capture_1) capture_2, Query.Below q capture.N → Desk.Response capture_3 capture capture_4 (f (List.map
       (bundle capture_1) capture_2)) r q) → ∀ (capture_5 : ℕ), (∀ b ∈ capture_2, List.length b ≤ capture_5) → capture_5 ≤ capture_1 → ∀ (q : Request), Query.Below q capture_1 → ∀ (a : Letter), decode a = q → a ∈ List.flatten capture_2 → Desk.Response capture_3 capture capture_4
       (f (List.map (bundle capture_1) capture_2)) r q from (by
        set_option backward.isDefEq.respectTransparency false in
        let qq16 := queue j
        let qq21 := fixed (Ledger Reader)
        let qq22 := fixed (List Request)
        let qq28 := Arr qq22 qq21
        let qq35 := fixed Request
        have qq48 := fun (qq36 : Stage) => have qq46 := (fun (qq37 : Sample → ℕ) (qq38 : Rep qq36 size qq37) => have qq41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ size _ qq37 (@Transfer.Prog.models_empty qq36) qq38 :);
          have qq44 := (fun (qq39 : Sample → List Scroll) (qq40 : Rep qq36 qq16 qq39) => have qq42 := (Transfer.Prog.models_push _ (fun ρ => List Scroll) (fixed (List Scroll)) _ qq16 _ qq39 qq41 qq40 :); have qq43 := (Transfer.Prog.fits _
          (fun ρ => List Request) (fun ρ => List.map (bundle ρ.1.2) ρ.2) _ qq22 _ qq42 (@Transfer.tr_std qq36 Type (List Request)) :); (Transfer.doneBase qq36 _ qq43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq36 Type
          (List Scroll)) qq44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq36 Type ℕ) qq46 :)
        let qq52 := messages qq16
        let qq68 := ieval f qq52
        have qq171 := fun (qq1 : Stage) => have qq169 := (fun (qq2 : Sample → Clock) (qq3 : Rep qq1 dial qq2) => have qq167 := (fun (qq4 : Reidx qq1) (qq5 : ∀ (i : Sample), Clock.OK (qq2 (qq4.run i))) =>
          have qq8 := (Transfer.Prog.models_push _ (fun ρ => Clock) (fixed Clock) _ dial _ (fun i => qq2 (qq4.run i)) (@Transfer.Prog.models_empty qq4.stage) (Rep.reidx qq3 qq4) :); have qq165 := (fun (qq6 : Sample → ℕ)
          (qq7 : Rep qq4.stage size qq6) => have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ size _ qq6 qq8 qq7 :); have qq10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2.N = ρ.2 * ρ.2) _ _ qq9 :);
          have qq164 : (∀ (qq11 : Reidx qq4.stage), (∀ (i : Sample), (qq2 (qq4.run (qq11.run i))).N = qq6 (qq11.run i) * qq6 (qq11.run i)) → Transfer.Need qq11.stage (Transfer.charge (Transfer.charge (Transfer.charge (Transfer.charge
            (Transfer.charge (Transfer.charge (Transfer.charge (Transfer.charge Stage.first (std Letter) a) (std Request) q) (std ℕ) horizonN) (std ℕ) r) qq28 f) (std (Ledger Reader)) origin) (std (Desk Reader)) desk) (std (List
            (List Letter))) qq16) (response qq68 r q)) := (fun (qq11 : Reidx qq4.stage) (qq12 : ∀ (i : Sample), (qq2 (qq4.run (qq11.run i))).N = qq6 (qq11.run i) * qq6 (qq11.run i)) => let qq13 := (qq11.stage :);
          have qq23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq22 _ (fun i => List Request) (@Transfer.Prog.models_empty qq13) (@Transfer.tr_std qq13 Type (List Request)) :);
          have qq24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq21 _ (fun i => Ledger Reader) qq23 (@Transfer.tr_std qq13 Type (Ledger Reader)) :); have qq25 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ qq24 :); have qq162 := (fun (qq14 : Sample → List (List Letter)) (qq15 : Rep qq13 qq16 qq14) => have qq160 := (fun (qq17 : Sample → Desk Reader) (qq18 : Rep qq13 desk qq17) => have qq158 := (fun
          (qq19 : Sample → Ledger Reader) (qq20 : Rep qq13 origin qq19) => have qq157 := (fun (qq26 : Sample → List Request → Ledger Reader) (qq27 : Rep qq13 f qq26) => have qq155 := (fun (qq29 : Sample → ℕ) (qq30 : Rep qq13 r qq29) =>
          have qq74 := (fun (qq31 : Hy Request) (qq32 : Reidx qq13) (qq33 : Sample → Request) (qq34 : Rep qq32.stage qq31 qq33) => have qq49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ size _ (fun i => qq6 (qq11.run
          (qq32.run i))) (@Transfer.Prog.models_empty qq32.stage) (Rep.reidx (Rep.reidx qq7 qq11) qq32) :); have qq50 := (Transfer.Prog.models_push _ (fun ρ => List Scroll) (fixed (List Scroll)) _ qq16 _ (fun i => qq14 (qq32.run i)) qq49
          (Rep.reidx qq15 qq32) :); have qq51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq48) _ qq50 :); have qq53 := (Transfer.Prog.models_push _ (fun ρ => List Request) qq22 _ qq52 _ (fun i => List.map (bundle (qq6
          (qq11.run (qq32.run i)))) (qq14 (qq32.run i))) (@Transfer.Prog.models_empty qq32.stage) qq51 :); have qq54 := (Transfer.Prog.models_push _ (fun ρ => Request) qq35 _ qq31 _ qq33 qq53 qq34 :);
          have qq55 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ qq54 :); have qq56 := (Transfer.Prog.models_push _ (fun ρ => Request) qq35 _ qq31 _ qq33 (@Transfer.Prog.models_empty qq32.stage) qq34 :);
          have qq57 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq4) qq11) qq32 :); have qq58 := (Transfer.Prog.models_push _ (fun ρ => Clock) (fixed Clock) _ dial _ (fun i => qq2 (qq4.run (qq11.run (qq32.run i)))) qq56 qq57 :);
          have qq59 := (Transfer.Prog.tr_readProp _ (fun ρ => Query.Below ρ.1.2 ρ.2.N) _ _ qq58 :); have qq60 := (Transfer.Prog.models_push _ (fun ρ => Desk Reader) (fixed (Desk Reader)) _ desk _ (fun i => qq17 (qq32.run i))
          (@Transfer.Prog.models_empty qq32.stage) (Rep.reidx qq18 qq32) :); have qq61 := (Transfer.Prog.models_push _ (fun ρ => Clock) (fixed Clock) _ dial _ (fun i => qq2 (qq4.run (qq11.run (qq32.run i)))) qq60 qq57 :);
          have qq62 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) qq21 _ origin _ (fun i => qq19 (qq32.run i)) qq61 (Rep.reidx qq20 qq32) :); have qq63 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ qq22 _ (fun i => List Request) (@Transfer.Prog.models_empty qq32.stage) (@Transfer.tr_std qq32.stage Type (List Request)) :); have qq64 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ qq21 _ (fun i => Ledger Reader) qq63 (@Transfer.tr_std qq32.stage Type (Ledger Reader)) :); have qq65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq28 _ f _ (fun i => qq26 (qq32.run i)) qq64
          (Rep.reidx qq27 qq32) :); have qq66 := (@Transfer.Prog.models_push qq32.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) qq22 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          ρ.1.2 → ρ.2) qq28 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty qq22) qq21) f) qq52 (fun i =>
          ⟨⟨⟨PUnit.unit, List Request⟩, Ledger Reader⟩, qq26 (qq32.run i)⟩) (fun i => List.map (bundle (qq6 (qq11.run (qq32.run i)))) (qq14 (qq32.run i))) qq65 qq51 :); have qq67 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 qq22 qq21 f qq52) _ qq66 :); have qq69 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) qq21 _ qq68 _ (fun i => qq26 (qq32.run i) (List.map (bundle (qq6 (qq11.run (qq32.run i)))) (qq14
          (qq32.run i)))) qq62 qq67 :); have qq70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ r _ (fun i => qq29 (qq32.run i)) qq69 (Rep.reidx qq30 qq32) :); have qq71 := (Transfer.Prog.models_push _ (fun ρ =>
          Request) qq35 _ qq31 _ qq33 qq70 qq34 :); have qq72 := (Transfer.Prog.tr_readProp _ (fun ρ => Desk.Response ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ qq71 :); have qq73 := (Transfer.tr_arrow _
          (response qq68 r qq31) _ _ qq59 qq72 :); (Transfer.tr_arrow _ _ _ _ qq55 qq73 :) :); have qq75 := (Transfer.tr_all _ _ (fun q => Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × List Request) × Request) (fun ρ => ρ.2 ∈ ρ.1.2)
          (Transfer.Prog.push ((_ : PUnit.{1}) × List Request) (fun ρ => Request) qq35 (Transfer.Prog.push PUnit.{1} (fun ρ => List Request) qq22 Transfer.Prog.empty qq52) q) → Transfer.Prog.readProp
          ((_ : (_ : PUnit.{1}) × Request) × Clock) (fun ρ => Query.Below ρ.1.2 ρ.2.N) (Transfer.Prog.push ((_ : PUnit.{1}) × Request) (fun ρ => Clock) (fixed Clock) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Request) qq35 Transfer.Prog.empty q) dial) → response qq68 r q) (fun i q => q ∈ List.map (bundle (qq6 (qq11.run i))) (qq14 i) → Query.Below q (qq2 (qq4.run (qq11.run i))).N → Desk.Response (qq17 i) (qq2 (qq4.run (qq11.run i)))
          (qq19 i) (qq26 i (List.map (bundle (qq6 (qq11.run i))) (qq14 i))) (qq29 i) q) (@Transfer.tr_std qq13 Type Request) qq74 :); have qq154 := (fun (qq76 : Reidx qq13) (qq77 : ∀ (i : Sample), ∀ q ∈ List.map (bundle (qq6 (qq11.run
          (qq76.run i)))) (qq14 (qq76.run i)), Query.Below q (qq2 (qq4.run (qq11.run (qq76.run i)))).N → Desk.Response (qq17 (qq76.run i)) (qq2 (qq4.run (qq11.run (qq76.run i)))) (qq19 (qq76.run i)) (qq26 (qq76.run i) (List.map (bundle (qq6
          (qq11.run (qq76.run i)))) (qq14 (qq76.run i)))) (qq29 (qq76.run i)) q) => have qq80 := (Transfer.Prog.models_push _ (fun ρ => List (List Letter)) (fixed (List (List Letter))) _ qq16 _ (fun i => qq14 (qq76.run i))
          (@Transfer.Prog.models_empty qq76.stage) (Rep.reidx qq15 qq76) :); have qq152 := (fun (qq78 : Sample → ℕ) (qq79 : Rep qq76.stage horizonN qq78) => have qq81 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ horizonN _ qq78 qq80 qq79 :); have qq82 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ b ∈ ρ.1.2, List.length b ≤ ρ.2) _ _ qq81 :); have qq151 := (fun (qq83 : Reidx qq76.stage) (qq84 : ∀ (i : Sample), ∀ b ∈ qq14 (qq76.run
          (qq83.run i)), List.length b ≤ qq78 (qq83.run i)) => have qq85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ (fun i => qq78 (qq83.run i)) (@Transfer.Prog.models_empty qq83.stage) (Rep.reidx qq79 qq83) :);
          have qq86 := (Rep.reidx (Rep.reidx (Rep.reidx qq7 qq11) qq76) qq83 :); have qq87 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ size _ (fun i => qq6 (qq11.run (qq76.run (qq83.run i)))) qq85 qq86 :);
          have qq88 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq87 :); have qq150 := (fun (qq89 : Reidx qq83.stage) (qq90 : ∀ (i : Sample), qq78 (qq83.run (qq89.run i)) ≤ qq6 (qq11.run (qq76.run (qq83.run
          (qq89.run i))))) => have qq105 := (Rep.reidx (Rep.reidx (Rep.reidx qq15 qq76) qq83) qq89 :); have qq111 := (Rep.reidx (Rep.reidx (Rep.reidx qq18 qq76) qq83) qq89 :); have qq116 := (Rep.reidx (Rep.reidx
          (Rep.reidx qq20 qq76) qq83) qq89 :); have qq130 := (Rep.reidx (Rep.reidx (Rep.reidx qq30 qq76) qq83) qq89 :); have qq148 := (fun (qq91 : Sample → Request) (qq92 : Rep qq89.stage q qq91) => have qq93 := (Transfer.Prog.models_push _
          (fun ρ => Request) qq35 _ q _ qq91 (@Transfer.Prog.models_empty qq89.stage) qq92 :); have qq94 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ size _ (fun i => qq6 (qq11.run (qq76.run (qq83.run (qq89.run i))))) qq93
          (Rep.reidx qq86 qq89) :); have qq95 := (Transfer.Prog.tr_readProp _ (fun ρ => Query.Below ρ.1.2 ρ.2) _ _ qq94 :); have qq147 := (fun (qq96 : Reidx qq89.stage) (qq97 : ∀ (i : Sample), Query.Below (qq91 (qq96.run i)) (qq6 (qq11.run
          (qq76.run (qq83.run (qq89.run (qq96.run i))))))) => have qq114 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx qq13 _ _ _ _ (Rep.reidx (Rep.reidx qq3 qq4) qq11) qq76) qq83) qq89) qq96 :);
          have qq119 := (Rep.reidx (@Rep.reidx _ qq28 _ f _ (@Rep.reidx _ qq28 _ f _ (@Rep.reidx qq13 qq28 _ f qq26 qq27 qq76) qq83) qq89) qq96 :); have qq145 := (fun (qq98 : Sample → Letter) (qq99 : Rep qq96.stage a qq98) =>
          have qq100 := (Transfer.Prog.models_push _ (fun ρ => Letter) (fixed Letter) _ a _ qq98 (@Transfer.Prog.models_empty qq96.stage) qq99 :); have qq101 := (Transfer.Prog.models_push _ (fun ρ => Request) qq35 _ q _ (fun i => qq91
          (qq96.run i)) qq100 (Rep.reidx qq92 qq96) :); have qq102 := (Transfer.Prog.tr_readProp _ (fun ρ => decode ρ.1.2 = ρ.2) _ _ qq101 :); have qq144 := (fun (qq103 : Reidx qq96.stage) (qq104 : ∀ (i : Sample), decode (qq98
          (qq103.run i)) = qq91 (qq96.run (qq103.run i))) => have qq106 := (Transfer.Prog.models_push _ (fun ρ => List (List Letter)) (fixed (List (List Letter))) _ qq16 _ (fun i => qq14 (qq76.run (qq83.run (qq89.run (qq96.run
          (qq103.run i)))))) (@Transfer.Prog.models_empty qq103.stage) (Rep.reidx (Rep.reidx qq105 qq96) qq103) :); have qq107 := (Transfer.Prog.models_push _ (fun ρ => Letter) (fixed Letter) _ a _ (fun i => qq98 (qq103.run i)) qq106
          (Rep.reidx qq99 qq103) :); have qq108 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ List.flatten ρ.1.2) _ _ qq107 :); have qq143 := (fun (qq109 : Reidx qq103.stage) (qq110 : ∀ (i : Sample), qq98 (qq103.run
          (qq109.run i)) ∈ List.flatten (qq14 (qq76.run (qq83.run (qq89.run (qq96.run (qq103.run (qq109.run i)))))))) => have qq112 := (Rep.reidx (Rep.reidx (Rep.reidx qq111 qq96) qq103) qq109 :); have qq113 := (Transfer.Prog.models_push _
          (fun ρ => Desk Reader) (fixed (Desk Reader)) _ desk _ (fun i => qq17 (qq76.run (qq83.run (qq89.run (qq96.run (qq103.run (qq109.run i))))))) (@Transfer.Prog.models_empty qq109.stage) qq112 :);
          have qq115 := (Transfer.Prog.models_push _ (fun ρ => Clock) (fixed Clock) _ dial _ (fun i => qq2 (qq4.run (qq11.run (qq76.run (qq83.run (qq89.run (qq96.run (qq103.run (qq109.run i))))))))) qq113 (Rep.reidx
          (Rep.reidx qq114 qq103) qq109) :); have qq117 := (Rep.reidx (Rep.reidx (Rep.reidx qq116 qq96) qq103) qq109 :); have qq118 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) qq21 _ origin _ (fun i => qq19 (qq76.run (qq83.run
          (qq89.run (qq96.run (qq103.run (qq109.run i))))))) qq115 qq117 :); have qq120 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq22 _ (fun i => List Request) (@Transfer.Prog.models_empty qq109.stage)
          (@Transfer.tr_std qq109.stage Type (List Request)) :); have qq121 := (@Transfer.tr_std qq109.stage Type (Ledger Reader) :); have qq122 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq21 _ (fun i =>
          Ledger Reader) qq120 qq121 :); have qq123 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq28 _ f _ (fun i => qq26 (qq76.run (qq83.run (qq89.run (qq96.run (qq103.run (qq109.run i))))))) qq122 (Rep.reidx
          (Rep.reidx qq119 qq103) qq109) :); have qq124 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ size _ (fun i => qq6 (qq11.run (qq76.run (qq83.run (qq89.run (qq96.run (qq103.run (qq109.run i))))))))
          (@Transfer.Prog.models_empty qq109.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx qq86 qq89) qq96) qq103) qq109) :); have qq125 := (Transfer.Prog.models_push _ (fun ρ => List Scroll) (fixed
          (List Scroll)) _ qq16 _ (fun i => qq14 (qq76.run (qq83.run (qq89.run (qq96.run (qq103.run (qq109.run i))))))) qq124 (@Rep.reidx _ _ _ qq16 _ (Rep.reidx (Rep.reidx qq105 qq96) qq103) qq109) :);
          have qq126 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq48) _ qq125 :); have qq127 := (@Transfer.Prog.models_push qq109.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) qq22
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) qq28 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty qq22) qq21) f) qq52 (fun i => ⟨⟨⟨PUnit.unit, List Request⟩, Ledger Reader⟩, qq26 (qq76.run (qq83.run (qq89.run (qq96.run (qq103.run (qq109.run i))))))⟩) (fun i => List.map (bundle (qq6
          (qq11.run (qq76.run (qq83.run (qq89.run (qq96.run (qq103.run (qq109.run i))))))))) (qq14 (qq76.run (qq83.run (qq89.run (qq96.run (qq103.run (qq109.run i)))))))) qq123 qq126 :); have qq128 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 qq22 qq21 f qq52) _ qq127 :); have qq129 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) qq21 _ qq68 _ (fun i => qq26 (qq76.run (qq83.run (qq89.run (qq96.run (qq103.run (qq109.run i)))))) (List.map
          (bundle (qq6 (qq11.run (qq76.run (qq83.run (qq89.run (qq96.run (qq103.run (qq109.run i))))))))) (qq14 (qq76.run (qq83.run (qq89.run (qq96.run (qq103.run (qq109.run i))))))))) qq118 qq128 :); have qq131 := (Rep.reidx (Rep.reidx
          (Rep.reidx qq130 qq96) qq103) qq109 :); have qq132 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ r _ (fun i => qq29 (qq76.run (qq83.run (qq89.run (qq96.run (qq103.run (qq109.run i))))))) qq129 qq131 :);
          have qq133 := (Rep.reidx (Rep.reidx (Rep.reidx qq92 qq96) qq103) qq109 :); have qq134 := (Transfer.Prog.models_push _ (fun ρ => Request) qq35 _ q _ (fun i => qq91 (qq96.run (qq103.run (qq109.run i)))) qq132 qq133 :);
          have qq135 := (Transfer.Prog.tr_readProp _ (fun ρ => Desk.Response ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ qq134 :);
          have qq141 : (∀ (qq136 : Sample), Desk.Response (qq17 (qq76.run (qq83.run (qq89.run (qq96.run (qq103.run (qq109.run qq136))))))) (qq2 (qq4.run (qq11.run (qq76.run (qq83.run (qq89.run (qq96.run (qq103.run (qq109.run qq136)))))))))
            (qq19 (qq76.run (qq83.run (qq89.run (qq96.run (qq103.run (qq109.run qq136))))))) (qq26 (qq76.run (qq83.run (qq89.run (qq96.run (qq103.run (qq109.run qq136)))))) (List.map (bundle (qq6 (qq11.run (qq76.run (qq83.run (qq89.run
            (qq96.run (qq103.run (qq109.run qq136))))))))) (qq14 (qq76.run (qq83.run (qq89.run (qq96.run (qq103.run (qq109.run qq136))))))))) (qq29 (qq76.run (qq83.run (qq89.run (qq96.run (qq103.run (qq109.run qq136))))))) (qq91 (qq96.run
            (qq103.run (qq109.run qq136))))) := (fun (qq136 : Sample) => let qq137 := (qq96.run (qq103.run (qq109.run qq136)) :); let qq138 := (qq83.run (qq89.run qq137) :); let qq139 := (qq76.run qq138 :); (qqq0 _ (qq5 (qq11.run qq139)) _
          (qq12 qq139) _ _ _ _ _ (qq77 qq138) _ (qq84 (qq89.run qq137)) (qq90 qq137) _ (qq97 (qq103.run (qq109.run qq136))) _ (qq104 (qq109.run qq136)) (qq110 qq136) :) :); have qq142 := (Transfer.finish
          (response qq68 r q) _ qq135 qq141 :); (Transfer.doneBase qq109.stage _ qq142 :) :); (Transfer.dischargeProof _ _ _ aj _ qq108 qq143 :) :); (Transfer.dischargeProof _ _ _ eq _ qq102 qq144 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std qq96.stage Type Letter) qq145 :) :); (Transfer.dischargeProof _ _ _ small _ qq95 qq147 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq89.stage Type Request) qq148 :) :);
          (Transfer.dischargeProof _ _ _ u _ qq88 qq150 :) :); (Transfer.dischargeProof _ _ _ n _ qq82 qq151 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq76.stage Type ℕ) qq152 :) :);
          (Transfer.dischargeProof _ _ _ g _ qq75 qq154 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq13 Type ℕ) qq155 :) :); (Transfer.dischargeFixed _ _ qq28 _ _ qq25 qq157 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std qq13 Type (Ledger Reader)) qq158 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq13 Type (Desk Reader)) qq160 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq13 Type (List
          (List Letter))) qq162 :) :); (Transfer.dischargeProof _ _ _ tick _ qq10 qq164 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq4.stage Type ℕ) qq165 :) :); (Transfer.dischargeProof _ _ _ ok _
          (@Transfer.Prog.tr_readProp qq1 _ _ _ _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ _ _ qq2 (@Transfer.Prog.models_empty qq1) qq3)) qq167 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type Clock) qq169 :)
        exact Transfer.doneClose _ _ qq171); clear r v ok f lo m h h' q small a eq aj g n u tick; intro capture ok capture tick capture capture capture f r g capture n u q small a eq aj)
    obtain ⟨s,hs,as'⟩ := List.mem_flatten.mp aj
    subst q
    exact (g _ (List.mem_map_of_mem hs)
      (tick.symm ▸ bundle_below ((n _ hs).trans u))).lift ok (by rfl) le_rfl
        (bundle_contains as' small)

theorem first : Nonempty (Trail capacity) := by
  have w := window.2
  obtain ⟨t,_⟩ := trail capacity origin (by (suffices q0 : ∀ (capture : Ledger Reader), capture ⊆ capture from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                have q11 := fun (q1 : Stage) => have q9 := (fun (q2 : Sample → Ledger Reader) (q3 : Rep q1 origin q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) (fixed
                                                  (Ledger Reader)) _ origin _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) (fixed (Ledger Reader)) _ origin _ q2 q4 q3 :);
                                                  have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ⊆ ρ.2) _ _ q5 :); have q8 := (Transfer.finish (incl origin origin) _ q6 (fun (q7 : Sample) => q0 (q2 q7)) :);
                                                  (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Ledger Reader)) q9 :)
                                                exact Transfer.doneClose _ _ q11); intro capture); rfl) (by
    unfold viable desk origin
    (suffices q0 : ∀ (capture : Clock) (capture_1 capture_2 : ℕ) (capture_3 : ℝ), Nat.cast (Clock.span capture (capture_1 + capture_1)) * Nat.cast capture_2 ≤ capture_3 → ∀ (capture_4 : ℝ), Desk.Viable (Tickets.desk capture_4)
       (Tickets.base capture_4 capture_3 capture_2) (Clock.span capture (capture_1 + capture_1)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q26 := fun (q19 : Stage) => have q24 := (fun (q20 : Sample → ℝ) (q21 : Rep q19 precision q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ precision _ q20 (@Transfer.Prog.models_empty q19) q21 :);
          have q23 := (Transfer.Prog.fits _ (fun ρ => Desk Reader) (fun ρ => Tickets.desk ρ.2) _ (fixed (Desk Reader)) _ q22 (@Transfer.tr_std q19 Type (Desk Reader)) :); (Transfer.doneBase q19 _ q23 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type ℝ) q24 :)
        let q29 := Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty precision
        have q30 := Transfer.doneClose _ _ q26
        let q42 := fixed (Ledger Reader)
        have q50 := fun (q32 : Stage) => have q48 := (fun (q33 : Sample → ℝ) (q34 : Rep q32 precision q33) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ precision _ q33 (@Transfer.Prog.models_empty q32) q34 :);
          have q46 := (fun (q35 : Sample → ℝ) (q36 : Rep q32 width q35) => have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ width _ q35 q39 q36 :); have q44 := (fun (q37 : Sample → ℕ) (q38 : Rep q32 size q37) =>
          have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ size _ q37 q40 q38 :); have q43 := (Transfer.Prog.fits _ (fun ρ => Ledger Reader) (fun ρ => Tickets.base ρ.1.1.2 ρ.1.2 ρ.2) _ q42 _ q41 (@Transfer.tr_std q32 Type
          (Ledger Reader)) :); (Transfer.doneBase q32 _ q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 Type ℕ) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 Type ℝ) q46 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 Type ℝ) q48 :)
        let q52 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fixed ℝ) q29 width) size
        have q53 := Transfer.doneClose _ _ q50
        let q60 := capacity + capacity
        have q68 := fun (q55 : Stage) => have q66 := (fun (q56 : Sample → Clock) (q57 : Rep q55 dial q56) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Clock) (fixed Clock) _ dial _ q56 (@Transfer.Prog.models_empty q55) q57 :);
          have q64 := (fun (q58 : Sample → ℕ) (q59 : Rep q55 q60 q58) => have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q60 _ q58 q61 q59 :); have q63 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ =>
          Clock.span ρ.1.2 ρ.2) _ (fixed ℕ) _ q62 (@Transfer.tr_std q55 Type ℕ) :); (Transfer.doneBase q55 _ q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55 Type ℕ) q64 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55 Type Clock) q66 :)
        have q70 := @instAddHy._proof_1 ℕ instAddNat capacity capacity
        have q90 := fun (q1 : Stage) => have q88 := (fun (q2 : Sample → Clock) (q3 : Rep q1 dial q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Clock) (fixed Clock) _ dial _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q86 := (fun (q4 : Sample → ℕ) (q5 : Rep q1 capacity q4) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ capacity _ q4 q10 q5 :); have q84 := (fun (q6 : Sample → ℕ) (q7 : Rep q1 size q6) =>
          have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ size _ q6 q11 q7 :); have q82 := (fun (q8 : Sample → ℝ) (q9 : Rep q1 width q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ width _ q8 q12 q9 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => Nat.cast (Clock.span ρ.1.1.1.2 (ρ.1.1.2 + ρ.1.1.2)) * Nat.cast ρ.1.2 ≤ ρ.2) _ _ q13 :); have q81 := (fun (q15 : Reidx q1)
          (q16 : ∀ (i : Sample), Nat.cast (Clock.span (q2 (q15.run i)) (q4 (q15.run i) + q4 (q15.run i))) * Nat.cast (q6 (q15.run i)) ≤ q8 (q15.run i)) => have q69 := (Transfer.Prog.models_push _ (fun ρ => Clock) (fixed Clock) _ dial _
          (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ q70 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx q1 _ _ _ q4 q5 q15)) (@Rep.reidx q1 _ _ _ q4 q5 q15)) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q60 _ (fun i => q4
          (q15.run i) + q4 (q15.run i)) q69 q71 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q68) _ q72 :); have q79 := (fun (q17 : Sample → ℝ) (q18 : Rep q15.stage precision q17) =>
          have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ precision _ q17 (@Transfer.Prog.models_empty q15.stage) q18 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ q27 :);
          have q31 := (Transfer.Prog.models_push _ (fun ρ => Desk Reader) (fixed (Desk Reader)) _ (Transfer.Prog.read ((_ : PUnit.{1}) × ℝ) (fun ρ => Desk Reader) (fun ρ => Tickets.desk ρ.2) q29 (fixed (Desk Reader)) q30) _ (fun i =>
          Tickets.desk (q17 i)) (@Transfer.Prog.models_empty q15.stage) q28 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q50) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
          (@Transfer.Prog.models_push _ _ _ _ q29 _ _ _ q27 (@Rep.reidx q1 _ _ _ q8 q9 q15)) (@Rep.reidx q1 _ _ _ q6 q7 q15)) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Ledger Reader) q42 _ (Transfer.Prog.read
          ((_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℕ) (fun ρ => Ledger Reader) (fun ρ => Tickets.base ρ.1.1.2 ρ.1.2 ρ.2) q52 q42 q53) _ (fun i => Tickets.base (q17 i) (q8 (q15.run i)) (q6 (q15.run i))) q31 q51 :);
          have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (cost q60) _ (fun i => Clock.span (q2 (q15.run i)) (q4 (q15.run i) + q4 (q15.run i))) q54 q73 :); have q75 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          Desk.Viable ρ.1.1.2 ρ.1.2 ρ.2) _ _ q74 :); have q77 := (fun (q76 : Sample) => q0 _ _ _ _ (q16 q76) (q17 q76) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q75 q77) :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q15.stage Type ℝ) q79 :) :); (Transfer.dischargeProof _ _ _ w _ q14 q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q82 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 Type ℕ) q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Clock) q88 :)
        exact Transfer.doneClose _ _ q90); clear w; intro capture capture capture capture w capture)
    exact Tickets.feasible _ _ _ w)
  exact ⟨t⟩
