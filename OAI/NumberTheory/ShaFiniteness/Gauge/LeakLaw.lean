-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Gauge.Basic
public import OAI.NumberTheory.ShaFiniteness.Gauge.Gain
public import OAI.NumberTheory.RankCircuits.Rectangle.Boot

/-!
# Leakage test
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

open Pas

structure Layer (D : Script) (s : Stamp) (ι : Type) where
  block : D.S ⟶ᵢ fixed ι
  t : ι → Option Stamp
  thin (i v) : t i = some v → v.Thin s

variable {D : Script} {s : Stamp} {ι : Type}

def depth (D : Script) : fixed (Option Stamp) ⟶ᵢ fixed ℕ :=
  Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Option Stamp → ℕ) (fun ρ v => Option.elim v 0 fun t => Stamp.m t (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (delta% D.6)) (Arr (fixed
    (Option Stamp)) (fixed ℕ)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q11 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Option Stamp)) _ (fun i => Option Stamp) (@Transfer.Prog.models_empty q1)
         (@Transfer.tr_std q1 Type (Option Stamp)) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q5 (@Transfer.tr_std q1 Type ℕ) :); have q7 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q9 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 D.n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q8 := (Transfer.Prog.fits _ (fun ρ => Option Stamp → ℕ) (fun ρ v => Option.elim v 0 fun t => Stamp.m t ρ.2) _ (Arr (fixed (Option Stamp)) (fixed ℕ)) _ q4 q7 :); (Transfer.doneBase q1 _ q8 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q9 :)
       exact Transfer.doneClose _ _ q11))

def Layer.level (A : Layer D s ι) : D.S ⟶ᵢ fixed ℕ :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × (Option Stamp → ℕ)) × ((delta% (delta% ρ.1).2) → ι)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → ℕ) (fun ρ => (delta% (delta% ρ.1).2) ∘ A.t ∘ (delta% ρ.2)) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × Type) × (Option Stamp → ℕ)) (fun ρ => (delta% (delta% ρ.1).2) → ι) (Arr D.S (fixed ι)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Option Stamp → ℕ) (Arr (fixed (Option Stamp)) (fixed ℕ))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% D.5)) (depth D)) (delta% A.1)) (Arr D.S (fixed ℕ)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q4 (@Transfer.tr_std q1 Type ι) :); have q6 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q24 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ι) (q9 : Rep q7.stage A.block q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (fixed (Option Stamp)) _ (fun i => Option Stamp) (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage Type (Option Stamp)) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q10 (@Transfer.tr_std q7.stage Type ℕ) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2
         (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q18 (@Transfer.tr_std q7.stage Type ℕ) :);
         have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q22 := (fun (q13 : ShelfModel.Sample → Option Stamp → ℕ) (q14 : Rep q7.stage (depth D) q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ =>
         Option Stamp → ℕ) (Arr (fixed (Option Stamp)) (fixed ℕ)) _ (depth D) _ q13 q15 q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ι) (Arr D.S (fixed ι)) _ A.block _ q8 q16 q9 :);
         have q21 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × (Option Stamp → ℕ)) × (ρ.1.2 → ι)) (fun ρ => ρ.1.1.2 → ℕ) (fun ρ => ρ.1.2 ∘ A.t ∘ ρ.2) (Transfer.Prog.push
         ((_ : (_ : PUnit.{1}) × Type) × (Option Stamp → ℕ)) (fun ρ => ρ.1.2 → ι) (Arr D.S (fixed ι)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Option Stamp → ℕ) (Arr (fixed (Option Stamp)) (fixed ℕ))
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) (depth D)) A.block) (Arr D.S (fixed ℕ)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run i)⟩, q13 i⟩, q8 i⟩) q17 q20 :);
         (Transfer.doneBase q7.stage _ q21 :) :); (Transfer.dischargeFixed _ _ (Arr (fixed (Option Stamp)) (fixed ℕ)) _ _ q12 q22 :) :); (Transfer.discharge _ _ (Arr D.S (fixed ι)) _ _ q6 q24 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q26 :)
       exact Transfer.doneClose _ _ q28))

def Gauge.index (g : Gauge D) : D.S ⟶ᵢ fixed ℕ := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port (delta% (delta% ρ.1).2) (Fin (delta% ρ.2))) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → ℕ) (fun ρ i =>
  ((delta% ρ.2).get i).val) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port (delta% (delta% ρ.1).2) (Fin (delta% ρ.2))) (HP D.S (HFin (delta% g.4))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% D.5)) (delta% g.4)) (delta% g.5)) (Arr D.S (fixed ℕ)) (by
                                                      (set_option backward.isDefEq.respectTransparency false in
                                                       have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                         (GermKit.U.standard Type) _ D.S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q23 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 g.J q4) =>
                                                         have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                         Fin ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin g.J) _ (fun i => Fin (q4 i)) q6 q8 :);
                                                         have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q9 :); have q21 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Port (q2 (q11.run i)) (Fin (q4
                                                         (q11.run i)))) (q13 : Rep q11.stage g.port q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q11.run i))
                                                         (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q4 (q11.run i)) q14
                                                         (Rep.reidx q5 q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 (Fin ρ.2)) (HP D.S (HFin g.J)) _ g.port _ q12 q15 q13 :); have q17 := (Transfer.Prog.models_push _
                                                         (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q18 := (Transfer.Prog.models_push _
                                                         (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q17 (@Transfer.tr_std q11.stage Type ℕ) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                         ρ.1.2 → ρ.2) _ _ q18 :); have q20 := (@Transfer.Prog.fits q11.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Fin ρ.2)) (fun ρ => ρ.1.1.2 → ℕ) (fun ρ i => (ρ.2.get i).val)
                                                         (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port ρ.1.2 (Fin ρ.2)) (HP D.S (HFin g.J)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ)
                                                         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) g.J) g.port) (Arr D.S (fixed ℕ)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q11.run i)⟩, q4
                                                         (q11.run i)⟩, q12 i⟩) q16 q19 :); (Transfer.doneBase q11.stage _ q20 :) :); (Transfer.discharge _ _ (HP D.S (HFin g.J)) _ _ q10 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                         (@Transfer.tr_std q1 Type ℕ) q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q25 :)
                                                       exact Transfer.doneClose _ _ q27))

def Slides (g : Gauge D) (lo hi : Layer D s ι) : Prop :=
  ∀ i j, lo.level i ≤ hi.level j + (g.index i - g.index j)

namespace Square
variable (S : Square D)

def curtain (s : S.menu) [Fintype ι] (A : Layer D s.val ι) :=
  S.web s A.block A.t

def LeakLaw : Prop :=
  ∀ (s : S.menu) {ι : Type} [Fintype ι] (g : Gauge D) (lo hi : Layer D s.val ι), Slides g lo hi →
    (S.slot s).gain (S.slot s).base (((S.slot s).act (g.G 0)).map (S.curtain s hi)) ≤
      (S.slot s).gain (S.slot s).base (S.curtain s lo)

end Square

namespace Layer
variable (A : Layer D s ι)

theorem hit (i : ι) (x) (e : A.block x = std i) :
    A.level x = depth D (std (A.t i)) := by
  unfold level; (suffices q0 : ∀ (capture : Type) (capture_1 : capture → ι) (x : capture), capture_1 x = i → ∀ (capture_2 : Option Stamp → ℕ), (capture_2 ∘ A.t ∘ capture_1) x = capture_2 (A.t i) from (by
                    set_option backward.isDefEq.respectTransparency false in
                    let q10 := Arr D.S (fixed ι)
                    let q27 := Arr (fixed (Option Stamp)) (fixed ℕ)
                    let q28 := depth D
                    let q29 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × (Option Stamp → ℕ)) (fun ρ => ρ.1.2 → ι) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Option Stamp → ℕ) q27
                      (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) q28) A.block
                    let q30 := Arr D.S (fixed ℕ)
                    have q56 := fun (q31 : ShelfModel.Stage) => have q54 := (fun (q32 : ShelfModel.Sample → Type) (q33 : Rep q31 D.S q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q32
                      (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q34 (@Transfer.tr_std q31 Type ι) :);
                      have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q53 := (fun (q37 : Reidx q31) (q38 : (i : ShelfModel.Sample) → q32 (q37.run i) → ι) (q39 : Rep q37.stage A.block q38) =>
                      have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Option Stamp)) _ (fun i => Option Stamp) (@Transfer.Prog.models_empty q37.stage) (@Transfer.tr_std q37.stage Type
                      (Option Stamp)) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q40 (@Transfer.tr_std q37.stage Type ℕ) :); have q42 := (Transfer.Prog.rep_readType _
                      (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q32 (q37.run i)) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q33 q37) :);
                      have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q32 (q37.run i)) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q33 q37) :);
                      have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q48 (@Transfer.tr_std q37.stage Type ℕ) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ =>
                      ρ.1.2 → ρ.2) _ _ q49 :); have q52 := (fun (q43 : ShelfModel.Sample → Option Stamp → ℕ) (q44 : Rep q37.stage q28 q43) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Option Stamp → ℕ) q27 _ q28 _ q43 q45 q44 :);
                      have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ι) q10 _ A.block _ q38 q46 q39 :); have q51 := (@Transfer.Prog.fits q37.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × (Option Stamp → ℕ)) × (ρ.1.2 → ι)) (fun ρ =>
                      ρ.1.1.2 → ℕ) (fun ρ => ρ.1.2 ∘ A.t ∘ ρ.2) q29 q30 (fun i => ⟨⟨⟨PUnit.unit, q32 (q37.run i)⟩, q43 i⟩, q38 i⟩) q47 q50 :); (Transfer.doneBase q37.stage _ q51 :) :); (Transfer.dischargeFixed _ _ q27 _ _ q42 q52 :) :);
                      (Transfer.discharge _ _ q10 _ _ q36 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 (Type 1) Type) q54 :)
                    have q57 := Transfer.doneClose _ _ q56
                    let q58 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × (Option Stamp → ℕ)) × (ρ.1.2 → ι)) (fun ρ => ρ.1.1.2 → ℕ) (fun ρ => ρ.1.2 ∘ A.t ∘ ρ.2) q29 q30 q57
                    have q67 := @ieval._proof_1 (fixed (Option Stamp)) (fixed ℕ) q28 (std (A.t i))
                    have q80 := fun (q1 : ShelfModel.Stage) => have q78 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2
                      (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q4 (@Transfer.tr_std q1 Type ι) :);
                      have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q77 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ι) (q9 : Rep q7.stage A.block q8) => have q75 := (fun
                      (q11 : Reidx q7.stage) (q12 : (i : ShelfModel.Sample) → q2 (q7.run (q11.run i))) (q13 : Rep q11.stage x q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2
                      (q7.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q7) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q14
                      (@Transfer.tr_std q11.stage Type ι) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ A.block _ (fun i => q8 (q11.run i)) q15 (Rep.reidx q9 q11) :); have q17 := (Transfer.Prog.models_push _
                      (fun ρ => ρ.1.1.2) D.S _ x _ q12 q16 q13 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S (fixed ι) A.block x) _ q17 :); have q19 := (Transfer.tr_eq _ _ (ieval A.block x) _ _ _ q18
                      (@Transfer.tr_std q11.stage ι i) :); have q74 := (fun (q20 : Reidx q11.stage) (q21 : ∀ (i_1 : ShelfModel.Sample), q8 (q11.run (q20.run i_1)) (q12 (q20.run i_1)) = i) => have q22 := (Transfer.Prog.models_push _
                      (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Option Stamp)) _ (fun i => Option Stamp) (@Transfer.Prog.models_empty q20.stage) (@Transfer.tr_std q20.stage Type (Option Stamp)) :);
                      have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q22 (@Transfer.tr_std q20.stage Type ℕ) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ =>
                      ρ.1.2 → ρ.2) _ _ q23 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run (q11.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx
                      (Rep.reidx (Rep.reidx q3 q7) q11) q20) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run (q11.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage)
                      (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q11) q20) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q62 (@Transfer.tr_std q20.stage Type ℕ) :);
                      have q73 := (fun (q25 : ShelfModel.Sample → Option Stamp → ℕ) (q26 : Rep q20.stage q28 q25) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Option Stamp → ℕ) q27 _ q28 _ q25 q59 q26 :);
                      have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ι) q10 _ A.block _ (fun i => q8 (q11.run (q20.run i))) q60 (Rep.reidx (Rep.reidx q9 q11) q20) :); have q64 := (Transfer.Prog.models_push _ (fun ρ =>
                      ρ.1.2 → ρ.2) q30 _ q58 _ (fun i => q25 i ∘ A.t ∘ q8 (q11.run (q20.run i))) q63 (Transfer.Prog.rep_read _ _ _ _ _ q57 _ q61) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ x _ (fun i => q12
                      (q20.run i)) q64 (Rep.reidx q13 q20) :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S (fixed ℕ) q58 x) _ q65 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ q67 _
                      (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q27 _ q28 _ q25 q23 q26) (@Transfer.tr_std _ _ _)) :); have q69 := (Transfer.tr_eq _ _ (ieval q58 x) (ieval q28 (std
                      (A.t i))) _ _ q66 q68 :); have q71 := (fun (q70 : ShelfModel.Sample) => q0 _ _ _ (q21 q70) (q25 q70) :); (Transfer.doneBase q20.stage _ (Transfer.finish _ _ q69 q71) :) :);
                      (Transfer.dischargeFixed _ _ q27 _ _ q24 q73 :) :); (Transfer.dischargeProof _ _ _ e _ q19 q74 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q7) q75 :) :); (Transfer.discharge _ _ q10 _ _ q6 q77 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q78 :)
                    exact Transfer.doneClose _ _ q80); clear x e; intro capture capture x e capture); simp [e]

theorem bound (x) : A.level x ≤ Slot.m (std s) D.n := by
  unfold level depth
  (suffices q0 : ∀ (capture : Type) (capture_1 : ℕ) (capture_2 : capture → ι) (x : capture), ((fun v => Option.elim v 0 fun t => Stamp.m t capture_1) ∘ A.t ∘ capture_2) x ≤ Stamp.m s capture_1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q12 := Arr D.S (fixed ι)
      let q16 := Arr (fixed (Option Stamp)) (fixed ℕ)
      have q27 := fun (q17 : ShelfModel.Stage) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Option Stamp)) _ (fun i => Option Stamp) (@Transfer.Prog.models_empty q17)
        (@Transfer.tr_std q17 Type (Option Stamp)) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q21 (@Transfer.tr_std q17 Type ℕ) :);
        have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q25 := (fun (q18 : ShelfModel.Sample → ℕ) (q19 : Rep q17 D.n q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q18
        (@Transfer.Prog.models_empty q17) q19 :); have q24 := (Transfer.Prog.fits _ (fun ρ => Option Stamp → ℕ) (fun ρ v => Option.elim v 0 fun t => Stamp.m t ρ.2) _ q16 _ q20 q23 :); (Transfer.doneBase q17 _ q24 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type ℕ) q25 :)
      have q28 := Transfer.doneClose _ _ q27
      let q29 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Option Stamp → ℕ) (fun ρ v => Option.elim v 0 fun t => Stamp.m t ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty D.n) q16 q28
      let q30 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × (Option Stamp → ℕ)) (fun ρ => ρ.1.2 → ι) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Option Stamp → ℕ) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty D.S) q29) A.block
      let q31 := Arr D.S (fixed ℕ)
      have q57 := fun (q32 : ShelfModel.Stage) => have q55 := (fun (q33 : ShelfModel.Sample → Type) (q34 : Rep q32 D.S q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q33
        (@Transfer.Prog.models_empty q32) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q35 (@Transfer.tr_std q32 Type ι) :); have q37 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q54 := (fun (q38 : Reidx q32) (q39 : (i : ShelfModel.Sample) → q33 (q38.run i) → ι) (q40 : Rep q38.stage A.block q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed (Option Stamp)) _ (fun i => Option Stamp) (@Transfer.Prog.models_empty q38.stage) (@Transfer.tr_std q38.stage Type (Option Stamp)) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q41 (@Transfer.tr_std q38.stage Type ℕ) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ D.S _ (fun i => q33 (q38.run i)) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q34 q38) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q33
        (q38.run i)) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q34 q38) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q49 (@Transfer.tr_std q38.stage Type ℕ) :);
        have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :); have q53 := (fun (q44 : ShelfModel.Sample → Option Stamp → ℕ) (q45 : Rep q38.stage (depth D) q44) => have q47 := (Transfer.Prog.models_push _ (fun ρ =>
        Option Stamp → ℕ) q16 _ (depth D) _ q44 q46 q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ι) q12 _ A.block _ q39 q47 q40 :); have q52 := (@Transfer.Prog.fits q38.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × (Option Stamp → ℕ)) × (ρ.1.2 → ι)) (fun ρ => ρ.1.1.2 → ℕ) (fun ρ => ρ.1.2 ∘ A.t ∘ ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × (Option Stamp → ℕ)) (fun ρ => ρ.1.2 → ι) q12
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Option Stamp → ℕ) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) (depth D)) A.block) q31 (fun i => ⟨⟨⟨PUnit.unit, q33
        (q38.run i)⟩, q44 i⟩, q39 i⟩) q48 q51 :); (Transfer.doneBase q38.stage _ q52 :) :); (Transfer.dischargeFixed _ _ q16 _ _ q43 q53 :) :); (Transfer.discharge _ _ q12 _ _ q37 q54 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type 1) Type) q55 :)
      have q58 := Transfer.doneClose _ _ q57
      let q59 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × (Option Stamp → ℕ)) × (ρ.1.2 → ι)) (fun ρ => ρ.1.1.2 → ℕ) (fun ρ => ρ.1.2 ∘ A.t ∘ ρ.2) q30 q31 q58
      have q85 := fun (q1 : ShelfModel.Stage) => have q83 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q6 (@Transfer.tr_std q1 Type ι) :); have q8 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q81 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 D.n q4) => have q80 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → ι) (q11 : Rep q9.stage A.block q10) =>
        have q78 := (fun (q13 : Reidx q9.stage) (q14 : (i : ShelfModel.Sample) → q2 (q9.run (q13.run i))) (q15 : Rep q13.stage x q14) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2
        (q9.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q9) q13) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => q4 (q9.run (q13.run i)))
        (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q5 q9) q13) :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Option Stamp → ℕ) q16 _ q29 _ (fun i v =>
        Option.elim v 0 fun t => Stamp.m t (q4 (q9.run (q13.run i)))) q60 q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ι) q12 _ A.block _ (fun i => q10 (q13.run i)) q63 (Rep.reidx q11 q13) :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q9.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q9) q13) :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q65 (@Transfer.tr_std q13.stage Type ℕ) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q31 _ q59 _
        (fun i => (fun v => Option.elim v 0 fun t => Stamp.m t (q4 (q9.run (q13.run i)))) ∘ A.t ∘ q10 (q13.run i)) q66 (Transfer.Prog.rep_read _ _ _ q30 _ q58 _ q64) :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) D.S _ x _ q14 q67 q15 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S (fixed ℕ) q59 x) _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval q59 x) _ (fun i => ((fun v =>
        Option.elim v 0 fun t => Stamp.m t (q4 (q9.run (q13.run i)))) ∘ A.t ∘ q10 (q13.run i)) (q14 i)) (@Transfer.Prog.models_empty q13.stage) q69 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1 (std s) D.n) _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std _ _ s)) (Rep.reidx (Rep.reidx q5 q9) q13)) :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Slot.m (std s) D.n) _ (fun i => Stamp.m s (q4 (q9.run (q13.run i)))) q70 q71 :); have q73 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q72 :);
        have q76 := (fun (q74 : ShelfModel.Sample) => q0 (q2 (q9.run (q13.run q74))) (q4 (q9.run (q13.run q74))) (q10 (q13.run q74)) (q14 q74) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q73 q76) :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q9) q78 :) :); (Transfer.discharge _ _ q12 _ _ q8 q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q81 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q83 :)
      exact Transfer.doneClose _ _ q85); clear x; intro capture capture capture x)
  suffices ∀ i, (A.t i).elim 0 (fun t => t.m _) ≤ _ from this _
  intro i
  cases h : A.t i with
  | none => exact Nat.zero_le _
  | some t =>
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (A.thin i t h).2 (by positivity))

end Layer

end OAI.NumberTheory.ShaFiniteness
