-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.ShaFiniteness.Gauge.LeakLaw
public import OAI.NumberTheory.ShaFiniteness.Gauge.Widen
public import OAI.NumberTheory.ShaFiniteness.Gauge.Selector

/-!
# Layers on the first pad block and slide conditions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Gauge.Pad
open Filter OAI.NumberTheory.RankCircuits NSA Growth

set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square (Stamp Slot)
open Ramp Pas
variable {D : Script} {g : Gauge D} (p : g.Pad) (j : Fin p.R)

/-- Focus on pad coordinate `j`, suppressing all other coordinates. -/
def clip {s : Stamp} {ι} (b : D.S ⟶ᵢ fixed ι) (t : ι → Option Stamp)
    (h : ∀ i v, t i = some v → v.Thin s) : Layer D s (Fin p.R × ι) where
  block := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Port (delta% ρ.2) (Fin (delta% p.1))) × ((delta% (delta% ρ.1).2) → ι)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → Fin p.R × ι) (fun ρ x =>
    ((delta% (delta% ρ.1).2).get x, (delta% ρ.2) x)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Port (delta% ρ.2) (Fin (delta% p.1))) (fun ρ => (delta% (delta% ρ.1).2) → ι) (Arr D.S (fixed ι)) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Port (delta% ρ.2) (Fin (delta% p.1))) (HP D.S (fixed (Fin (delta% p.1)))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% D.5)) (delta% p.3)) b)
    (Arr D.S (fixed (Fin p.R × ι))) (by
               (set_option backward.isDefEq.respectTransparency false in
                have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2
                  (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Fin p.R)) _ (fun i => Fin p.R) q4 (@Transfer.tr_std q1 Type (Fin p.R)) :);
                  have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q5 :); have q25 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Port (q2 (q7.run i)) (Fin p.R)) (q9 : Rep q7.stage p.port q8) =>
                  have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _
                  (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q10 (@Transfer.tr_std q7.stage Type ι) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q23 := (fun
                  (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run i)) → ι) (q15 : Rep q13.stage b q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2
                  (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.2 (Fin p.R)) (HP D.S (fixed (Fin p.R))) _ p.port _ (fun i => q8
                  (q13.run i)) q16 (Rep.reidx q9 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ι) (Arr D.S (fixed ι)) _ b _ q14 q17 q15 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type)
                  (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type)
                  (GermKit.U.standard Type) _ (fixed (Fin p.R × ι)) _ (fun i => Fin p.R × ι) q19 (@Transfer.tr_std q13.stage Type (Fin p.R × ι)) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :);
                  have q22 := (@Transfer.Prog.fits q13.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.R)) × (ρ.1.2 → ι)) (fun ρ => ρ.1.1.2 → Fin p.R × ι) (fun ρ x => (ρ.1.2.get x, ρ.2 x)) (Transfer.Prog.push
                  ((ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.R)) (fun ρ => ρ.1.2 → ι) (Arr D.S (fixed ι)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Port ρ.2 (Fin p.R)) (HP D.S (fixed (Fin p.R)))
                  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) p.port) b) (Arr D.S (fixed (Fin p.R × ι))) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q13.run i))⟩, q8
                  (q13.run i)⟩, q14 i⟩) q18 q21 :); (Transfer.doneBase q13.stage _ q22 :) :); (Transfer.discharge _ _ (Arr D.S (fixed ι)) _ _ q12 q23 :) :); (Transfer.discharge _ _ (HP D.S (fixed (Fin p.R))) _ _ q6 q25 :) :);
                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q27 :)
                exact Transfer.doneClose _ _ q29))
  t a := if a.1 = j then t a.2 else some s
  thin a v e := by
    split at e
    · exact h _ _ e
    · cases e; exact .refl _

variable (r : g.Ramp)

def hi := p.clip j r.bands r.thinner r.thin

theorem thin_wider (i v) (e : r.wider i = some v) : v.Thin r.slot := by
  rw [Ramp.wider,Function.comp_apply] at e
  cases h : r.thinner i with
  | none => rw [h,Fee.shorten] at e; contradiction
  | some t =>
    rw [h,Fee.shorten] at e
    split at e
    · cases e
      apply OAI.NumberTheory.RankCircuits.Square.Stamp.Thin.trans _ (r.thin _ _ h)
      exact ⟨rfl,sub_le_self _ r.delta_pos.le⟩
    · contradiction

def lo := p.clip j r.bands r.wider (thin_wider r)

theorem index_in {x} (h : p.block x = std j) :
    (p.big j).index x = hval (hpGet g.port x) := by
  unfold Gauge.index big pair
  (suffices q0 : ∀ (capture : Type) (capture_1 : Port capture (Fin p.1)) {x : capture}, capture_1.get x = j → ∀ (capture_2 : ℕ) (capture_3 : Port capture (Fin capture_2)) (capture_4 : Port.Orth capture_1 capture_3), (fun i => ((Port.sub
     (Port.pair capture_1 capture_3 (hpPair._proof_1 ⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, Fin p.R⟩, Fin capture_2⟩, capture_1⟩, capture_3⟩, capture_4⟩)) (Port.full (weave j capture_2))).get i).val) x = (capture_3.get x).val from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q14 := fixed (Fin p.R)
      let q15 := HP D.S q14
      let q36 := g.port
      let q37 := HFin g.J
      let q45 := HP D.S q37
      have q50 := @unit D g
      have q51 := @arch D g
      let q52 := ProdObj q14 q37
      let q53 := HFin (std p.R * g.J)
      have q54 := @orth D g p
      let q55 := hpPair p.port q36 q54
      have q56 := @instNeZeroNatR D g p
      let q57 := HEquiv q52 q53
      have q58 := @big._proof_2 D g p j
      let q59 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin p.R × Fin ρ.2 ≃ Fin (p.R * ρ.2)) (fun ρ => weave j ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty g.J) q57 q58
      let q60 := hpFull q59
      have q61 := @big._proof_3 D g p
      let q62 : (Gauge D) := { theta := g.theta, unit := q50, arch := q51, J := std p.R * g.J, port := hpSub q55 q60, fits := q61 }
      let q63 := HP D.S (HFin q62.J)
      have q64 := @index._proof_1 D q62
      let q65 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Fin ρ.2)) (fun ρ => ρ.1.1.2 → ℕ) (fun ρ i => (ρ.2.get i).val) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port ρ.1.2
        (Fin ρ.2)) q63 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S) q62.J) q62.port) (Arr D.S (fixed ℕ)) q64
      let q98 := ieval (hpGet q36) x
      have q124 := fun (q1 : ShelfModel.Stage) => have q122 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Fin p.R)) _ (fun i => Fin p.R) q5 (@Transfer.tr_std q1 Type (Fin p.R)) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q6 :);
        have q120 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Port (q2 (q8.run i)) (Fin p.R)) (q10 : Rep q8.stage p.port q9) => have q118 := (fun (q11 : Reidx q8.stage) (q12 : (i : ShelfModel.Sample) → q2 (q8.run (q11.run i)))
        (q13 : Rep q11.stage x q12) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q8.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q8) q11) :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => Fin p.R) q16 (@Transfer.tr_std q11.stage Type (Fin p.R)) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q15 _ p.port _ (fun i =>
        q9 (q11.run i)) q17 (Rep.reidx q10 q11) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 D.S q14 p.port) _ q18 :); have q20 := (@Transfer.Prog.models_push q11.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        ρ.1.2 → ρ.2) (Arr D.S q14) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S) q14) (block p) (fun i => ⟨⟨PUnit.unit, q2 (q8.run
        (q11.run i))⟩, Fin p.R⟩) (fun i => (q9 (q11.run i)).get) q17 q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ x _ q12 q20 q13 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S q14
        (block p) x) _ q21 :); have q23 := (Transfer.tr_eq _ _ (ieval (block p) x) _ _ _ q22 (@Transfer.tr_std q11.stage (Fin p.R) j) :); have q117 := (fun (q24 : Reidx q11.stage) (q25 : ∀ (i : ShelfModel.Sample), (q9 (q11.run
        (q24.run i))).get (q12 (q24.run i)) = j) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q8.run (q11.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q8) q11) q24) :); have q115 := (fun (q26 : ShelfModel.Sample → ℕ) (q27 : Rep q24.stage g.J q26) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q26
        (@Transfer.Prog.models_empty q24.stage) q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin g.J) _ (fun i => Fin (q26 i)) q28 q30 :);
        have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q31 :); have q113 := (fun (q33 : Reidx q24.stage) (q34 : (i : ShelfModel.Sample) → Port (q2 (q8.run (q11.run (q24.run (q33.run i))))) (Fin (q26 (q33.run i))))
        (q35 : Rep q33.stage q36 q34) => have q38 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q11) q24) q33 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q8.run (q11.run (q24.run
        (q33.run i))))) (@Transfer.Prog.models_empty q33.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => Fin p.R) q39 (@Transfer.tr_std q33.stage Type (Fin p.R)) :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q26 (q33.run i)) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q27 q33) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q37 _ (fun i => Fin (q26 (q33.run i))) q40 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) q15 _ p.port _ (fun i => q9
        (q11.run (q24.run (q33.run i)))) q43 (@Rep.reidx _ _ _ p.port _ (@Rep.reidx _ _ _ p.port _ (Rep.reidx q10 q11) q24) q33) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.1.2 ρ.1.2) q45 _ q36 _ q34 q44 q35 :);
        have q47 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q46 :); have q111 := (fun (q48 : Reidx q33.stage) (q49 : ∀ (i : ShelfModel.Sample), Port.Orth (q9 (q11.run (q24.run (q33.run (q48.run i))))) (q34
        (q48.run i))) => have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (std p.R) g.J) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ g.J _ (Rep.reidx q27 q33) q48)) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q8.run (q11.run (q24.run (q33.run
        (q48.run i)))))) (@Transfer.Prog.models_empty q48.stage) (@Rep.reidx _ q4 _ D.S _ q38 q48) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q62.J _ (fun i => p.R * q26 (q33.run (q48.run i))) q67 q66 :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => Fin p.R) (@Transfer.Prog.models_empty q48.stage) (@Transfer.tr_std q48.stage Type (Fin p.R)) :); have q70 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q37 _ (fun i => Fin (q26 (q33.run (q48.run i)))) q69 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q48.stage) (@Rep.reidx _ _ _ g.J _
        (Rep.reidx q27 q33) q48))) :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q8.run (q11.run (q24.run (q33.run
        (q48.run i)))))) (@Transfer.Prog.models_empty q48.stage) (@Rep.reidx _ q4 _ D.S _ q38 q48) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q52 _ (fun i => Fin p.R × Fin (q26 (q33.run (q48.run i)))) q72 q71 :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q53 _ (fun i => Fin (p.R * q26 (q33.run (q48.run i)))) q73 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q48.stage) q66)) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => Fin p.R) q72 (@Transfer.tr_std q48.stage Type (Fin p.R)) :); have q76 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q26 (q33.run (q48.run i))) (@Transfer.Prog.models_empty q48.stage) (Rep.reidx (Rep.reidx q27 q33) q48) :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q76 :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q37 _ (fun i => Fin (q26 (q33.run (q48.run i)))) q75 q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) q15 _ p.port _ (fun i => q9 (q11.run
        (q24.run (q33.run (q48.run i))))) q78 (@Rep.reidx _ _ _ p.port _ (@Rep.reidx _ _ _ p.port _ (@Rep.reidx _ _ _ p.port _ (Rep.reidx q10 q11) q24) q33) q48) :); have q80 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.1.1.2 ρ.1.2) q45 _ q36 _ (fun i => q34 (q48.run i)) q79 (@Rep.reidx _ _ _ g.port q34 q35 q48) :); have q81 := (@Transfer.Prog.models_assumeProof q48.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) × Port ρ.1.1.1.2 ρ.1.2) (fun ρ => Port.Orth ρ.1.2 ρ.2) (hpOrth p.port q36) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => Port ρ.1.1.1.2 ρ.1.2) q45 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) q15
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty D.S) q14) q37) p.port) q36) q54 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q11.run (q24.run (q33.run (q48.run i)))))⟩, Fin p.R⟩, Fin (q26 (q33.run (q48.run i)))⟩, q9 (q11.run (q24.run (q33.run
        (q48.run i))))⟩, q34 (q48.run i)⟩) q49 q80 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (hpPair._proof_2 _ _ q54) _ q81 :); have q83 := (@Transfer.Prog.models_push q48.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type)
        (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP D.S q52) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty D.S) q52) q53) q55 (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q11.run (q24.run (q33.run (q48.run i)))))⟩, Fin p.R × Fin (q26 (q33.run (q48.run i)))⟩, Fin (p.R * q26 (q33.run (q48.run i)))⟩) (fun i => Port.pair
        (q9 (q11.run (q24.run (q33.run (q48.run i))))) (q34 (q48.run i)) (hpPair._proof_1 ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q11.run (q24.run (q33.run (q48.run i)))))⟩, Fin p.R⟩, Fin (q26 (q33.run (q48.run i)))⟩, q9 (q11.run (q24.run (q33.run
        (q48.run i))))⟩, q34 (q48.run i)⟩, q49 i⟩)) q74 q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q52 _ (fun i => Fin p.R × Fin (q26 (q33.run (q48.run i)))) (@Transfer.Prog.models_empty q48.stage) q71 :);
        have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std p.R * g.J) _ (fun i => p.R * q26 (q33.run (q48.run i))) (@Transfer.Prog.models_empty q48.stage) q66 :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q53 _ (fun i => Fin (p.R * q26 (q33.run (q48.run i)))) q84 q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i =>
        q26 (q33.run (q48.run i))) (@Transfer.Prog.models_empty q48.stage) (Rep.reidx (Rep.reidx q27 q33) q48) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) q57 _ q59 _ (fun i => weave j (q26 (q33.run
        (q48.run i)))) q87 (Transfer.Prog.rep_read _ _ _ _ _ q58 _ q88) :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpFull._proof_1 q52 q53 q59) _ q89 :); have q91 := (@Transfer.Prog.models_push q48.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP q52 q53) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2)
        (HP D.S q52) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty D.S) q52) q53) q55) q60 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q11.run (q24.run (q33.run (q48.run i)))))⟩, Fin p.R × Fin (q26 (q33.run (q48.run i)))⟩, Fin (p.R * q26 (q33.run (q48.run i)))⟩, Port.pair (q9
        (q11.run (q24.run (q33.run (q48.run i))))) (q34 (q48.run i)) (hpPair._proof_1 ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q11.run (q24.run (q33.run (q48.run i)))))⟩, Fin p.R⟩, Fin (q26 (q33.run (q48.run i)))⟩, q9 (q11.run (q24.run (q33.run
        (q48.run i))))⟩, q34 (q48.run i)⟩, q49 i⟩)⟩) (fun i => Port.full (weave j (q26 (q33.run (q48.run i))))) q83 q90 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSub._proof_1 D.S q52 q53 q55 q60) _ q91 :);
        have q93 := (@Transfer.Prog.models_push q48.stage ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port ρ.1.2 (Fin ρ.2)) q63 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty D.S) q62.J) q62.port (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q11.run (q24.run (q33.run (q48.run i)))))⟩, p.R * q26 (q33.run (q48.run i))⟩) (fun i => Port.sub (Port.pair (q9 (q11.run (q24.run (q33.run
        (q48.run i))))) (q34 (q48.run i)) (hpPair._proof_1 ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q11.run (q24.run (q33.run (q48.run i)))))⟩, Fin p.R⟩, Fin (q26 (q33.run (q48.run i)))⟩, q9 (q11.run (q24.run (q33.run (q48.run i))))⟩, q34
        (q48.run i)⟩, q49 i⟩)) (Port.full (weave j (q26 (q33.run (q48.run i)))))) q68 q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q72 (@Transfer.tr_std q48.stage Type ℕ) :);
        have q95 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr D.S (fixed ℕ)) _ q65 _ (fun i i_1 => ((Port.sub (Port.pair (q9 (q11.run (q24.run (q33.run (q48.run i))))) (q34 (q48.run i)) (hpPair._proof_1 ⟨⟨⟨⟨⟨⟨PUnit.unit, q2
        (q8.run (q11.run (q24.run (q33.run (q48.run i)))))⟩, Fin p.R⟩, Fin (q26 (q33.run (q48.run i)))⟩, q9 (q11.run (q24.run (q33.run (q48.run i))))⟩, q34 (q48.run i)⟩, q49 i⟩)) (Port.full (weave j (q26 (q33.run
        (q48.run i)))))).get i_1).val) q94 (Transfer.Prog.rep_read _ _ _ _ _ q64 _ q93) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ x _ (fun i => q12 (q24.run (q33.run (q48.run i)))) q95 (@Rep.reidx _ _ _ x _
        (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q12 q13 q24) q33) q48) :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S (fixed ℕ) q65 x) _ q96 :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpGet._proof_1 D.S q37 q36) _ (@Transfer.Prog.models_push _ _ _ q45 _ q36 _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q37 _ _ q72 q77) (@Rep.reidx _ _ _ g.port q34 q35 q48)) :); have q100 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q37 _ (fun i => Fin (q26 (q33.run (q48.run i)))) q72 q77 :); have q101 := (@Transfer.Prog.models_push q48.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr D.S q37) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S) q37) (hpGet q36) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q11.run (q24.run (q33.run (q48.run i)))))⟩, Fin (q26 (q33.run
        (q48.run i)))⟩) (fun i => (q34 (q48.run i)).get) q100 q99 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ x _ (fun i => q12 (q24.run (q33.run (q48.run i)))) q101 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _
        (@Rep.reidx _ _ _ x q12 q13 q24) q33) q48) :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S q37 (hpGet q36) x) _ q102 :); have q104 := (@Transfer.Prog.models_push q48.stage ((_ : PUnit.{1}) × ℕ) (fun ρ =>
        Fin ρ.2) q37 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty g.J) q98 (fun i => ⟨PUnit.unit, q26 (q33.run (q48.run i))⟩) (fun i => (q34 (q48.run i)).get (q12 (q24.run (q33.run (q48.run i))))) q76 q103 :);
        have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 g.J q98) _ q104 :); have q106 := (Transfer.tr_eq _ _ (ieval q65 x) (hval q98) _ _ q97 q105 :); have q109 := (fun (q107 : ShelfModel.Sample) => q0 _ _ (q25 (q33.run
        (q48.run q107))) _ _ (q49 q107) :); (Transfer.doneBase q48.stage _ (Transfer.finish _ _ q106 q109) :) :); (Transfer.dischargeProof _ _ _ (id (@orth D g p)) _ q47 q111 :) :); (Transfer.discharge _ _ (HP D.S
        (HFin g.J)) _ _ q32 q113 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24.stage Type ℕ) q115 :) :); (Transfer.dischargeProof _ _ _ h _ q23 q117 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q8) q118 :) :);
        (Transfer.discharge _ _ (HP D.S (fixed (Fin p.R))) _ _ q7 q120 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q122 :)
      exact Transfer.doneClose _ _ q124); clear x h; intro capture capture x h capture capture capture)
  simp [Port.sub,Port.pair,Port.full,weave_val,h]

theorem index_out {x} (h : p.block x ≠ std j) :
    g.J ≤ (p.big j).index x := by
  unfold Gauge.index big pair
  (suffices q0 : ∀ (capture : Type) (capture_1 : Port capture (Fin p.1)) {x : capture}, ¬capture_1.get x = j → ∀ (capture_2 : ℕ) (capture_3 : Port capture (Fin capture_2)) (capture_4 : Port.Orth capture_1 capture_3), capture_2 ≤ (fun i =>
     ((Port.sub (Port.pair capture_1 capture_3 (hpPair._proof_1 ⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, Fin p.R⟩, Fin capture_2⟩, capture_1⟩, capture_3⟩, capture_4⟩)) (Port.full (weave j capture_2))).get i).val) x from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q14 := fixed (Fin p.R)
      let q15 := HP D.S q14
      let q43 := HP D.S (HFin g.J)
      have q49 := @unit D g
      have q50 := @arch D g
      let q51 := ProdObj q14 (HFin g.J)
      let q52 := HFin (std p.R * g.J)
      have q53 := @orth D g p
      let q54 := hpPair p.port g.port q53
      have q55 := @instNeZeroNatR D g p
      let q56 := HEquiv q51 q52
      have q57 := @big._proof_2 D g p j
      let q58 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin p.R × Fin ρ.2 ≃ Fin (p.R * ρ.2)) (fun ρ => weave j ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty g.J) q56 q57
      let q59 := hpFull q58
      have q60 := @big._proof_3 D g p
      let q61 : (Gauge D) := { theta := g.theta, unit := q49, arch := q50, J := std p.R * g.J, port := hpSub q54 q59, fits := q60 }
      let q62 := HP D.S (HFin q61.J)
      have q63 := @index._proof_1 D q61
      let q64 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Fin ρ.2)) (fun ρ => ρ.1.1.2 → ℕ) (fun ρ i => (ρ.2.get i).val) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port ρ.1.2
        (Fin ρ.2)) q62 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S) q61.J) q61.port) (Arr D.S (fixed ℕ)) q63
      have q117 := fun (q1 : ShelfModel.Stage) => have q115 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Fin p.R)) _ (fun i => Fin p.R) q5 (@Transfer.tr_std q1 Type (Fin p.R)) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q6 :);
        have q113 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Port (q2 (q8.run i)) (Fin p.R)) (q10 : Rep q8.stage p.port q9) => have q111 := (fun (q11 : Reidx q8.stage) (q12 : (i : ShelfModel.Sample) → q2 (q8.run (q11.run i)))
        (q13 : Rep q11.stage x q12) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q8.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q8) q11) :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => Fin p.R) q16 (@Transfer.tr_std q11.stage Type (Fin p.R)) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q15 _ p.port _ (fun i =>
        q9 (q11.run i)) q17 (Rep.reidx q10 q11) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 D.S q14 p.port) _ q18 :); have q20 := (@Transfer.Prog.models_push q11.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        ρ.1.2 → ρ.2) (Arr D.S q14) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S) q14) (block p) (fun i => ⟨⟨PUnit.unit, q2 (q8.run
        (q11.run i))⟩, Fin p.R⟩) (fun i => (q9 (q11.run i)).get) q17 q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ x _ q12 q20 q13 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S q14
        (block p) x) _ q21 :); have q23 := (Transfer.tr_eq _ _ (ieval (block p) x) _ _ _ q22 (@Transfer.tr_std q11.stage (Fin p.R) j) :); have q109 := (fun (q24 : Reidx q11.stage) (q25 : ∀ (i : ShelfModel.Sample), ¬(q9 (q11.run
        (q24.run i))).get (q12 (q24.run i)) = j) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q8.run (q11.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q8) q11) q24) :); have q107 := (fun (q26 : ShelfModel.Sample → ℕ) (q27 : Rep q24.stage g.J q26) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q26
        (@Transfer.Prog.models_empty q24.stage) q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin g.J) _ (fun i => Fin (q26 i)) q28 q30 :);
        have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q31 :); have q105 := (fun (q33 : Reidx q24.stage) (q34 : (i : ShelfModel.Sample) → Port (q2 (q8.run (q11.run (q24.run (q33.run i))))) (Fin (q26 (q33.run i))))
        (q35 : Rep q33.stage g.port q34) => have q36 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q11) q24) q33 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q8.run (q11.run (q24.run
        (q33.run i))))) (@Transfer.Prog.models_empty q33.stage) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => Fin p.R) q37 (@Transfer.tr_std q33.stage Type (Fin p.R)) :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q26 (q33.run i)) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q27 q33) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin g.J) _ (fun i => Fin (q26 (q33.run i))) q38 q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) q15 _ p.port _
        (fun i => q9 (q11.run (q24.run (q33.run i)))) q41 (@Rep.reidx _ _ _ p.port _ (@Rep.reidx _ _ _ p.port _ (Rep.reidx q10 q11) q24) q33) :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.1.1.2 ρ.1.2) q43 _ g.port _ q34 q42 q35 :); have q45 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q44 :); have q103 := (fun (q46 : Reidx q33.stage) (q47 : ∀ (i : ShelfModel.Sample), Port.Orth (q9
        (q11.run (q24.run (q33.run (q46.run i))))) (q34 (q46.run i))) => have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q26 (q33.run (q46.run i))) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx
        (Rep.reidx q27 q33) q46) :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (std p.R) g.J) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q46.stage) (@Transfer.tr_std _ ℕ _)) (Rep.reidx (Rep.reidx q27 q33) q46)) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q8.run (q11.run (q24.run (q33.run
        (q46.run i)))))) (@Transfer.Prog.models_empty q46.stage) (@Rep.reidx _ q4 _ D.S _ q36 q46) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q61.J _ (fun i => p.R * q26 (q33.run (q46.run i))) q66 q65 :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => Fin p.R) (@Transfer.Prog.models_empty q46.stage) (@Transfer.tr_std q46.stage Type (Fin p.R)) :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ (HFin g.J) _ (fun i => Fin (q26 (q33.run (q46.run i)))) q68 (@Transfer.Prog.rep_readType _ _ _ _ _ q48) :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q69 :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q8.run (q11.run (q24.run (q33.run (q46.run i)))))) (@Transfer.Prog.models_empty q46.stage) (@Rep.reidx _ q4 _ D.S _ q36 q46) :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q51 _ (fun i => Fin p.R × Fin (q26 (q33.run (q46.run i)))) q71 q70 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q52 _ (fun i => Fin (p.R * q26
        (q33.run (q46.run i)))) q72 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q46.stage) q65)) :); have q74 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q14 _ (fun i => Fin p.R) q71 (@Transfer.tr_std q46.stage Type (Fin p.R)) :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q48 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
        (HFin g.J) _ (fun i => Fin (q26 (q33.run (q46.run i)))) q74 q75 :); have q77 := (Rep.reidx (@Rep.reidx _ _ _ p.port _ (@Rep.reidx _ _ _ p.port _ (Rep.reidx q10 q11) q24) q33) q46 :); have q78 := (Transfer.Prog.models_push _
        (fun ρ => Port ρ.1.1.2 ρ.1.2) q15 _ p.port _ (fun i => q9 (q11.run (q24.run (q33.run (q46.run i))))) q76 q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.1.2 ρ.1.2) q43 _ g.port _ (fun i => q34 (q46.run i)) q78
        (@Rep.reidx _ _ _ g.port q34 q35 q46) :); have q80 := (@Transfer.Prog.models_assumeProof q46.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) × Port ρ.1.1.1.2 ρ.1.2) (fun ρ =>
        Port.Orth ρ.1.2 ρ.2) (hpOrth p.port g.port) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => Port ρ.1.1.1.2 ρ.1.2) q43 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) q15 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S) q14) (HFin g.J)) p.port) g.port) q53 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q11.run (q24.run (q33.run (q46.run i)))))⟩, Fin p.R⟩, Fin (q26 (q33.run
        (q46.run i)))⟩, q9 (q11.run (q24.run (q33.run (q46.run i))))⟩, q34 (q46.run i)⟩) q47 q79 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (hpPair._proof_2 _ _ q53) _ q80 :); have q82 := (@Transfer.Prog.models_push q46.stage
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP D.S q51) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S) q51) q52) q54 (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q11.run (q24.run (q33.run (q46.run i)))))⟩, Fin p.R × Fin (q26 (q33.run (q46.run i)))⟩, Fin
        (p.R * q26 (q33.run (q46.run i)))⟩) (fun i => Port.pair (q9 (q11.run (q24.run (q33.run (q46.run i))))) (q34 (q46.run i)) (hpPair._proof_1 ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q11.run (q24.run (q33.run (q46.run i)))))⟩, Fin p.R⟩, Fin (q26
        (q33.run (q46.run i)))⟩, q9 (q11.run (q24.run (q33.run (q46.run i))))⟩, q34 (q46.run i)⟩, q47 i⟩)) q73 q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q51 _ (fun i => Fin p.R × Fin (q26 (q33.run (q46.run i))))
        (@Transfer.Prog.models_empty q46.stage) q70 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std p.R * g.J) _ (fun i => p.R * q26 (q33.run (q46.run i))) (@Transfer.Prog.models_empty q46.stage) q65 :);
        have q85 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q52 _ (fun i => Fin (p.R * q26 (q33.run (q46.run i)))) q83 q85 :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q26 (q33.run (q46.run i))) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx (Rep.reidx q27 q33) q46) :); have q88 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 ≃ ρ.2) q56 _ q58 _ (fun i => weave j (q26 (q33.run (q46.run i)))) q86 (Transfer.Prog.rep_read _ _ _ _ _ q57 _ q87) :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpFull._proof_1 q51 q52 q58) _ q88 :);
        have q90 := (@Transfer.Prog.models_push q46.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP q51 q52) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP D.S q51) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S) q51) q52) q54) q59 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q11.run (q24.run (q33.run (q46.run i)))))⟩, Fin p.R × Fin (q26 (q33.run (q46.run i)))⟩, Fin
        (p.R * q26 (q33.run (q46.run i)))⟩, Port.pair (q9 (q11.run (q24.run (q33.run (q46.run i))))) (q34 (q46.run i)) (hpPair._proof_1 ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q11.run (q24.run (q33.run (q46.run i)))))⟩, Fin p.R⟩, Fin (q26 (q33.run
        (q46.run i)))⟩, q9 (q11.run (q24.run (q33.run (q46.run i))))⟩, q34 (q46.run i)⟩, q47 i⟩)⟩) (fun i => Port.full (weave j (q26 (q33.run (q46.run i))))) q82 q89 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpSub._proof_1 D.S q51 q52 q54 q59) _ q90 :); have q92 := (@Transfer.Prog.models_push q46.stage ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port ρ.1.2 (Fin ρ.2)) q62 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ)
        (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S) q61.J) q61.port (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q11.run (q24.run (q33.run (q46.run i)))))⟩, p.R * q26 (q33.run (q46.run i))⟩) (fun i => Port.sub
        (Port.pair (q9 (q11.run (q24.run (q33.run (q46.run i))))) (q34 (q46.run i)) (hpPair._proof_1 ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q11.run (q24.run (q33.run (q46.run i)))))⟩, Fin p.R⟩, Fin (q26 (q33.run (q46.run i)))⟩, q9 (q11.run (q24.run
        (q33.run (q46.run i))))⟩, q34 (q46.run i)⟩, q47 i⟩)) (Port.full (weave j (q26 (q33.run (q46.run i)))))) q67 q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q71
        (@Transfer.tr_std q46.stage Type ℕ) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr D.S (fixed ℕ)) _ q64 _ (fun i i_1 => ((Port.sub (Port.pair (q9 (q11.run (q24.run (q33.run (q46.run i))))) (q34 (q46.run i))
        (hpPair._proof_1 ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q11.run (q24.run (q33.run (q46.run i)))))⟩, Fin p.R⟩, Fin (q26 (q33.run (q46.run i)))⟩, q9 (q11.run (q24.run (q33.run (q46.run i))))⟩, q34 (q46.run i)⟩, q47 i⟩)) (Port.full (weave j
        (q26 (q33.run (q46.run i)))))).get i_1).val) q93 (Transfer.Prog.rep_read _ _ _ _ _ q63 _ q92) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ x _ (fun i => q12 (q24.run (q33.run (q46.run i)))) q94
        (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q12 q13 q24) q33) q46) :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S (fixed ℕ) q64 x) _ q95 :); have q97 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ (ieval q64 x) _ (fun i => ((Port.sub (Port.pair (q9 (q11.run (q24.run (q33.run (q46.run i))))) (q34 (q46.run i)) (hpPair._proof_1 ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q11.run (q24.run (q33.run
        (q46.run i)))))⟩, Fin p.R⟩, Fin (q26 (q33.run (q46.run i)))⟩, q9 (q11.run (q24.run (q33.run (q46.run i))))⟩, q34 (q46.run i)⟩, q47 i⟩)) (Port.full (weave j (q26 (q33.run (q46.run i)))))).get (q12 (q24.run (q33.run
        (q46.run i))))).val) q48 q96 :); have q98 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q97 :); have q101 := (fun (q99 : ShelfModel.Sample) => q0 _ _ (q25 (q33.run (q46.run q99))) _ _ (q47 q99) :);
        (Transfer.doneBase q46.stage _ (Transfer.finish _ _ q98 q101) :) :); (Transfer.dischargeProof _ _ _ (id (@orth D g p)) _ q45 q103 :) :); (Transfer.discharge _ _ (HP D.S (HFin g.J)) _ _ q32 q105 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24.stage Type ℕ) q107 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not _ _ q23) q109 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q8) q111 :) :);
        (Transfer.discharge _ _ (HP D.S (fixed (Fin p.R))) _ _ q7 q113 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q115 :)
      exact Transfer.doneClose _ _ q117); clear x h; intro capture capture x h capture capture capture)
  simp [Port.sub,Port.pair,Port.full,weave_val]
  apply le_add_left
  apply Nat.le_mul_of_pos_left
  simpa [Fin.pos_iff_ne_zero,← Equiv.eq_symm_apply] using h

set_option maxHeartbeats 4000000 in
theorem hi_in {x} (h : p.block x = std j) :
    (p.hi j r).level x = r.l (hpGet g.port x) := by
  unfold Layer.level hi clip depth Ramp.l Ramp.bands
  (suffices q0 : ∀ (capture : Type) (capture_1 : Port capture (Fin p.1)) {x : capture}, capture_1.get x = j → ∀ (capture_2 capture_3 : ℕ) (capture_4 : Port capture (Fin capture_3)), Eq (α := ℕ) (((fun (v : Option Stamp) => Option.elim v
     (OfNat.ofNat (nat_lit 0)) fun (t : Stamp) => Stamp.m t capture_2) ∘ Function.comp (β := Fin p.R × Fin r.N) (Layer.t
     (s := r.slot) { block := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.1)) × (ρ.1.2 → Fin r.N)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.1)) × (ρ.1.2 → Fin r.N)) =>
                       ρ.1.1.2 → Fin p.R × Fin r.N) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.1)) × (ρ.1.2 → Fin r.N)) (x : ρ.1.1.2) => (Port.get ρ.1.2 x, ρ.2 x)) (Transfer.Prog.push
                       ((ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.1)) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.1)) => ρ.1.2 → Fin r.N) (Arr D.S (fixed (Fin r.N))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun
                       (ρ : (_ : PUnit.{1}) × Type) => Port ρ.2 (Fin p.1)) (HP D.S (fixed (Fin p.1))) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.5) p.3) (icomp
                       (bucket r.N g.J) (hpGet g.port))) (Arr D.S (fixed (Fin p.R × Fin r.N))) (clip._proof_1 p (icomp (bucket r.N g.J) (hpGet g.port))), t := fun (a : Fin p.R × Fin r.N) =>
                       if a.1 = j then r.thinner a.2 else some r.slot, thin := fun (a : Fin p.R × Fin r.N) (v : Stamp) (e : (if a.1 = j then r.thinner a.2 else some r.slot) = some v) =>
                       clip._proof_2 p j r.thinner r.thin a v e : Layer D r.slot (Fin p.R × Fin r.N) }) fun (x : capture) => (capture_1.get x, (bucketStd r.N capture_3 ∘ capture_4.get) x)) x) ((fun (j : Fin capture_3) => Option.elim
     (r.thinner (bucketStd r.N capture_3 j)) (OfNat.ofNat (nat_lit 0)) fun (s : Stamp) => Stamp.m s capture_2) (capture_4.get x)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q11 := HP D.S (fixed (Fin p.R))
      have q15 := @ieval._proof_1 D.S (fixed (Fin p.R)) (block p) x
      let q37 := Arr D.S (fixed (Fin r.N))
      let q38 := HFin g.J
      have q39 := @pos D g r
      let q40 := bucket r.N g.J
      let q41 := hpGet g.port
      let q42 := icomp q40 q41
      let q43 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.R)) (fun ρ => ρ.1.2 → Fin r.N) q37 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Port ρ.2 (Fin p.R)) q11 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty D.S) p.port) q42
      let q44 := Arr D.S (fixed (Fin p.R × Fin r.N))
      have q72 := fun (q45 : ShelfModel.Stage) => have q70 := (fun (q46 : ShelfModel.Sample → Type) (q47 : Rep q45 D.S q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q46 (@Transfer.Prog.models_empty q45) q47 :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Fin p.R)) _ (fun i => Fin p.R) q48 (@Transfer.tr_std q45 Type (Fin p.R)) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q49 :);
        have q69 := (fun (q51 : Reidx q45) (q52 : (i : ShelfModel.Sample) → Port (q46 (q51.run i)) (Fin p.R)) (q53 : Rep q51.stage p.port q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q46 (q51.run i))
        (@Transfer.Prog.models_empty q51.stage) (Rep.reidx q47 q51) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Fin r.N)) _ (fun i => Fin r.N) q54 (@Transfer.tr_std q51.stage Type (Fin r.N)) :);
        have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q55 :); have q68 := (fun (q57 : Reidx q51.stage) (q58 : (i : ShelfModel.Sample) → q46 (q51.run (q57.run i)) → Fin r.N) (q59 : Rep q57.stage q42 q58) =>
        have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q46 (q51.run (q57.run i))) (@Transfer.Prog.models_empty q57.stage) (Rep.reidx (Rep.reidx q47 q51) q57) :); have q61 := (Transfer.Prog.models_push _
        (fun ρ => Port ρ.2 (Fin p.R)) q11 _ p.port _ (fun i => q52 (q57.run i)) q60 (Rep.reidx q53 q57) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Fin r.N) q37 _ q42 _ q58 q61 q59 :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q46 (q51.run (q57.run i))) (@Transfer.Prog.models_empty q57.stage) (Rep.reidx (Rep.reidx q47 q51) q57) :); have q64 := (@Transfer.tr_std q57.stage Type
        (Fin p.R × Fin r.N) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Fin p.R × Fin r.N)) _ (fun i => Fin p.R × Fin r.N) q63 q64 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q65 :); have q67 := (@Transfer.Prog.fits q57.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.R)) × (ρ.1.2 → Fin r.N)) (fun ρ => ρ.1.1.2 → Fin p.R × Fin r.N) (fun ρ x => (ρ.1.2.get x, ρ.2 x)) q43 q44
        (fun i => ⟨⟨⟨PUnit.unit, q46 (q51.run (q57.run i))⟩, q52 (q57.run i)⟩, q58 i⟩) q62 q66 :); (Transfer.doneBase q57.stage _ q67 :) :); (Transfer.discharge _ _ q37 _ _ q56 q68 :) :); (Transfer.discharge _ _ q11 _ _ q50 q69 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q45 (Type 1) Type) q70 :)
      have q73 := Transfer.doneClose _ _ q72
      let q74 := some r.slot
      have q84 := @Eq.refl (Option Stamp) q74
      have q85 := fun (q82 : q74 = q74) (q83 : q82 ≍ q84) => Stamp.Thin.refl r.slot
      have q95 := fun (q75 : Fin p.R × Fin r.N) (q76 : Stamp) (q77 : (if q75.1 = j then r.thinner q75.2 else q74) = some q76) => have q90 := (fun (q78 : ¬q75.1 = j) => have q79 := (Eq.mp (@congrFun' _ Prop _ _ (@congrArg _ _ _ q74 Eq
        (@if_neg _ _ q78 _ _ q74)) _) q77 :); have q87 := (fun (q81 : q76 ≍ r.slot) => @Eq.ndrec Stamp r.slot (fun v => ∀ (e : q74 = some v), e ≍ q84 → Stamp.Thin v r.slot) q85 q76 (Eq.symm (eq_of_heq q81)) q79 :); have q88 := (fun
        (q80 : some q76 = q74) => Option.some.noConfusion q80 q87 :); (@Eq.casesOn (Option Stamp) q74 (fun a t => some q76 = a → q79 ≍ t → Stamp.Thin q76 r.slot) (some q76) q79 q88 rfl (HEq.refl q79) :) :); have q93 := (fun
        (q91 : q75.1 = j) => have q92 := (Eq.mp (@congrFun' _ Prop _ _ (@congrArg _ _ _ _ Eq (@if_pos _ _ q91 _ _ q74)) _) q77 :); (thin _ _ _ q92 :) :);
        (@Decidable.casesOn (q75.1 = j) (fun x => Stamp.Thin q76 r.slot) (instDecidableEqFin p.R q75.1 j) q90 q93 :)
      let q96 : (Layer D r.slot (Fin p.R × Fin r.N)) := { block := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.R)) × (ρ.1.2 → Fin r.N)) (fun ρ => ρ.1.1.2 → Fin p.R × Fin r.N) (fun ρ x =>
                                                            (ρ.1.2.get x, ρ.2 x)) q43 q44 q73, t := fun a => if a.1 = j then r.thinner a.2 else q74, thin := q95 }
      let q97 := Arr (fixed (Option Stamp)) (fixed ℕ)
      have q98 := depth._proof_1 D
      let q99 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Option Stamp → ℕ) (fun ρ v => Option.elim v 0 fun t => Stamp.m t ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty D.n) q97 q98
      let q100 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × (Option Stamp → ℕ)) (fun ρ => ρ.1.2 → Fin p.R × Fin r.N) q44 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Option Stamp → ℕ) q97
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S) q99) q96.block
      have q101 := @Layer.level._proof_1 D r.slot (Fin p.R × Fin r.N) q96
      let q102 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × (Option Stamp → ℕ)) × (ρ.1.2 → Fin p.R × Fin r.N)) (fun ρ => ρ.1.1.2 → ℕ) (fun ρ => ρ.1.2 ∘ q96.t ∘ ρ.2) q100 (Arr D.S (fixed ℕ)) q101
      have q107 := @icomp._proof_1 D.S q38 (fixed (Fin r.N)) q40 q41
      have q124 := @l._proof_2 D g r
      let q125 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → ℕ) (fun ρ j => Option.elim (r.thinner (bucketStd r.N ρ.1.2 j)) 0 fun s => Stamp.m s ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
        (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty g.J) D.n) (Arr q38 (fixed ℕ)) q124
      let q126 := ieval q41 x
      have q152 := fun (q1 : ShelfModel.Stage) => have q150 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Fin p.R)) _ (fun i => Fin p.R) q5 (@Transfer.tr_std q1 Type (Fin p.R)) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q6 :);
        have q149 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Port (q2 (q8.run i)) (Fin p.R)) (q10 : Rep q8.stage p.port q9) => have q147 := (fun (q12 : Reidx q8.stage) (q13 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run i)))
        (q14 : Rep q12.stage x q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q8.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q8) q12) :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Fin p.R)) _ (fun i => Fin p.R) q16 (@Transfer.tr_std q12.stage Type (Fin p.R)) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP D.S
        (fixed (Fin p.R))) _ p.port _ (fun i => q9 (q12.run i)) q17 (Rep.reidx q10 q12) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 D.S (fixed (Fin p.R)) p.port) _ q18 :);
        have q20 := (@Transfer.Prog.models_push q12.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr D.S (fixed (Fin p.R))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S) (fixed (Fin p.R))) (block p) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q12.run i))⟩, Fin p.R⟩) (fun i => (q9 (q12.run i)).get) q17 q19 :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ x _ q13 q20 q14 :); have q22 := (Transfer.tr_eq _ _ (ieval (block p) x) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q21) (@Transfer.tr_std q12.stage
        (Fin p.R) j) :); have q146 := (fun (q23 : Reidx q12.stage) (q24 : ∀ (i : ShelfModel.Sample), (q9 (q12.run (q23.run i))).get (q13 (q23.run i)) = j) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2
        (q8.run (q12.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q12) q23) :); have q144 := (fun (q25 : ShelfModel.Sample → ℕ) (q26 : Rep q23.stage D.n q25) => have q142 := (fun
        (q27 : ShelfModel.Sample → ℕ) (q28 : Rep q23.stage g.J q27) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q27 (@Transfer.Prog.models_empty q23.stage) q28 :); have q31 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin g.J) _ (fun i => Fin (q27 i)) q29 q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q32 :);
        have q140 := (fun (q34 : Reidx q23.stage) (q35 : (i : ShelfModel.Sample) → Port (q2 (q8.run (q12.run (q23.run (q34.run i))))) (Fin (q27 (q34.run i)))) (q36 : Rep q34.stage g.port q35) => have q103 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q8) q12) q23) q34 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q8.run (q12.run (q23.run (q34.run i))))) (@Transfer.Prog.models_empty q34.stage) q103 :);
        have q105 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => q25 (q34.run i)) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx q26 q34) :); have q106 := (Transfer.Prog.models_push _ (fun ρ =>
        Option Stamp → ℕ) q97 _ q99 _ (fun i v => Option.elim v 0 fun t => Stamp.m t (q25 (q34.run i))) q104 (Transfer.Prog.rep_read _ _ _ _ _ q98 _ q105) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2
        (q8.run (q12.run (q23.run (q34.run i))))) (@Transfer.Prog.models_empty q34.stage) q103 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q27 (q34.run i)) (@Transfer.Prog.models_empty q34.stage)
        (Rep.reidx q28 q34) :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q38 _ (fun i => Fin (q27 (q34.run i))) q108 q110 :);
        have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Fin r.N)) _ (fun i => Fin r.N) q111 (@Transfer.tr_std q34.stage Type (Fin r.N)) :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _
        (@bucket._proof_1 _ q39 g.J) _ q109 :); have q114 := (@Transfer.Prog.models_push q34.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q38 (fixed (Fin r.N))) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S) q38) (fixed (Fin r.N))) q40 (fun i =>
        ⟨⟨⟨PUnit.unit, q2 (q8.run (q12.run (q23.run (q34.run i))))⟩, Fin (q27 (q34.run i))⟩, Fin r.N⟩) (fun i => bucketStd r.N (q27 (q34.run i))) q112 q113 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpGet._proof_1 D.S q38 g.port) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ q35 q111 q36) :); have q116 := (@Transfer.Prog.models_push q34.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ =>
        ρ.1.1.1.2 → ρ.1.1.2) (Arr D.S q38) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q38 (fixed (Fin r.N))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S) q38) (fixed (Fin r.N))) q40) q41 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q12.run
        (q23.run (q34.run i))))⟩, Fin (q27 (q34.run i))⟩, Fin r.N⟩, bucketStd r.N (q27 (q34.run i))⟩) (fun i => (q35 i).get) q114 q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.2 (Fin p.R)) q11 _ p.port _ (fun i => q9
        (q12.run (q23.run (q34.run i)))) q104 (@Rep.reidx _ q11 _ p.port _ (@Rep.reidx _ q11 _ p.port _ (Rep.reidx q10 q12) q23) q34) :); have q118 := (@Transfer.Prog.models_push q34.stage ((ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.R))
        (fun ρ => ρ.1.2 → Fin r.N) q37 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Port ρ.2 (Fin p.R)) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S) p.port) q42 (fun i => ⟨⟨PUnit.unit, q2 (q8.run
        (q12.run (q23.run (q34.run i))))⟩, q9 (q12.run (q23.run (q34.run i)))⟩) (fun i => bucketStd r.N (q27 (q34.run i)) ∘ (q35 i).get) q117 (Transfer.Prog.rep_read _ _ _ _ _ q107 _ q116) :); have q119 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → Fin p.R × Fin r.N) q44 _ q96.block _ (fun i x => ((q9 (q12.run (q23.run (q34.run i)))).get x, (bucketStd r.N (q27 (q34.run i)) ∘ (q35 i).get) x)) q106 (Transfer.Prog.rep_read _ _ _ _ _ q73 _ q118) :);
        have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q108 (@Transfer.tr_std q34.stage Type ℕ) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr D.S (fixed ℕ)) _ q102 _
        (fun i => (fun v => Option.elim v 0 fun t => Stamp.m t (q25 (q34.run i))) ∘ q96.t ∘ fun x => ((q9 (q12.run (q23.run (q34.run i)))).get x, (bucketStd r.N (q27 (q34.run i)) ∘ (q35 i).get) x)) q120
        (Transfer.Prog.rep_read _ _ _ q100 _ q101 _ q119) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ x _ (fun i => q13 (q23.run (q34.run i))) q121 (Rep.reidx (Rep.reidx q14 q23) q34) :);
        have q123 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S (fixed ℕ) q102 x) _ q122 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q38 _ (fun i => Fin (q27 (q34.run i)))
        (@Transfer.Prog.models_empty q34.stage) q110 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q127 (@Transfer.tr_std q34.stage Type ℕ) :); have q129 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q27 (q34.run i)) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx q28 q34) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => q25 (q34.run i)) q129
        (Rep.reidx q26 q34) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q38 (fixed ℕ)) _ q125 _ (fun i j => Option.elim (r.thinner (bucketStd r.N (q27 (q34.run i)) j)) 0 fun s => Stamp.m s (q25
        (q34.run i))) q128 (Transfer.Prog.rep_read _ _ _ _ _ q124 _ q130) :); have q132 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S q38 q41 x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ _
        (@Transfer.Prog.models_push _ _ _ _ _ q41 _ _ q111 q115) (Rep.reidx (Rep.reidx q14 q23) q34)) :); have q133 := (@Transfer.Prog.models_push q34.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q38
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q38 (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q38) (fixed ℕ)) q125) q126 (fun i => ⟨⟨⟨PUnit.unit, Fin (q27 (q34.run i))⟩, ℕ⟩, fun j => Option.elim (r.thinner (bucketStd r.N (q27 (q34.run i)) j)) 0 fun s => Stamp.m s (q25 (q34.run i))⟩) (fun i =>
        (q35 i).get (q13 (q23.run (q34.run i)))) q131 q132 :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q38 (fixed ℕ) q125 q126) _ q133 :); have q135 := (Transfer.tr_eq _ _ (ieval q102 x)
        (ieval q125 q126) _ _ q123 q134 :); have q138 := (fun (q136 : ShelfModel.Sample) => q0 _ _ (q24 (q34.run q136)) (q25 (q34.run q136)) (q27 (q34.run q136)) (q35 q136) :); (Transfer.doneBase q34.stage _
        (Transfer.finish _ _ q135 q138) :) :); (Transfer.discharge _ _ (HP D.S (HFin g.J)) _ _ q33 q140 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage Type ℕ) q142 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q23.stage Type ℕ) q144 :) :); (Transfer.dischargeProof _ _ _ h _ q22 q146 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q8) q147 :) :); (Transfer.discharge _ _ q11 _ _ q7 q149 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q150 :)
      exact Transfer.doneClose _ _ q152); clear x h; intro capture capture x h capture capture capture)
  simp [h]

set_option maxHeartbeats 4000000 in
theorem hi_out {x} (h : p.block x ≠ std j) :
    (p.hi j r).level x = r.order := by
  unfold Layer.level hi clip depth Ramp.order
  (suffices q0 : ∀ (capture : Type) (capture_1 : Port capture (Fin p.1)) {x : capture}, ¬capture_1.get x = j → ∀ (capture_2 : ℕ) (capture_3 : capture → Fin r.N), ((fun (v : Option Stamp) => Option.elim v (OfNat.ofNat (nat_lit 0)) fun
     (t : Stamp) => Stamp.m t capture_2) ∘ Layer.t (s := r.slot) { block := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.1)) × (ρ.1.2 → Fin r.N)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Port ρ.2
                                                                     (Fin p.1)) × (ρ.1.2 → Fin r.N)) => ρ.1.1.2 → Fin p.R × Fin r.N) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.1)) × (ρ.1.2 → Fin r.N)) (x : ρ.1.1.2) =>
                                                                     (Port.get ρ.1.2 x, ρ.2 x)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.1)) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.1)) =>
                                                                     ρ.1.2 → Fin r.N) (Arr D.S (fixed (Fin r.N))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Port ρ.2 (Fin p.1)) (HP D.S (fixed
                                                                     (Fin p.1))) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.5) p.3) (bands r)) (Arr D.S (fixed
                                                                     (Fin p.R × Fin r.N))) (clip._proof_1 p (bands r)), t := fun (a : Fin p.R × Fin r.N) => if a.1 = j then r.thinner a.2 else some r.slot, thin := fun (a : Fin p.R × Fin r.N)
                                                                     (v : Stamp) (e : (if a.1 = j then r.thinner a.2 else some r.slot) = some v) => clip._proof_2 p j r.thinner r.thin a v e : Layer D r.slot (Fin p.R × Fin r.N) } ∘ fun
     (x : capture) => (capture_1.get x, capture_3 x)) x = Stamp.m r.slot capture_2 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q10 := HP D.S (fixed (Fin p.R))
      have q14 := @ieval._proof_1 D.S (fixed (Fin p.R)) (block p) x
      let q32 := Arr D.S (fixed (Fin r.N))
      let q33 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.R)) (fun ρ => ρ.1.2 → Fin r.N) q32 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Port ρ.2 (Fin p.R)) q10 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) p.port) (bands r)
      let q34 := Arr D.S (fixed (Fin p.R × Fin r.N))
      have q62 := fun (q35 : ShelfModel.Stage) => have q60 := (fun (q36 : ShelfModel.Sample → Type) (q37 : Rep q35 D.S q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q36
        (@Transfer.Prog.models_empty q35) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Fin p.R)) _ (fun i => Fin p.R) q38 (@Transfer.tr_std q35 Type (Fin p.R)) :);
        have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q39 :); have q59 := (fun (q41 : Reidx q35) (q42 : (i : ShelfModel.Sample) → Port (q36 (q41.run i)) (Fin p.R)) (q43 : Rep q41.stage p.port q42) =>
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q36 (q41.run i)) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q37 q41) :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ (fixed (Fin r.N)) _ (fun i => Fin r.N) q44 (@Transfer.tr_std q41.stage Type (Fin r.N)) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q45 :); have q58 := (fun
        (q47 : Reidx q41.stage) (q48 : (i : ShelfModel.Sample) → q36 (q41.run (q47.run i)) → Fin r.N) (q49 : Rep q47.stage (bands r) q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _
        (fun i => q36 (q41.run (q47.run i))) (@Transfer.Prog.models_empty q47.stage) (Rep.reidx (Rep.reidx q37 q41) q47) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.2 (Fin p.R)) q10 _ p.port _ (fun i => q42
        (q47.run i)) q50 (Rep.reidx q43 q47) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Fin r.N) q32 _ (bands r) _ q48 q51 q49 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ D.S _ (fun i => q36 (q41.run (q47.run i))) (@Transfer.Prog.models_empty q47.stage) (Rep.reidx (Rep.reidx q37 q41) q47) :); have q54 := (@Transfer.tr_std q47.stage Type (Fin p.R × Fin r.N) :);
        have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Fin p.R × Fin r.N)) _ (fun i => Fin p.R × Fin r.N) q53 q54 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q55 :);
        have q57 := (@Transfer.Prog.fits q47.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.R)) × (ρ.1.2 → Fin r.N)) (fun ρ => ρ.1.1.2 → Fin p.R × Fin r.N) (fun ρ x => (ρ.1.2.get x, ρ.2 x)) q33 q34 (fun i => ⟨⟨⟨PUnit.unit, q36
        (q41.run (q47.run i))⟩, q42 (q47.run i)⟩, q48 i⟩) q52 q56 :); (Transfer.doneBase q47.stage _ q57 :) :); (Transfer.discharge _ _ q32 _ _ q46 q58 :) :); (Transfer.discharge _ _ q10 _ _ q40 q59 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 (Type 1) Type) q60 :)
      have q63 := Transfer.doneClose _ _ q62
      let q64 := some r.slot
      have q74 := @Eq.refl (Option Stamp) q64
      have q75 := fun (q72 : q64 = q64) (q73 : q72 ≍ q74) => Stamp.Thin.refl r.slot
      have q85 := fun (q65 : Fin p.R × Fin r.N) (q66 : Stamp) (q67 : (if q65.1 = j then r.thinner q65.2 else q64) = some q66) => have q80 := (fun (q68 : ¬q65.1 = j) => have q69 := (Eq.mp (@congrFun' _ Prop _ _ (@congrArg _ _ _ q64 Eq
        (@if_neg _ _ q68 _ _ q64)) _) q67 :); have q77 := (fun (q71 : q66 ≍ r.slot) => @Eq.ndrec Stamp r.slot (fun v => ∀ (e : q64 = some v), e ≍ q74 → Stamp.Thin v r.slot) q75 q66 (Eq.symm (eq_of_heq q71)) q69 :); have q78 := (fun
        (q70 : some q66 = q64) => Option.some.noConfusion q70 q77 :); (@Eq.casesOn (Option Stamp) q64 (fun a t => some q66 = a → q69 ≍ t → Stamp.Thin q66 r.slot) (some q66) q69 q78 rfl (HEq.refl q69) :) :); have q83 := (fun
        (q81 : q65.1 = j) => have q82 := (Eq.mp (@congrFun' _ Prop _ _ (@congrArg _ _ _ _ Eq (@if_pos _ _ q81 _ _ q64)) _) q67 :); (thin _ _ _ q82 :) :);
        (@Decidable.casesOn (q65.1 = j) (fun x => Stamp.Thin q66 r.slot) (instDecidableEqFin p.R q65.1 j) q80 q83 :)
      let q86 : (Layer D r.slot (Fin p.R × Fin r.N)) := { block := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.R)) × (ρ.1.2 → Fin r.N)) (fun ρ => ρ.1.1.2 → Fin p.R × Fin r.N) (fun ρ x =>
                                                            (ρ.1.2.get x, ρ.2 x)) q33 q34 q63, t := fun a => if a.1 = j then r.thinner a.2 else q64, thin := q85 }
      let q87 := Arr (fixed (Option Stamp)) (fixed ℕ)
      have q88 := depth._proof_1 D
      let q89 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Option Stamp → ℕ) (fun ρ v => Option.elim v 0 fun t => Stamp.m t ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty D.n) q87 q88
      let q90 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × (Option Stamp → ℕ)) (fun ρ => ρ.1.2 → Fin p.R × Fin r.N) q34 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Option Stamp → ℕ) q87
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) q89) q86.block
      have q91 := @Layer.level._proof_1 D r.slot (Fin p.R × Fin r.N) q86
      let q92 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × (Option Stamp → ℕ)) × (ρ.1.2 → Fin p.R × Fin r.N)) (fun ρ => ρ.1.1.2 → ℕ) (fun ρ => ρ.1.2 ∘ q86.t ∘ ρ.2) q90 (Arr D.S (fixed ℕ)) q91
      have q121 := fun (q1 : ShelfModel.Stage) => have q119 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Fin p.R)) _ (fun i => Fin p.R) q4 (@Transfer.tr_std q1 Type (Fin p.R)) :);
        have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q5 :); have q118 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Port (q2 (q7.run i)) (Fin p.R)) (q9 : Rep q7.stage p.port q8) => have q116 := (fun
        (q11 : Reidx q7.stage) (q12 : (i : ShelfModel.Sample) → q2 (q7.run (q11.run i))) (q13 : Rep q11.stage x q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run
        (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q7) q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Fin p.R)) _ (fun i => Fin p.R) q15
        (@Transfer.tr_std q11.stage Type (Fin p.R)) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP D.S (fixed (Fin p.R))) _ p.port _ (fun i => q8 (q11.run i)) q16 (Rep.reidx q9 q11) :);
        have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 D.S (fixed (Fin p.R)) p.port) _ q17 :); have q19 := (@Transfer.Prog.models_push q11.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr D.S (fixed
        (Fin p.R))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) (fixed (Fin p.R))) (block p)
        (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q11.run i))⟩, Fin p.R⟩) (fun i => (q8 (q11.run i)).get) q16 q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ x _ q12 q19 q13 :); have q21 := (Transfer.tr_eq _ _ (ieval
        (block p) x) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q20) (@Transfer.tr_std q11.stage (Fin p.R) j) :); have q114 := (fun (q22 : Reidx q11.stage) (q23 : ∀ (i : ShelfModel.Sample), ¬(q8 (q11.run (q22.run i))).get (q12
        (q22.run i)) = j) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run (q11.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q11) q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Fin r.N)) _ (fun i => Fin r.N) q26 (@Transfer.tr_std q22.stage Type (Fin r.N)) :);
        have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q112 := (fun (q24 : ShelfModel.Sample → ℕ) (q25 : Rep q22.stage D.n q24) => have q111 := (fun (q29 : Reidx q22.stage)
        (q30 : (i : ShelfModel.Sample) → q2 (q7.run (q11.run (q22.run (q29.run i)))) → Fin r.N) (q31 : Rep q29.stage (bands r) q30) => have q93 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q11) q22) q29 :);
        have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run (q11.run (q22.run (q29.run i))))) (@Transfer.Prog.models_empty q29.stage) q93 :);
        have q95 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => q24 (q29.run i)) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx q25 q29) :); have q96 := (Transfer.Prog.models_push _ (fun ρ =>
        Option Stamp → ℕ) q87 _ q89 _ (fun i v => Option.elim v 0 fun t => Stamp.m t (q24 (q29.run i))) q94 (Transfer.Prog.rep_read _ _ _ _ _ q88 _ q95) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.2
        (Fin p.R)) q10 _ p.port _ (fun i => q8 (q11.run (q22.run (q29.run i)))) q94 (@Rep.reidx _ q10 _ p.port _ (@Rep.reidx _ q10 _ p.port _ (Rep.reidx q9 q11) q22) q29) :); have q98 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → Fin r.N) q32 _ (bands r) _ q30 q97 q31 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Fin p.R × Fin r.N) q34 _ q86.block _ (fun i x => ((q8 (q11.run (q22.run (q29.run i)))).get x, q30 i x)) q96
        (Transfer.Prog.rep_read _ _ _ _ _ q63 _ q98) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run (q11.run (q22.run (q29.run i)))))
        (@Transfer.Prog.models_empty q29.stage) q93 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q100 (@Transfer.tr_std q29.stage Type ℕ) :);
        have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr D.S (fixed ℕ)) _ q92 _ (fun i => (fun v => Option.elim v 0 fun t => Stamp.m t (q24 (q29.run i))) ∘ q86.t ∘ fun x => ((q8 (q11.run (q22.run
        (q29.run i)))).get x, q30 i x)) q101 (Transfer.Prog.rep_read _ _ _ q90 _ q91 _ q99) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ x _ (fun i => q12 (q22.run (q29.run i))) q102 (Rep.reidx
        (Rep.reidx q13 q22) q29) :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S (fixed ℕ) q92 x) _ q103 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1 (std r.slot) D.n) _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q29.stage) (@Transfer.tr_std _ _ _)) (Rep.reidx q25 q29)) :); have q106 := (Transfer.tr_eq _ _
        (ieval q92 x) (Slot.m (std r.slot) D.n) _ _ q104 q105 :); have q109 := (fun (q107 : ShelfModel.Sample) => q0 _ _ (q23 (q29.run q107)) (q24 (q29.run q107)) (q30 q107) :); (Transfer.doneBase q29.stage _
        (Transfer.finish _ _ q106 q109) :) :); (Transfer.discharge _ _ q32 _ _ q28 q111 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22.stage Type ℕ) q112 :) :); (Transfer.dischargeProof _ _ _ h _
        (Transfer.tr_not _ _ q21) q114 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q7) q116 :) :); (Transfer.discharge _ _ q10 _ _ q6 q118 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q119 :)
      exact Transfer.doneClose _ _ q121); clear x h; intro capture capture x h capture capture)
  simp [h]

private theorem tol :
    std (slack D) * r.order + 1 ≤ D.n * std r.delta := by
  have l : 1 ≺ (D.n : ℝˢ) := Fits.large D.S
  have hz := Ramp.slack_pos D
  have b : std (slack D) + 1 ≤ D.n * std (slack D * r.slot.t) := by
    have q : 0 < std (slack D * r.slot.t) := by (suffices q0 : 0 < slack D * r.slot.t from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                    have q2 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q1 (@Transfer.tr_std ShelfModel.Stage.first ℝ 0)
                                                    have q3 := @Transfer.tr_std ShelfModel.Stage.first ℝ (slack D * r.slot.t)
                                                    have q4 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std (slack D * r.slot.t)) _ (fun i => slack D * r.slot.t) q2 q3
                                                    have q5 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q4
                                                    exact Transfer.finish _ _ q5 (fun (q6 : ShelfModel.Sample) => q0))); exact mul_pos hz r.slot.t_pos
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 : (Hy ℝ) := hnatCast D.n
     let qq3 := std (slack D * r.slot.t)
     let qq4 := qq2 * qq3
     have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
     have qq9 := fun (qq5 : Tropic.Good qq7 false false qq3) => @Iff.mp (0 < qq3) (¬Tropic.Good qq7 true true qq3) (Tropic.Op.ltNot qq7 (Tropic.Step.zero qq7) qq3) q (Tropic.Step.of_zero qq7 qq3 true qq5)
     let qq10 := Tropic.Step.two qq7
     let qq11 := Tropic.Step.one qq7
     have qq12 := Tropic.Step.cmp_link qq7 qq10 qq3 qq11 (@And.left _ _ (@trop_std _)) qq9
     have qq13 := @Iff.mp _ (¬Tropic.Cmp qq7 qq10 qq2 qq11) (@Iff.refl _) l
     have qq14 := Tropic.Step.prod_nz qq7 qq2 qq3 qq4 rfl (Tropic.Step.cmp_z _ _ _ _ qq13) qq9
     let qq15 := Tropic.Op.sub qq7 (std (slack D) + 1) qq4
     let qq16 : (Tropic.Basis qq7) := { base := 13, env := Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq11) (Tropic.fork qq7 1 (fun h => qq2) fun h => qq3)) (Tropic.fork qq7 4 (Tropic.fork qq7 3 (fun h => qq4) fun h => std (slack D))
       (Tropic.fork qq7 5 (fun h => std (slack D) + 1) fun h => qq15)) }
     have qq17 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq7 qq16 1 qq2 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq16 2 qq3 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq16 3 qq4 13 rfl rfl) (@Eq.refl (Hy ℝ) qq4) qq14
     have qq18 := Tropic.Mag.ofUnit _ _ qq10 _ (Tropic.Mag.negUnit _ _ _ qq17)
     have qq19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ qq10 _ (@Tropic.Mag.ofOne qq7 _ _ (@Tropic.spot_intro qq7 _ 0 qq11 13 rfl rfl))) _ qq18
     have qq20 := Tropic.spot_intro qq7 qq16 4 (std (slack D)) 13 rfl rfl
     have qq22 := Tropic.spot_intro qq7 qq16 5 (std (slack D) + 1) 13 rfl rfl
     have qq23 := Tropic.Lin.radd _ _ _ _ qq20 _ _ (Tropic.spot_intro qq7 qq16 0 qq11 13 rfl rfl) _ _ qq22 rfl
     have qq24 := Tropic.Lin.rzPlus _ _ _ qq23 _ (@Tropic.Lin.rzNeg qq7 qq16 _ (@Tropic.Lin.radd qq7 qq16 qq15 _ (@Tropic.spot_intro qq7 qq16 6 qq15 13 rfl rfl) qq4 _ (Tropic.spot_intro qq7 qq16 3 qq4 13 rfl rfl) _ _ qq22
       (@Tropic.Op.subRow qq7 _ qq4)))
     have qq26 := Tropic.Mag.weak _ _ _ qq10 _ _ (Tropic.spot_intro qq7 qq16 0 qq11 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq16 2 qq3 13 rfl rfl) (@Tropic.Op.orElim _ _ (@And.right _ _ (@trop_std _)) qq9) qq12 (Tropic.Mag.rootMark qq7 qq10)
     have qq30 := fun (qq25 : Tropic.Cmp qq7 qq10 qq4 qq11) => have qq27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq16 3 qq4 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq16 0 qq11 13 rfl rfl) qq25 qq14
       (Tropic.Mag.rootMark qq7 qq10) :); have qq28 := (Tropic.Mag.plus _ _ _ _ qq19 _ (Tropic.Mag.plus _ _ _ _ qq26 _ qq27) :); have qq29 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq16 0 qq11 13 rfl rfl) _ _
       (Tropic.spot_intro qq7 qq16 1 qq2 13 rfl rfl) qq13 qq12 _ qq28 (@Tropic.checked qq7 qq16 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ qq29 :)
     have qq31 := Tropic.Lin.ofSmall qq7 qq16 true qq4 true qq11 (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro qq7 qq16 0 qq11 13 rfl rfl) qq30
     have qq32 := Tropic.Lin.plus qq7 qq16 true qq4 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))))) (Tropic.Lin.ofZero _ _ true qq4 _ qq24)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) qq31
     have qq42 := fun (qq40 : ¬Tropic.Good qq7 true false qq3) => @Iff.mp (0 < qq3) (¬Tropic.Good qq7 true true qq3) (Tropic.Op.ltNot qq7 (Tropic.Step.zero qq7) qq3) q (Tropic.Step.sign_cover _ _ qq40)
     have qq43 := Tropic.Step.prod_sign qq7 qq2 qq3 qq4 rfl false false (trop_hnatCast D.n) (Classical.byContradiction qq42)
     have qq45 := fun (qq39 : Tropic.Good qq7 true true qq4) => Tropic.Step.prod_nz qq7 qq2 qq3 qq4 rfl (Tropic.Step.cmp_z _ _ _ _ qq13) qq9 (Tropic.Step.sign_zero _ _ qq43 qq39)
     have qq51 := Tropic.checked qq7 qq16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
     have qq53 := fun (qq1 : ¬std (slack D) + 1 ≤ qq4) => have qq36 := (fun (qq34 : ¬Tropic.Good qq7 true false qq15) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub qq7 _ qq4) (@Tropic.Step.sign_cover qq7 qq15 qq34)) :);
       have qq37 := (Tropic.Lin.ofGood qq7 qq16 true qq4 false qq15 (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.spot_intro qq7 qq16 6 qq15 13 rfl rfl) (Classical.byContradiction qq36) :); have qq47 := (fun (qq21 : ¬Tropic.Promo qq7 true qq4
       (std (slack D))) => have qq33 := (Tropic.Lin.ofNotPromo qq7 qq16 qq4 true (std (slack D)) (Tropic.Pack.spot (Nat.pow 13 4)) qq20 qq21 :); have qq38 := (Tropic.Lin.plus qq7 qq16 true qq4 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 4))) qq33 (Tropic.Pack.spot (Nat.pow 13 6)) qq37 :); (Tropic.Lin.finish qq7 qq16 true qq4 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro qq7 qq16 3 qq4 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 4))) (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Lin.plus _ _ _ _ _ qq32 _ qq38) 0 (@Tropic.checked qq7 qq16 _ 13 rfl rfl) qq45 :) :); have qq48 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq47) :);
       have qq49 := (Tropic.Mag.weak _ _ _ qq10 _ _ qq20 _ _ (Tropic.spot_intro qq7 qq16 0 qq11 13 rfl rfl) (And.left (trop_std (slack D))) (Tropic.Step.cmp_link _ qq10 _ _ qq48 qq14) (Tropic.Mag.rootMark qq7 qq10) :);
       have qq50 := (Tropic.Mag.plus _ _ _ _ qq49 _ (@Tropic.Mag.plus qq7 qq16 qq10 _ qq26 _ (@Tropic.Mag.weak qq7 qq16 qq10 qq10 qq4 _ (Tropic.spot_intro qq7 qq16 3 qq4 13 rfl rfl) _ _ qq20 qq48 qq14 (Tropic.Mag.rootMark qq7 qq10))) :);
       have qq52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq16 0 qq11 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq16 1 qq2 13 rfl rfl) qq13 qq12 _ (Tropic.Mag.plus _ _ _ _ qq19 _ qq50) qq51 :); (Tropic.Mag.finish _ _ qq52 :)
     exact Classical.byContradiction qq53)
  unfold Ramp.order Ramp.delta
  (suffices q0 : ∀ (capture : ℕ), slack D + 1 ≤ Nat.cast capture * (slack D * r.slot.t) → slack D * Nat.cast (Stamp.m r.slot capture) + 1 ≤ Nat.cast capture * (2 * slack D * r.slot.t) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := std (slack D)
      let q6 := fixed ℝ
      let q8 : (Hy ℝ) := hnatCast D.n
      let q9 := std (slack D * r.slot.t)
      let q19 := Slot.m (std r.slot) D.n
      let q20 : (Hy ℝ) := hnatCast q19
      let q21 := q4 * q20
      let q32 := std (2 * slack D * r.slot.t)
      have q43 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q4 1) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q4 _ _
        (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ _)) (@Transfer.tr_std q1 ℝ _)) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (q4 + 1) _ (fun i => slack D + 1) (@Transfer.Prog.models_empty q1) q5 :);
        have q41 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 D.n q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast D.n) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q8 _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q6 _ q9 _ (fun i => slack D * r.slot.t) q12 (@Transfer.tr_std q1 ℝ (slack D * r.slot.t)) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q8 q9) _ q13 :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (q8 * q9) _ (fun i => Nat.cast (q2 i) * (slack D * r.slot.t)) q7 q14 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q40 := (fun
        (q17 : Reidx q1) (q18 : ∀ (i : ShelfModel.Sample), slack D + 1 ≤ Nat.cast (q2 (q17.run i)) * (slack D * r.slot.t)) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q4 _ (fun i => slack D)
        (@Transfer.Prog.models_empty q17.stage) (@Transfer.tr_std q17.stage ℝ (slack D)) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1 (std r.slot) D.n) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q17.stage) (@Transfer.tr_std _ _ _)) (@Rep.reidx q1 _ _ D.n q2 q3 q17)) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q19 _
        (fun i => Stamp.m r.slot (q2 (q17.run i))) (@Transfer.Prog.models_empty q17.stage) q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q19) _ q24 :); have q26 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q6 _ q20 _ (fun i => Nat.cast (Stamp.m r.slot (q2 (q17.run i)))) q22 q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q4 q20) _ q26 :); have q28 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q6 _ q21 _ (fun i => slack D * Nat.cast (Stamp.m r.slot (q2 (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 1 _ (fun i => 1) q28
        (@Transfer.tr_std q17.stage ℝ 1) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q21 1) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (q21 + 1) _ (fun i =>
        slack D * Nat.cast (Stamp.m r.slot (q2 (q17.run i))) + 1) (@Transfer.Prog.models_empty q17.stage) q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q8 _ (fun i => Nat.cast (q2 (q17.run i)))
        (@Transfer.Prog.models_empty q17.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (@hnatCast._proof_1 ℝ Real.instNatCast D.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q17.stage)
        (@Rep.reidx q1 _ _ D.n q2 q3 q17))) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q32 _ (fun i => 2 * slack D * r.slot.t) q33 (@Transfer.tr_std _ ℝ _) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q8 q32) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (q8 * q32) _ (fun i => Nat.cast (q2 (q17.run i)) * (2 * slack D * r.slot.t)) q31 q35 :);
        have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q36 :); have q39 := (Transfer.finish _ _ q37 (fun (q38 : ShelfModel.Sample) => q0 _ (q18 q38)) :); (Transfer.doneBase q17.stage _ q39 :) :);
        (Transfer.dischargeProof _ _ _ b _ q16 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q41 :)
      exact Transfer.doneClose _ _ q43); clear b; intro capture b)
  unfold OAI.NumberTheory.RankCircuits.Square.Stamp.m
  apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one
    (mul_nonneg (Nat.cast_nonneg _) r.slot.t_pos.le)).le hz.le) _)
  linarith

private theorem drop (n : ℕ) (t : Option Stamp) (d η : ℝ) (h : η + 1 ≤ n * d) :
    let a := (Fee.shorten d t).elim 0 (fun s => s.m n)
    a = 0 ∨ a + η ≤ ((t.elim 0 (fun s => s.m n) : ℕ) : ℝ) := by
  cases t with
  | none => exact Or.inl rfl
  | some s =>
    rw [Fee.shorten]
    split
    · right
      change (⌈(n:ℝ)*(s.t-d)⌉₊ : ℝ) + η ≤ (⌈(n:ℝ)*s.t⌉₊ : ℝ)
      have : 0 ≤ s.t - d := by linarith
      linarith [Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n) this), Nat.le_ceil ((n:ℝ)*s.t)]
    · exact Or.inl rfl

set_option maxHeartbeats 4000000 in
theorem lo_in {x} (h : p.block x = std j) :
    (p.lo j r).level x = 0 ∨ (p.lo j r).level x + std (slack D) * r.order ≤
      (r.l (hpGet g.port x) : ℝˢ) := by
  have b := tol r
  unfold Layer.level lo clip depth Ramp.l Ramp.bands Ramp.wider
  (suffices q0 : ∀ (capture : ℕ), ∀ (x10 : ℕ), (slack D * Nat.cast capture + 1 ≤ Nat.cast x10 * delta r) → ∀ (x12 : Type), ∀ (x13 : Port x12 (Fin p.1)), ∀ {x14 : x12}, (x13.get x14 = j) → ∀ (x16 : ℕ), ∀ (x17 : Port x12 (Fin x16)), @Or
     (@Eq ℕ (@Function.comp x12 (Option Stamp) ℕ (fun v => Option.elim v 0 fun t => Stamp.m t x10) (@Function.comp x12 (Fin p.R × Fin r.N) (Option Stamp) (@Layer.t D r.slot (Fin p.R × Fin r.N)
     ({ block := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.1)) × (ρ.1.2 → Fin r.N)) (fun ρ => ρ.1.1.2 → Fin p.R × Fin r.N) (fun ρ x => (ρ.1.2.get x, ρ.2 x)) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.1)) (fun ρ => ρ.1.2 → Fin r.N) (Arr D.S (fixed (Fin r.N))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Port ρ.2 (Fin p.1)) (HP D.S (fixed (Fin p.1)))
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.5) p.3) (icomp (bucket r.N g.J) (hpGet g.port))) (Arr D.S (fixed (Fin p.R × Fin r.N))) (clip._proof_1 p (icomp (bucket r.N g.J)
          (hpGet g.port))), t := fun a => if a.1 = j then (Fee.shorten (delta r) ∘ r.thinner) a.2 else some r.slot, thin := fun a v e => clip._proof_2 p j (Fee.shorten (delta r) ∘ r.thinner) (thin_wider r) a v e })) (fun x =>
     (x13.get x, (bucketStd r.N x16 ∘ x17.get) x))) x14) (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0)) (@LE.le ℝ _ (@HAdd.hAdd ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Function.comp x12 (Option Stamp) ℕ (fun v => Option.elim v 0 fun t => Stamp.m t x10)
     (@Function.comp x12 (Fin p.R × Fin r.N) (Option Stamp) (@Layer.t D r.slot (Fin p.R × Fin r.N)
     ({ block := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.1)) × (ρ.1.2 → Fin r.N)) (fun ρ => ρ.1.1.2 → Fin p.R × Fin r.N) (fun ρ x => (ρ.1.2.get x, ρ.2 x)) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.1)) (fun ρ => ρ.1.2 → Fin r.N) (Arr D.S (fixed (Fin r.N))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Port ρ.2 (Fin p.1)) (HP D.S (fixed (Fin p.1)))
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.5) p.3) (icomp (bucket r.N g.J) (hpGet g.port))) (Arr D.S (fixed (Fin p.R × Fin r.N))) (clip._proof_1 p (icomp (bucket r.N g.J)
          (hpGet g.port))), t := fun a => if a.1 = j then (Fee.shorten (delta r) ∘ r.thinner) a.2 else some r.slot, thin := fun a v e => clip._proof_2 p j (Fee.shorten (delta r) ∘ r.thinner) (thin_wider r) a v e })) (fun x =>
     (x13.get x, (bucketStd r.N x16 ∘ x17.get) x))) x14)) (slack D * Nat.cast capture)) (Nat.cast ((fun j => Option.elim (r.thinner (bucketStd r.N x16 j)) 0 fun s => Stamp.m s x10) (x17.get x14)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 : (Hy ℝ) := hnatCast (order r)
      let q7 := std (slack D) * q6
      have q8 := @instMulHy._proof_1 ℝ Real.instMul (std (slack D)) q6
      let q9 := fixed ℝ
      have q18 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast D.n) (std (delta r))
      let q29 := GermKit.U.standard Type
      let q36 := HP D.S (fixed (Fin p.R))
      have q40 := @ieval._proof_1 D.S (fixed (Fin p.R)) (block p) x
      let q61 := Arr D.S (fixed (Fin r.N))
      let q62 := HFin g.J
      have q63 := @pos D g r
      let q64 := bucket r.N g.J
      let q65 := hpGet g.port
      let q66 := icomp q64 q65
      let q67 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.R)) (fun ρ => ρ.1.2 → Fin r.N) q61 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Port ρ.2 (Fin p.R)) q36 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q29 Transfer.Prog.empty D.S) p.port) q66
      let q68 := Arr D.S (fixed (Fin p.R × Fin r.N))
      have q96 := fun (q69 : ShelfModel.Stage) => have q94 := (fun (q70 : ShelfModel.Sample → Type) (q71 : Rep q69 D.S q70) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ D.S _ q70
        (@Transfer.Prog.models_empty q69) q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ (fixed (Fin p.R)) _ (fun i => Fin p.R) q72 (@Transfer.tr_std q69 Type (Fin p.R)) :); have q74 := (Transfer.Prog.rep_readType _
        (fun ρ => Port ρ.1.2 ρ.2) _ _ q73 :); have q93 := (fun (q75 : Reidx q69) (q76 : (i : ShelfModel.Sample) → Port (q70 (q75.run i)) (Fin p.R)) (q77 : Rep q75.stage p.port q76) => have q78 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q29 _ D.S _ (fun i => q70 (q75.run i)) (@Transfer.Prog.models_empty q75.stage) (Rep.reidx q71 q75) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ (fixed (Fin r.N)) _ (fun i => Fin r.N) q78
        (@Transfer.tr_std q75.stage Type (Fin r.N)) :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q79 :); have q92 := (fun (q81 : Reidx q75.stage) (q82 : (i : ShelfModel.Sample) → q70 (q75.run
        (q81.run i)) → Fin r.N) (q83 : Rep q81.stage q66 q82) => have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ D.S _ (fun i => q70 (q75.run (q81.run i))) (@Transfer.Prog.models_empty q81.stage) (Rep.reidx
        (Rep.reidx q71 q75) q81) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.2 (Fin p.R)) q36 _ p.port _ (fun i => q76 (q81.run i)) q84 (Rep.reidx q77 q81) :); have q86 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → Fin r.N) q61 _ q66 _ q82 q85 q83 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ D.S _ (fun i => q70 (q75.run (q81.run i))) (@Transfer.Prog.models_empty q81.stage) (Rep.reidx (Rep.reidx q71 q75) q81) :);
        have q88 := (@Transfer.tr_std q81.stage Type (Fin p.R × Fin r.N) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ (fixed (Fin p.R × Fin r.N)) _ (fun i => Fin p.R × Fin r.N) q87 q88 :);
        have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q89 :); have q91 := (@Transfer.Prog.fits q81.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.R)) × (ρ.1.2 → Fin r.N)) (fun ρ =>
        ρ.1.1.2 → Fin p.R × Fin r.N) (fun ρ x => (ρ.1.2.get x, ρ.2 x)) q67 q68 (fun i => ⟨⟨⟨PUnit.unit, q70 (q75.run (q81.run i))⟩, q76 (q81.run i)⟩, q82 i⟩) q86 q90 :); (Transfer.doneBase q81.stage _ q91 :) :);
        (Transfer.discharge _ _ q61 _ _ q80 q92 :) :); (Transfer.discharge _ _ q36 _ _ q74 q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q69 (Type 1) Type) q94 :)
      have q97 := Transfer.doneClose _ _ q96
      let q98 := some r.slot
      have q108 := @Eq.refl (Option Stamp) q98
      have q109 := fun (q106 : q98 = q98) (q107 : q106 ≍ q108) => Stamp.Thin.refl r.slot
      have q119 := fun (q99 : Fin p.R × Fin r.N) (q100 : Stamp) (q101 : (if q99.1 = j then (Fee.shorten (delta r) ∘ r.thinner) q99.2 else q98) = some q100) => have q114 := (fun (q102 : ¬q99.1 = j) => have q103 := (Eq.mp
        (@congrFun' _ Prop _ _ (@congrArg _ _ _ q98 Eq (@if_neg _ _ q102 _ _ q98)) _) q101 :); have q111 := (fun (q105 : q100 ≍ r.slot) => @Eq.ndrec Stamp r.slot (fun v => ∀ (e : q98 = some v), e ≍ q108 → Stamp.Thin v r.slot) q109 q100
        (Eq.symm (eq_of_heq q105)) q103 :); have q112 := (fun (q104 : some q100 = q98) => Option.some.noConfusion q104 q111 :); (@Eq.casesOn (Option Stamp) q98 (fun a t => some q100 = a → q103 ≍ t → Stamp.Thin q100 r.slot)
        (some q100) q103 q112 rfl (HEq.refl q103) :) :); have q117 := (fun (q115 : q99.1 = j) => have q116 := (Eq.mp (@congrFun' _ Prop _ _ (@congrArg _ _ _ _ Eq (@if_pos _ _ q115 _ _ q98)) _) q101 :); (thin_wider _ _ _ q116 :) :);
        (@Decidable.casesOn (q99.1 = j) (fun x => Stamp.Thin q100 r.slot) (instDecidableEqFin p.R q99.1 j) q114 q117 :)
      let q120 : (Layer D r.slot (Fin p.R × Fin r.N)) := { block := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.R)) × (ρ.1.2 → Fin r.N)) (fun ρ => ρ.1.1.2 → Fin p.R × Fin r.N) (fun ρ x =>
                                                             (ρ.1.2.get x, ρ.2 x)) q67 q68 q97, t := fun a => if a.1 = j then (Fee.shorten (delta r) ∘ r.thinner) a.2 else q98, thin := q119 }
      let q121 := Arr (fixed (Option Stamp)) (fixed ℕ)
      have q122 := depth._proof_1 D
      let q123 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Option Stamp → ℕ) (fun ρ v => Option.elim v 0 fun t => Stamp.m t ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty D.n) q121 q122
      let q124 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × (Option Stamp → ℕ)) (fun ρ => ρ.1.2 → Fin p.R × Fin r.N) q68 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Option Stamp → ℕ) q121
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q29 Transfer.Prog.empty D.S) q123) q120.block
      have q125 := @Layer.level._proof_1 D r.slot (Fin p.R × Fin r.N) q120
      let q126 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × (Option Stamp → ℕ)) × (ρ.1.2 → Fin p.R × Fin r.N)) (fun ρ => ρ.1.1.2 → ℕ) (fun ρ => ρ.1.2 ∘ q120.t ∘ ρ.2) q124 (Arr D.S (fixed ℕ)) q125
      have q131 := @icomp._proof_1 D.S q62 (fixed (Fin r.N)) q64 q65
      let q148 := ieval q126 x
      let q150 : (Hy ℝ) := hnatCast q148
      have q161 := @l._proof_2 D g r
      let q162 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → ℕ) (fun ρ j => Option.elim (r.thinner (bucketStd r.N ρ.1.2 j)) 0 fun s => Stamp.m s ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
        (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty g.J) D.n) (Arr q62 (fixed ℕ)) q161
      let q163 := ieval q65 x
      let q164 := ieval q162 q163
      have q195 := fun (q1 : ShelfModel.Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (std (slack D)) _ (fun i => slack D) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (slack D)) :); have q193 := (fun
        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (order r) q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (order r) _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast (order r)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q6 _ (fun i => Nat.cast (q2 i)) q10 q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q7 _
        (fun i => slack D * Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q13) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ 1 _ (fun i => 1) q14 (@Transfer.tr_std q1 ℝ 1) :);
        have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q7 1) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (q7 + 1) _ (fun i => slack D * Nat.cast (q2 i) + 1)
        (@Transfer.Prog.models_empty q1) q16 :); have q191 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 D.n q4) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q4 (@Transfer.Prog.models_empty q1) q5 :);
        have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast D.n) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (hnatCast D.n) _ (fun i => Nat.cast (q4 i))
        (@Transfer.Prog.models_empty q1) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (std (delta r)) _ (fun i => delta r) q21 (@Transfer.tr_std q1 ℝ (delta r)) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q9 _ (hnatCast D.n * std (delta r)) _ (fun i => Nat.cast (q4 i) * delta r) q17 (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q22) :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q23 :); have q190 := (fun
        (q25 : Reidx q1) (q26 : ∀ (i : ShelfModel.Sample), slack D * Nat.cast (q2 (q25.run i)) + 1 ≤ Nat.cast (q4 (q25.run i)) * delta r) => have q188 := (fun (q27 : ShelfModel.Sample → Type) (q28 : Rep q25.stage D.S q27) =>
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ D.S _ q27 (@Transfer.Prog.models_empty q25.stage) q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ (fixed (Fin p.R)) _ (fun i => Fin p.R) q30
        (@Transfer.tr_std q25.stage Type (Fin p.R)) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q31 :); have q187 := (fun (q33 : Reidx q25.stage) (q34 : (i : ShelfModel.Sample) → Port (q27 (q33.run i))
        (Fin p.R)) (q35 : Rep q33.stage p.port q34) => have q185 := (fun (q37 : Reidx q33.stage) (q38 : (i : ShelfModel.Sample) → q27 (q33.run (q37.run i))) (q39 : Rep q37.stage x q38) => have q41 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q29 _ D.S _ (fun i => q27 (q33.run (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q28 q33) q37) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ (fixed (Fin p.R)) _ (fun i =>
        Fin p.R) q41 (@Transfer.tr_std q37.stage Type (Fin p.R)) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP D.S (fixed (Fin p.R))) _ p.port _ (fun i => q34 (q37.run i)) q42 (Rep.reidx q35 q37) :);
        have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 D.S (fixed (Fin p.R)) p.port) _ q43 :); have q45 := (@Transfer.Prog.models_push q37.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr D.S (fixed
        (Fin p.R))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q29 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q29 Transfer.Prog.empty D.S) (fixed (Fin p.R))) (block p) (fun i => ⟨⟨PUnit.unit, q27 (q33.run
        (q37.run i))⟩, Fin p.R⟩) (fun i => (q34 (q37.run i)).get) q42 q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ x _ q38 q45 q39 :); have q47 := (Transfer.tr_eq _ _ (ieval (block p) x) _ _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q46) (@Transfer.tr_std q37.stage (Fin p.R) j) :); have q184 := (fun (q48 : Reidx q37.stage) (q49 : ∀ (i : ShelfModel.Sample), (q34 (q37.run (q48.run i))).get (q38 (q48.run i)) = j) =>
        have q52 := (Rep.reidx (Rep.reidx (Rep.reidx q28 q33) q37) q48 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ D.S _ (fun i => q27 (q33.run (q37.run (q48.run i)))) (@Transfer.Prog.models_empty q48.stage) q52 :);
        have q127 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q25) q33) q37) q48 :); have q154 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q25) q33) q37) q48 :); have q182 := (fun (q50 : ShelfModel.Sample → ℕ)
        (q51 : Rep q48.stage g.J q50) => have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q50 (@Transfer.Prog.models_empty q48.stage) q51 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q54 :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ (HFin g.J) _ (fun i => Fin (q50 i)) q53 q55 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q56 :); have q180 := (fun (q58 : Reidx q48.stage)
        (q59 : (i : ShelfModel.Sample) → Port (q27 (q33.run (q37.run (q48.run (q58.run i))))) (Fin (q50 (q58.run i)))) (q60 : Rep q58.stage g.port q59) => have q128 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => q4
        (q25.run (q33.run (q37.run (q48.run (q58.run i)))))) (@Transfer.Prog.models_empty q58.stage) (Rep.reidx q127 q58) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ D.S _ (fun i => q27 (q33.run (q37.run (q48.run
        (q58.run i))))) (@Transfer.Prog.models_empty q58.stage) (Rep.reidx q52 q58) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Option Stamp → ℕ) q121 _ q123 _ (fun i v => Option.elim v 0 fun t => Stamp.m t (q4 (q25.run (q33.run
        (q37.run (q48.run (q58.run i))))))) q129 (Transfer.Prog.rep_read _ _ _ _ _ q122 _ q128) :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ D.S _ (fun i => q27 (q33.run (q37.run (q48.run (q58.run i)))))
        (@Transfer.Prog.models_empty q58.stage) (Rep.reidx q52 q58) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q50 (q58.run i)) (@Transfer.Prog.models_empty q58.stage) (Rep.reidx q51 q58) :);
        have q134 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ q62 _ (fun i => Fin (q50 (q58.run i))) q132 q134 :);
        have q136 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ (fixed (Fin r.N)) _ (fun i => Fin r.N) q135 (@Transfer.tr_std q58.stage Type (Fin r.N)) :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _
        (@bucket._proof_1 _ q63 g.J) _ q133 :); have q138 := (@Transfer.Prog.models_push q58.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q62 (fixed (Fin r.N))) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q29 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q29 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q29 Transfer.Prog.empty D.S) q62) (fixed (Fin r.N))) q64
        (fun i => ⟨⟨⟨PUnit.unit, q27 (q33.run (q37.run (q48.run (q58.run i))))⟩, Fin (q50 (q58.run i))⟩, Fin r.N⟩) (fun i => bucketStd r.N (q50 (q58.run i))) q136 q137 :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpGet._proof_1 D.S q62 g.port) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ q59 q135 q60) :); have q140 := (@Transfer.Prog.models_push q58.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ =>
        ρ.1.1.1.2 → ρ.1.1.2) (Arr D.S q62) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q62 (fixed (Fin r.N))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        Type) q29 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q29 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q29 Transfer.Prog.empty D.S) q62) (fixed (Fin r.N))) q64) q65 (fun i => ⟨⟨⟨⟨PUnit.unit, q27 (q33.run (q37.run
        (q48.run (q58.run i))))⟩, Fin (q50 (q58.run i))⟩, Fin r.N⟩, bucketStd r.N (q50 (q58.run i))⟩) (fun i => (q59 i).get) q138 q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.2 (Fin p.R)) q36 _ p.port _ (fun i => q34
        (q37.run (q48.run (q58.run i)))) q129 (@Rep.reidx _ q36 _ p.port _ (@Rep.reidx _ q36 _ p.port _ (Rep.reidx q35 q37) q48) q58) :); have q142 := (@Transfer.Prog.models_push q58.stage ((ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.R))
        (fun ρ => ρ.1.2 → Fin r.N) q61 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Port ρ.2 (Fin p.R)) q36 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q29 Transfer.Prog.empty D.S) p.port) q66 (fun i => ⟨⟨PUnit.unit, q27
        (q33.run (q37.run (q48.run (q58.run i))))⟩, q34 (q37.run (q48.run (q58.run i)))⟩) (fun i => bucketStd r.N (q50 (q58.run i)) ∘ (q59 i).get) q141 (Transfer.Prog.rep_read _ _ _ _ _ q131 _ q140) :);
        have q143 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Fin p.R × Fin r.N) q68 _ q120.block _ (fun i x => ((q34 (q37.run (q48.run (q58.run i)))).get x, (bucketStd r.N (q50 (q58.run i)) ∘ (q59 i).get) x)) q130
        (Transfer.Prog.rep_read _ _ _ _ _ q97 _ q142) :); have q144 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ (fixed ℕ) _ (fun i => ℕ) q132 (@Transfer.tr_std q58.stage Type ℕ) :); have q145 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) (Arr D.S (fixed ℕ)) _ q126 _ (fun i => (fun v => Option.elim v 0 fun t => Stamp.m t (q4 (q25.run (q33.run (q37.run (q48.run (q58.run i))))))) ∘ q120.t ∘ fun x => ((q34 (q37.run (q48.run
        (q58.run i)))).get x, (bucketStd r.N (q50 (q58.run i)) ∘ (q59 i).get) x)) q144 (Transfer.Prog.rep_read _ _ _ q124 _ q125 _ q143) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ x _ (fun i => q38 (q48.run
        (q58.run i))) q145 (Rep.reidx (Rep.reidx q39 q48) q58) :); have q147 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S (fixed ℕ) q126 x) _ q146 :); have q149 := (Transfer.tr_eq _ _ q148 _ _ _ q147
        (@Transfer.tr_std q58.stage ℕ 0) :); have q151 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q148) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q148 _ _
        (@Transfer.Prog.models_empty q58.stage) q147) :); have q152 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q150 _ (fun i => Nat.cast (((fun v => Option.elim v 0 fun t => Stamp.m t (q4 (q25.run (q33.run (q37.run (q48.run
        (q58.run i))))))) ∘ q120.t ∘ fun x => ((q34 (q37.run (q48.run (q58.run i)))).get x, (bucketStd r.N (q50 (q58.run i)) ∘ (q59 i).get) x)) (q38 (q48.run (q58.run i))))) (@Transfer.Prog.models_empty q58.stage) q151 :);
        have q153 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (std (slack D)) _ (fun i => slack D) (@Transfer.Prog.models_empty q58.stage) (@Transfer.tr_std q58.stage ℝ (slack D)) :); have q155 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ (order r) _ (fun i => q2 (q25.run (q33.run (q37.run (q48.run (q58.run i)))))) (@Transfer.Prog.models_empty q58.stage) (Rep.reidx q154 q58) :); have q156 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast (order r)) _ q155 :); have q157 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q6 _ (fun i => Nat.cast (q2 (q25.run (q33.run (q37.run (q48.run (q58.run i))))))) q153 q156 :);
        have q158 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q7 _ (fun i => slack D * Nat.cast (q2 (q25.run (q33.run (q37.run (q48.run (q58.run i))))))) q152 (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q157) :);
        have q159 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q150 q7) _ q158 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (q150 + q7) _ (fun i => Nat.cast (((fun v => Option.elim v 0 fun t =>
        Stamp.m t (q4 (q25.run (q33.run (q37.run (q48.run (q58.run i))))))) ∘ q120.t ∘ fun x => ((q34 (q37.run (q48.run (q58.run i)))).get x, (bucketStd r.N (q50 (q58.run i)) ∘ (q59 i).get) x)) (q38 (q48.run
        (q58.run i)))) + slack D * Nat.cast (q2 (q25.run (q33.run (q37.run (q48.run (q58.run i))))))) (@Transfer.Prog.models_empty q58.stage) q159 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ q62 _ (fun i => Fin (q50
        (q58.run i))) (@Transfer.Prog.models_empty q58.stage) q134 :); have q166 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ (fixed ℕ) _ (fun i => ℕ) q165 (@Transfer.tr_std q58.stage Type ℕ) :);
        have q167 := (Transfer.Prog.rep_read _ _ _ _ _ q161 _ (@Transfer.Prog.models_push _ _ _ _ _ D.n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ g.J _ _ (@Transfer.Prog.models_empty q58.stage) (Rep.reidx q51 q58))
        (Rep.reidx q127 q58)) :); have q168 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q62 (fixed ℕ)) _ q162 _ (fun i j => Option.elim (r.thinner (bucketStd r.N (q50 (q58.run i)) j)) 0 fun s => Stamp.m s (q4 (q25.run
        (q33.run (q37.run (q48.run (q58.run i))))))) q166 q167 :); have q169 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S q62 q65 x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ _
        (@Transfer.Prog.models_push _ _ _ _ _ q65 _ _ q135 q139) (Rep.reidx (Rep.reidx q39 q48) q58)) :); have q170 := (@Transfer.Prog.models_push q58.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q62
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q62 (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q29 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q29 Transfer.Prog.empty q62) (fixed ℕ)) q162) q163 (fun i => ⟨⟨⟨PUnit.unit, Fin (q50 (q58.run i))⟩, ℕ⟩, fun j => Option.elim (r.thinner (bucketStd r.N (q50 (q58.run i)) j)) 0 fun s => Stamp.m s (q4 (q25.run (q33.run (q37.run
        (q48.run (q58.run i))))))⟩) (fun i => (q59 i).get (q38 (q48.run (q58.run i)))) q168 q169 :); have q171 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q62 (fixed ℕ) q162 q163) _ q170 :);
        have q172 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q164 _ (fun i => Option.elim (r.thinner (bucketStd r.N (q50 (q58.run i)) ((q59 i).get (q38 (q48.run (q58.run i)))))) 0 fun s => Stamp.m s (q4 (q25.run (q33.run
        (q37.run (q48.run (q58.run i))))))) (@Transfer.Prog.models_empty q58.stage) q171 :); have q173 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q164) _ q172 :); have q174 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q9 _ (hnatCast q164) _ (fun i => Nat.cast (Option.elim (r.thinner (bucketStd r.N (q50 (q58.run i)) ((q59 i).get (q38 (q48.run (q58.run i)))))) 0 fun s => Stamp.m s (q4 (q25.run (q33.run (q37.run (q48.run
        (q58.run i)))))))) q160 q173 :); have q175 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q174 :); have q178 := (fun (q176 : ShelfModel.Sample) => q0 _ _ (q26 (q33.run (q37.run (q48.run (q58.run q176))))) _ _ (q49
        (q58.run q176)) (q50 (q58.run q176)) (q59 q176) :); have q179 := (Transfer.finish _ _ (Transfer.tr_or _ _ _ _ q149 q175) q178 :); (Transfer.doneBase q58.stage _ q179 :) :); (Transfer.discharge _ _ (HP D.S
        (HFin g.J)) _ _ q57 q180 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48.stage Type ℕ) q182 :) :); (Transfer.dischargeProof _ _ _ h _ q47 q184 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q28 q33) q185 :) :);
        (Transfer.discharge _ _ q36 _ _ q32 q187 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25.stage (Type 1) Type) q188 :) :); (Transfer.dischargeProof _ _ _ b _ q24 q190 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q191 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q193 :)
      exact Transfer.doneClose _ _ q195); clear x h b; intro capture capture b capture capture x h capture capture)
  simp only [Function.comp_apply, h, if_true]
  exact drop _ _ _ _ b

set_option maxHeartbeats 4000000 in
theorem slides (hr : r.Eligible) :
    Slides (p.big j) (p.lo j r) (p.hi j r) := by
  intro a b
  have w : (p.lo j r).level a ≤ r.order := (p.lo j r).bound _
  by_cases hb : p.block b = std j
  swap
  · rw [p.hi_out j r hb]
    exact le_add_right w
  rw [p.hi_in j r hb, p.index_in j hb]
  let x := hpGet g.port a
  let y := hpGet g.port b
  by_cases ha : p.block a = std j
  swap
  · by_cases h : g.J ≤ 2 * hval y
    · rw [hr.edge h]
      exact le_add_right w
    have m := p.index_out j ha
    have k := hr.padding
    change _ ≤ r.l y + (_ - hval y)
    (suffices q0 : ∀ (capture : ℕ) (capture_1 : Type) (capture_2 : Port capture_1 (Fin capture)) (b : capture_1), ¬capture ≤ Nat.cast (nat_lit 2) * (capture_2.get b).val → ∀ (capture_3 : capture_1 → ℕ)
       (a : capture_1), capture ≤ capture_3 a → ∀ (capture_4 : ℕ), Nat.cast (nat_lit 2) * capture_4 ≤ capture → ∀ (capture_5 : capture_1 → ℕ), capture_5 a ≤ capture_4 → ∀ (capture_6 : Fin capture → ℕ), capture_5 a ≤ capture_6
       (capture_2.get b) + (capture_3 a - (capture_2.get b).val) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q6 := GermKit.U.standard Type
        have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q21 := HFin g.J
        let q26 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty D.S) q21
        let q44 := Arr D.S (fixed ℕ)
        let q45 := index (big p j)
        let q56 := ieval q45 a
        let q76 := Layer.level (lo p j r)
        let q96 := Arr q21 (fixed ℕ)
        let q104 := q56 - hval y
        have q105 := @instAddHy._proof_1 ℕ instAddNat (ieval (l r) y) q104
        have q159 := fun (q1 : ShelfModel.Stage) => have q157 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 g.J q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q155 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 D.S q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ D.S _ q4
          (@Transfer.Prog.models_empty q1) q5 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin g.J) _ (fun i => Fin (q2 i)) q7 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q10 :);
          have q153 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Port (q4 (q12.run i)) (Fin (q2 (q12.run i)))) (q14 : Rep q12.stage g.port q13) => have q151 := (fun (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → q4
          (q12.run (q15.run i))) (q17 : Rep q15.stage b q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q2 (q12.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx
          (Rep.reidx q3 q12) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q15.stage) (@Transfer.tr_std q15.stage ℕ (Nat.cast 2)) :);
          have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ D.S _ (fun i => q4 (q12.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q5 q12) q15) :); have q23 := (Transfer.Prog.models_push _
          (fun ρ => Type) q6 _ q21 _ (fun i => Fin (q2 (q12.run (q15.run i)))) q22 (@Transfer.Prog.rep_readType _ _ _ _ _ q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP D.S q21) _ g.port _ (fun i => q13
          (q15.run i)) q23 (Rep.reidx q14 q15) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 D.S q21 g.port) _ q24 :); have q27 := (@Transfer.Prog.models_push q15.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          ρ.1.2 → ρ.2) (Arr D.S q21) q26 (hpGet g.port) (fun i => ⟨⟨PUnit.unit, q4 (q12.run (q15.run i))⟩, Fin (q2 (q12.run (q15.run i)))⟩) (fun i => (q13 (q15.run i)).get) q23 q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) D.S _ b _ q16 q27 q17 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S q21 (hpGet g.port) b) _ q28 :); have q30 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q21
          (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty g.J) y (fun i => ⟨PUnit.unit, q2 (q12.run (q15.run i))⟩) (fun i => (q13 (q15.run i)).get (q16 i)) q18 q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hval._proof_1 g.J y) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval y) _ (fun i => ((q13 (q15.run i)).get (q16 i)).val) q20 q31 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMulHy._proof_1 ℕ instMulNat 2 (hval y)) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * hval y) _ (fun i => Nat.cast 2 * ((q13 (q15.run i)).get (q16 i)).val) q18 q33 :);
          have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q34 :); have q149 := (fun (q36 : Reidx q15.stage) (q37 : ∀ (i : ShelfModel.Sample), ¬q2 (q12.run (q15.run (q36.run i))) ≤ Nat.cast 2 * ((q13 (q15.run
          (q36.run i))).get (q16 (q36.run i))).val) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ D.S _ (fun i => q4 (q12.run (q15.run (q36.run i)))) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q5 q12) q15) q36) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℕ) _ (fun i => ℕ) q38 (@Transfer.tr_std q36.stage Type ℕ) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q39 :); have q148 := (fun (q41 : Reidx q36.stage) (q42 : (i : ShelfModel.Sample) → q4 (q12.run (q15.run (q36.run (q41.run i)))) → ℕ) (q43 : Rep q41.stage q45 q42) => have q46 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q5 q12) q15) q36) q41 :); have q147 := (fun (q47 : Reidx q41.stage) (q48 : (i : ShelfModel.Sample) → q4 (q12.run (q15.run (q36.run (q41.run (q47.run i)))))) (q49 : Rep q47.stage a q48) =>
          have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q2 (q12.run (q15.run (q36.run (q41.run (q47.run i)))))) (@Transfer.Prog.models_empty q47.stage) (@Rep.reidx _ _ _ g.J _ (@Rep.reidx _ _ _ g.J _
          (@Rep.reidx _ _ _ g.J _ (Rep.reidx (Rep.reidx q3 q12) q15) q36) q41) q47) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ D.S _ (fun i => q4 (q12.run (q15.run (q36.run (q41.run (q47.run i))))))
          (@Transfer.Prog.models_empty q47.stage) (@Rep.reidx _ q6 _ D.S _ q46 q47) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℕ) _ (fun i => ℕ) q51 (@Transfer.tr_std q47.stage Type ℕ) :);
          have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q44 _ q45 _ (fun i => q42 (q47.run i)) q52 (Rep.reidx q43 q47) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ a _ q48 q53 q49 :);
          have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S (fixed ℕ) q45 a) _ q54 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q56 _ (fun i => q42 (q47.run i) (q48 i)) q50 q55 :);
          have q58 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q57 :); have q146 := (fun (q59 : Reidx q47.stage) (q60 : ∀ (i : ShelfModel.Sample), q2 (q12.run (q15.run (q36.run (q41.run (q47.run (q59.run i)))))) ≤ q42
          (q47.run (q59.run i)) (q48 (q59.run i))) => have q65 := (Rep.reidx (@Rep.reidx _ _ _ g.J _ (@Rep.reidx _ _ _ g.J _ (@Rep.reidx _ _ _ g.J _ (Rep.reidx (Rep.reidx q3 q12) q15) q36) q41) q47) q59 :); have q112 := (Rep.reidx
          (@Rep.reidx _ _ _ g.port _ (@Rep.reidx _ _ _ g.port _ (@Rep.reidx _ _ _ g.port _ (Rep.reidx q14 q15) q36) q41) q47) q59 :); have q118 := (Rep.reidx (@Rep.reidx _ _ _ b _ (@Rep.reidx _ _ _ b _
          (@Rep.reidx _ _ _ b q16 q17 q36) q41) q47) q59 :); have q144 := (fun (q61 : ShelfModel.Sample → ℕ) (q62 : Rep q59.stage (order r) q61) => have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2
          (order r)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ q61 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q59.stage) (@Transfer.tr_std _ ℕ _)) q62) :); have q64 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ (2 * order r) _ (fun i => Nat.cast 2 * q61 i) (@Transfer.Prog.models_empty q59.stage) q63 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q2 (q12.run (q15.run (q36.run
          (q41.run (q47.run (q59.run i))))))) q64 q65 :); have q67 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q66 :); have q143 := (fun (q68 : Reidx q59.stage) (q69 : ∀ (i : ShelfModel.Sample), Nat.cast 2 * q61
          (q68.run i) ≤ q2 (q12.run (q15.run (q36.run (q41.run (q47.run (q59.run (q68.run i)))))))) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ D.S _ (fun i => q4 (q12.run (q15.run (q36.run (q41.run (q47.run (q59.run
          (q68.run i)))))))) (@Transfer.Prog.models_empty q68.stage) (@Rep.reidx _ q6 _ D.S _ (@Rep.reidx _ q6 _ D.S _ (@Rep.reidx _ q6 _ D.S _ q46 q47) q59) q68) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℕ) _
          (fun i => ℕ) q70 (@Transfer.tr_std q68.stage Type ℕ) :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q71 :); have q142 := (fun (q73 : Reidx q68.stage) (q74 : (i : ShelfModel.Sample) → q4 (q12.run (q15.run
          (q36.run (q41.run (q47.run (q59.run (q68.run (q73.run i)))))))) → ℕ) (q75 : Rep q73.stage q76 q74) => have q77 := (Rep.reidx (@Rep.reidx _ q6 _ D.S _ (@Rep.reidx _ q6 _ D.S _ (@Rep.reidx _ q6 _ D.S _ q46 q47) q59) q68) q73 :);
          have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ D.S _ (fun i => q4 (q12.run (q15.run (q36.run (q41.run (q47.run (q59.run (q68.run (q73.run i))))))))) (@Transfer.Prog.models_empty q73.stage) q77 :);
          have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℕ) _ (fun i => ℕ) q78 (@Transfer.tr_std q73.stage Type ℕ) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q44 _ q76 _ q74 q79 q75 :);
          have q81 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ a _ (fun i => q48 (q59.run (q68.run (q73.run i)))) q80 (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a q48 q49 q59) q68) q73) :);
          have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S (fixed ℕ) q76 a) _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval q76 a) _ (fun i => q74 i (q48 (q59.run (q68.run (q73.run i)))))
          (@Transfer.Prog.models_empty q73.stage) q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (order r) _ (fun i => q61 (q68.run (q73.run i))) q83 (Rep.reidx (Rep.reidx q62 q68) q73) :);
          have q85 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q84 :); have q141 := (fun (q86 : Reidx q73.stage) (q87 : ∀ (i : ShelfModel.Sample), q74 (q86.run i) (q48 (q59.run (q68.run (q73.run (q86.run i))))) ≤ q61 (q68.run
          (q73.run (q86.run i)))) => have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q2 (q12.run (q15.run (q36.run (q41.run (q47.run (q59.run (q68.run (q73.run (q86.run i))))))))))
          (@Transfer.Prog.models_empty q86.stage) (@Rep.reidx _ _ _ g.J _ (@Rep.reidx _ _ _ g.J _ (@Rep.reidx _ _ _ g.J _ q65 q68) q73) q86) :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q88 :);
          have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q21 _ (fun i => Fin (q2 (q12.run (q15.run (q36.run (q41.run (q47.run (q59.run (q68.run (q73.run (q86.run i))))))))))) (@Transfer.Prog.models_empty q86.stage) q89 :);
          have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℕ) _ (fun i => ℕ) q90 (@Transfer.tr_std q86.stage Type ℕ) :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q91 :);
          have q100 := (Rep.reidx (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a q48 q49 q59) q68) q73) q86 :); have q113 := (Rep.reidx (Rep.reidx (Rep.reidx q112 q68) q73) q86 :); have q119 := (Rep.reidx (Rep.reidx
          (Rep.reidx q118 q68) q73) q86 :); have q125 := (Rep.reidx (@Rep.reidx _ q44 _ q45 _ (@Rep.reidx _ q44 _ q45 _ (@Rep.reidx _ q44 _ q45 _ (Rep.reidx q43 q47) q59) q68) q73) q86 :); have q140 := (fun (q93 : Reidx q86.stage)
          (q94 : (i : ShelfModel.Sample) → Fin (q2 (q12.run (q15.run (q36.run (q41.run (q47.run (q59.run (q68.run (q73.run (q86.run (q93.run i))))))))))) → ℕ) (q95 : Rep q93.stage (l r) q94) => have q97 := (Transfer.Prog.models_push _
          (fun ρ => Type) q6 _ D.S _ (fun i => q4 (q12.run (q15.run (q36.run (q41.run (q47.run (q59.run (q68.run (q73.run (q86.run (q93.run i))))))))))) (@Transfer.Prog.models_empty q93.stage) (@Rep.reidx _ q6 _ D.S _
          (@Rep.reidx _ q6 _ D.S _ q77 q86) q93) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℕ) _ (fun i => ℕ) q97 (@Transfer.tr_std q93.stage Type ℕ) :); have q99 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) q44 _ q76 _ (fun i => q74 (q86.run (q93.run i))) q98 (@Rep.reidx _ q44 _ q76 _ (@Rep.reidx _ q44 _ q76 q74 q75 q86) q93) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ a _ (fun i => q48
          (q59.run (q68.run (q73.run (q86.run (q93.run i)))))) q99 (Rep.reidx q100 q93) :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S (fixed ℕ) q76 a) _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ (ieval q76 a) _ (fun i => q74 (q86.run (q93.run i)) (q48 (q59.run (q68.run (q73.run (q86.run (q93.run i))))))) (@Transfer.Prog.models_empty q93.stage) q102 :); have q106 := (Rep.reidx (@Rep.reidx _ _ _ g.J _
          (@Rep.reidx _ _ _ g.J _ (@Rep.reidx _ _ _ g.J _ q65 q68) q73) q86) q93 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q2 (q12.run (q15.run (q36.run (q41.run (q47.run (q59.run (q68.run
          (q73.run (q86.run (q93.run i))))))))))) (@Transfer.Prog.models_empty q93.stage) q106 :); have q108 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q6 _ q21 _ (fun i => Fin (q2 (q12.run (q15.run (q36.run (q41.run (q47.run (q59.run (q68.run (q73.run (q86.run (q93.run i)))))))))))) (@Transfer.Prog.models_empty q93.stage) q108 :); have q110 := (Transfer.Prog.models_push _
          (fun ρ => Type) q6 _ (fixed ℕ) _ (fun i => ℕ) q109 (@Transfer.tr_std q93.stage Type ℕ) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q96 _ (l r) _ q94 q110 q95 :); have q114 := (Transfer.Prog.models_push _
          (fun ρ => Type) q6 _ q21 _ (fun i => Fin (q2 (q12.run (q15.run (q36.run (q41.run (q47.run (q59.run (q68.run (q73.run (q86.run (q93.run i)))))))))))) q97 q108 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2)
          (HP D.S q21) _ g.port _ (fun i => q13 (q15.run (q36.run (q41.run (q47.run (q59.run (q68.run (q73.run (q86.run (q93.run i)))))))))) q114 (Rep.reidx q113 q93) :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hpGet._proof_1 D.S q21 g.port) _ q115 :); have q117 := (@Transfer.Prog.models_push q93.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr D.S q21) q26 (hpGet g.port) (fun i => ⟨⟨PUnit.unit, q4 (q12.run
          (q15.run (q36.run (q41.run (q47.run (q59.run (q68.run (q73.run (q86.run (q93.run i))))))))))⟩, Fin (q2 (q12.run (q15.run (q36.run (q41.run (q47.run (q59.run (q68.run (q73.run (q86.run (q93.run i)))))))))))⟩) (fun i => (q13
          (q15.run (q36.run (q41.run (q47.run (q59.run (q68.run (q73.run (q86.run (q93.run i)))))))))).get) q114 q116 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ b _ (fun i => q16 (q36.run (q41.run (q47.run
          (q59.run (q68.run (q73.run (q86.run (q93.run i))))))))) q117 (Rep.reidx q119 q93) :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S q21 (hpGet g.port) b) _ q120 :);
          have q122 := (@Transfer.Prog.models_push q93.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q21 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q96
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q21) (fixed ℕ)) (l r)) y (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q12.run (q15.run (q36.run (q41.run
          (q47.run (q59.run (q68.run (q73.run (q86.run (q93.run i)))))))))))⟩, ℕ⟩, q94 i⟩) (fun i => (q13 (q15.run (q36.run (q41.run (q47.run (q59.run (q68.run (q73.run (q86.run (q93.run i)))))))))).get (q16 (q36.run (q41.run (q47.run
          (q59.run (q68.run (q73.run (q86.run (q93.run i)))))))))) q111 q121 :); have q123 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q21 (fixed ℕ) (l r) y) _ q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ (ieval (l r) y) _ (fun i => q94 i ((q13 (q15.run (q36.run (q41.run (q47.run (q59.run (q68.run (q73.run (q86.run (q93.run i)))))))))).get (q16 (q36.run (q41.run (q47.run (q59.run (q68.run (q73.run (q86.run
          (q93.run i))))))))))) (@Transfer.Prog.models_empty q93.stage) q123 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q44 _ q45 _ (fun i => q42 (q47.run (q59.run (q68.run (q73.run (q86.run (q93.run i))))))) q98
          (Rep.reidx q125 q93) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ a _ (fun i => q48 (q59.run (q68.run (q73.run (q86.run (q93.run i)))))) q126 (Rep.reidx q100 q93) :);
          have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S (fixed ℕ) q45 a) _ q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q56 _ (fun i => q42 (q47.run (q59.run (q68.run (q73.run (q86.run
          (q93.run i)))))) (q48 (q59.run (q68.run (q73.run (q86.run (q93.run i))))))) (@Transfer.Prog.models_empty q93.stage) q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval y) _ (fun i => ((q13 (q15.run
          (q36.run (q41.run (q47.run (q59.run (q68.run (q73.run (q86.run (q93.run i)))))))))).get (q16 (q36.run (q41.run (q47.run (q59.run (q68.run (q73.run (q86.run (q93.run i)))))))))).val) q129 (@Transfer.Prog.rep_read _ _ _ _ _ _
          (@hval._proof_1 g.J y) _ (@Transfer.Prog.models_push _ _ _ q21 _ y _ _ q107 q121)) :); have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat q56 (hval y)) _ q130 :);
          have q132 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q104 _ (fun i => q42 (q47.run (q59.run (q68.run (q73.run (q86.run (q93.run i)))))) (q48 (q59.run (q68.run (q73.run (q86.run (q93.run i)))))) - ((q13 (q15.run
          (q36.run (q41.run (q47.run (q59.run (q68.run (q73.run (q86.run (q93.run i)))))))))).get (q16 (q36.run (q41.run (q47.run (q59.run (q68.run (q73.run (q86.run (q93.run i)))))))))).val) q124 q131 :);
          have q133 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval (l r) y + q104) _ (fun i => q94 i ((q13 (q15.run (q36.run (q41.run (q47.run (q59.run (q68.run (q73.run (q86.run (q93.run i)))))))))).get (q16 (q36.run
          (q41.run (q47.run (q59.run (q68.run (q73.run (q86.run (q93.run i)))))))))) + (q42 (q47.run (q59.run (q68.run (q73.run (q86.run (q93.run i)))))) (q48 (q59.run (q68.run (q73.run (q86.run (q93.run i)))))) - ((q13 (q15.run (q36.run
          (q41.run (q47.run (q59.run (q68.run (q73.run (q86.run (q93.run i)))))))))).get (q16 (q36.run (q41.run (q47.run (q59.run (q68.run (q73.run (q86.run (q93.run i)))))))))).val)) q103 (Transfer.Prog.rep_read _ _ _ _ _ q105 _ q132) :);
          have q134 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q133 :); have q138 := (fun (q135 : ShelfModel.Sample) => let q136 := (q73.run (q86.run (q93.run q135)) :); (q0 _ _ _ _ (q37 (q41.run (q47.run (q59.run
          (q68.run q136))))) _ _ (q60 (q68.run q136)) _ (q69 q136) _ (q87 (q93.run q135)) (q94 q135) :) :); (Transfer.doneBase q93.stage _ (Transfer.finish _ _ q134 q138) :) :); (Transfer.discharge _ _ q96 _ _ q92 q140 :) :);
          (Transfer.dischargeProof _ _ _ w _ q85 q141 :) :); (Transfer.discharge _ _ q44 _ _ q72 q142 :) :); (Transfer.dischargeProof _ _ _ k _ q67 q143 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q59.stage Type ℕ) q144 :) :); (Transfer.dischargeProof _ _ _ m _ q58 q146 :) :); (Transfer.discharge _ _ _ _ _ q46 q147 :) :); (Transfer.discharge _ _ q44 _ _ q40 q148 :) :); (Transfer.dischargeProof _ _ _ h _
          (Transfer.tr_not _ _ q35) q149 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q5 q12) q151 :) :); (Transfer.discharge _ _ (HP D.S (HFin g.J)) _ _ q11 q153 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
          (Type 1) Type) q155 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q157 :)
        exact Transfer.doneClose _ _ q159); clear a b w hb x y ha h m k; intro capture capture capture b h capture a m capture k capture w capture)
    norm_num at h k; omega
  rw [p.index_in j ha]
  change _ ≤ r.l y + (hval x - hval y)
  obtain h|h := p.lo_in j r ha
  · rw [h]; (suffices q0 : ∀ (capture : ℕ) (capture_1 : Fin capture → ℕ) (capture_2 : Type) (capture_3 : Port capture_2 (Fin capture)) (b a : capture_2), 0 ≤ capture_1 (capture_3.get b) + ((capture_3.get a).val - (capture_3.get b).val) from
               (by
                set_option backward.isDefEq.respectTransparency false in
                let q1 := HFin g.J
                exact (by positivity : (0 ≤ ieval (l r) y + (hval x - hval y)))); clear a b w hb x y ha h; intro capture capture capture capture b a); omega
  change _ ≤ (r.l x : ℝˢ) at h
  rcases le_total (hval x) (hval y) with l|l
  · apply le_add_right
    apply le_trans _ (hr.mono l)
    (suffices q0 : ∀ (capture : Type), ∀ (x17 : capture → ℕ), ∀ (x18 : capture), ∀ (x19 : ℕ), ∀ (x20 : ℕ), ∀ (x21 : Fin x20 → ℕ), ∀ (x22 : Port capture (Fin x20)), (Nat.cast (x17 x18) + slack D * Nat.cast x19 ≤ Nat.cast (x21
       (x22.get x18))) → @LE.le ℕ Nat.instPreorder.toLE (x17 x18) (x21 (x22.get x18)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q11 := Layer.level (lo p j r)
        let q21 := HFin g.J
        let q28 := Arr q21 (fixed ℕ)
        let q37 := ieval q11 a
        let q38 : (Hy ℝ) := hnatCast q37
        let q39 := std (slack D) * hnatCast (order r)
        have q50 := @instMulHy._proof_1 ℝ Real.instMul (std (slack D)) (hnatCast (order r))
        have q58 := @hnatCast._proof_1 ℝ Real.instNatCast (ieval (Ramp.l r) x)
        let q64 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S) q21
        let q68 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q28 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q21)
          (fixed ℕ)) (Ramp.l r)
        have q114 := fun (q1 : ShelfModel.Stage) => have q112 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q5 (@Transfer.tr_std q1 Type ℕ) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q110 := (fun (q8 : Reidx q1)
          (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → ℕ) (q10 : Rep q8.stage q11 q9) => have q108 := (fun (q12 : Reidx q8.stage) (q13 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run i))) (q14 : Rep q12.stage a q13) => have q106 := (fun
          (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q12.stage (order r) q15) => have q104 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q12.stage g.J q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q17
          (@Transfer.Prog.models_empty q12.stage) q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => Fin (q17 i))
          (@Transfer.Prog.models_empty q12.stage) q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q22 (@Transfer.tr_std q12.stage Type ℕ) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q23 :); have q103 := (fun (q25 : Reidx q12.stage) (q26 : (i : ShelfModel.Sample) → Fin (q17 (q25.run i)) → ℕ) (q27 : Rep q25.stage (Ramp.l r) q26) => have q29 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ D.S _ (fun i => q2 (q8.run (q12.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q12) q25) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _
          (fun i => q17 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q18 q25) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
          (HFin g.J) _ (fun i => Fin (q17 (q25.run i))) q29 q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q32 :); have q101 := (fun (q34 : Reidx q25.stage) (q35 : (i : ShelfModel.Sample) → Port (q2 (q8.run
          (q12.run (q25.run (q34.run i))))) (Fin (q17 (q25.run (q34.run i))))) (q36 : Rep q34.stage g.port q35) => have q40 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q12) q25) q34 :); have q41 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q8.run (q12.run (q25.run (q34.run i))))) (@Transfer.Prog.models_empty q34.stage) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q41
          (@Transfer.tr_std q34.stage Type ℕ) :); have q43 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q12) q25) q34 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr D.S (fixed ℕ)) _ q11 _ (fun i => q9 (q12.run (q25.run
          (q34.run i)))) q42 q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ a _ (fun i => q13 (q25.run (q34.run i))) q44 (Rep.reidx (Rep.reidx q14 q25) q34) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 D.S (fixed ℕ) q11 a) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q37 _ (fun i => q9 (q12.run (q25.run (q34.run i))) (q13 (q25.run (q34.run i))))
          (@Transfer.Prog.models_empty q34.stage) q46 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q37) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q38 _ (fun i =>
          Nat.cast (q9 (q12.run (q25.run (q34.run i))) (q13 (q25.run (q34.run i))))) (@Transfer.Prog.models_empty q34.stage) q48 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std (slack D)) _ (fun i => slack D)
          (@Transfer.Prog.models_empty q34.stage) (@Transfer.tr_std q34.stage ℝ (slack D)) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (order r) _ (fun i => q15 (q25.run (q34.run i)))
          (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q16 q25) q34) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (order r)) _ q52 :); have q54 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (order r)) _ (fun i => Nat.cast (q15 (q25.run (q34.run i)))) q51 q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q39 _ (fun i => slack D * Nat.cast (q15 (q25.run
          (q34.run i)))) q49 (Transfer.Prog.rep_read _ _ _ _ _ q50 _ q54) :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q38 q39) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ (q38 + q39) _ (fun i => Nat.cast (q9 (q12.run (q25.run (q34.run i))) (q13 (q25.run (q34.run i)))) + slack D * Nat.cast (q15 (q25.run (q34.run i)))) (@Transfer.Prog.models_empty q34.stage) q56 :);
          have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => Fin (q17 (q25.run (q34.run i)))) (@Transfer.Prog.models_empty q34.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q34.stage) (@Rep.reidx _ _ _ g.J _ (Rep.reidx q18 q25) q34))) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q59
          (@Transfer.tr_std q34.stage Type ℕ) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q28 _ (Ramp.l r) _ (fun i => q26 (q34.run i)) q60 (Rep.reidx q27 q34) :); have q62 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ q21 _ (fun i => Fin (q17 (q25.run (q34.run i)))) q41 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q34.stage) (@Rep.reidx _ _ _ g.J _
          (Rep.reidx q18 q25) q34))) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 D.S q21 g.port) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ q35 q62 q36) :); have q65 := (@Transfer.Prog.models_push q34.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr D.S q21) q64 (hpGet g.port) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q12.run (q25.run (q34.run i))))⟩, Fin (q17 (q25.run (q34.run i)))⟩) (fun i =>
          (q35 i).get) q62 q63 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ a _ (fun i => q13 (q25.run (q34.run i))) q65 (Rep.reidx (Rep.reidx q14 q25) q34) :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 D.S q21 (hpGet g.port) a) _ q66 :); have q69 := (@Transfer.Prog.models_push q34.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q21 q68 x (fun i => ⟨⟨⟨PUnit.unit, Fin (q17
          (q25.run (q34.run i)))⟩, ℕ⟩, q26 (q34.run i)⟩) (fun i => (q35 i).get (q13 (q25.run (q34.run i)))) q61 q67 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q21 (fixed ℕ) (Ramp.l r) x) _ q69 :);
          have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval (Ramp.l r) x) _ (fun i => q26 (q34.run i) ((q35 i).get (q13 (q25.run (q34.run i))))) (@Transfer.Prog.models_empty q34.stage) q70 :);
          have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (ieval (Ramp.l r) x)) _ (fun i => Nat.cast (q26 (q34.run i) ((q35 i).get (q13 (q25.run (q34.run i)))))) q57
          (Transfer.Prog.rep_read _ _ _ _ _ q58 _ q71) :); have q73 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q72 :); have q100 := (fun (q74 : Reidx q34.stage) (q75 : ∀ (i : ShelfModel.Sample), Nat.cast (q9 (q12.run
          (q25.run (q34.run (q74.run i)))) (q13 (q25.run (q34.run (q74.run i))))) + slack D * Nat.cast (q15 (q25.run (q34.run (q74.run i)))) ≤ Nat.cast (q26 (q34.run (q74.run i)) ((q35 (q74.run i)).get (q13 (q25.run (q34.run
          (q74.run i))))))) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q8.run (q12.run (q25.run (q34.run (q74.run i)))))) (@Transfer.Prog.models_empty q74.stage)
          (@Rep.reidx _ q4 _ D.S _ q40 q74) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q76 (@Transfer.tr_std q74.stage Type ℕ) :); have q78 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) (Arr D.S (fixed ℕ)) _ q11 _ (fun i => q9 (q12.run (q25.run (q34.run (q74.run i))))) q77 (Rep.reidx q43 q74) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ a _ (fun i => q13 (q25.run (q34.run
          (q74.run i)))) q78 (@Rep.reidx _ _ _ a _ (Rep.reidx (Rep.reidx q14 q25) q34) q74) :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S (fixed ℕ) q11 a) _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ q37 _ (fun i => q9 (q12.run (q25.run (q34.run (q74.run i)))) (q13 (q25.run (q34.run (q74.run i))))) (@Transfer.Prog.models_empty q74.stage) q80 :); have q82 := (Rep.reidx (Rep.reidx (Rep.reidx q18 q25) q34) q74 :);
          have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q17 (q25.run (q34.run (q74.run i)))) (@Transfer.Prog.models_empty q74.stage) q82 :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => Fin (q17 (q25.run (q34.run (q74.run i))))) (@Transfer.Prog.models_empty q74.stage) q84 :); have q86 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q85 (@Transfer.tr_std q74.stage Type ℕ) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q28 _ (Ramp.l r) _ (fun i => q26 (q34.run (q74.run i))) q86 (Rep.reidx
          (Rep.reidx q27 q34) q74) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => Fin (q17 (q25.run (q34.run (q74.run i))))) q76 q84 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hpGet._proof_1 D.S q21 g.port) _ (@Transfer.Prog.models_push _ _ _ _ q64 _ _ _ q88 (@Rep.reidx _ _ _ g.port q35 q36 q74)) :); have q90 := (@Transfer.Prog.models_push q74.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          ρ.1.2 → ρ.2) (Arr D.S q21) q64 (hpGet g.port) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q12.run (q25.run (q34.run (q74.run i)))))⟩, Fin (q17 (q25.run (q34.run (q74.run i))))⟩) (fun i => (q35 (q74.run i)).get) q88 q89 :);
          have q91 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ a _ (fun i => q13 (q25.run (q34.run (q74.run i)))) q90 (@Rep.reidx _ _ _ a _ (Rep.reidx (Rep.reidx q14 q25) q34) q74) :);
          have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S q21 (hpGet g.port) a) _ q91 :); have q93 := (@Transfer.Prog.models_push q74.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ =>
          ρ.1.1.2) q21 q68 x (fun i => ⟨⟨⟨PUnit.unit, Fin (q17 (q25.run (q34.run (q74.run i))))⟩, ℕ⟩, q26 (q34.run (q74.run i))⟩) (fun i => (q35 (q74.run i)).get (q13 (q25.run (q34.run (q74.run i))))) q87 q92 :);
          have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q21 (fixed ℕ) (Ramp.l r) x) _ q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval (Ramp.l r) x) _ (fun i => q26 (q34.run (q74.run i))
          ((q35 (q74.run i)).get (q13 (q25.run (q34.run (q74.run i)))))) q81 q94 :); have q96 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q95 :); have q98 := (fun (q97 : ShelfModel.Sample) => q0 _ _ _ _ _ _ _ (q75 q97) :);
          (Transfer.doneBase q74.stage _ (Transfer.finish _ _ q96 q98) :) :); (Transfer.dischargeProof _ _ _ h _ q73 q100 :) :); (Transfer.discharge _ _ (HP D.S (HFin g.J)) _ _ q33 q101 :) :); (Transfer.discharge _ _ q28 _ _ q24 q103 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type ℕ) q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type ℕ) q106 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q8) q108 :) :);
          (Transfer.discharge _ _ (Arr D.S (fixed ℕ)) _ _ q7 q110 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q112 :)
        exact Transfer.doneClose _ _ q114); clear a w x ha h l; intro capture capture a capture capture capture capture h)
    exact_mod_cast (le_trans (le_add_of_nonneg_right (mul_nonneg (slack_pos D).le (by positivity))) h)
  · have k := hr.ramp l
    (suffices q0 : ∀ (capture : ℕ), ∀ (x18 : Fin capture → ℕ), ∀ (x19 : Type), ∀ (x20 : Port x19 (Fin capture)), ∀ (x21 : x19), ∀ (x22 : x19), ∀ (x23 : ℕ), (Nat.cast (x18 (x20.get x21)) - Nat.cast (x18 (x20.get x22)) ≤ Nat.cast
       (x20.get x21).val - Nat.cast (x20.get x22).val + slack D * Nat.cast x23) → (@LE.le ℕ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE ((x20.get x22).val) ((x20.get x21).val)) → ∀ (capture_1 : x19 → ℕ), Nat.cast
       (capture_1 x21) + slack D * Nat.cast x23 ≤ Nat.cast (x18 (x20.get x21)) → capture_1 x21 ≤ x18 (x20.get x22) + ((x20.get x21).val - (x20.get x22).val) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q5 := HFin g.J
        let q14 := Arr q5 (fixed ℕ)
        let q33 : (Hy ℝ) := hnatCast (ieval (Ramp.l r) x)
        let q34 := ieval (Ramp.l r) y
        let q35 : (Hy ℝ) := hnatCast q34
        have q36 := @hnatCast._proof_1 ℝ Real.instNatCast (ieval (Ramp.l r) x)
        let q43 := hpGet g.port
        let q44 := HP D.S q5
        let q51 := Arr D.S q5
        let q58 := fixed ℝ
        let q69 : (Hy ℝ) := hnatCast (hval x) - hnatCast (hval y)
        let q70 : (Hy ℝ) := hnatCast (order r)
        let q71 := std (slack D) * q70
        have q72 := @instSubHy._proof_1 ℝ Real.instSub (hnatCast (hval x)) (hnatCast (hval y))
        have q82 := @instMulHy._proof_1 ℝ Real.instMul (std (slack D)) q70
        let q117 := Layer.level (lo p j r)
        let q118 := ieval q117 a
        let q119 : (Hy ℝ) := hnatCast q118
        have q163 := @instAddHy._proof_1 ℕ instAddNat q34 (hval x - hval y)
        have q178 := @instSubHy._proof_1 ℕ instSubNat (hval x) (hval y)
        have q207 := fun (q1 : ShelfModel.Stage) => have q205 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 g.J q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q7 :);
          have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q8 (@Transfer.tr_std q1 Type ℕ) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q204 := (fun
          (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Fin (q2 (q11.run i)) → ℕ) (q13 : Rep q11.stage (Ramp.l r) q12) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q2 (q11.run i))
          (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :); have q202 := (fun (q15 : ShelfModel.Sample → Type) (q16 : Rep q11.stage D.S q15) =>
          have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q15 (@Transfer.Prog.models_empty q11.stage) q16 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin g.J) _ (fun i => Fin (q2
          (q11.run i))) q17 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q20 :); have q200 := (fun (q22 : Reidx q11.stage) (q23 : (i : ShelfModel.Sample) → Port (q15 (q22.run i)) (Fin (q2 (q11.run
          (q22.run i))))) (q24 : Rep q22.stage g.port q23) => have q198 := (fun (q25 : Reidx q22.stage) (q26 : (i : ShelfModel.Sample) → q15 (q22.run (q25.run i))) (q27 : Rep q25.stage a q26) => have q196 := (fun (q28 : Reidx q25.stage)
          (q29 : (i : ShelfModel.Sample) → q15 (q22.run (q25.run (q28.run i)))) (q30 : Rep q28.stage b q29) => have q37 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q22) q25) q28 :); have q38 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q2 (q11.run (q22.run (q25.run (q28.run i))))) (@Transfer.Prog.models_empty q28.stage) q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q38 :);
          have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => Fin (q2 (q11.run (q22.run (q25.run (q28.run i)))))) (@Transfer.Prog.models_empty q28.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q40 (@Transfer.tr_std q28.stage Type ℕ) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ (Ramp.l r) _ (fun i => q12 (q22.run (q25.run (q28.run i)))) q41
          (@Rep.reidx _ q14 _ _ _ (@Rep.reidx _ q14 _ _ _ (@Rep.reidx _ q14 _ _ q12 q13 q22) q25) q28) :); have q45 := (Rep.reidx (Rep.reidx (Rep.reidx q16 q22) q25) q28 :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ D.S _ (fun i => q15 (q22.run (q25.run (q28.run i)))) (@Transfer.Prog.models_empty q28.stage) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => Fin (q2 (q11.run (q22.run (q25.run
          (q28.run i)))))) q46 q39 :); have q48 := (Rep.reidx (@Rep.reidx _ _ _ g.port q23 q24 q25) q28 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q44 _ g.port _ (fun i => q23 (q25.run (q28.run i))) q47 q48 :);
          have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 D.S q5 g.port) _ q49 :); have q52 := (@Transfer.Prog.models_push q28.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q51 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S) q5) q43 (fun i => ⟨⟨PUnit.unit, q15 (q22.run (q25.run (q28.run i)))⟩, Fin (q2 (q11.run (q22.run (q25.run
          (q28.run i)))))⟩) (fun i => (q23 (q25.run (q28.run i))).get) q47 q50 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ a _ (fun i => q26 (q28.run i)) q52 (Rep.reidx q27 q28) :);
          have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S q5 q43 a) _ q53 :); have q55 := (@Transfer.Prog.models_push q28.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q5
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5)
          (fixed ℕ)) (Ramp.l r)) x (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q11.run (q22.run (q25.run (q28.run i)))))⟩, ℕ⟩, q12 (q22.run (q25.run (q28.run i)))⟩) (fun i => (q23 (q25.run (q28.run i))).get (q26 (q28.run i))) q42 q54 :);
          have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q5 (fixed ℕ) (Ramp.l r) x) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval (Ramp.l r) x) _ (fun i => q12 (q22.run (q25.run
          (q28.run i))) ((q23 (q25.run (q28.run i))).get (q26 (q28.run i)))) (@Transfer.Prog.models_empty q28.stage) q56 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q58 _ q33 _ (fun i => Nat.cast (q12 (q22.run (q25.run
          (q28.run i))) ((q23 (q25.run (q28.run i))).get (q26 (q28.run i))))) (@Transfer.Prog.models_empty q28.stage) (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q57) :); have q60 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) D.S _ b _ q29 q52 q30 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S q5 q43 b) _ q60 :); have q62 := (@Transfer.Prog.models_push q28.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q5 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) (fixed ℕ)) (Ramp.l r)) y (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q11.run (q22.run (q25.run (q28.run i)))))⟩, ℕ⟩, q12 (q22.run (q25.run (q28.run i)))⟩) (fun i =>
          (q23 (q25.run (q28.run i))).get (q29 i)) q42 q61 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q5 (fixed ℕ) (Ramp.l r) y) _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q34 _
          (fun i => q12 (q22.run (q25.run (q28.run i))) ((q23 (q25.run (q28.run i))).get (q29 i))) (@Transfer.Prog.models_empty q28.stage) q63 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast q34) _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q58 _ q35 _ (fun i => Nat.cast (q12 (q22.run (q25.run (q28.run i))) ((q23 (q25.run (q28.run i))).get
          (q29 i)))) q59 q65 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q33 q35) _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q58 _ (q33 - q35) _ (fun i => Nat.cast (q12 (q22.run
          (q25.run (q28.run i))) ((q23 (q25.run (q28.run i))).get (q26 (q28.run i)))) - Nat.cast (q12 (q22.run (q25.run (q28.run i))) ((q23 (q25.run (q28.run i))).get (q29 i)))) (@Transfer.Prog.models_empty q28.stage) q67 :);
          have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 g.J x) _ (@Transfer.Prog.models_push _ _ _ q5 _ x _ _ q38 q54) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval x) _ (fun i => ((q23 (q25.run
          (q28.run i))).get (q26 (q28.run i))).val) (@Transfer.Prog.models_empty q28.stage) q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hval x)) _ q74 :);
          have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q58 _ (hnatCast (hval x)) _ (fun i => Nat.cast ((q23 (q25.run (q28.run i))).get (q26 (q28.run i))).val) (@Transfer.Prog.models_empty q28.stage) q75 :);
          have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 g.J y) _ (@Transfer.Prog.models_push _ _ _ q5 _ y _ _ q38 q61) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval y) _ (fun i => ((q23 (q25.run
          (q28.run i))).get (q29 i)).val) (@Transfer.Prog.models_empty q28.stage) q77 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hval y)) _ q78 :); have q80 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q58 _ (hnatCast (hval y)) _ (fun i => Nat.cast ((q23 (q25.run (q28.run i))).get (q29 i)).val) q76 q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q58 _ q69 _ (fun i => Nat.cast ((q23 (q25.run
          (q28.run i))).get (q26 (q28.run i))).val - Nat.cast ((q23 (q25.run (q28.run i))).get (q29 i)).val) (@Transfer.Prog.models_empty q28.stage) (Transfer.Prog.rep_read _ _ _ _ _ q72 _ q80) :); have q83 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q58 _ (std (slack D)) _ (fun i => slack D) (@Transfer.Prog.models_empty q28.stage) (@Transfer.tr_std q28.stage ℝ (slack D)) :); have q194 := (fun (q31 : ShelfModel.Sample → ℕ) (q32 : Rep q28.stage (order r) q31) =>
          have q84 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (order r) _ q31 (@Transfer.Prog.models_empty q28.stage) q32 :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast
          (order r)) _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q58 _ q70 _ (fun i => Nat.cast (q31 i)) q83 q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q58 _ q71 _ (fun i => slack D * Nat.cast
          (q31 i)) q81 (Transfer.Prog.rep_read _ _ _ _ _ q82 _ q86) :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q69 q71) _ q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q58 _
          (q69 + q71) _ (fun i => Nat.cast ((q23 (q25.run (q28.run i))).get (q26 (q28.run i))).val - Nat.cast ((q23 (q25.run (q28.run i))).get (q29 i)).val + slack D * Nat.cast (q31 i)) q68 q88 :); have q90 := (Transfer.Prog.tr_readProp _
          (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q89 :); have q193 := (fun (q91 : Reidx q28.stage) (q92 : ∀ (i : ShelfModel.Sample), Nat.cast (q12 (q22.run (q25.run (q28.run (q91.run i)))) ((q23 (q25.run (q28.run (q91.run i)))).get (q26 (q28.run
          (q91.run i))))) - Nat.cast (q12 (q22.run (q25.run (q28.run (q91.run i)))) ((q23 (q25.run (q28.run (q91.run i)))).get (q29 (q91.run i)))) ≤ Nat.cast ((q23 (q25.run (q28.run (q91.run i)))).get (q26 (q28.run
          (q91.run i)))).val - Nat.cast ((q23 (q25.run (q28.run (q91.run i)))).get (q29 (q91.run i))).val + slack D * Nat.cast (q31 (q91.run i))) => have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q15 (q22.run
          (q25.run (q28.run (q91.run i))))) (@Transfer.Prog.models_empty q91.stage) (Rep.reidx q45 q91) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q2 (q11.run (q22.run (q25.run (q28.run
          (q91.run i)))))) (@Transfer.Prog.models_empty q91.stage) (@Rep.reidx _ _ _ g.J _ q37 q91) :); have q95 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ q5 _ (fun i => Fin (q2 (q11.run (q22.run (q25.run (q28.run (q91.run i))))))) q93 q95 :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 D.S q5 g.port) _ (@Transfer.Prog.models_push _ _ _ q44 _ _ _ _ q96
          (@Rep.reidx _ _ _ g.port _ q48 q91)) :); have q98 := (@Transfer.Prog.models_push q91.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q51 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S) q5) q43 (fun i => ⟨⟨PUnit.unit, q15 (q22.run (q25.run (q28.run (q91.run i))))⟩, Fin (q2 (q11.run (q22.run (q25.run (q28.run (q91.run i))))))⟩) (fun i =>
          (q23 (q25.run (q28.run (q91.run i)))).get) q96 q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ b _ (fun i => q29 (q91.run i)) q98 (Rep.reidx q30 q91) :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 D.S q5 q43 b) _ q99 :); have q101 := (@Transfer.Prog.models_push q91.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty g.J) y (fun i =>
          ⟨PUnit.unit, q2 (q11.run (q22.run (q25.run (q28.run (q91.run i)))))⟩) (fun i => (q23 (q25.run (q28.run (q91.run i)))).get (q29 (q91.run i))) q94 q100 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hval._proof_1 g.J y) _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval y) _ (fun i => ((q23 (q25.run (q28.run (q91.run i)))).get (q29 (q91.run i))).val)
          (@Transfer.Prog.models_empty q91.stage) q102 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S q5 q43 a) _ (@Transfer.Prog.models_push _ _ _ _ _ a _ _ q98 (@Rep.reidx _ _ _ a _ (Rep.reidx q27 q28) q91)) :);
          have q105 := (@Transfer.Prog.models_push q91.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty g.J) x (fun i => ⟨PUnit.unit, q2 (q11.run (q22.run (q25.run
          (q28.run (q91.run i)))))⟩) (fun i => (q23 (q25.run (q28.run (q91.run i)))).get (q26 (q28.run (q91.run i)))) q94 q104 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 g.J x) _ q105 :);
          have q107 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval x) _ (fun i => ((q23 (q25.run (q28.run (q91.run i)))).get (q26 (q28.run (q91.run i)))).val) q103 q106 :); have q108 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q107 :); have q140 := (Rep.reidx (@Rep.reidx _ q14 _ _ _ (@Rep.reidx _ q14 _ _ _ (@Rep.reidx _ q14 _ _ q12 q13 q22) q25) q28) q91 :); have q192 := (fun (q109 : Reidx q91.stage)
          (q110 : ∀ (i : ShelfModel.Sample), ((q23 (q25.run (q28.run (q91.run (q109.run i))))).get (q29 (q91.run (q109.run i)))).val ≤ ((q23 (q25.run (q28.run (q91.run (q109.run i))))).get (q26 (q28.run (q91.run (q109.run i))))).val) =>
          have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q15 (q22.run (q25.run (q28.run (q91.run (q109.run i)))))) (@Transfer.Prog.models_empty q109.stage) (@Rep.reidx _ q4 _ D.S _
          (Rep.reidx q45 q91) q109) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q111 (@Transfer.tr_std q109.stage Type ℕ) :); have q113 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q112 :); have q190 := (fun (q114 : Reidx q109.stage) (q115 : (i : ShelfModel.Sample) → q15 (q22.run (q25.run (q28.run (q91.run (q109.run (q114.run i)))))) → ℕ) (q116 : Rep q114.stage q117 q115) =>
          have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q15 (q22.run (q25.run (q28.run (q91.run (q109.run (q114.run i))))))) (@Transfer.Prog.models_empty q114.stage) (@Rep.reidx _ q4 _ D.S _
          (@Rep.reidx _ q4 _ D.S _ (Rep.reidx q45 q91) q109) q114) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q120 (@Transfer.tr_std q114.stage Type ℕ) :);
          have q122 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr D.S (fixed ℕ)) _ q117 _ q115 q121 q116 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ a _ (fun i => q26 (q28.run (q91.run (q109.run
          (q114.run i))))) q122 (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a _ (Rep.reidx q27 q28) q91) q109) q114) :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S (fixed ℕ) q117 a) _ q123 :);
          have q125 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q118 _ (fun i => q115 i (q26 (q28.run (q91.run (q109.run (q114.run i)))))) (@Transfer.Prog.models_empty q114.stage) q124 :);
          have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q118) _ q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q58 _ q119 _ (fun i => Nat.cast (q115 i (q26 (q28.run (q91.run (q109.run
          (q114.run i))))))) (@Transfer.Prog.models_empty q114.stage) q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q58 _ (std (slack D)) _ (fun i => slack D) (@Transfer.Prog.models_empty q114.stage)
          (@Transfer.tr_std q114.stage ℝ (slack D)) :); have q129 := (Rep.reidx (Rep.reidx (Rep.reidx q32 q91) q109) q114 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (order r) _ (fun i => q31 (q91.run (q109.run
          (q114.run i)))) (@Transfer.Prog.models_empty q114.stage) q129 :); have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (order r)) _ q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q58 _ q70 _ (fun i => Nat.cast (q31 (q91.run (q109.run (q114.run i))))) q128 q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q58 _ q71 _ (fun i => slack D * Nat.cast (q31 (q91.run (q109.run (q114.run i))))) q127
          (Transfer.Prog.rep_read _ _ _ _ _ q82 _ q132) :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q119 q71) _ q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q58 _ (q119 + q71) _
          (fun i => Nat.cast (q115 i (q26 (q28.run (q91.run (q109.run (q114.run i)))))) + slack D * Nat.cast (q31 (q91.run (q109.run (q114.run i))))) (@Transfer.Prog.models_empty q114.stage) q134 :);
          have q136 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q2 (q11.run (q22.run (q25.run (q28.run (q91.run (q109.run (q114.run i)))))))) (@Transfer.Prog.models_empty q114.stage) (@Rep.reidx _ _ _ g.J _
          (@Rep.reidx _ _ _ g.J _ (@Rep.reidx _ _ _ g.J _ q37 q91) q109) q114) :); have q137 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => Fin
          (q2 (q11.run (q22.run (q25.run (q28.run (q91.run (q109.run (q114.run i))))))))) (@Transfer.Prog.models_empty q114.stage) q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q138
          (@Transfer.tr_std q114.stage Type ℕ) :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ (Ramp.l r) _ (fun i => q12 (q22.run (q25.run (q28.run (q91.run (q109.run (q114.run i))))))) q139 (Rep.reidx
          (Rep.reidx q140 q109) q114) :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => Fin (q2 (q11.run (q22.run (q25.run (q28.run (q91.run (q109.run (q114.run i))))))))) q120 q137 :);
          have q143 := (Rep.reidx (@Rep.reidx _ _ _ g.port _ (@Rep.reidx _ _ _ g.port _ q48 q91) q109) q114 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q44 _ g.port _ (fun i => q23 (q25.run (q28.run (q91.run
          (q109.run (q114.run i)))))) q142 q143 :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 D.S q5 g.port) _ q144 :); have q146 := (@Transfer.Prog.models_push q114.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
          (fun ρ => ρ.1.2 → ρ.2) q51 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S) q5) q43 (fun i => ⟨⟨PUnit.unit, q15 (q22.run (q25.run (q28.run
          (q91.run (q109.run (q114.run i))))))⟩, Fin (q2 (q11.run (q22.run (q25.run (q28.run (q91.run (q109.run (q114.run i))))))))⟩) (fun i => (q23 (q25.run (q28.run (q91.run (q109.run (q114.run i)))))).get) q142 q145 :);
          have q147 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ a _ (fun i => q26 (q28.run (q91.run (q109.run (q114.run i))))) q146 (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a _
          (Rep.reidx q27 q28) q91) q109) q114) :); have q148 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S q5 q43 a) _ q147 :); have q149 := (@Transfer.Prog.models_push q114.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q5 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) (fixed ℕ)) (Ramp.l r)) x (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q11.run (q22.run (q25.run (q28.run (q91.run (q109.run (q114.run i))))))))⟩, ℕ⟩, q12 (q22.run
          (q25.run (q28.run (q91.run (q109.run (q114.run i))))))⟩) (fun i => (q23 (q25.run (q28.run (q91.run (q109.run (q114.run i)))))).get (q26 (q28.run (q91.run (q109.run (q114.run i)))))) q141 q148 :);
          have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q5 (fixed ℕ) (Ramp.l r) x) _ q149 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval (Ramp.l r) x) _ (fun i => q12 (q22.run (q25.run
          (q28.run (q91.run (q109.run (q114.run i)))))) ((q23 (q25.run (q28.run (q91.run (q109.run (q114.run i)))))).get (q26 (q28.run (q91.run (q109.run (q114.run i))))))) (@Transfer.Prog.models_empty q114.stage) q150 :);
          have q152 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q58 _ q33 _ (fun i => Nat.cast (q12 (q22.run (q25.run (q28.run (q91.run (q109.run (q114.run i)))))) ((q23 (q25.run (q28.run (q91.run (q109.run (q114.run i)))))).get (q26
          (q28.run (q91.run (q109.run (q114.run i)))))))) q135 (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q151) :); have q153 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q152 :); have q189 := (fun (q154 : Reidx q114.stage)
          (q155 : ∀ (i : ShelfModel.Sample), Nat.cast (q115 (q154.run i) (q26 (q28.run (q91.run (q109.run (q114.run (q154.run i))))))) + slack D * Nat.cast (q31 (q91.run (q109.run (q114.run (q154.run i))))) ≤ Nat.cast (q12 (q22.run (q25.run
          (q28.run (q91.run (q109.run (q114.run (q154.run i))))))) ((q23 (q25.run (q28.run (q91.run (q109.run (q114.run (q154.run i))))))).get (q26 (q28.run (q91.run (q109.run (q114.run (q154.run i))))))))) =>
          have q156 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q15 (q22.run (q25.run (q28.run (q91.run (q109.run (q114.run (q154.run i)))))))) (@Transfer.Prog.models_empty q154.stage) (@Rep.reidx _ q4 _ D.S _
          (@Rep.reidx _ q4 _ D.S _ (@Rep.reidx _ q4 _ D.S _ (Rep.reidx q45 q91) q109) q114) q154) :); have q157 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q156 (@Transfer.tr_std q154.stage Type ℕ) :);
          have q158 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr D.S (fixed ℕ)) _ q117 _ (fun i => q115 (q154.run i)) q157 (@Rep.reidx _ _ _ q117 q115 q116 q154) :); have q159 := (Rep.reidx (@Rep.reidx _ _ _ a _
          (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a _ (Rep.reidx q27 q28) q91) q109) q114) q154 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ a _ (fun i => q26 (q28.run (q91.run (q109.run (q114.run
          (q154.run i)))))) q158 q159 :); have q161 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S (fixed ℕ) q117 a) _ q160 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q118 _ (fun i => q115 (q154.run i)
          (q26 (q28.run (q91.run (q109.run (q114.run (q154.run i))))))) (@Transfer.Prog.models_empty q154.stage) q161 :); have q164 := (Rep.reidx (@Rep.reidx _ _ _ g.J _ (@Rep.reidx _ _ _ g.J _
          (@Rep.reidx _ _ _ g.J _ q37 q91) q109) q114) q154 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q2 (q11.run (q22.run (q25.run (q28.run (q91.run (q109.run (q114.run (q154.run i)))))))))
          (@Transfer.Prog.models_empty q154.stage) q164 :); have q166 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q165 :); have q167 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => Fin (q2 (q11.run (q22.run
          (q25.run (q28.run (q91.run (q109.run (q114.run (q154.run i)))))))))) (@Transfer.Prog.models_empty q154.stage) q166 :); have q168 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q167
          (@Transfer.tr_std q154.stage Type ℕ) :); have q169 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ (Ramp.l r) _ (fun i => q12 (q22.run (q25.run (q28.run (q91.run (q109.run (q114.run (q154.run i)))))))) q168
          (@Rep.reidx _ q14 _ _ _ (Rep.reidx (Rep.reidx q140 q109) q114) q154) :); have q170 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => Fin (q2 (q11.run (q22.run (q25.run (q28.run (q91.run (q109.run (q114.run
          (q154.run i)))))))))) q156 q166 :); have q171 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 D.S q5 g.port) _ (@Transfer.Prog.models_push _ _ _ q44 _ _ _ _ q170 (@Rep.reidx _ _ _ g.port _ q143 q154)) :);
          have q172 := (@Transfer.Prog.models_push q154.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q51 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q4 Transfer.Prog.empty D.S) q5) q43 (fun i => ⟨⟨PUnit.unit, q15 (q22.run (q25.run (q28.run (q91.run (q109.run (q114.run (q154.run i)))))))⟩, Fin (q2 (q11.run (q22.run (q25.run (q28.run (q91.run (q109.run (q114.run
          (q154.run i)))))))))⟩) (fun i => (q23 (q25.run (q28.run (q91.run (q109.run (q114.run (q154.run i))))))).get) q170 q171 :); have q173 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ b _ (fun i => q29 (q91.run (q109.run
          (q114.run (q154.run i))))) q172 (@Rep.reidx _ _ _ b _ (@Rep.reidx _ _ _ b _ (@Rep.reidx _ _ _ b _ (Rep.reidx q30 q91) q109) q114) q154) :); have q174 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S q5 q43 b) _ q173 :);
          have q175 := (@Transfer.Prog.models_push q154.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q5 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q14
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) (fixed ℕ)) (Ramp.l r)) y (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q11.run (q22.run (q25.run (q28.run
          (q91.run (q109.run (q114.run (q154.run i)))))))))⟩, ℕ⟩, q12 (q22.run (q25.run (q28.run (q91.run (q109.run (q114.run (q154.run i)))))))⟩) (fun i => (q23 (q25.run (q28.run (q91.run (q109.run (q114.run (q154.run i))))))).get (q29
          (q91.run (q109.run (q114.run (q154.run i)))))) q169 q174 :); have q176 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q5 (fixed ℕ) (Ramp.l r) y) _ q175 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q34 _ (fun i => q12 (q22.run (q25.run (q28.run (q91.run (q109.run (q114.run (q154.run i))))))) ((q23 (q25.run (q28.run (q91.run (q109.run (q114.run (q154.run i))))))).get (q29 (q91.run (q109.run (q114.run
          (q154.run i))))))) (@Transfer.Prog.models_empty q154.stage) q176 :); have q179 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 g.J x) _ (@Transfer.Prog.models_push _ _ _ q5 _ x _ _ q165 (@Transfer.Prog.rep_read _ _ _ _ _ q5
          (@ieval._proof_1 D.S q5 q43 a) _ (@Transfer.Prog.models_push _ _ _ _ _ a _ _ q172 q159))) :); have q180 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval x) _ (fun i => ((q23 (q25.run (q28.run (q91.run (q109.run
          (q114.run (q154.run i))))))).get (q26 (q28.run (q91.run (q109.run (q114.run (q154.run i))))))).val) (@Transfer.Prog.models_empty q154.stage) q179 :); have q181 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval y) _
          (fun i => ((q23 (q25.run (q28.run (q91.run (q109.run (q114.run (q154.run i))))))).get (q29 (q91.run (q109.run (q114.run (q154.run i)))))).val) q180 (@Transfer.Prog.rep_read _ _ _ _ _ _ (@hval._proof_1 g.J y) _
          (@Transfer.Prog.models_push _ _ _ q5 _ y _ _ q165 q174)) :); have q182 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval x - hval y) _ (fun i => ((q23 (q25.run (q28.run (q91.run (q109.run (q114.run
          (q154.run i))))))).get (q26 (q28.run (q91.run (q109.run (q114.run (q154.run i))))))).val - ((q23 (q25.run (q28.run (q91.run (q109.run (q114.run (q154.run i))))))).get (q29 (q91.run (q109.run (q114.run (q154.run i)))))).val) q177
          (Transfer.Prog.rep_read _ _ _ _ _ q178 _ q181) :); have q183 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q34 + (hval x - hval y)) _ (fun i => q12 (q22.run (q25.run (q28.run (q91.run (q109.run (q114.run
          (q154.run i))))))) ((q23 (q25.run (q28.run (q91.run (q109.run (q114.run (q154.run i))))))).get (q29 (q91.run (q109.run (q114.run (q154.run i)))))) + (((q23 (q25.run (q28.run (q91.run (q109.run (q114.run (q154.run i))))))).get (q26
          (q28.run (q91.run (q109.run (q114.run (q154.run i))))))).val - ((q23 (q25.run (q28.run (q91.run (q109.run (q114.run (q154.run i))))))).get (q29 (q91.run (q109.run (q114.run (q154.run i)))))).val)) q162
          (Transfer.Prog.rep_read _ _ _ _ _ q163 _ q182) :); have q184 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q183 :); have q187 := (fun (q185 : ShelfModel.Sample) => q0 _ _ _ _ _ _ _ (q92 (q109.run (q114.run
          (q154.run q185)))) (q110 (q114.run (q154.run q185))) _ (q155 q185) :); (Transfer.doneBase q154.stage _ (Transfer.finish _ _ q184 q187) :) :); (Transfer.dischargeProof _ _ _ h _ q153 q189 :) :); (Transfer.discharge _ _ (Arr D.S
          (fixed ℕ)) _ _ q113 q190 :) :); (Transfer.dischargeProof _ _ _ l _ q108 q192 :) :); (Transfer.dischargeProof _ _ _ k _ q90 q193 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28.stage Type ℕ) q194 :) :);
          (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q16 q22) q25) q196 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q16 q22) q198 :) :); (Transfer.discharge _ _ (HP D.S (HFin g.J)) _ _ q21 q200 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage (Type 1) Type) q202 :) :); (Transfer.discharge _ _ q14 _ _ q10 q204 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q205 :)
        exact Transfer.doneClose _ _ q207); clear a b w hb x y ha h l k; intro capture capture capture capture a b capture k l capture h)
    rw [← Nat.cast_le (α := ℝ), Nat.cast_add, Nat.cast_sub l]
    linarith

open Stage.Obj

theorem curtain (S : Square D) (s : S.menu) {ι} [Fintype ι] b (t : ι → Option Stamp) h :
    S.curtain s (p.clip j b t h) = ((S.slot s).block p.block j).map (S.web s b t) := by
  let M := p.clip j b t h
  have row (i : ι) : (S.slot s).block M.block (j,i) =
      (S.slot s).block p.block j * (S.slot s).block b i := by
    unfold BAction.block
    rw [← (S.slot s).vert_mul (Op.rat_block ..) (Op.rat_block ..)]
    congr 1
    simp only [Op.block,Op.mask_mul]
    congr 1
    unfold M clip; (suffices q0 : ∀ (capture : Type) (capture_1 : Port capture (Fin p.1)) (b : capture → ι), (fun x => (fun x => (capture_1.get x, b x)) x = (j, i)) = fun i_1 => (fun x => capture_1.get x = j) i_1 ∧ (fun x =>
                      b x = i) i_1 from (by
                       set_option backward.isDefEq.respectTransparency false in
                       let q10 := HP D.S (fixed (Fin p.R))
                       let q17 := Arr D.S (fixed ι)
                       let q18 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.R)) (fun ρ => ρ.1.2 → ι) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Port ρ.2 (Fin p.R)) q10
                         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) p.port) b
                       let q19 := Arr D.S (fixed (Fin p.R × ι))
                       have q46 := fun (q20 : ShelfModel.Stage) => have q44 := (fun (q21 : ShelfModel.Sample → Type) (q22 : Rep q20 D.S q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q21
                         (@Transfer.Prog.models_empty q20) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Fin p.R)) _ (fun i => Fin p.R) q23 (@Transfer.tr_std q20 Type (Fin p.R)) :);
                         have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q24 :); have q43 := (fun (q26 : Reidx q20) (q27 : (i : ShelfModel.Sample) → Port (q21 (q26.run i)) (Fin p.R))
                         (q28 : Rep q26.stage p.port q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q21 (q26.run i)) (@Transfer.Prog.models_empty q26.stage)
                         (Rep.reidx q22 q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q29 (@Transfer.tr_std q26.stage Type ι) :);
                         have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q42 := (fun (q32 : Reidx q26.stage) (q33 : (i : ShelfModel.Sample) → q21 (q26.run (q32.run i)) → ι) (q34 : Rep q32.stage b q33) =>
                         have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q21 (q26.run (q32.run i))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx q22 q26) q32) :);
                         have q36 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.2 (Fin p.R)) q10 _ p.port _ (fun i => q27 (q32.run i)) q35 (Rep.reidx q28 q32) :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
                         ρ.1.2 → ι) q17 _ b _ q33 q36 q34 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q21 (q26.run (q32.run i))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx
                         (Rep.reidx q22 q26) q32) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Fin p.R × ι)) _ (fun i => Fin p.R × ι) q38 (@Transfer.tr_std q32.stage Type
                         (Fin p.R × ι)) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :); have q41 := (@Transfer.Prog.fits q32.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.R)) × (ρ.1.2 → ι))
                         (fun ρ => ρ.1.1.2 → Fin p.R × ι) (fun ρ x => (ρ.1.2.get x, ρ.2 x)) q18 q19 (fun i => ⟨⟨⟨PUnit.unit, q21 (q26.run (q32.run i))⟩, q27 (q32.run i)⟩, q33 i⟩) q37 q40 :); (Transfer.doneBase q32.stage _ q41 :) :);
                         (Transfer.discharge _ _ q17 _ _ q31 q42 :) :); (Transfer.discharge _ _ q10 _ _ q25 q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type 1) Type) q44 :)
                       have q47 := Transfer.doneClose _ _ q46
                       let q48 := some s.val
                       have q58 := @Eq.refl (Option Stamp) q48
                       have q59 := fun (q56 : q48 = q48) (q57 : q56 ≍ q58) => Stamp.Thin.refl s.val
                       have q69 := fun (q49 : Fin p.R × ι) (q50 : Stamp) (q51 : (if q49.1 = j then t q49.2 else q48) = some q50) => have q64 := (fun (q52 : ¬q49.1 = j) => have q53 := (Eq.mp (@congrFun' _ Prop _ _ (@congrArg _ _ _ q48 Eq
                         (@if_neg _ _ q52 _ _ q48)) _) q51 :); have q61 := (fun (q55 : q50 ≍ s.val) => @Eq.ndrec Stamp s.val (fun v => ∀ (e : q48 = some v), e ≍ q58 → Stamp.Thin v s.val) q59 q50 (Eq.symm (eq_of_heq q55)) q53 :);
                         have q62 := (fun (q54 : some q50 = q48) => Option.some.noConfusion q54 q61 :); (@Eq.casesOn (Option Stamp) q48 (fun a t => some q50 = a → q53 ≍ t → Stamp.Thin q50 s.val) (some q50) q53 q62 rfl (HEq.refl q53) :) :);
                         have q67 := (fun (q65 : q49.1 = j) => have q66 := (Eq.mp (@congrFun' _ Prop _ _ (@congrArg _ _ _ _ Eq (@if_pos _ _ q65 _ _ q48)) _) q51 :); (h _ _ q66 :) :);
                         (@Decidable.casesOn (q49.1 = j) (fun x => Stamp.Thin q50 s.val) (instDecidableEqFin p.R q49.1 j) q64 q67 :)
                       let q70 := { block := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.R)) × (ρ.1.2 → ι)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.R)) × (ρ.1.2 → ι)) =>
                                      ρ.1.1.2 → Fin p.R × ι) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Port ρ.2 (Fin p.R)) × (ρ.1.2 → ι)) (x : ρ.1.1.2) => (Port.get ρ.1.2 x, ρ.2 x)) q18 q19 q47, t := fun (a : Fin p.R × ι) =>
                                      if a.1 = j then t a.2 else q48, thin := q69 : Layer D (s.val (p := fun (x : Stamp) => x ∈ S.menu)) (Fin p.R × ι) }.block
                       let q84 := IPred D.S
                       let q85 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S
                       have q86 := @Op.block._proof_1 D.S (Fin p.R) (block p) j
                       let q87 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Fin p.R)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x = j) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Fin p.R) (Arr D.S (fixed
                         (Fin p.R))) q85 (block p)) q84 q86
                       have q94 := @Op.block._proof_1 D.S ι b i
                       let q95 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x = i) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) q17 q85 b) q84 q94
                       have q106 := fun (q75 : ShelfModel.Stage) => have q104 := (fun (q76 : ShelfModel.Sample → Type) (q77 : Rep q75 D.S q76) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q76
                         (@Transfer.Prog.models_empty q75) q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q78 (@Transfer.tr_std q75 Type Prop) :);
                         have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q79 :); have q103 := (fun (q81 : Reidx q75) (q82 : (i : ShelfModel.Sample) → q76 (q81.run i) → Prop) (q83 : Rep q81.stage q87 q82) =>
                         have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q76 (q81.run i)) (@Transfer.Prog.models_empty q81.stage) (Rep.reidx q77 q81) :);
                         have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q88 (@Transfer.tr_std q81.stage Type Prop) :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ =>
                         ρ.1.2 → ρ.2) _ _ q89 :); have q102 := (fun (q91 : Reidx q81.stage) (q92 : (i : ShelfModel.Sample) → q76 (q81.run (q91.run i)) → Prop) (q93 : Rep q91.stage q95 q92) => have q96 := (Transfer.Prog.models_push _
                         (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q76 (q81.run (q91.run i))) (@Transfer.Prog.models_empty q91.stage) (Rep.reidx (Rep.reidx q77 q81) q91) :); have q97 := (Transfer.Prog.models_push _
                         (fun ρ => ρ.2 → Prop) q84 _ q87 _ (fun i => q82 (q91.run i)) q96 (Rep.reidx q83 q91) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q84 _ q95 _ q92 q97 q93 :);
                         have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q96 (@Transfer.tr_std q91.stage Type Prop) :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ =>
                         ρ.1.2 → ρ.2) _ _ q99 :); have q101 := (@Transfer.Prog.fits q91.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∧ ρ.2 i) (Transfer.Prog.push
                         ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) q84 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q84 q85 q87) q95) q84 (fun i => ⟨⟨⟨PUnit.unit, q76 (q81.run
                         (q91.run i))⟩, q82 (q91.run i)⟩, q92 i⟩) q98 q100 :); (Transfer.doneBase q91.stage _ q101 :) :); (Transfer.discharge _ _ q84 _ _ q90 q102 :) :); (Transfer.discharge _ _ q84 _ _ q80 q103 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q75 (Type 1) Type) q104 :)
                       have q120 := fun (q1 : ShelfModel.Stage) => have q118 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2
                         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Fin p.R)) _ (fun i => Fin p.R) q4 (@Transfer.tr_std q1 Type (Fin p.R)) :);
                         have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q5 :); have q117 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Port (q2 (q7.run i)) (Fin p.R)) (q9 : Rep q7.stage p.port q8) =>
                         have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
                         have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q11 (@Transfer.tr_std q7.stage Type ι) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
                         ρ.1.2 → ρ.2) _ _ q12 :); have q116 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → q2 (q7.run (q14.run i)) → ι) (q16 : Rep q14.stage b q15) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Type)
                         (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q7) q14) :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ q47 _
                         (@Transfer.Prog.models_push _ _ _ q17 _ b _ q15 (@Transfer.Prog.models_push _ _ _ q10 _ p.port _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ D.S _ _ (@Transfer.Prog.models_empty q14.stage) (Rep.reidx
                         (Rep.reidx q3 q7) q14)) (@Rep.reidx _ q10 _ p.port q8 q9 q14)) q16) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Fin p.R × ι) q19 _ q70 _ (fun i x => ((q8 (q14.run i)).get x, q15 i x)) q71 q72 :);
                         have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (@Op.block._proof_1 D.S (Fin p.R × ι) q70 (j, i)) _ q73 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 D.S (fixed (Fin p.R)) p.port) _
                         (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ q85 _ _ _ q71 (@Transfer.tr_std _ Type _)) (@Rep.reidx _ q10 _ p.port q8 q9 q14)) :);
                         have q108 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Fin p.R) (Arr D.S (fixed (Fin p.R))) q85 (block p) (fun i => ⟨PUnit.unit, q2 (q7.run (q14.run i))⟩) (fun i => (q8
                         (q14.run i)).get) q71 q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) q84 _ q87 _ (fun i x => (q8 (q14.run i)).get x = j) q71 (Transfer.Prog.rep_read _ _ _ _ _ q86 _ q108) :);
                         have q110 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q84 _ q95 _ (fun i_1 x => q15 i_1 x = i) q109 (@Transfer.Prog.rep_read _ _ _ _ _ q84 q94 _
                         (@Transfer.Prog.models_push _ _ _ q17 q85 b _ q15 q71 q16)) :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q106) _ q110 :); have q114 := (fun (q112 : ShelfModel.Sample) => q0 (q2 (q7.run
                         (q14.run q112))) (q8 (q14.run q112)) (q15 q112) :); have q115 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q74 q111) q114 :); (Transfer.doneBase q14.stage _ q115 :) :);
                         (Transfer.discharge _ _ q17 _ _ q13 q116 :) :); (Transfer.discharge _ _ q10 _ _ q6 q117 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q118 :)
                       exact Transfer.doneClose _ _ q120); clear b M; intro capture capture b)
    funext x; simp
  have focus (i) : M.t (j,i) = t i := if_pos rfl
  change S.web s M.block M.t = _
  rw [Cabinet.web,Cabinet.web,Hom.map_iSup]
  apply le_antisymm
  · apply iSup_le; rintro ⟨k,i⟩
    by_cases h : k = j
    · subst k; rw [row, focus, Hom.mul_map]
      exact le_iSup_of_le i le_rfl
    rw [show M.t (k,i) = some s.val from if_neg h, S.suffix_self, Hom.map_bot]
    exact bot_le
  apply iSup_le; intro i
  apply le_iSup_of_le (j,i)
  rw [row, focus, Hom.mul_map]

end OAI.NumberTheory.ShaFiniteness.Gauge.Pad
