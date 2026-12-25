-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Scale
public import OAI.NumberTheory.EllipticRank.ScaleEj
public import OAI.NumberTheory.EllipticRank.Dense.Bill
public import OAI.NumberTheory.EllipticRank.Rebase.Raw

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

/-- Number of columns per quote. -/
abbrev Quota : NSA.Obj := HFin (EjN 14)

/-- Mesh resolution -/
abbrev quoteMesh : ℝˢ := Slack 590000000

structure QuoteData where
  s : Stamp
  x : ℝ
  y : ℝ

abbrev Quotes := fixed QuoteData
/-- Slot and widths to test single-column masks. -/
abbrev Quote := Hy QuoteData

namespace Quote
def s (r : Quote) : Slot := Transfer.Prog.read ((_ : PUnit.{1}) × QuoteData) (fun ρ => Stamp) (fun ρ => (delta% ρ.2).s) (Transfer.Prog.push PUnit.{1} (fun ρ => QuoteData) (fixed QuoteData) Transfer.Prog.empty r) (fixed Stamp) (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → QuoteData) (q3 : Rep q1 r q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => QuoteData) (fixed QuoteData) _ r _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ => ρ.2.s) _ (fixed Stamp) _ q4 (@Transfer.tr_std q1 Type Stamp) :); (Transfer.doneBase q1 _ q5 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type QuoteData) q6 :)
                                 exact Transfer.doneClose _ _ q8))
def x (r : Quote) : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × QuoteData) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).x) (Transfer.Prog.push PUnit.{1} (fun ρ => QuoteData) (fixed QuoteData) Transfer.Prog.empty r) (fixed ℝ) (by
                              (set_option backward.isDefEq.respectTransparency false in
                               have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → QuoteData) (q3 : Rep q1 r q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => QuoteData) (fixed QuoteData) _ r _ q2
                                 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.x) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type QuoteData) q6 :)
                               exact Transfer.doneClose _ _ q8))
def y (r : Quote) : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × QuoteData) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).y) (Transfer.Prog.push PUnit.{1} (fun ρ => QuoteData) (fixed QuoteData) Transfer.Prog.empty r) (fixed ℝ) (by
                              (set_option backward.isDefEq.respectTransparency false in
                               have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → QuoteData) (q3 : Rep q1 r q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => QuoteData) (fixed QuoteData) _ r _ q2
                                 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.y) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type QuoteData) q6 :)
                               exact Transfer.doneClose _ _ q8))
/-- Slope floor through precision, forced on filled carts by reduction rebates. -/
def floor (r : Quote) := (r.y - r.s.mu)*r.s.nu
end Quote

namespace Params
variable (z : Params)

/-- Admissible quote. Mass of slot measured by `mu` is significant
relative to mesh; widths at least `floorWide`, but may exceed the `Width`
range of a non-roomy trial. -/
def Client (c : Quote) :=
  z.Live c.s ∧ quoteMesh⁻¹ ≤ c.s.mu ∧
  z.floorWide ≤ c.x ∧ c.x ≤ z.ledge ∧ z.floorWide ≤ c.y ∧ c.y ≤ z.ledge

/-- Branch matrices allowed as columns: zero, or (dyadic case) booked
version of an integral matrix meeting the width limit with slack. -/
def Buys (c : Quote) (A : z.branch) :=
  A = 0 ∨ ∃ B : z.branch, A = z.booked B ∧ z.Dyad c.s ∧ z.OkB B ∧
    c.x + z.htB B + z.logSize z.bookingNum + (Ej 0)⁻¹ ≤ c.y

/-- Scale for surcharge. -/
def target (c : Quote) :=
  z.K0 / 100 * c.s.self

/-- Cart budget per unit at empty cut. -/
def cashBound (c : Quote) :=
  c.y*c.s.nu + z.K0/100000000 * c.s.self

/-- Batch of columns. Internal. -/
abbrev Cart := Arr Quota z.branch

def Filled (c : Quote) (f : z.Cart) :=
  ∀ i, z.Buys c (f i)

set_option maxHeartbeats 4000000 in
def replace (f : z.Cart) (i : Quota) (A : z.branch) : z.Cart :=
  Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × StationField) × Type) × (Fin (delta% (delta% (delta% ρ.1).1).2) → Gal((delta% (delta% ρ.1).2).K/ℚ) → Matrix (delta% ρ.2) (delta% ρ.2) (delta% (delta% ρ.1).2).K)) × Fin
    (delta% (delta% (delta% (delta% ρ.1).1).1).2)) × (Gal((delta% (delta% (delta% (delta% ρ.1).1).1).2).K/ℚ) → Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K))
    (fun ρ => Fin (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) → Gal((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K/ℚ) → Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2)
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K) (fun ρ => Function.update (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
    ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × StationField) × Type) × (Fin (delta% (delta% (delta% ρ.1).1).2) → Gal((delta% (delta% ρ.1).2).K/ℚ) → Matrix (delta% ρ.2) (delta% ρ.2) (delta% (delta% ρ.1).2).K)) × Fin
    (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ => Gal((delta% (delta% (delta% (delta% ρ.1).1).1).2).K/ℚ) → Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2)
    (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (branch z) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × StationField) × Type) × (Fin (delta% (delta% (delta% ρ.1).1).2) → Gal((delta% (delta% ρ.1).2).K/ℚ) → Matrix
    (delta% ρ.2) (delta% ρ.2) (delta% (delta% ρ.1).2).K)) (fun ρ => Fin (delta% (delta% (delta% (delta% ρ.1).1).1).2)) Quota (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × StationField) × Type) (fun ρ => Fin
    (delta% (delta% (delta% ρ.1).1).2) → Gal((delta% (delta% ρ.1).2).K/ℚ) → Matrix (delta% ρ.2) (delta% ρ.2) (delta% (delta% ρ.1).2).K) (Cart z) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × StationField) (fun ρ => Type)
    (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (EjN 14)) (delta% z.toAmbient.1))
    (delta% z.toSettings.12)) f) i) A) (Cart z) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q8 := GermKit.U.standard Type
       have q68 := fun (q1 : ShelfModel.Stage) => have q66 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (EjN 14) q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (EjN 14) _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Quota _ (fun i => Fin (q2 i))
         (@Transfer.Prog.models_empty q1) q10 :); have q64 := (fun (q4 : ShelfModel.Sample → StationField) (q5 : Rep q1 z.k q4) => have q16 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q4
         (@Transfer.Prog.models_empty q1) q5 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (NF.Gal z.k) _ (fun i => Gal((q4 i).K/ℚ))
         (@Transfer.Prog.models_empty q1) q17 :); have q62 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 z.L q6) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ z.L _ q6 (@Transfer.Prog.models_empty q1) q7 :);
         have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ z.L _ q6 q12 q7 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q4 q13 q5 :); have q15 := (Transfer.Prog.rep_readType _
         (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q14 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (mat z) _ (fun i => Matrix (q6 i) (q6 i) (q4 i).K) q18 q15 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (branch z) _ (fun i => Gal((q4 i).K/ℚ) → Matrix (q6 i) (q6 i) (q4 i).K) q11 q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ q21 :); have q61 := (fun (q23 : Reidx q1) (q24 : (i : ShelfModel.Sample) → Fin (q2 (q23.run i)) → Gal((q4 (q23.run i)).K/ℚ) → Matrix (q6 (q23.run i)) (q6 (q23.run i)) (q4 (q23.run i)).K)
         (q25 : Rep q23.stage f q24) => have q59 := (fun (q26 : Reidx q23.stage) (q27 : (i : ShelfModel.Sample) → Fin (q2 (q23.run (q26.run i)))) (q28 : Rep q26.stage i q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ =>
         StationField) (fixed StationField) _ z.k _ (fun i => q4 (q23.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q5 q23) q26) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Gal(ρ.2.K/ℚ)) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (NF.Gal z.k) _ (fun i => Gal((q4 (q23.run (q26.run i))).K/ℚ)) (@Transfer.Prog.models_empty q26.stage) q30 :);
         have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ z.L _ (fun i => q6 (q23.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q7 q23) q26) :); have q33 := (Transfer.Prog.models_push _
         (fun ρ => Type) q8 _ z.L _ (fun i => q6 (q23.run (q26.run i))) q32 (Rep.reidx (Rep.reidx q7 q23) q26) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q4 (q23.run
         (q26.run i))) q33 (Rep.reidx (Rep.reidx q5 q23) q26) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (mat z) _ (fun i =>
         Matrix (q6 (q23.run (q26.run i))) (q6 (q23.run (q26.run i))) (q4 (q23.run (q26.run i))).K) q31 q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q58 := (fun (q38 : Reidx q26.stage)
         (q39 : (i : ShelfModel.Sample) → Gal((q4 (q23.run (q26.run (q38.run i)))).K/ℚ) → Matrix (q6 (q23.run (q26.run (q38.run i)))) (q6 (q23.run (q26.run (q38.run i)))) (q4 (q23.run (q26.run (q38.run i)))).K)
         (q40 : Rep q38.stage A q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (EjN 14) _ (fun i => q2 (q23.run (q26.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx
         (Rep.reidx q3 q23) q26) q38) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q4 (q23.run (q26.run (q38.run i)))) q41 (Rep.reidx (Rep.reidx (Rep.reidx q5 q23) q26) q38) :);
         have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ z.L _ (fun i => q6 (q23.run (q26.run (q38.run i)))) q42 (Rep.reidx (Rep.reidx (Rep.reidx q7 q23) q26) q38) :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
         Fin ρ.1.1.2 → Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) (Cart z) _ f _ (fun i => q24 (q26.run (q38.run i))) q43 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q24 q25 q26) q38) :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
         Fin ρ.1.1.1.2) Quota _ i _ (fun i => q27 (q38.run i)) q44 (Rep.reidx q28 q38) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (branch z) _ A _ q39 q45 q40 :);
         have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ z.L _ (fun i => q6 (q23.run (q26.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx (Rep.reidx q7 q23) q26) q38) :);
         have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ z.L _ (fun i => q6 (q23.run (q26.run (q38.run i)))) q47 (Rep.reidx (Rep.reidx (Rep.reidx q7 q23) q26) q38) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
         StationField) (fixed StationField) _ z.k _ (fun i => q4 (q23.run (q26.run (q38.run i)))) q48 (Rep.reidx (Rep.reidx (Rep.reidx q5 q23) q26) q38) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (NF.Gal z.k) _ (fun i => Gal((q4 (q23.run (q26.run (q38.run i)))).K/ℚ)) (@Transfer.Prog.models_empty q38.stage)
         (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q23) q26) q38))) :); have q52 := (Transfer.Prog.models_push _
         (fun ρ => Type) q8 _ (mat z) _ (fun i => Matrix (q6 (q23.run (q26.run (q38.run i)))) (q6 (q23.run (q26.run (q38.run i)))) (q4 (q23.run (q26.run (q38.run i)))).K) q51 q50 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Quota _ (fun i => Fin (q2 (q23.run (q26.run (q38.run i))))) (@Transfer.Prog.models_empty q38.stage)
         (@Transfer.Prog.rep_readType _ _ _ _ _ q41) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (branch z) _ (fun i => Gal((q4 (q23.run (q26.run (q38.run i)))).K/ℚ) → Matrix (q6 (q23.run (q26.run (q38.run i)))) (q6
         (q23.run (q26.run (q38.run i)))) (q4 (q23.run (q26.run (q38.run i)))).K) q54 q53 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q55 :); have q57 := (@Transfer.Prog.fits q38.stage
         ((ρ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × StationField) × Type) × (Fin ρ.1.1.2 → Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K)) × Fin ρ.1.1.1.2) × (Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K)) (fun ρ =>
         Fin ρ.1.1.1.1.1.2 → Gal(ρ.1.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.1.1.2.K) (fun ρ => Function.update ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
         ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × StationField) × Type) × (Fin ρ.1.1.2 → Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K)) × Fin ρ.1.1.1.2) (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (branch z)
         (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × StationField) × Type) × (Fin ρ.1.1.2 → Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K)) (fun ρ => Fin ρ.1.1.1.2) Quota (Transfer.Prog.push
         ((_ : (_ : (_ : PUnit.{1}) × ℕ) × StationField) × Type) (fun ρ => Fin ρ.1.1.2 → Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) (Cart z) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × StationField) (fun ρ => Type) q8 (Transfer.Prog.push
         ((_ : PUnit.{1}) × ℕ) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (EjN 14)) z.k) z.L) f) i) A) (Cart z) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q23.run (q26.run
         (q38.run i)))⟩, q4 (q23.run (q26.run (q38.run i)))⟩, q6 (q23.run (q26.run (q38.run i)))⟩, q24 (q26.run (q38.run i))⟩, q27 (q38.run i)⟩, q39 i⟩) q46 q56 :); (Transfer.doneBase q38.stage _ q57 :) :); (Transfer.discharge _ _
         (branch z) _ _ q37 q58 :) :); (Transfer.discharge _ _ Quota _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
         (@Rep.reidx q1 _ _ _ q2 q3 q23))) q59 :) :); (Transfer.discharge _ _ (Cart z) _ _ q22 q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 (Type 1) StationField) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q66 :)
       exact Transfer.doneClose _ _ q68))

end Params

namespace Plates
variable (z : Plates true) [z.G.Small Quota]

/-- Cost of a cart at a master tape cut. -/
def costCart (c : Quote) (f : z.Cart) (U : z.C.Zone z.w) :=
  z.bill c.s c.x c.y f ((z.X c.s).hull U)

theorem legal_costCart : Legal z.costCart := by unfold costCart; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                                                  (legal_bill z J_2) (legal_auto Quota J_2)) (plot_proof fun i => ‹Scale.Small z.G Quota›)) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × QuoteData) (fun ρ => Stamp) (fun ρ => ρ.2.s)
                                                  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => QuoteData) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                  (legal_ieval_const r_1 J_2) (plot_id J_2))))))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × QuoteData) (fun ρ => ℝ) (fun ρ => ρ.2.x) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => QuoteData)
                                                  (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))))
                                                  (Transfer.Prog.plot_read ((_ : PUnit.{1}) × QuoteData) (fun ρ => ℝ) (fun ρ => ρ.2.y) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => QuoteData) (legal_auto Transfer.Prog.empty J_2) (Plot.app
                                                  (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))) (Plot.app (Plot.app (Plot.app (legal_ieval J_2)
                                                  (legal_auto Quota J_2)) (legal_auto (Params.branch z.toParams) J_2)) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app
  (Obj.legal_hull J_2) (Plot.app (Sheets.legal_X z.toSheets J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × QuoteData) (fun ρ => Stamp) (fun ρ => ρ.2.s) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => QuoteData)
  (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))))) ‹Plot x_2›)

/-- Raw bill condition. -/
def Sale :=
  ∀ {c f}, z.Client c → z.Filled c f →
    z.costCart c f ⊥ ≤ z.G.res (z.cashBound c) * z.unit

/-- Unused cart column where replacements can't raise cost significantly (through Ej12). -/
def Saturated (c : Quote) (f : z.Cart) :=
  z.Filled c f ∧ ∃ i : Quota, f i = 0 ∧ ∀ A, z.Buys c A →
    (z.costCart c (z.replace f i A) ⊥).val ≤ₐ[Ej 12] (z.costCart c f ⊥).val

end Plates

/-- Small hyperfinite family of quotes. -/
structure QuoteSheet where
  J : NSA.Obj.{0}
  [finite : HFinite J]
  [nonempty : Nonempty J]
  ask : J ⟶ᵢ Quotes
  small : (hcard J : ℝˢ) ≤ Slack 580000000

attribute [instance] QuoteSheet.finite QuoteSheet.nonempty

namespace Params

def Quoted (z : Params) (q : QuoteSheet) :=
  ∀ j, z.Client (q.ask j)

/-- Covering the admissible quotes, preserving dyadic eligibility. -/
def Net (z : Params) (q : QuoteSheet) :=
  z.Quoted q ∧ ∀ c : Quote, z.Client c → ∃ j,
    let d : Quote := q.ask j
    |d.s.a - c.s.a| ≤ quoteMesh⁻¹ ∧
    |d.s.b - c.s.b| ≤ quoteMesh⁻¹ ∧
    |d.s.t - c.s.t| ≤ quoteMesh⁻¹ ∧
    |d.x - c.x| ≤ quoteMesh⁻¹ ∧
    |d.y - c.y| ≤ quoteMesh⁻¹ ∧
    (z.Dyad c.s → z.Dyad d.s)

end Params

end OAI.NumberTheory.RankCircuits.Square
