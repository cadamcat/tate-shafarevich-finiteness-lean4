-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Wear.Band
public import OAI.NumberTheory.ShaFiniteness.Initial.RiseRange
public import OAI.NumberTheory.ShaFiniteness.Gauge.Proof
public import OAI.NumberTheory.EllipticRank.Shield.API

/-!
# The Pascal deck
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Play
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

open Shield Pas

variable (u : Play) (g : Gauge u.d)

def pal : HP u.z.L (HFin g.J) := hpSub hpSnd g.port

def palIndex : Line u.z.L := Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Port ((delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2)) (Fin (delta% ρ.2))) (fun ρ =>
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) × (delta% (delta% (delta% ρ.1).1).2) → ℕ) (fun ρ i => ((delta% ρ.2).get i).val) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => Port
  ((delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2)) (Fin (delta% ρ.2))) (HP (z u).L (HFin g.J)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
  (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% u.h.1)) (delta% u.d.5)) (delta% g.4)) (pal u g)) (Line (z u).L) (by
                                 (set_option backward.isDefEq.respectTransparency false in
                                  let q8 := (z u).L
                                  let q20 := HP q8 (HFin g.J)
                                  have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                    (GermKit.U.standard Type) _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q32 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 u.d.S q4) => have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                    Type) (GermKit.U.standard Type) _ u.d.S _ q4 q9 q5 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                    (GermKit.U.standard Type) _ q8 _ (fun i => q2 i × q4 i) (@Transfer.Prog.models_empty q1) q11 :); have q30 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 g.J q6) =>
                                    have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :);
                                    have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin g.J) _ (fun i => Fin (q6 i)) q12 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                    Port ρ.1.2 ρ.2) _ _ q15 :); have q29 := (fun (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → Port (q2 (q17.run i) × q4 (q17.run i)) (Fin (q6 (q17.run i)))) (q19 : Rep q17.stage (pal u g) q18) =>
                                    have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ (fun i => q2 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17) :);
                                    have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ (fun i => q4 (q17.run i)) q21 (Rep.reidx q5 q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                    (fixed ℕ) _ g.J _ (fun i => q6 (q17.run i)) q22 (Rep.reidx q7 q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Port (ρ.1.1.2 × ρ.1.2) (Fin ρ.2)) q20 _ (pal u g) _ q18 q23 q19 :);
                                    have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => q2 (q17.run i) × q4 (q17.run i)) (@Transfer.Prog.models_empty q17.stage)
                                    (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17))
                                    (Rep.reidx q5 q17))) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q25 (@Transfer.tr_std q17.stage Type ℕ) :);
                                    have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q28 := (@Transfer.Prog.fits q17.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Port (ρ.1.1.2 × ρ.1.2)
                                    (Fin ρ.2)) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2 → ℕ) (fun ρ i => (ρ.2.get i).val) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => Port (ρ.1.1.2 × ρ.1.2) (Fin ρ.2)) q20
                                    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty u.h.I) u.d.S) g.J) (pal u g)) (Line q8) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q17.run i)⟩, q4 (q17.run i)⟩, q6
                                    (q17.run i)⟩, q18 i⟩) q24 q27 :); (Transfer.doneBase q17.stage _ q28 :) :); (Transfer.discharge _ _ q20 _ _ q16 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q30 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q34 :)
                                  exact Transfer.doneClose _ _ q36))

def palE : zMat u.z.L := Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × Port ((delta% (delta% ρ.1).2) × (delta% ρ.2)) (Fin (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => Matrix
  ((delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2)) ((delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2)) ℤ) (fun ρ => Wear.E (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun ρ =>
  Port ((delta% (delta% ρ.1).2) × (delta% ρ.2)) (Fin (delta% (delta% (delta% ρ.1).1).2))) (HP (z u).L (HFin g.J)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
  ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (delta% g.4)) (delta% u.h.1)) (delta% u.d.5)) (pal u g)) (zMat (z u).L) (by
                             (set_option backward.isDefEq.respectTransparency false in
                              let q8 := (z u).L
                              let q20 := HP q8 (HFin g.J)
                              have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                (GermKit.U.standard Type) _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q32 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 u.d.S q4) => have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                Type) (GermKit.U.standard Type) _ u.d.S _ q4 q9 q5 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                (GermKit.U.standard Type) _ q8 _ (fun i => q2 i × q4 i) (@Transfer.Prog.models_empty q1) q11 :); have q30 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 g.J q6) => have q13 := (Transfer.Prog.models_push _
                                (fun ρ => ℕ) (fixed ℕ) _ g.J _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                (GermKit.U.standard Type) _ (HFin g.J) _ (fun i => Fin (q6 i)) q12 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q15 :); have q29 := (fun (q17 : Reidx q1)
                                (q18 : (i : ShelfModel.Sample) → Port (q2 (q17.run i) × q4 (q17.run i)) (Fin (q6 (q17.run i)))) (q19 : Rep q17.stage (pal u g) q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _
                                (fun i => q6 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q7 q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ (fun i => q2
                                (q17.run i)) q21 (Rep.reidx q3 q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ (fun i => q4 (q17.run i)) q22 (Rep.reidx q5 q17) :);
                                have q24 := (Transfer.Prog.models_push _ (fun ρ => Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) q20 _ (pal u g) _ q18 q23 q19 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _
                                (fun i => q2 (q17.run i) × q4 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
                                (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17)) (Rep.reidx q5 q17))) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i =>
                                q2 (q17.run i) × q4 (q17.run i)) q25 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17)) (Rep.reidx q5 q17))) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q26 :);
                                have q28 := (@Transfer.Prog.fits q17.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) ℤ) (fun ρ =>
                                Wear.E ρ.2) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun ρ => Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) q20 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Type)
                                (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty g.J) u.h.I) u.d.S)
                                (pal u g)) (zMat q8) (fun i => ⟨⟨⟨⟨PUnit.unit, q6 (q17.run i)⟩, q2 (q17.run i)⟩, q4 (q17.run i)⟩, q18 i⟩) q24 q27 :); (Transfer.doneBase q17.stage _ q28 :) :); (Transfer.discharge _ _ q20 _ _ q16 q29 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q32 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q34 :)
                              exact Transfer.doneClose _ _ q36))
def palF : zMat u.z.L := Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × Port ((delta% (delta% ρ.1).2) × (delta% ρ.2)) (Fin (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => Matrix
  ((delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2)) ((delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2)) ℤ) (fun ρ => Wear.F (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun ρ =>
  Port ((delta% (delta% ρ.1).2) × (delta% ρ.2)) (Fin (delta% (delta% (delta% ρ.1).1).2))) (HP (z u).L (HFin g.J)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
  ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (delta% g.4)) (delta% u.h.1)) (delta% u.d.5)) (pal u g)) (zMat (z u).L) (by
                             (set_option backward.isDefEq.respectTransparency false in
                              let q8 := (z u).L
                              let q20 := HP q8 (HFin g.J)
                              have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                (GermKit.U.standard Type) _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q32 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 u.d.S q4) => have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                Type) (GermKit.U.standard Type) _ u.d.S _ q4 q9 q5 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                (GermKit.U.standard Type) _ q8 _ (fun i => q2 i × q4 i) (@Transfer.Prog.models_empty q1) q11 :); have q30 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 g.J q6) => have q13 := (Transfer.Prog.models_push _
                                (fun ρ => ℕ) (fixed ℕ) _ g.J _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                (GermKit.U.standard Type) _ (HFin g.J) _ (fun i => Fin (q6 i)) q12 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q15 :); have q29 := (fun (q17 : Reidx q1)
                                (q18 : (i : ShelfModel.Sample) → Port (q2 (q17.run i) × q4 (q17.run i)) (Fin (q6 (q17.run i)))) (q19 : Rep q17.stage (pal u g) q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _
                                (fun i => q6 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q7 q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ (fun i => q2
                                (q17.run i)) q21 (Rep.reidx q3 q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ (fun i => q4 (q17.run i)) q22 (Rep.reidx q5 q17) :);
                                have q24 := (Transfer.Prog.models_push _ (fun ρ => Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) q20 _ (pal u g) _ q18 q23 q19 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _
                                (fun i => q2 (q17.run i) × q4 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
                                (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17)) (Rep.reidx q5 q17))) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i =>
                                q2 (q17.run i) × q4 (q17.run i)) q25 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17)) (Rep.reidx q5 q17))) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q26 :);
                                have q28 := (@Transfer.Prog.fits q17.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) ℤ) (fun ρ =>
                                Wear.F ρ.2) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun ρ => Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) q20 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Type)
                                (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty g.J) u.h.I) u.d.S)
                                (pal u g)) (zMat q8) (fun i => ⟨⟨⟨⟨PUnit.unit, q6 (q17.run i)⟩, q2 (q17.run i)⟩, q4 (q17.run i)⟩, q18 i⟩) q24 q27 :); (Transfer.doneBase q17.stage _ q28 :) :); (Transfer.discharge _ _ q20 _ _ q16 q29 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q32 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q34 :)
                              exact Transfer.doneClose _ _ q36))

theorem pal_inverse : u.palE g * u.palF g = 1 := by
  unfold palE palF
  (suffices q0 : ∀ (capture : Type), ∀ (x4 : Type), ∀ (x5 : Fintype capture), ∀ (x6 : Fintype x4), ∀ (x7 : ℕ), ∀ (x8 : Port (capture × x4) (Fin x7)), ∀ (x9 : DecidableEq capture), ∀ (x10 : DecidableEq x4), @Eq (Matrix (capture × x4)
     (capture × x4) ℤ) (@HMul.hMul (Matrix (capture × x4) (capture × x4) ℤ) (Matrix (capture × x4) (capture × x4) ℤ) (Matrix (capture × x4) (capture × x4) ℤ) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (capture × x4) (capture × x4)
     (capture × x4) ℤ inferInstance instDistribOfSemiring.toMul Int.instSemiring.toAddCommMonoid) (Wear.E x8) (Wear.F x8)) (@OfNat.ofNat (Matrix (capture × x4) (capture × x4) ℤ) (nat_lit 1) (@One.toOfNat1 (Matrix (capture × x4)
     (capture × x4) ℤ) (@Matrix.one (capture × x4) ℤ inferInstance _ _))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := u.h.I
      let q8 := u.d.S
      let q20 := (z u).L
      let q29 := HP q20 (HFin g.J)
      let q30 := pal u g
      let q40 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun ρ => Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) q29 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Type) q4 (Transfer.Prog.push
        ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty g.J) q5) q8) q30
      let q41 := zMat q20
      have q75 := fun (q42 : ShelfModel.Stage) => have q73 := (fun (q43 : ShelfModel.Sample → Type) (q44 : Rep q42 q5 q43) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q43 (@Transfer.Prog.models_empty q42) q44 :);
        have q71 := (fun (q45 : ShelfModel.Sample → Type) (q46 : Rep q42 q8 q45) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ q45 q49 q46 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => q43 i × q45 i) (@Transfer.Prog.models_empty q42) q51 :); have q69 := (fun (q47 : ShelfModel.Sample → ℕ)
        (q48 : Rep q42 g.J q47) => have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q47 (@Transfer.Prog.models_empty q42) q48 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q53 :);
        have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin g.J) _ (fun i => Fin (q47 i)) q52 q54 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q55 :); have q68 := (fun (q57 : Reidx q42)
        (q58 : (i : ShelfModel.Sample) → Port (q43 (q57.run i) × q45 (q57.run i)) (Fin (q47 (q57.run i)))) (q59 : Rep q57.stage q30 q58) => have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q47 (q57.run i))
        (@Transfer.Prog.models_empty q57.stage) (Rep.reidx q48 q57) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q43 (q57.run i)) q60 (Rep.reidx q44 q57) :); have q62 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ u.d.S _ (fun i => q45 (q57.run i)) q61 (Rep.reidx q46 q57) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) q29 _ q30 _ q58 q62 q59 :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => q43 (q57.run i) × q45 (q57.run i)) (@Transfer.Prog.models_empty q57.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q4 _ q8 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q57.stage) (Rep.reidx q44 q57)) (Rep.reidx q46 q57))) :); have q65 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q20 _ (fun i => q43 (q57.run i) × q45 (q57.run i)) q64 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q8 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _
        (@Transfer.Prog.models_empty q57.stage) (Rep.reidx q44 q57)) (Rep.reidx q46 q57))) :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q65 :); have q67 := (@Transfer.Prog.fits q57.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) ℤ) (fun ρ => Wear.E ρ.2) q40 q41 (fun i => ⟨⟨⟨⟨PUnit.unit, q47 (q57.run i)⟩, q43
        (q57.run i)⟩, q45 (q57.run i)⟩, q58 i⟩) q63 q66 :); (Transfer.doneBase q57.stage _ q67 :) :); (Transfer.discharge _ _ q29 _ _ q56 q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 Type ℕ) q69 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 (Type 1) Type) q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 (Type 1) Type) q73 :)
      have q76 := Transfer.doneClose _ _ q75
      let q77 := Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) ℤ) (fun ρ => Wear.E ρ.2) q40 q41 q76
      have q111 := fun (q78 : ShelfModel.Stage) => have q109 := (fun (q79 : ShelfModel.Sample → Type) (q80 : Rep q78 q5 q79) => have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q79 (@Transfer.Prog.models_empty q78) q80 :);
        have q107 := (fun (q81 : ShelfModel.Sample → Type) (q82 : Rep q78 q8 q81) => have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ q81 q85 q82 :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => q79 i × q81 i) (@Transfer.Prog.models_empty q78) q87 :); have q105 := (fun (q83 : ShelfModel.Sample → ℕ)
        (q84 : Rep q78 g.J q83) => have q89 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q83 (@Transfer.Prog.models_empty q78) q84 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q89 :);
        have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin g.J) _ (fun i => Fin (q83 i)) q88 q90 :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q91 :); have q104 := (fun (q93 : Reidx q78)
        (q94 : (i : ShelfModel.Sample) → Port (q79 (q93.run i) × q81 (q93.run i)) (Fin (q83 (q93.run i)))) (q95 : Rep q93.stage q30 q94) => have q96 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q83 (q93.run i))
        (@Transfer.Prog.models_empty q93.stage) (Rep.reidx q84 q93) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q79 (q93.run i)) q96 (Rep.reidx q80 q93) :); have q98 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ u.d.S _ (fun i => q81 (q93.run i)) q97 (Rep.reidx q82 q93) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) q29 _ q30 _ q94 q98 q95 :);
        have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => q79 (q93.run i) × q81 (q93.run i)) (@Transfer.Prog.models_empty q93.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q4 _ q8 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q93.stage) (Rep.reidx q80 q93)) (Rep.reidx q82 q93))) :); have q101 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q20 _ (fun i => q79 (q93.run i) × q81 (q93.run i)) q100 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q8 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _
        (@Transfer.Prog.models_empty q93.stage) (Rep.reidx q80 q93)) (Rep.reidx q82 q93))) :); have q102 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q101 :); have q103 := (@Transfer.Prog.fits q93.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) ℤ) (fun ρ => Wear.F ρ.2) q40 q41 (fun i => ⟨⟨⟨⟨PUnit.unit, q83 (q93.run i)⟩, q79
        (q93.run i)⟩, q81 (q93.run i)⟩, q94 i⟩) q99 q102 :); (Transfer.doneBase q93.stage _ q103 :) :); (Transfer.discharge _ _ q29 _ _ q92 q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78 Type ℕ) q105 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78 (Type 1) Type) q107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78 (Type 1) Type) q109 :)
      have q112 := Transfer.doneClose _ _ q111
      let q113 := Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) ℤ) (fun ρ => Wear.F ρ.2) q40 q41 q112
      have q114 := @HMatrix.mul._proof_1 q20 q20 q20 ℤ Int.instSemiring instHIdxProdObj q77 q113
      let q131 := HMatrix q20 q20 ℤ
      have q134 := @HMatrix.instOneElOfZero._proof_1 q20 ℤ instHIdxProdObj instMulZeroClassOfSemiring.toZero Int.instRing.toAddGroupWithOne.toOne
      have q161 := fun (q1 : ShelfModel.Stage) => have q159 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q157 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 q8 q6) => have q155 := (fun (q9 : Reidx q1)
        (q10 : (i : ShelfModel.Sample) → Fintype (q2 (q9.run i))) (q11 : Rep q9.stage (I := FintObj q5) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q9.run i))) idxFin q10) => have q153 := (fun (q12 : Reidx q9.stage)
        (q13 : (i : ShelfModel.Sample) → Fintype (q6 (q9.run (q12.run i)))) (q14 : Rep q12.stage (I := FintObj q8) (α := fun (i : ShelfModel.Sample) => Fintype (q6 (q9.run (q12.run i)))) idxFin q13) =>
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q9) q12) :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q8 _ (fun i => q6 (q9.run (q12.run i))) q17 (Rep.reidx (Rep.reidx q7 q9) q12) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q20 _ (fun i => q2 (q9.run (q12.run i)) × q6 (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) q19 :); have q151 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q12.stage g.J q15) =>
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q15 (@Transfer.Prog.models_empty q12.stage) q16 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin g.J) _ (fun i => Fin (q15 i)) q21 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q24 :); have q150 := (fun (q26 : Reidx q12.stage)
        (q27 : (i : ShelfModel.Sample) → Port (q2 (q9.run (q12.run (q26.run i))) × q6 (q9.run (q12.run (q26.run i)))) (Fin (q15 (q26.run i)))) (q28 : Rep q26.stage q30 q27) => have q148 := (fun (q31 : Reidx q26.stage)
        (q32 : (i : ShelfModel.Sample) → DecidableEq (q2 (q9.run (q12.run (q26.run (q31.run i)))))) (q33 : Rep q31.stage (I := DecEqObj q5) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q9.run (q12.run (q26.run
        (q31.run i)))))) idxDec q32) => have q34 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q9) q12) q26) q31 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q6 (q9.run (q12.run (q26.run
        (q31.run i))))) (@Transfer.Prog.models_empty q31.stage) q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => DecidableEq ρ.2) _ _ q35 :); have q146 := (fun (q37 : Reidx q31.stage) (q38 : (i : ShelfModel.Sample) → DecidableEq
        (q6 (q9.run (q12.run (q26.run (q31.run (q37.run i))))))) (q39 : Rep q37.stage (I := DecEqObj q8) (α := fun (i : ShelfModel.Sample) => DecidableEq (q6 (q9.run (q12.run (q26.run (q31.run (q37.run i))))))) idxDec q38) =>
        have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q9.run (q12.run (q26.run (q31.run (q37.run i)))))) (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q3 q9) q12) q26) q31) q37) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q6 (q9.run (q12.run (q26.run (q31.run (q37.run i)))))) q115
        (@Rep.reidx _ q4 _ _ _ q34 q37) :); have q117 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => q2 (q9.run (q12.run (q26.run (q31.run
        (q37.run i))))) × q6 (q9.run (q12.run (q26.run (q31.run (q37.run i)))))) (@Transfer.Prog.models_empty q37.stage) q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => q2 (q9.run (q12.run (q26.run
        (q31.run (q37.run i))))) × q6 (q9.run (q12.run (q26.run (q31.run (q37.run i)))))) q118 q117 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => q2 (q9.run (q12.run (q26.run (q31.run
        (q37.run i))))) × q6 (q9.run (q12.run (q26.run (q31.run (q37.run i)))))) q119 q117 :); have q121 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q10 q11 q12) q26) q31) q37 :);
        have q122 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q5) _ idxFin _ (fun i => q10 (q12.run (q26.run (q31.run (q37.run i))))) q116 q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
        (FintObj q8) _ idxFin _ (fun i => q13 (q26.run (q31.run (q37.run i)))) q122 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q13 q14 q26) q31) q37) :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instHIdxProdObj._proof_1 q5 q8 u.h.idx u.d.idx) _ q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q20) _ idxFin _ (fun i => inferInstance) q120 q124 :); have q126 := (Rep.reidx (Rep.reidx
        (Rep.reidx q16 q26) q31) q37 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q15 (q26.run (q31.run (q37.run i)))) (@Transfer.Prog.models_empty q37.stage) q126 :);
        have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q9.run (q12.run (q26.run (q31.run (q37.run i)))))) q127 (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx
        (Rep.reidx q3 q9) q12) q26) q31) q37) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q6 (q9.run (q12.run (q26.run (q31.run (q37.run i)))))) q128 (@Rep.reidx _ q4 _ _ _ q34 q37) :);
        have q130 := (Transfer.Prog.models_push _ (fun ρ => Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) q29 _ q30 _ (fun i => q27 (q31.run (q37.run i))) q129 (@Rep.reidx _ q29 _ q30 _ (@Rep.reidx _ q29 _ q30 q27 q28 q31) q37) :);
        have q132 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q131 _ q77 _ (fun i => Wear.E (q27 (q31.run (q37.run i)))) q125 (Transfer.Prog.rep_read _ _ _ _ _ q76 _ q130) :);
        have q133 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q131 _ q113 _ (fun i => Wear.F (q27 (q31.run (q37.run i)))) q132 (@Transfer.Prog.rep_read _ _ _ _ q40 q41 q112 _ q130) :);
        have q135 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q5) _ idxDec _ (fun i => q32 (q37.run i)) q116 (@Rep.reidx _ _ _ _ q32 q33 q37) :); have q136 := (Transfer.Prog.models_push _ (fun ρ =>
        DecidableEq ρ.1.2) (DecEqObj q8) _ idxDec _ q38 q135 q39 :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (@instHIdxProdObj._proof_2 q5 q8 u.h.idx u.d.idx) _ q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ =>
        DecidableEq ρ.2) (DecEqObj q20) _ idxDec _ (fun i => inferInstance) q118 q137 :); have q139 := (Transfer.tr_eq _ _ (q77 * q113) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q114 _ q133) (Transfer.Prog.rep_read _ _ _ _ _ q134 _ q138) :);
        have q144 : (∀ (q140 : ShelfModel.Sample), Wear.E (q27 (q31.run (q37.run q140))) * Wear.F (q27 (q31.run (q37.run q140))) = 1) := (fun (q140 : ShelfModel.Sample) => let q141 := (q26.run (q31.run (q37.run q140)) :);
        let q142 := (q9.run (q12.run q141) :); (q0 (q2 q142) (q6 q142) (q10 (q12.run q141)) (q13 q141) (q15 q141) (q27 (q31.run (q37.run q140))) (q32 (q37.run q140)) (q38 q140) :) :); (Transfer.doneBase q37.stage _
        (Transfer.finish _ _ q139 q144) :) :); (Transfer.discharge _ _ (DecEqObj q8) _ _ q36 q146 :) :); (Transfer.discharge _ _ (DecEqObj q5) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q3 q9) q12) q26))) q148 :) :); (Transfer.discharge _ _ q29 _ _ q25 q150 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q12.stage Type ℕ) q151 :) :); (Transfer.discharge _ _ (FintObj q8) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q8 _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 q4 _ _ q6 q7 q9))) q153 :) :); (Transfer.discharge _ _ (FintObj q5) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ q5 _ q2
        (@Transfer.Prog.models_empty q1) q3)) q155 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q157 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q159 :)
      exact Transfer.doneClose _ _ q161); intro capture capture capture capture capture capture capture capture); exact Wear.inverse _

def palLabel : u.z.L ⟶ᵢ fixed Unit := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (delta% (delta% ρ.1).2) × (delta% ρ.2) → Unit) (fun ρ x => ()) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
  (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% u.h.1)) (delta% u.d.5)) (Arr (z u).L (fixed Unit)) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           let q6 := (z u).L
                                           have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                             (GermKit.U.standard Type) _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q16 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 u.d.S q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                             (GermKit.U.standard Type) _ u.d.S _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                             (GermKit.U.standard Type) _ q6 _ (fun i => q2 i × q4 i) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Unit) _
                                             (fun i => Unit) q10 (@Transfer.tr_std q1 Type Unit) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                             (GermKit.U.standard Type) _ u.d.S _ q4 q13 q5 :); have q15 := (@Transfer.Prog.fits q1 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2 → Unit) (fun ρ x => ()) (Transfer.Prog.push
                                             ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty u.h.I) u.d.S) (Arr q6 (fixed Unit))
                                             (fun i => ⟨⟨PUnit.unit, q2 i⟩, q4 i⟩) q14 q12 :); (Transfer.doneBase q1 _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q16 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q18 :)
                                           exact Transfer.doneClose _ _ q20))

def palK : u.z.L ⟶ᵢ fixed ℤ := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) × (delta% ρ.2) → ℕ)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2) → ℤ) (fun ρ i => Nat.cast
  ((delta% ρ.2) i)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (delta% (delta% ρ.1).2) × (delta% ρ.2) → ℕ) (Line (z u).L) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% u.h.1)) (delta% u.d.5)) (palIndex u g)) (Arr (z u).L (fixed ℤ)) (by
                                   (set_option backward.isDefEq.respectTransparency false in
                                    let q6 := (z u).L
                                    let q16 := Line q6
                                    have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                      (GermKit.U.standard Type) _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q25 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 u.d.S q4) => have q8 := (Transfer.Prog.models_push _
                                      (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                      (GermKit.U.standard Type) _ q6 _ (fun i => q2 i × q4 i) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i =>
                                      ℕ) q10 (@Transfer.tr_std q1 Type ℕ) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q24 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → q2
                                      (q13.run i) × q4 (q13.run i) → ℕ) (q15 : Rep q13.stage (palIndex u g) q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ (fun i => q2 (q13.run i))
                                      (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ (fun i => q4 (q13.run i)) q17
                                      (Rep.reidx q5 q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2 → ℕ) q16 _ (palIndex u g) _ q14 q18 q15 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                      (GermKit.U.standard Type) _ q6 _ (fun i => q2 (q13.run i) × q4 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                                      (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13)) (Rep.reidx q5 q13))) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                      (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q20 (@Transfer.tr_std q13.stage Type ℤ) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :);
                                      have q23 := (@Transfer.Prog.fits q13.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 × ρ.2 → ℕ)) (fun ρ => ρ.1.1.2 × ρ.1.2 → ℤ) (fun ρ i => Nat.cast (ρ.2 i)) (Transfer.Prog.push
                                      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2 → ℕ) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                      (GermKit.U.standard Type) Transfer.Prog.empty u.h.I) u.d.S) (palIndex u g)) (Arr q6 (fixed ℤ)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q13.run i)⟩, q4 (q13.run i)⟩, q14 i⟩) q19 q22 :);
                                      (Transfer.doneBase q13.stage _ q23 :) :); (Transfer.discharge _ _ q16 _ _ q12 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q25 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q27 :)
                                    exact Transfer.doneClose _ _ q29))

def palRot : fixed Unit ⟶ᵢ u.z.k.Gal ⟶ᵢ u.z.k.K := Transfer.Prog.read PUnit.{1} (fun ρ => Unit → Script.Br u.d → u.d.K) (fun ρ x => Gauge.h g) Transfer.Prog.empty (Arr (fixed Unit) (Arr (NF.Gal (z u).k) (NF.K (z u).k))) (by
                                                       (set_option backward.isDefEq.respectTransparency false in
                                                        have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                        have q2 := @Transfer.tr_std ShelfModel.Stage.first Type Unit
                                                        have q3 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Unit) _ (fun i => Unit) q1 q2
                                                        let q4 := (z u).k
                                                        let q5 := NF.Gal q4
                                                        have q6 := NF.Gal._proof_1 (⟨PUnit.unit, field u.d⟩)
                                                        have q7 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => Gal((field u.d).K/ℚ)) q1 (@Transfer.Prog.rep_readType _ _ _ _ _
                                                          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q1 (@Transfer.tr_std _ _ _)))
                                                        let q8 := NF.K q4
                                                        have q9 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => (field u.d).K) q7 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                          (PUnit.{1}) _ _ _ q4 _ _ q1 (@Transfer.tr_std _ _ _)))
                                                        have q10 := Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9
                                                        let q11 := Arr q5 q8
                                                        have q12 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q11 _ (fun i => Gal((field u.d).K/ℚ) → (field u.d).K) q3 q10
                                                        have q13 := Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12
                                                        exact Transfer.Prog.fits _ (fun ρ => Unit → Script.Br u.d → u.d.K) (fun ρ x => Gauge.h g) _ (Arr (fixed Unit) q11) _ q1 q13))

theorem palOrder (l r : Button) (d : ℕˢ)
    (h : ∀ i j, select (u.palIndex g) l i = std true → select (u.palIndex g) r j = std true →
      d ≤ u.palIndex g i - u.palIndex g j) :
    u.z.HasOrder (u.z.squareInt (zMask (select (u.palIndex g) l) * u.palF g))
      (u.z.squareInt (u.palE g * zMask (select (u.palIndex g) r))) u.palLabel (u.palK g) d := by
  unfold palE palF palK palLabel
  unfold palIndex at h ⊢
  (suffices q0 : ∀ (capture capture_1 : Type) (l : ℕ → Bool) (capture_2 : ℕ) (capture_3 : Port (capture × capture_1) (Fin capture_2)) (r : ℕ → Bool) (d : ℕ), (∀ (i j : capture × capture_1), (l ∘ fun i =>
     (capture_3.get i).val) i = true → (r ∘ fun i => (capture_3.get i).val) j = true → d ≤ (fun i => (capture_3.get i).val) i - (fun i => (capture_3.get i).val) j) → ∀ (capture_4 : Finite (capture × capture_1)) (capture_5 : Fintype capture)
     (capture_6 : Fintype capture_1) (capture_7 : DecidableEq capture) (capture_8 : DecidableEq capture_1), UniversalOrder ((Matrix.diagonal fun s => if (l ∘ fun i => (capture_3.get i).val) s = true then 1 else 0) * Wear.F capture_3)
     (Wear.E capture_3 * Matrix.diagonal fun s => if (r ∘ fun i => (capture_3.get i).val) s = true then 1 else 0) (fun x => ()) (fun i => Nat.cast ((fun i => (capture_3.get i).val) i)) d from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := u.h.I
      let q8 := u.d.S
      let q13 := (z u).toParams
      let q14 := q13.L
      let q26 := HP q14 (HFin g.J)
      let q27 := pal u g
      let q46 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q8
      let q47 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => Port (ρ.1.1.2 × ρ.1.2) (Fin ρ.2)) q26 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) q46 g.J) q27
      let q48 := Line q14
      have q82 := fun (q49 : ShelfModel.Stage) => have q80 := (fun (q50 : ShelfModel.Sample → Type) (q51 : Rep q49 q5 q50) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q50 (@Transfer.Prog.models_empty q49) q51 :);
        have q78 := (fun (q52 : ShelfModel.Sample → Type) (q53 : Rep q49 q8 q52) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ q52 q56 q53 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q50 i × q52 i) (@Transfer.Prog.models_empty q49) q58 :); have q76 := (fun (q54 : ShelfModel.Sample → ℕ)
        (q55 : Rep q49 g.J q54) => have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q54 (@Transfer.Prog.models_empty q49) q55 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q60 :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin g.J) _ (fun i => Fin (q54 i)) q59 q61 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q62 :); have q75 := (fun (q64 : Reidx q49)
        (q65 : (i : ShelfModel.Sample) → Port (q50 (q64.run i) × q52 (q64.run i)) (Fin (q54 (q64.run i)))) (q66 : Rep q64.stage q27 q65) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q50 (q64.run i))
        (@Transfer.Prog.models_empty q64.stage) (Rep.reidx q51 q64) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q52 (q64.run i)) q67 (Rep.reidx q53 q64) :); have q69 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q54 (q64.run i)) q68 (Rep.reidx q55 q64) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Port (ρ.1.1.2 × ρ.1.2) (Fin ρ.2)) q26 _ q27 _ q65 q69 q66 :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q50 (q64.run i) × q52 (q64.run i)) (@Transfer.Prog.models_empty q64.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q4 _ q8 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q64.stage) (Rep.reidx q51 q64)) (Rep.reidx q53 q64))) :); have q72 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q71 (@Transfer.tr_std q64.stage Type ℕ) :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q72 :); have q74 := (@Transfer.Prog.fits q64.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Port (ρ.1.1.2 × ρ.1.2) (Fin ρ.2)) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2 → ℕ) (fun ρ i => (ρ.2.get i).val) q47 q48 (fun i => ⟨⟨⟨⟨PUnit.unit, q50 (q64.run i)⟩, q52 (q64.run i)⟩, q54
        (q64.run i)⟩, q65 i⟩) q70 q73 :); (Transfer.doneBase q64.stage _ q74 :) :); (Transfer.discharge _ _ q26 _ _ q63 q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49 Type ℕ) q76 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49 (Type 1) Type) q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49 (Type 1) Type) q80 :)
      have q83 := Transfer.doneClose _ _ q82
      let q84 := Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Port (ρ.1.1.2 × ρ.1.2) (Fin ρ.2)) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2 → ℕ) (fun ρ i => (ρ.2.get i).val) q47 q48 q83
      let q85 := select q84 l
      let q100 := Arr q14 (fixed Bool)
      let q105 := select q84 r
      let q169 := zMat q14
      let q170 := HMatrix q14 q14 ℤ
      let q171 := zMask q85
      let q172 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun ρ => Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) q26 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Type) q4 (Transfer.Prog.push
        ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty g.J) q5) q8) q27
      have q206 := fun (q173 : ShelfModel.Stage) => have q204 := (fun (q174 : ShelfModel.Sample → Type) (q175 : Rep q173 q5 q174) => have q180 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q174
        (@Transfer.Prog.models_empty q173) q175 :); have q202 := (fun (q176 : ShelfModel.Sample → Type) (q177 : Rep q173 q8 q176) => have q181 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ q176 q180 q177 :);
        have q182 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q181 :); have q183 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q174 i × q176 i) (@Transfer.Prog.models_empty q173) q182 :);
        have q200 := (fun (q178 : ShelfModel.Sample → ℕ) (q179 : Rep q173 g.J q178) => have q184 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q178 (@Transfer.Prog.models_empty q173) q179 :);
        have q185 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q184 :); have q186 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin g.J) _ (fun i => Fin (q178 i)) q183 q185 :); have q187 := (Transfer.Prog.rep_readType _
        (fun ρ => Port ρ.1.2 ρ.2) _ _ q186 :); have q199 := (fun (q188 : Reidx q173) (q189 : (i : ShelfModel.Sample) → Port (q174 (q188.run i) × q176 (q188.run i)) (Fin (q178 (q188.run i)))) (q190 : Rep q188.stage q27 q189) =>
        have q191 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q178 (q188.run i)) (@Transfer.Prog.models_empty q188.stage) (Rep.reidx q179 q188) :); have q192 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ (fun i => q174 (q188.run i)) q191 (Rep.reidx q175 q188) :); have q193 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q176 (q188.run i)) q192 (Rep.reidx q177 q188) :);
        have q194 := (Transfer.Prog.models_push _ (fun ρ => Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) q26 _ q27 _ q189 q193 q190 :); have q195 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q174 (q188.run i) × q176
        (q188.run i)) (@Transfer.Prog.models_empty q188.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q8 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _
        (@Transfer.Prog.models_empty q188.stage) (Rep.reidx q175 q188)) (Rep.reidx q177 q188))) :); have q196 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q174 (q188.run i) × q176 (q188.run i)) q195
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q8 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q188.stage) (Rep.reidx q175 q188)) (Rep.reidx q177 q188))) :);
        have q197 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q196 :); have q198 := (@Transfer.Prog.fits q188.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) (fun ρ =>
        Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) ℤ) (fun ρ => Wear.F ρ.2) q172 q169 (fun i => ⟨⟨⟨⟨PUnit.unit, q178 (q188.run i)⟩, q174 (q188.run i)⟩, q176 (q188.run i)⟩, q189 i⟩) q194 q197 :); (Transfer.doneBase q188.stage _ q198 :) :);
        (Transfer.discharge _ _ q26 _ _ q187 q199 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q173 Type ℕ) q200 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q173 (Type 1) Type) q202 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q173 (Type 1) Type) q204 :)
      have q207 := Transfer.doneClose _ _ q206
      let q208 := Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) ℤ) (fun ρ => Wear.F ρ.2) q172 q169 q207
      let q209 := q171 * q208
      have q210 := @HMatrix.mul._proof_1 q14 q14 q14 ℤ Int.instSemiring instHIdxProdObj q171 q208
      let q235 := Swatch q14
      let q246 := Params.intSquare q13
      let q247 := Params.squareInt q13 q209
      have q248 := Params.HasOrder._proof_2 q13
      have q283 := fun (q250 : ShelfModel.Stage) => have q281 := (fun (q251 : ShelfModel.Sample → Type) (q252 : Rep q250 q5 q251) => have q257 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q251
        (@Transfer.Prog.models_empty q250) q252 :); have q279 := (fun (q253 : ShelfModel.Sample → Type) (q254 : Rep q250 q8 q253) => have q258 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ q253 q257 q254 :);
        have q259 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q258 :); have q260 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q251 i × q253 i) (@Transfer.Prog.models_empty q250) q259 :);
        have q277 := (fun (q255 : ShelfModel.Sample → ℕ) (q256 : Rep q250 g.J q255) => have q261 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q255 (@Transfer.Prog.models_empty q250) q256 :);
        have q262 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q261 :); have q263 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin g.J) _ (fun i => Fin (q255 i)) q260 q262 :); have q264 := (Transfer.Prog.rep_readType _
        (fun ρ => Port ρ.1.2 ρ.2) _ _ q263 :); have q276 := (fun (q265 : Reidx q250) (q266 : (i : ShelfModel.Sample) → Port (q251 (q265.run i) × q253 (q265.run i)) (Fin (q255 (q265.run i)))) (q267 : Rep q265.stage q27 q266) =>
        have q268 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q255 (q265.run i)) (@Transfer.Prog.models_empty q265.stage) (Rep.reidx q256 q265) :); have q269 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ (fun i => q251 (q265.run i)) q268 (Rep.reidx q252 q265) :); have q270 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q253 (q265.run i)) q269 (Rep.reidx q254 q265) :);
        have q271 := (Transfer.Prog.models_push _ (fun ρ => Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) q26 _ q27 _ q266 q270 q267 :); have q272 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q251 (q265.run i) × q253
        (q265.run i)) (@Transfer.Prog.models_empty q265.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q8 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _
        (@Transfer.Prog.models_empty q265.stage) (Rep.reidx q252 q265)) (Rep.reidx q254 q265))) :); have q273 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q251 (q265.run i) × q253 (q265.run i)) q272
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q8 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q265.stage) (Rep.reidx q252 q265)) (Rep.reidx q254 q265))) :);
        have q274 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q273 :); have q275 := (@Transfer.Prog.fits q265.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) (fun ρ =>
        Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) ℤ) (fun ρ => Wear.E ρ.2) q172 q169 (fun i => ⟨⟨⟨⟨PUnit.unit, q255 (q265.run i)⟩, q251 (q265.run i)⟩, q253 (q265.run i)⟩, q266 i⟩) q271 q274 :); (Transfer.doneBase q265.stage _ q275 :) :);
        (Transfer.discharge _ _ q26 _ _ q264 q276 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q250 Type ℕ) q277 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q250 (Type 1) Type) q279 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q250 (Type 1) Type) q281 :)
      have q284 := Transfer.doneClose _ _ q283
      let q285 := Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) ℤ) (fun ρ => Wear.E ρ.2) q172 q169 q284
      let q286 := zMask q105
      let q287 := q285 * q286
      have q288 := @HMatrix.mul._proof_1 q14 q14 q14 ℤ Int.instSemiring instHIdxProdObj q285 q286
      let q300 := Params.squareInt q13 q287
      let q313 := Arr q14 (fixed Unit)
      have q321 := fun (q302 : ShelfModel.Stage) => have q319 := (fun (q303 : ShelfModel.Sample → Type) (q304 : Rep q302 q5 q303) => have q307 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q303
        (@Transfer.Prog.models_empty q302) q304 :); have q314 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q303 (@Transfer.Prog.models_empty q302) q304 :); have q317 := (fun (q305 : ShelfModel.Sample → Type)
        (q306 : Rep q302 q8 q305) => have q308 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ q305 q307 q306 :); have q309 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q308 :);
        have q310 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q303 i × q305 i) (@Transfer.Prog.models_empty q302) q309 :); have q311 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Unit) _ (fun i =>
        Unit) q310 (@Transfer.tr_std q302 Type Unit) :); have q312 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q311 :); have q315 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q305 q314 q306 :);
        have q316 := (@Transfer.Prog.fits q302 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2 → Unit) (fun ρ x => ()) q46 q313 (fun i => ⟨⟨PUnit.unit, q303 i⟩, q305 i⟩) q315 q312 :); (Transfer.doneBase q302 _ q316 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q302 (Type 1) Type) q317 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q302 (Type 1) Type) q319 :)
      have q323 := Transfer.doneClose _ _ q321
      let q324 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2 → Unit) (fun ρ x => ()) q46 q313 q323
      let q346 := Arr q14 (fixed ℤ)
      have q353 := fun (q326 : ShelfModel.Stage) => have q351 := (fun (q327 : ShelfModel.Sample → Type) (q328 : Rep q326 q5 q327) => have q331 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q327
        (@Transfer.Prog.models_empty q326) q328 :); have q349 := (fun (q329 : ShelfModel.Sample → Type) (q330 : Rep q326 q8 q329) => have q332 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ q329 q331 q330 :);
        have q333 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q332 :); have q334 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q327 i × q329 i) (@Transfer.Prog.models_empty q326) q333 :);
        have q335 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q334 (@Transfer.tr_std q326 Type ℕ) :); have q336 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q335 :); have q348 := (fun
        (q337 : Reidx q326) (q338 : (i : ShelfModel.Sample) → q327 (q337.run i) × q329 (q337.run i) → ℕ) (q339 : Rep q337.stage (palIndex u g) q338) => have q340 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q327
        (q337.run i)) (@Transfer.Prog.models_empty q337.stage) (Rep.reidx q328 q337) :); have q341 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q329 (q337.run i)) q340 (Rep.reidx q330 q337) :);
        have q342 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2 → ℕ) q48 _ (palIndex u g) _ q338 q341 q339 :); have q343 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q327 (q337.run i) × q329 (q337.run i))
        (@Transfer.Prog.models_empty q337.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q8 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q337.stage)
        (Rep.reidx q328 q337)) (Rep.reidx q330 q337))) :); have q344 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q343 (@Transfer.tr_std q337.stage Type ℤ) :); have q345 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q344 :); have q347 := (@Transfer.Prog.fits q337.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 × ρ.2 → ℕ)) (fun ρ => ρ.1.1.2 × ρ.1.2 → ℤ) (fun ρ i => Nat.cast (ρ.2 i)) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2 → ℕ) q48 q46 (palIndex u g)) q346 (fun i => ⟨⟨⟨PUnit.unit, q327 (q337.run i)⟩, q329 (q337.run i)⟩, q338 i⟩) q342 q345 :); (Transfer.doneBase q337.stage _ q347 :) :);
        (Transfer.discharge _ _ q48 _ _ q336 q348 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q326 (Type 1) Type) q349 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q326 (Type 1) Type) q351 :)
      let q354 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2 → ℕ) q48 q46 q84
      have q356 := Transfer.doneClose _ _ q353
      let q357 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 × ρ.2 → ℕ)) (fun ρ => ρ.1.1.2 × ρ.1.2 → ℤ) (fun ρ i => Nat.cast (ρ.2 i)) q354 q346 q356
      have q392 := fun (q1 : ShelfModel.Stage) => have q390 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q388 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 q8 q6) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ q6 q15 q7 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q16 :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q2 i × q6 i) (@Transfer.Prog.models_empty q1) q17 :); have q386 := (fun (q9 : ShelfModel.Sample → ℕ → Bool) (q10 : Rep q1 l q9) => have q384 := (fun
        (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q1 g.J q11) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q11 (@Transfer.Prog.models_empty q1) q12 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin g.J) _ (fun i => Fin (q11 i)) q18 q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q21 :); have q383 := (fun
        (q23 : Reidx q1) (q24 : (i : ShelfModel.Sample) → Port (q2 (q23.run i) × q6 (q23.run i)) (Fin (q11 (q23.run i)))) (q25 : Rep q23.stage q27 q24) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2
        (q23.run i)) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q3 q23) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q6 (q23.run i)) q32 (Rep.reidx q7 q23) :);
        have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q33 :); have q381 := (fun (q28 : ShelfModel.Sample → ℕ → Bool) (q29 : Rep q23.stage r q28) => have q379 := (fun (q30 : ShelfModel.Sample → ℕ)
        (q31 : Rep q23.stage d q30) => have q129 : (∀ (q35 : NSA.Obj.El q14) (q36 : Reidx q23.stage) (q37 : (i : ShelfModel.Sample) → q2 (q23.run (q36.run i)) × q6 (q23.run (q36.run i))), Rep q36.stage q35 q37 → Transfer.Tr q36.stage
                                         (∀ (x : NSA.Obj.El q14), ieval q85 q35 = std true → ieval q105 x = std true → d ≤ ieval q84 q35 - ieval q84 x) fun i => ∀ (y : q2 (q23.run (q36.run i)) × q6 (q23.run (q36.run i))), (q9 (q23.run
                                         (q36.run i)) ∘ fun i_1 => ((q24 (q36.run i)).get i_1).val) (q37 i) = true → (q28 (q36.run i) ∘ fun i_1 => ((q24 (q36.run i)).get i_1).val) y = true → q30 (q36.run i) ≤ ((q24 (q36.run i)).get
                                         (q37 i)).val - ((q24 (q36.run i)).get y).val) := (fun (q35 : NSA.Obj.El q14) (q36 : Reidx q23.stage) (q37 : (i : ShelfModel.Sample) → q2 (q23.run (q36.run i)) × q6 (q23.run (q36.run i)))
        (q38 : Rep q36.stage q35 q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q23.run (q36.run i))) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx (Rep.reidx q3 q23) q36) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q6 (q23.run (q36.run i))) q39 (Rep.reidx (Rep.reidx q7 q23) q36) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q40 :);
        let q114 := (ieval q84 q35 :); have q127 : (∀ (q42 : NSA.Obj.El q14) (q43 : Reidx q36.stage) (q44 : (i : ShelfModel.Sample) → q2 (q23.run (q36.run (q43.run i))) × q6 (q23.run (q36.run (q43.run i)))), Rep q43.stage (α := fun
                                         (i : ShelfModel.Sample) => q2 (q23.run (q36.run (q43.run i))) × q6 (q23.run (q36.run (q43.run i)))) q42 q44 → Transfer.Tr q43.stage
                                         (ieval q85 q35 = std true → ieval q105 q42 = std true → Transfer.Prog.readProp ((_ : (_ : Unit) × ℕ) × ℕ) (fun (ρ : (_ : (_ : Unit) × ℕ) × ℕ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℕ) => ℕ).snd
                                         (β := fun (ρ : Unit) => ℕ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℕ) => ℕ)) (Transfer.Prog.push ((_ : Unit) × ℕ) (fun (ρ : (_ : Unit) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push Unit (fun (ρ : Unit) => ℕ)
                                         (fixed ℕ) Transfer.Prog.empty d) (q114 - ieval q84 q42))) fun (i : ShelfModel.Sample) => (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun
                                         (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) =>
                                         ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) =>
                                         Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
                                         Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q2 (q23.run (q36.run
                                         (q43.run i))) × q6 (q23.run (q36.run (q43.run i))))) Bool) (q9 (q23.run (q36.run (q43.run i))) ∘ fun (i_1 : Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun
                                         (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q2 (q23.run (q36.run (q43.run i))) × q6
                                         (q23.run (q36.run (q43.run i))))) Bool))) => (Port.get (q24 (q36.run (q43.run i))) i_1).val)) (q37 (q43.run i)) : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun
                                         (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) × ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) =>
                                         ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) =>
                                         Type).snd (β := fun (x : PUnit.{1}) => Type)).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
                                         (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) =>
                                         Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type))
                                         (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
                                         (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q2 (q23.run (q36.run (q43.run i))) × q6
                                         (q23.run (q36.run (q43.run i))))) Bool) (q9 (q23.run (q36.run (q43.run i))) ∘ fun (i_1 : Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type)
                                         (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q2 (q23.run (q36.run (q43.run i))) × q6 (q23.run (q36.run (q43.run i))))) Bool))) =>
                                         (Port.get (q24 (q36.run (q43.run i))) i_1).val)) (q37 (q43.run i))).2 = true → (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) =>
                                         Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
                                         (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
                                         (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd
                                         (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q2 (q23.run (q36.run
                                         (q43.run i))) × q6 (q23.run (q36.run (q43.run i))))) Bool) (q28 (q36.run (q43.run i)) ∘ fun (i_1 : Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × Type) =>
                                         Type) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q2 (q23.run (q36.run (q43.run i))) × q6 (q23.run (q36.run
                                         (q43.run i))))) Bool))) => (Port.get (q24 (q36.run (q43.run i))) i_1).val)) (q44 i) : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd
                                         (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) × ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
                                         (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
                                         (x : PUnit.{1}) => Type)).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
                                         Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
                                         (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
                                         (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))
                                         (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q2 (q23.run (q36.run (q43.run i))) × q6 (q23.run (q36.run (q43.run i))))) Bool) (q28
                                         (q36.run (q43.run i)) ∘ fun (i_1 : Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type)
                                         (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q2 (q23.run (q36.run (q43.run i))) × q6 (q23.run (q36.run (q43.run i))))) Bool))) => (Port.get (q24 (q36.run (q43.run i))) i_1).val))
                                         (q44 i)).2 = true → LE.le (α := ℕ) (Sigma.snd (β := fun (ρ : Unit) => ℕ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun
                                         (ρ : Unit) => ℕ) () (q30 (q36.run (q43.run i)))) (Fin.val (n := q11 (q23.run (q36.run (q43.run i)))) (Port.get (q24 (q36.run (q43.run i))) (q37 (q43.run i))) - (Port.get (q24 (q36.run (q43.run i)))
                                         (q44 i)).val))) : ℕ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : Unit) => ℕ) () (q30 (q36.run (q43.run i)))) (Fin.val
                                         (n := q11 (q23.run (q36.run (q43.run i)))) (Port.get (q24 (q36.run (q43.run i))) (q37 (q43.run i))) - (Port.get (q24 (q36.run (q43.run i))) (q44 i)).val)) : ℕ)) := (fun (q42 : NSA.Obj.El q14)
        (q43 : Reidx q36.stage) (q44 : (i : ShelfModel.Sample) → q2 (q23.run (q36.run (q43.run i))) × q6 (q23.run (q36.run (q43.run i)))) (q45 : Rep q43.stage q42 q44) => have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _
        (fun i => q2 (q23.run (q36.run (q43.run i)))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q23) q36) q43) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q6 (q23.run
        (q36.run (q43.run i)))) q86 (Rep.reidx (Rep.reidx (Rep.reidx q7 q23) q36) q43) :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _
        (fun i => q2 (q23.run (q36.run (q43.run i))) × q6 (q23.run (q36.run (q43.run i)))) (@Transfer.Prog.models_empty q43.stage) q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q89
        (@Transfer.tr_std q43.stage Type Bool) :); have q91 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q23) q36) q43 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℕ → Bool) Button _ l _ (fun i => q9 (q23.run (q36.run
        (q43.run i)))) q89 q91 :); have q93 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q23) q36) q43 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q23.run (q36.run (q43.run i))))
        (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q23) q36) q43) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q6 (q23.run (q36.run (q43.run i)))) q94 (Rep.reidx
        (Rep.reidx (Rep.reidx q7 q23) q36) q43) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q11 (q23.run (q36.run (q43.run i)))) q95 q93 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Port
        (ρ.1.1.2 × ρ.1.2) (Fin ρ.2)) q26 _ q27 _ (fun i => q24 (q36.run (q43.run i))) q96 (@Rep.reidx _ q26 _ q27 _ (@Rep.reidx _ q26 _ q27 q24 q25 q36) q43) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q48 _ q84 _
        (fun i i_1 => ((q24 (q36.run (q43.run i))).get i_1).val) q92 (Transfer.Prog.rep_read _ _ _ _ _ q83 _ q97) :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (@select._proof_1 q14 q84 l) _ q98 :);
        have q101 := (@Transfer.Prog.models_push q43.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q100 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q14) (fixed Bool)) q85 (fun i => ⟨⟨PUnit.unit, q2 (q23.run (q36.run (q43.run i))) × q6 (q23.run (q36.run (q43.run i)))⟩, Bool⟩) (fun i => q9 (q23.run (q36.run (q43.run i))) ∘ fun i_1 => ((q24 (q36.run
        (q43.run i))).get i_1).val) q90 q99 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q14 _ q35 _ (fun i => q37 (q43.run i)) q101 (@Rep.reidx _ q14 _ q35 q37 q38 q43) :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q14 (fixed Bool) q85 q35) _ q102 :); have q104 := (Transfer.tr_eq _ _ (ieval q85 q35) _ _ _ q103 (@Transfer.tr_std q43.stage Bool true) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ℕ → Bool) Button _ r _
        (fun i => q28 (q36.run (q43.run i))) q89 (Rep.reidx (Rep.reidx q29 q36) q43) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q48 _ q84 _ (fun i i_1 => ((q24 (q36.run (q43.run i))).get i_1).val) q106
        (Transfer.Prog.rep_read _ _ _ _ _ q83 _ q97) :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (@select._proof_1 q14 q84 r) _ q107 :); have q109 := (@Transfer.Prog.models_push q43.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 → ρ.2) q100 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q14) (fixed Bool)) q105 (fun i => ⟨⟨PUnit.unit, q2 (q23.run (q36.run
        (q43.run i))) × q6 (q23.run (q36.run (q43.run i)))⟩, Bool⟩) (fun i => q28 (q36.run (q43.run i)) ∘ fun i_1 => ((q24 (q36.run (q43.run i))).get i_1).val) q90 q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q14 _ q42 _ q44 q109 q45 :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q14 (fixed Bool) q105 q42) _ q110 :); have q112 := (Transfer.tr_eq _ _ (ieval q105 q42) _ _ _ q111
        (@Transfer.tr_std q43.stage Bool true) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ d _ (fun i => q30 (q36.run (q43.run i))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx q31 q36) q43) :);
        let q115 := (ieval q84 q42 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q89 (@Transfer.tr_std q43.stage Type ℕ) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
        (Arr q14 (fixed ℕ)) _ q84 _ (fun i i_1 => ((q24 (q36.run (q43.run i))).get i_1).val) q116 (Transfer.Prog.rep_read _ _ _ _ _ q83 _ q97) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q14 _ q35 _ (fun i => q37
        (q43.run i)) q117 (Rep.reidx q38 q43) :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q14 (fixed ℕ) q84 q35) _ q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q114 _ (fun i => ((q24
        (q36.run (q43.run i))).get (q37 (q43.run i))).val) (@Transfer.Prog.models_empty q43.stage) q119 :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q14 (fixed ℕ) q84 q42) _
        (@Transfer.Prog.models_push _ _ _ q14 _ q42 _ q44 q117 q45) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q115 _ (fun i => ((q24 (q36.run (q43.run i))).get (q44 i)).val) q120 q121 :);
        have q123 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat q114 q115) _ q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q114 - q115) _ (fun i => ((q24 (q36.run (q43.run i))).get
        (q37 (q43.run i))).val - ((q24 (q36.run (q43.run i))).get (q44 i)).val) q113 q123 :); have q125 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q124 :); (Transfer.tr_arrow _ _ _ _ q104
        (Transfer.tr_arrow _ _ _ _ q112 q125) :) :); (Transfer.tr_all q14 _ (fun j => ieval q85 q35 = std true → ieval q105 j = std true → d ≤ q114 - ieval q84 j) (fun i j => (q9 (q23.run (q36.run i)) ∘ fun i_1 => ((q24
        (q36.run i)).get i_1).val) (q37 i) = true → (q28 (q36.run i) ∘ fun i_1 => ((q24 (q36.run i)).get i_1).val) j = true → q30 (q36.run i) ≤ ((q24 (q36.run i)).get (q37 i)).val - ((q24 (q36.run i)).get j).val) q41 q127 :) :);
        have q130 := (Transfer.tr_all q14 _ (fun i => ∀ (j : NSA.Obj.El q14), ieval q85 i = std true → ieval q105 j = std true → d ≤ ieval q84 i - ieval q84 j) (fun i i_1 => ∀ (j : q2 (q23.run i) × q6 (q23.run i)), (q9
        (q23.run i) ∘ fun i_2 => ((q24 i).get i_2).val) i_1 = true → (q28 i ∘ fun i_2 => ((q24 i).get i_2).val) j = true → q30 i ≤ ((q24 i).get i_1).val - ((q24 i).get j).val) q34 q129 :); have q378 := (fun (q131 : Reidx q23.stage)
        (q132 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q23.run (q131.run i)) × q6 (q23.run (q131.run i))), (q9 (q23.run (q131.run i)) ∘ fun i_2 => ((q24 (q131.run i)).get i_2).val) i_1 = true → (q28 (q131.run i) ∘ fun i_2 => ((q24
        (q131.run i)).get i_2).val) j = true → q30 (q131.run i) ≤ ((q24 (q131.run i)).get i_1).val - ((q24 (q131.run i)).get j).val) => have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q23.run (q131.run i)))
        (@Transfer.Prog.models_empty q131.stage) (Rep.reidx (Rep.reidx q3 q23) q131) :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q6 (q23.run (q131.run i))) q133 (Rep.reidx (Rep.reidx q7 q23) q131) :);
        have q135 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q134 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q2 (q23.run (q131.run i)) × q6 (q23.run (q131.run i)))
        (@Transfer.Prog.models_empty q131.stage) q135 :); have q137 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q136 :); have q376 := (fun (q138 : Reidx q131.stage) (q139 : ∀ (i : ShelfModel.Sample), Finite (q2 (q23.run
        (q131.run (q138.run i))) × q6 (q23.run (q131.run (q138.run i))))) => have q143 := (Rep.reidx (Rep.reidx (Rep.reidx q7 q23) q131) q138 :); have q222 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q23) q131) q138 :); have q228 := (Rep.reidx
        (Rep.reidx (Rep.reidx q12 q23) q131) q138 :); have q374 := (fun (q140 : Reidx q138.stage) (q141 : (i : ShelfModel.Sample) → Fintype (q2 (q23.run (q131.run (q138.run (q140.run i)))))) (q142 : Rep q140.stage (I := FintObj q5)
        (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q23.run (q131.run (q138.run (q140.run i)))))) idxFin q141) => have q144 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q6 (q23.run (q131.run (q138.run
        (q140.run i))))) (@Transfer.Prog.models_empty q140.stage) (Rep.reidx q143 q140) :); have q145 := (Transfer.Prog.rep_readType _ (fun ρ => Fintype ρ.2) _ _ q144 :); have q289 := (Rep.reidx (Rep.reidx
        (Rep.reidx q29 q131) q138) q140 :); have q359 := (Rep.reidx (Rep.reidx (Rep.reidx q31 q131) q138) q140 :); have q372 := (fun (q146 : Reidx q140.stage) (q147 : (i : ShelfModel.Sample) → Fintype (q6 (q23.run (q131.run (q138.run
        (q140.run (q146.run i))))))) (q148 : Rep q146.stage (I := FintObj q8) (α := fun (i : ShelfModel.Sample) => Fintype (q6 (q23.run (q131.run (q138.run (q140.run (q146.run i))))))) idxFin q147) =>
        have q149 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q23.run (q131.run (q138.run (q140.run (q146.run i)))))) (@Transfer.Prog.models_empty q146.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q3 q23) q131) q138) q140) q146) :); have q150 := (Transfer.Prog.rep_readType _ (fun ρ => DecidableEq ρ.2) _ _ q149 :); have q231 := (Rep.reidx (@Rep.reidx _ q26 _ q27 _
        (@Rep.reidx _ q26 _ q27 _ (@Rep.reidx _ q26 _ q27 q24 q25 q131) q138) q140) q146 :); have q370 := (fun (q151 : Reidx q146.stage) (q152 : (i : ShelfModel.Sample) → DecidableEq (q2 (q23.run (q131.run (q138.run (q140.run (q146.run
        (q151.run i)))))))) (q153 : Rep q151.stage (I := DecEqObj q5) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run i)))))))) idxDec q152) =>
        have q154 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q6 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run i))))))) (@Transfer.Prog.models_empty q151.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (Rep.reidx q143 q140) q146) q151) :); have q155 := (Transfer.Prog.rep_readType _ (fun ρ => DecidableEq ρ.2) _ _ q154 :); have q162 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q3 q23) q131) q138) q140) q146) q151 :); have q223 := (Rep.reidx (Rep.reidx (Rep.reidx q222 q140) q146) q151 :); have q229 := (Rep.reidx (Rep.reidx (Rep.reidx q228 q140) q146) q151 :);
        have q368 := (fun (q156 : Reidx q151.stage) (q157 : (i : ShelfModel.Sample) → DecidableEq (q6 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i))))))))) (q158 : Rep q156.stage (I := DecEqObj q8) (α := fun
        (i : ShelfModel.Sample) => DecidableEq (q6 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i))))))))) idxDec q157) => have q161 := (fun (q159 : ShelfModel.Sample) => q139 (q140.run (q146.run (q151.run
        (q156.run q159)))) :); have q163 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i)))))))) (@Transfer.Prog.models_empty q156.stage)
        (Rep.reidx q162 q156) :); have q164 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q6 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i)))))))) q163 (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q143 q140) q146) q151) q156) :); have q165 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q164 :); have q166 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q13.L _ (fun i => q2 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i))))))) × q6 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i))))))))
        (@Transfer.Prog.models_empty q156.stage) q165 :); have q167 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Unit) _ (fun i => Unit) q166 (@Transfer.tr_std q156.stage Type Unit) :);
        have q168 := (@Transfer.Prog.models_assumeProof q156.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q14) (fixed Unit)) (Params.HasOrder._proof_2 q13) (fun i => ⟨⟨PUnit.unit, q2 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i))))))) × q6 (q23.run (q131.run (q138.run (q140.run
        (q146.run (q151.run (q156.run i)))))))⟩, Unit⟩) q161 q167 :); have q211 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q5) _ idxFin _ (fun i => q141 (q146.run (q151.run (q156.run i)))) q164 (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q141 q142 q146) q151) q156) :); have q212 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q8) _ idxFin _ (fun i => q147 (q151.run (q156.run i))) q211 (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ q147 q148 q151) q156) :); have q213 := (Transfer.Prog.rep_read _ _ _ _ _ (@instHIdxProdObj._proof_1 q5 q8 u.h.idx u.d.idx) _ q212 :); have q214 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i =>
        q2 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i))))))) × q6 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i)))))))) (@Transfer.Prog.models_empty q156.stage) q165 :);
        have q215 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q2 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i))))))) × q6 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run
        (q156.run i)))))))) q214 q165 :); have q216 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q2 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i))))))) × q6 (q23.run (q131.run (q138.run
        (q140.run (q146.run (q151.run (q156.run i)))))))) q215 q165 :); have q217 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q14) _ idxFin _ (fun i => inferInstance) q216 q213 :);
        have q218 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q5) _ idxDec _ (fun i => q152 (q156.run i)) q164 (@Rep.reidx _ _ _ _ q152 q153 q156) :); have q219 := (Transfer.Prog.models_push _ (fun ρ =>
        DecidableEq ρ.1.2) (DecEqObj q8) _ idxDec _ q157 q218 q158 :); have q220 := (Transfer.Prog.rep_read _ _ _ _ _ (@instHIdxProdObj._proof_2 q5 q8 u.h.idx u.d.idx) _ q219 :); have q221 := (Transfer.Prog.models_push _ (fun ρ =>
        DecidableEq ρ.2) (DecEqObj q14) _ idxDec _ (fun i => inferInstance) q214 q220 :); have q224 := (Transfer.Prog.models_push _ (fun ρ => ℕ → Bool) Button _ l _ (fun i => q9 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run
        (q156.run i)))))))) q214 (Rep.reidx q223 q156) :); have q225 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i))))))))
        (@Transfer.Prog.models_empty q156.stage) (Rep.reidx q162 q156) :); have q226 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q143 q140) q146) q151) q156 :); have q227 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.d.S _ (fun i => q6 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i)))))))) q225 q226 :); have q230 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q11 (q23.run (q131.run
        (q138.run (q140.run (q146.run (q151.run (q156.run i)))))))) q227 (Rep.reidx q229 q156) :); have q232 := (Transfer.Prog.models_push _ (fun ρ => Port (ρ.1.1.2 × ρ.1.2) (Fin ρ.2)) q26 _ q27 _ (fun i => q24 (q131.run (q138.run (q140.run
        (q146.run (q151.run (q156.run i))))))) q230 (Rep.reidx (Rep.reidx q231 q151) q156) :); have q233 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q48 _ q84 _ (fun i i_1 => ((q24 (q131.run (q138.run (q140.run (q146.run (q151.run
        (q156.run i))))))).get i_1).val) q224 (Transfer.Prog.rep_read _ _ _ _ _ q83 _ q232) :); have q234 := (Transfer.Prog.rep_read _ _ _ _ _ (@select._proof_1 q14 q84 l) _ q233 :); have q236 := (@Transfer.Prog.models_push q156.stage
        ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → Bool) q235 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) (DecEqObj q14) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q14) idxDec) q85 (fun i => ⟨⟨PUnit.unit, q2 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i))))))) × q6 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run
        (q156.run i)))))))⟩, inferInstance⟩) (fun i => q9 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i))))))) ∘ fun i_1 => ((q24 (q131.run (q138.run (q140.run (q146.run (q151.run
        (q156.run i))))))).get i_1).val) q221 q234 :); have q237 := (Transfer.Prog.rep_read _ _ _ _ _ (@zMask._proof_1 q14 instHIdxProdObj q85) _ q236 :); have q238 := (@Transfer.Prog.models_push q156.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q170 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj q14)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q14) q14) q14) idxFin) q171 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i))))))) × q6 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run
        (q156.run i)))))))⟩, q2 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i))))))) × q6 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i)))))))⟩, q2 (q23.run (q131.run (q138.run (q140.run
        (q146.run (q151.run (q156.run i))))))) × q6 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i)))))))⟩, inferInstance⟩) (fun i => Matrix.diagonal fun s => if (q9 (q23.run (q131.run (q138.run (q140.run (q146.run
        (q151.run (q156.run i))))))) ∘ fun i_1 => ((q24 (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i))))))).get i_1).val) s = true then 1 else 0) q217 q237 :); have q239 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ g.J _ (fun i => q11 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i)))))))) (@Transfer.Prog.models_empty q156.stage) (Rep.reidx q229 q156) :); have q240 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ (fun i => q2 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i)))))))) q239 (Rep.reidx q162 q156) :); have q241 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q6
        (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i)))))))) q240 q226 :); have q242 := (Transfer.Prog.models_push _ (fun ρ => Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) q26 _ q27 _ (fun i => q24 (q131.run (q138.run
        (q140.run (q146.run (q151.run (q156.run i))))))) q241 (Rep.reidx (Rep.reidx q231 q151) q156) :); have q243 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q170 _ q208 _ (fun i => Wear.F (q24 (q131.run (q138.run
        (q140.run (q146.run (q151.run (q156.run i)))))))) q238 (Transfer.Prog.rep_read _ _ _ _ _ q207 _ q242) :); have q244 := (@Transfer.Prog.models_push q156.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 ℤ) q169
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q14) q209 (fun i => ⟨PUnit.unit, q2 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i))))))) × q6 (q23.run (q131.run (q138.run (q140.run
        (q146.run (q151.run (q156.run i)))))))⟩) (fun i => (Matrix.diagonal fun s => if (q9 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i))))))) ∘ fun i_1 => ((q24 (q131.run (q138.run (q140.run (q146.run (q151.run
        (q156.run i))))))).get i_1).val) s = true then 1 else 0) * Wear.F (q24 (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i)))))))) q166 (Transfer.Prog.rep_read _ _ _ _ _ q210 _ q243) :);
        have q245 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.squareInt._proof_1 q13 q209) _ q244 :); have q249 := (@Transfer.Prog.models_push q156.stage ({ ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite ρ.1.2 }) (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.1.2 ℤ) q246 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Finite ρ.1.2) (HFinite q14) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q14) (fixed Unit)) q248) q247 (fun i => ⟨⟨⟨PUnit.unit, q2 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i))))))) × q6 (q23.run (q131.run
        (q138.run (q140.run (q146.run (q151.run (q156.run i)))))))⟩, Unit⟩, q139 (q140.run (q146.run (q151.run (q156.run i))))⟩) (fun i => (Matrix.diagonal fun s => if (q9 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run
        (q156.run i))))))) ∘ fun i_1 => ((q24 (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i))))))).get i_1).val) s = true then 1 else 0) * Wear.F (q24 (q131.run (q138.run (q140.run (q146.run (q151.run
        (q156.run i)))))))) q168 q245 :); have q290 := (Rep.reidx (Rep.reidx (Rep.reidx q289 q146) q151) q156 :); have q291 := (Transfer.Prog.models_push _ (fun ρ => ℕ → Bool) Button _ r _ (fun i => q28 (q131.run (q138.run (q140.run
        (q146.run (q151.run (q156.run i))))))) q214 q290 :); have q292 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q48 _ q84 _ (fun i i_1 => ((q24 (q131.run (q138.run (q140.run (q146.run (q151.run
        (q156.run i))))))).get i_1).val) q291 (Transfer.Prog.rep_read _ _ _ _ _ q83 _ q232) :); have q293 := (Transfer.Prog.rep_read _ _ _ _ _ (@select._proof_1 q14 q84 r) _ q292 :); have q294 := (@Transfer.Prog.models_push q156.stage
        ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → Bool) q235 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) (DecEqObj q14) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q14) idxDec) q105 (fun i => ⟨⟨PUnit.unit, q2 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i))))))) × q6 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run
        (q156.run i)))))))⟩, inferInstance⟩) (fun i => q28 (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i)))))) ∘ fun i_1 => ((q24 (q131.run (q138.run (q140.run (q146.run (q151.run
        (q156.run i))))))).get i_1).val) q221 q293 :); have q295 := (Transfer.Prog.rep_read _ _ _ _ _ (@zMask._proof_1 q14 instHIdxProdObj q105) _ q294 :); have q296 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q170 _ q285 _ (fun i => Wear.E (q24 (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i)))))))) q217 (@Transfer.Prog.rep_read _ _ _ _ q172 q169 q284 _ q242) :);
        have q297 := (@Transfer.Prog.models_push q156.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q170 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q170 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj q14)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q14) q14) q14) idxFin) q285) q286 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i))))))) × q6 (q23.run (q131.run (q138.run (q140.run (q146.run
        (q151.run (q156.run i)))))))⟩, q2 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i))))))) × q6 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i)))))))⟩, q2 (q23.run (q131.run (q138.run
        (q140.run (q146.run (q151.run (q156.run i))))))) × q6 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i)))))))⟩, inferInstance⟩, Wear.E (q24 (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i)))))))⟩)
        (fun i => Matrix.diagonal fun s => if (q28 (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i)))))) ∘ fun i_1 => ((q24 (q131.run (q138.run (q140.run (q146.run (q151.run
        (q156.run i))))))).get i_1).val) s = true then 1 else 0) q296 q295 :); have q298 := (@Transfer.Prog.models_push q156.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 ℤ) q169 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q14) q287 (fun i => ⟨PUnit.unit, q2 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i))))))) × q6 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i)))))))⟩)
        (fun i => Wear.E (q24 (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i))))))) * Matrix.diagonal fun s => if (q28 (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i)))))) ∘ fun i_1 => ((q24 (q131.run (q138.run
        (q140.run (q146.run (q151.run (q156.run i))))))).get i_1).val) s = true then 1 else 0) q166 (Transfer.Prog.rep_read _ _ _ _ _ q288 _ q297) :); have q299 := (Transfer.Prog.rep_read _ _ _ _ _
        (Params.squareInt._proof_1 q13 q287) _ q298 :); have q301 := (@Transfer.Prog.models_push q156.stage ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite ρ.1.2 }) × Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.1.2 ℤ) q246 (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite ρ.1.2 } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite ρ.1.2 }) => Matrix ρ.1.1.2 ρ.1.1.2 ℤ) q246
        (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Finite ρ.1.2) (HFinite q14) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) =>
        Type) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q4 Transfer.Prog.empty q14) (fixed Unit)) q248) q247) q300 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run
        (q156.run i))))))) × q6 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i)))))))⟩, Unit⟩, q139 (q140.run (q146.run (q151.run (q156.run i))))⟩, (Matrix.diagonal fun s => if (q9 (q23.run (q131.run (q138.run
        (q140.run (q146.run (q151.run (q156.run i))))))) ∘ fun i_1 => ((q24 (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i))))))).get i_1).val) s = true then 1 else 0) * Wear.F (q24 (q131.run (q138.run (q140.run (q146.run
        (q151.run (q156.run i)))))))⟩) (fun i => Wear.E (q24 (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i))))))) * Matrix.diagonal fun s => if (q28 (q131.run (q138.run (q140.run (q146.run (q151.run
        (q156.run i)))))) ∘ fun i_1 => ((q24 (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i))))))).get i_1).val) s = true then 1 else 0) q249 q299 :); have q322 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q321) _ q227 :); have q325 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2) q313 _ q324 _ (fun i x => ()) q301 q322 :); have q355 := (Transfer.Prog.rep_read _ _ _ q354 _
        (Transfer.doneClose _ _ q353) _ (@Transfer.Prog.models_push _ _ _ q48 q46 q84 _ _ q227 (Transfer.Prog.rep_read _ _ _ _ _ q83 _ q232)) :); have q358 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.1.2 → ℤ) q346 _ q357 _
        (fun i i_1 => Nat.cast ((q24 (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i))))))).get i_1).val) q325 q355 :); have q360 := (Rep.reidx (Rep.reidx (Rep.reidx q359 q146) q151) q156 :);
        have q361 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ d _ (fun i => q30 (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run i))))))) q358 q360 :); have q362 := (Transfer.Prog.tr_readProp _ (fun
        (ρ : (_ : (ρ : (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite ρ.1.2 }) × Matrix ρ.1.1.2 ρ.1.1.2 ℤ) × Matrix ρ.1.1.1.2 ρ.1.1.1.2 ℤ) × (ρ.1.1.1.1.2 → ρ.1.1.1.2)) × (ρ.1.1.1.1.1.2 → ℤ)) × ℕ) =>
        @UniversalOrder ρ.1.1.1.1.1.1.1.2 ρ.1.1.1.1.1.1.2 (Params.HasOrder._proof_1 ρ) ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q361 :);
        have q366 : (∀ (q363 : ShelfModel.Sample), UniversalOrder ((Matrix.diagonal fun s => if (q9 (q23.run (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run q363))))))) ∘ fun i => ((q24 (q131.run (q138.run (q140.run (q146.run
          (q151.run (q156.run q363))))))).get i).val) s = true then 1 else 0) * Wear.F (q24 (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run q363)))))))) (Wear.E (q24 (q131.run (q138.run (q140.run (q146.run (q151.run
          (q156.run q363))))))) * Matrix.diagonal fun s => if (q28 (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run q363)))))) ∘ fun i => ((q24 (q131.run (q138.run (q140.run (q146.run (q151.run
          (q156.run q363))))))).get i).val) s = true then 1 else 0) (fun x => ()) (fun i => Nat.cast ((fun i => ((q24 (q131.run (q138.run (q140.run (q146.run (q151.run (q156.run q363))))))).get i).val) i)) (q30 (q131.run (q138.run (q140.run
          (q146.run (q151.run (q156.run q363)))))))) := (fun (q363 : ShelfModel.Sample) => let q364 := (q146.run (q151.run (q156.run q363)) :); (q0 _ _ _ _ _ _ _ (q132 (q138.run (q140.run q364))) (q139 (q140.run q364)) (q141 q364) (q147
        (q151.run (q156.run q363))) (q152 (q156.run q363)) (q157 q363) :) :); have q367 := (Transfer.finish (Params.HasOrder q13 q247 q300 q324 q357 d) _ q362 q366 :); (Transfer.doneBase q156.stage _ q367 :) :); (Transfer.discharge _ _
        (DecEqObj q8) _ _ q155 q368 :) :); (Transfer.discharge _ _ (DecEqObj q5) _ _ q150 q370 :) :); (Transfer.discharge _ _ (FintObj q8) _ _ q145 q372 :) :); (Transfer.discharge _ _ (FintObj q5) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q3 q23) q131) q138))) q374 :) :); (Transfer.dischargeProof _ _ _ (id
        (Params.HasOrder._proof_2 q13)) _ (Transfer.tr_fact (IsHFinite q14) _ q137) q376 :) :); (Transfer.dischargeProof _ _ _ h _ q130 q378 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage Type ℕ) q379 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage Type (ℕ → Bool)) q381 :) :); (Transfer.discharge _ _ q26 _ _ q22 q383 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q384 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (ℕ → Bool)) q386 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q388 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q390 :)
      exact Transfer.doneClose _ _ q392); clear l r d h; intro capture capture l capture capture r d h capture capture capture capture capture)
  exact Wear.order_test _ _ _ d h

theorem palTensor (p : Nat.Primes) (j) :
    u.z.k.TensorUnit (std p) (u.palRot g j) := by
  unfold palRot
  (suffices q0 : ∀ (x5 : Unit), @TensorUnit ((field u.d).K) ((field u.d).field) (NF.TensorUnit._proof_2 ⟨⟨⟨PUnit.unit, field u.d⟩, p⟩, (fun x => Gauge.h g) x5⟩) p ((fun x => Gauge.h g) x5) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := (z u).k
      let q5 := NF.Gal q4
      let q6 := NF.K q4
      let q7 := Arr q5 q6
      let q8 := Arr (fixed Unit) q7
      have q9 := @Transfer.Prog.models_empty ShelfModel.Stage.first
      have q10 := @Transfer.tr_std ShelfModel.Stage.first Type Unit
      let q11 := GermKit.U.standard Type
      have q12 := Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (fixed Unit) _ (fun i => Unit) q9 q10
      have q13 := NF.Gal._proof_1 (⟨PUnit.unit, field u.d⟩)
      have q14 := Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q5 _ (fun i => Gal((field u.d).K/ℚ)) q9 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ q9 (@Transfer.tr_std _ _ _)))
      have q15 := Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q6 _ (fun i => (field u.d).K) q14 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ q9 (@Transfer.tr_std _ _ _)))
      have q16 := Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15
      have q17 := Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q7 _ (fun i => Gal((field u.d).K/ℚ) → (field u.d).K) q12 q16
      have q18 := Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17
      have q19 := Transfer.Prog.fits _ (fun ρ => Unit → Script.Br u.d → u.d.K) (fun ρ x => Gauge.h g) _ q8 _ q9 q18
      let q20 := Transfer.Prog.read PUnit.{1} (fun ρ => Unit → Script.Br u.d → u.d.K) (fun ρ x => Gauge.h g) Transfer.Prog.empty q8 q19
      let q29 := ieval q20 j
      let q32 := Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q4
      have q39 := fun (q1 : ShelfModel.Stage) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (fixed Unit) _ (fun i => Unit) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Unit) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q5 _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q4 _ _
        (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q6 _ (fun i => (field u.d).K) q22 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q11 _ q7 _ (fun i => Gal((field u.d).K/ℚ) → (field u.d).K) q21 q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q8 _ q20 _ (fun i x => Gauge.h g) q25 (@Transfer.Prog.rep_read q1
        (PUnit.{1}) _ _ _ q8 q19 _ (@Transfer.Prog.models_empty q1)) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ (fun i => field u.d) (@Transfer.Prog.models_empty q1)
        (@Transfer.tr_std q1 StationField (field u.d)) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ (std p) _ (fun i => p) q30 (@Transfer.tr_std q1 Nat.Primes p) :); have q37 := (fun
        (q2 : ShelfModel.Sample → Unit) (q3 : Rep q1 j q2) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed Unit) _ j _ q2 q26 q3 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1
        (fixed Unit) q7 q20 j) _ q27 :); have q33 := (@Transfer.Prog.models_push q1 ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Gal(ρ.1.2.K/ℚ) → ρ.1.2.K) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ =>
        Nat.Primes) hPrimes q32 (std p)) q29 (fun i => ⟨⟨PUnit.unit, field u.d⟩, p⟩) (fun i => Gauge.h g) q31 q28 :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => TensorUnit ρ.1.2 ρ.2) _ _ q33 :); have q36 := (Transfer.finish
        (NF.TensorUnit q4 (std p) q29) _ q34 (fun (q35 : ShelfModel.Sample) => q0 (q2 q35)) :); (Transfer.doneBase q1 _ q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Unit) q37 :)
      exact Transfer.doneClose _ _ q39); clear j; intro j)
  exact ⟨fun _ k => (k g.theta (fun v => (g.unit p v).le)).2,
    fun σ => g.h_unit σ p⟩

def deck (s : Stamp) (p : Nat.Primes) : Deck u.z.toPlates where
  s := lip s
  live := u.lip_live s
  p := std p
  has := u.has p
  index := u.palIndex g
  E := u.palE g
  F := u.palF g
  w := 1
  positive := zero_lt_one
  charge := by
    rw [show u.z.fare (std p) (Plates.hdigit (std p) 1) = 0 by
      unfold Params.fare; (suffices q0 : ∀ (capture : ℕ), @Eq ℝ (@HDiv.hDiv ℝ ℝ ℝ _ (@HMul.hMul ℝ ℝ ℝ _ (@Int.cast ℝ _ (@Nat.cast ℤ _ (@padicValNat p.val (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))) (Real.log (Nat.cast p.val)))
                             (Nat.cast capture)) 0 from (by
                              set_option backward.isDefEq.respectTransparency false in
                              let q4 := Plates.hdigit (std p) 1
                              let q5 : (Hy ℤ) := hnatCast q4
                              let q6 : (Hy ℝ) := hintCast q5
                              let q7 := q6 * HPrime.log (std p)
                              let q8 := (z u).n
                              let q9 : (Hy ℝ) := hnatCast q8
                              have q10 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q7 q9
                              have q11 := @instMulHy._proof_1 ℝ Real.instMul q6 (HPrime.log (std p))
                              have q18 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat (std p))
                              have q34 := fun (q1 : ShelfModel.Stage) => have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (Plates.hdigit._proof_1 (std p) 1) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1
                                (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ p)) (@Transfer.tr_std q1 ℕ _)) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i =>
                                padicValNat p.val 1) (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q4) _ q13 :); have q15 := (Transfer.Prog.models_push _
                                (fun ρ => ℤ) (fixed ℤ) _ q5 _ (fun i => Nat.cast (padicValNat p.val 1)) (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
                                (@hintCast._proof_1 ℝ Real.instIntCast q5) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q6 _ (fun i => Int.cast (Nat.cast (padicValNat p.val 1)))
                                (@Transfer.Prog.models_empty q1) q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ (std p) _ (fun i => p) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Nat.Primes p) :);
                                have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 (std p)) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat (std p)) _ (fun i => p.val)
                                (@Transfer.Prog.models_empty q1) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HPrime.num (std p)) _ (fun i => Nat.cast p.val) (@Transfer.Prog.models_empty q1)
                                (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q21) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num (std p))) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                (HPrime.log (std p)) _ (fun i => Real.log (Nat.cast p.val)) q17 q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q7 _ (fun i => Int.cast (Nat.cast (padicValNat p.val 1)) * Real.log
                                (Nat.cast p.val)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q24) :); have q32 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 u.d.n q2) =>
                                have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
                                (@hnatCast._proof_1 ℝ Real.instNatCast q8) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q9 _ (fun i => Nat.cast (q2 i)) q25 q27 :); have q29 := (Transfer.tr_eq _ _ _ _ _ _
                                (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q28) (@Transfer.tr_std q1 ℝ 0) :); have q31 := (Transfer.finish _ _ q29 (fun (q30 : ShelfModel.Sample) => q0 (q2 q30)) :); (Transfer.doneBase q1 _ q31 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q32 :)
                              exact Transfer.doneClose _ _ q34); intro capture); simp]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := (z u).toSettings
     let q3 := Scale.v q2.sharp
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Tropic.Step.one q6
     have q9 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
     have q10 := @Iff.mp _ (¬Tropic.Cmp q6 (ScaleSeq.Q 300000000) (ScaleSeq.Q 400000000) q7) (@Iff.refl _) (ScaleSeq.Q_gap q9)
     have q11 := Tropic.Step.cmp_link q6 (Scale.v q2.h) (ScaleSeq.Q 400000000) q7 (@And.right _ _ (@ScaleSeq.QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
     have q13 := fun (q1 : ¬Much q3 0 1) => have q8 := (fun (q4 : ¬Tropic.Cmp q6 q3 q7 (Tropic.Step.zero q6)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q4) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q8) q11 rfl :)
     exact Classical.byContradiction q13)
  undo := by
    unfold palE palF
    (suffices q0 : ∀ (capture : Type), ∀ (x6 : Type), ∀ (x7 : Fintype capture), ∀ (x8 : Fintype x6), ∀ (x9 : ℕ), ∀ (x10 : Port (capture × x6) (Fin x9)), ∀ (x11 : DecidableEq capture), ∀ (x12 : DecidableEq x6), @Eq (Matrix (capture × x6)
       (capture × x6) ℤ) (@HMul.hMul (Matrix (capture × x6) (capture × x6) ℤ) (Matrix (capture × x6) (capture × x6) ℤ) (Matrix (capture × x6) (capture × x6) ℤ) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (capture × x6) (capture × x6)
       (capture × x6) ℤ inferInstance instDistribOfSemiring.toMul Int.instSemiring.toAddCommMonoid) (Wear.F x10) (Wear.E x10)) (@HSMul.hSMul ℤ (Matrix (capture × x6) (capture × x6) ℤ) (Matrix (capture × x6) (capture × x6) ℤ) (@instHSMul ℤ
       (Matrix (capture × x6) (capture × x6) ℤ) Matrix.smul) (@Nat.cast ℤ _ (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat (Matrix (capture × x6) (capture × x6) ℤ) (nat_lit 1) (@One.toOfNat1 (Matrix (capture × x6)
       (capture × x6) ℤ) (@Matrix.one (capture × x6) ℤ inferInstance _ _)))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q5 := u.h.I
        let q8 := u.d.S
        let q20 := (z u).L
        let q29 := HP q20 (HFin g.J)
        let q30 := pal u g
        let q40 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun ρ => Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) q29 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Type) q4 (Transfer.Prog.push
          ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty g.J) q5) q8) q30
        let q41 := zMat q20
        have q75 := fun (q42 : ShelfModel.Stage) => have q73 := (fun (q43 : ShelfModel.Sample → Type) (q44 : Rep q42 q5 q43) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q43 (@Transfer.Prog.models_empty q42) q44 :);
          have q71 := (fun (q45 : ShelfModel.Sample → Type) (q46 : Rep q42 q8 q45) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ q45 q49 q46 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => q43 i × q45 i) (@Transfer.Prog.models_empty q42) q51 :); have q69 := (fun (q47 : ShelfModel.Sample → ℕ)
          (q48 : Rep q42 g.J q47) => have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q47 (@Transfer.Prog.models_empty q42) q48 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q53 :);
          have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin g.J) _ (fun i => Fin (q47 i)) q52 q54 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q55 :); have q68 := (fun (q57 : Reidx q42)
          (q58 : (i : ShelfModel.Sample) → Port (q43 (q57.run i) × q45 (q57.run i)) (Fin (q47 (q57.run i)))) (q59 : Rep q57.stage q30 q58) => have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q47 (q57.run i))
          (@Transfer.Prog.models_empty q57.stage) (Rep.reidx q48 q57) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q43 (q57.run i)) q60 (Rep.reidx q44 q57) :); have q62 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ u.d.S _ (fun i => q45 (q57.run i)) q61 (Rep.reidx q46 q57) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) q29 _ q30 _ q58 q62 q59 :);
          have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => q43 (q57.run i) × q45 (q57.run i)) (@Transfer.Prog.models_empty q57.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ _ _ q4 _ q8 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q57.stage) (Rep.reidx q44 q57)) (Rep.reidx q46 q57))) :); have q65 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ q20 _ (fun i => q43 (q57.run i) × q45 (q57.run i)) q64 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q8 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _
          (@Transfer.Prog.models_empty q57.stage) (Rep.reidx q44 q57)) (Rep.reidx q46 q57))) :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q65 :); have q67 := (@Transfer.Prog.fits q57.stage
          ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) ℤ) (fun ρ => Wear.F ρ.2) q40 q41 (fun i => ⟨⟨⟨⟨PUnit.unit, q47 (q57.run i)⟩, q43
          (q57.run i)⟩, q45 (q57.run i)⟩, q58 i⟩) q63 q66 :); (Transfer.doneBase q57.stage _ q67 :) :); (Transfer.discharge _ _ q29 _ _ q56 q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 Type ℕ) q69 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 (Type 1) Type) q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 (Type 1) Type) q73 :)
        have q76 := Transfer.doneClose _ _ q75
        let q77 := Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) ℤ) (fun ρ => Wear.F ρ.2) q40 q41 q76
        have q111 := fun (q78 : ShelfModel.Stage) => have q109 := (fun (q79 : ShelfModel.Sample → Type) (q80 : Rep q78 q5 q79) => have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q79
          (@Transfer.Prog.models_empty q78) q80 :); have q107 := (fun (q81 : ShelfModel.Sample → Type) (q82 : Rep q78 q8 q81) => have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ q81 q85 q82 :);
          have q87 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => q79 i × q81 i) (@Transfer.Prog.models_empty q78) q87 :); have q105 := (fun
          (q83 : ShelfModel.Sample → ℕ) (q84 : Rep q78 g.J q83) => have q89 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q83 (@Transfer.Prog.models_empty q78) q84 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin g.J) _ (fun i => Fin (q83 i)) q88 q90 :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q91 :); have q104 := (fun
          (q93 : Reidx q78) (q94 : (i : ShelfModel.Sample) → Port (q79 (q93.run i) × q81 (q93.run i)) (Fin (q83 (q93.run i)))) (q95 : Rep q93.stage q30 q94) => have q96 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _
          (fun i => q83 (q93.run i)) (@Transfer.Prog.models_empty q93.stage) (Rep.reidx q84 q93) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q79 (q93.run i)) q96 (Rep.reidx q80 q93) :);
          have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q81 (q93.run i)) q97 (Rep.reidx q82 q93) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Port (ρ.1.2 × ρ.2)
          (Fin ρ.1.1.2)) q29 _ q30 _ q94 q98 q95 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => q79 (q93.run i) × q81 (q93.run i)) (@Transfer.Prog.models_empty q93.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q8 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q93.stage) (Rep.reidx q80 q93)) (Rep.reidx q82 q93))) :);
          have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => q79 (q93.run i) × q81 (q93.run i)) q100 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q8 _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q93.stage) (Rep.reidx q80 q93)) (Rep.reidx q82 q93))) :); have q102 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q101 :);
          have q103 := (@Transfer.Prog.fits q93.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) ℤ) (fun ρ => Wear.E ρ.2) q40 q41 (fun i =>
          ⟨⟨⟨⟨PUnit.unit, q83 (q93.run i)⟩, q79 (q93.run i)⟩, q81 (q93.run i)⟩, q94 i⟩) q99 q102 :); (Transfer.doneBase q93.stage _ q103 :) :); (Transfer.discharge _ _ q29 _ _ q92 q104 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q78 Type ℕ) q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78 (Type 1) Type) q107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78 (Type 1) Type) q109 :)
        have q112 := Transfer.doneClose _ _ q111
        let q113 := Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) ℤ) (fun ρ => Wear.E ρ.2) q40 q41 q112
        have q114 := @HMatrix.mul._proof_1 q20 q20 q20 ℤ Int.instSemiring instHIdxProdObj q77 q113
        let q131 := HMatrix q20 q20 ℤ
        have q134 := @HMatrix.instSMulHyEl._proof_1 q20 q20 ℤ ℤ instSMulOfMul (hnatCast 1) 1
        have q138 := @HMatrix.instOneElOfZero._proof_1 q20 ℤ instHIdxProdObj instMulZeroClassOfSemiring.toZero Int.instRing.toAddGroupWithOne.toOne
        have q166 := fun (q1 : ShelfModel.Stage) => have q164 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q162 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 q8 q6) => have q160 := (fun (q9 : Reidx q1)
          (q10 : (i : ShelfModel.Sample) → Fintype (q2 (q9.run i))) (q11 : Rep q9.stage (I := FintObj q5) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q9.run i))) idxFin q10) => have q158 := (fun (q12 : Reidx q9.stage)
          (q13 : (i : ShelfModel.Sample) → Fintype (q6 (q9.run (q12.run i)))) (q14 : Rep q12.stage (I := FintObj q8) (α := fun (i : ShelfModel.Sample) => Fintype (q6 (q9.run (q12.run i)))) idxFin q13) =>
          have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q9) q12) :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ q8 _ (fun i => q6 (q9.run (q12.run i))) q17 (Rep.reidx (Rep.reidx q7 q9) q12) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ q20 _ (fun i => q2 (q9.run (q12.run i)) × q6 (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) q19 :); have q156 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q12.stage g.J q15) =>
          have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q15 (@Transfer.Prog.models_empty q12.stage) q16 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin g.J) _ (fun i => Fin (q15 i)) q21 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q24 :); have q155 := (fun
          (q26 : Reidx q12.stage) (q27 : (i : ShelfModel.Sample) → Port (q2 (q9.run (q12.run (q26.run i))) × q6 (q9.run (q12.run (q26.run i)))) (Fin (q15 (q26.run i)))) (q28 : Rep q26.stage q30 q27) => have q153 := (fun
          (q31 : Reidx q26.stage) (q32 : (i : ShelfModel.Sample) → DecidableEq (q2 (q9.run (q12.run (q26.run (q31.run i)))))) (q33 : Rep q31.stage (I := DecEqObj q5) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q9.run (q12.run
          (q26.run (q31.run i)))))) idxDec q32) => have q34 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q9) q12) q26) q31 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q6 (q9.run (q12.run (q26.run
          (q31.run i))))) (@Transfer.Prog.models_empty q31.stage) q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => DecidableEq ρ.2) _ _ q35 :); have q151 := (fun (q37 : Reidx q31.stage)
          (q38 : (i : ShelfModel.Sample) → DecidableEq (q6 (q9.run (q12.run (q26.run (q31.run (q37.run i))))))) (q39 : Rep q37.stage (I := DecEqObj q8) (α := fun (i : ShelfModel.Sample) => DecidableEq (q6 (q9.run (q12.run (q26.run (q31.run
          (q37.run i))))))) idxDec q38) => have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q9.run (q12.run (q26.run (q31.run (q37.run i)))))) (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ q4 _ _ _
          (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q3 q9) q12) q26) q31) q37) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q6 (q9.run (q12.run (q26.run (q31.run
          (q37.run i)))))) q115 (@Rep.reidx _ q4 _ _ _ q34 q37) :); have q117 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => q2 (q9.run
          (q12.run (q26.run (q31.run (q37.run i))))) × q6 (q9.run (q12.run (q26.run (q31.run (q37.run i)))))) (@Transfer.Prog.models_empty q37.stage) q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => q2
          (q9.run (q12.run (q26.run (q31.run (q37.run i))))) × q6 (q9.run (q12.run (q26.run (q31.run (q37.run i)))))) q118 q117 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => q2 (q9.run (q12.run (q26.run
          (q31.run (q37.run i))))) × q6 (q9.run (q12.run (q26.run (q31.run (q37.run i)))))) q119 q117 :); have q121 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q10 q11 q12) q26) q31) q37 :);
          have q122 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q5) _ idxFin _ (fun i => q10 (q12.run (q26.run (q31.run (q37.run i))))) q116 q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
          (FintObj q8) _ idxFin _ (fun i => q13 (q26.run (q31.run (q37.run i)))) q122 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q13 q14 q26) q31) q37) :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instHIdxProdObj._proof_1 q5 q8 u.h.idx u.d.idx) _ q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q20) _ idxFin _ (fun i => inferInstance) q120 q124 :); have q126 := (Rep.reidx (Rep.reidx
          (Rep.reidx q16 q26) q31) q37 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q15 (q26.run (q31.run (q37.run i)))) (@Transfer.Prog.models_empty q37.stage) q126 :);
          have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q9.run (q12.run (q26.run (q31.run (q37.run i)))))) q127 (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx
          (Rep.reidx q3 q9) q12) q26) q31) q37) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q6 (q9.run (q12.run (q26.run (q31.run (q37.run i)))))) q128 (@Rep.reidx _ q4 _ _ _ q34 q37) :);
          have q130 := (Transfer.Prog.models_push _ (fun ρ => Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) q29 _ q30 _ (fun i => q27 (q31.run (q37.run i))) q129 (@Rep.reidx _ q29 _ q30 _ (@Rep.reidx _ q29 _ q30 q27 q28 q31) q37) :);
          have q132 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q131 _ q77 _ (fun i => Wear.F (q27 (q31.run (q37.run i)))) q125 (Transfer.Prog.rep_read _ _ _ _ _ q76 _ q130) :);
          have q133 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q131 _ q113 _ (fun i => Wear.E (q27 (q31.run (q37.run i)))) q132 (@Transfer.Prog.rep_read _ _ _ _ q40 q41 q112 _ q130) :);
          have q135 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q37.stage) (@Transfer.tr_std q37.stage ℕ 1) :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℤ instNatCastInt 1) _ q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast 1) _ (fun i => Nat.cast 1) q119 q136 :); have q139 := (Transfer.Prog.models_push _ (fun ρ =>
          DecidableEq ρ.1.2) (DecEqObj q5) _ idxDec _ (fun i => q32 (q37.run i)) q116 (@Rep.reidx _ _ _ _ q32 q33 q37) :); have q140 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q8) _ idxDec _ q38 q139 q39 :);
          have q141 := (Transfer.Prog.rep_read _ _ _ _ _ (@instHIdxProdObj._proof_2 q5 q8 u.h.idx u.d.idx) _ q140 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj q20) _ idxDec _ (fun i =>
          inferInstance) q118 q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ℤ) q131 _ 1 _ (fun i => 1) q137 (Transfer.Prog.rep_read _ _ _ _ _ q138 _ q142) :); have q144 := (Transfer.tr_eq _ _
          (q77 * q113) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q114 _ q133) (Transfer.Prog.rep_read _ _ _ _ _ q134 _ q143) :);
          have q149 : (∀ (q145 : ShelfModel.Sample), @Eq (Matrix (q2 (q9.run (q12.run (q26.run (q31.run (q37.run q145))))) × q6 (q9.run (q12.run (q26.run (q31.run (q37.run q145)))))) (q2 (q9.run (q12.run (q26.run (q31.run
            (q37.run q145))))) × q6 (q9.run (q12.run (q26.run (q31.run (q37.run q145)))))) ℤ) (Wear.F (q27 (q31.run (q37.run q145))) * Wear.E (q27 (q31.run (q37.run q145)))) (@HSMul.hSMul ℤ (Matrix (q2 (q9.run (q12.run (q26.run (q31.run
            (q37.run q145))))) × q6 (q9.run (q12.run (q26.run (q31.run (q37.run q145)))))) (q2 (q9.run (q12.run (q26.run (q31.run (q37.run q145))))) × q6 (q9.run (q12.run (q26.run (q31.run (q37.run q145)))))) ℤ) (Matrix (q2 (q9.run (q12.run
            (q26.run (q31.run (q37.run q145))))) × q6 (q9.run (q12.run (q26.run (q31.run (q37.run q145)))))) (q2 (q9.run (q12.run (q26.run (q31.run (q37.run q145))))) × q6 (q9.run (q12.run (q26.run (q31.run (q37.run q145)))))) ℤ) _
            (Nat.cast 1) 1)) := (fun (q145 : ShelfModel.Sample) => let q146 := (q26.run (q31.run (q37.run q145)) :); let q147 := (q9.run (q12.run q146) :); (q0 (q2 q147) (q6 q147) (q10 (q12.run q146)) (q13 q146) (q15 q146) (q27 (q31.run
          (q37.run q145))) (q32 (q37.run q145)) (q38 q145) :) :); (Transfer.doneBase q37.stage _ (Transfer.finish _ _ q144 q149) :) :); (Transfer.discharge _ _ (DecEqObj q8) _ _ q36 q151 :) :); (Transfer.discharge _ _ (DecEqObj q5) _ _
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q3 q9) q12) q26))) q153 :) :);
          (Transfer.discharge _ _ q29 _ _ q25 q155 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type ℕ) q156 :) :); (Transfer.discharge _ _ (FintObj q8) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q8 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q6 q7 q9))) q158 :) :); (Transfer.discharge _ _ (FintObj q5) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3)) q160 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q162 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q164 :)
        exact Transfer.doneClose _ _ q166); intro capture capture capture capture capture capture capture capture); simp [Wear.undo]
  U := 1
  N := u.palE g
  B := u.palF g
  factor := mul_one _
  inverse := by
    rw [pal_inverse]
    (suffices q0 : ∀ (capture : Type), ∀ (x6 : Type), ∀ (x7 : DecidableEq capture), ∀ (x8 : DecidableEq x6), @Eq (Matrix (capture × x6) (capture × x6) ℤ) (@OfNat.ofNat (Matrix (capture × x6) (capture × x6) ℤ) (nat_lit 1) (@One.toOfNat1
       (Matrix (capture × x6) (capture × x6) ℤ) (@Matrix.one (capture × x6) ℤ inferInstance _ _))) (@HSMul.hSMul ℤ (Matrix (capture × x6) (capture × x6) ℤ) (Matrix (capture × x6) (capture × x6) ℤ) (@instHSMul ℤ (Matrix (capture × x6)
       (capture × x6) ℤ) Matrix.smul) (@Nat.cast ℤ _ (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat (Matrix (capture × x6) (capture × x6) ℤ) (nat_lit 1) (@One.toOfNat1 (Matrix (capture × x6) (capture × x6) ℤ) (@Matrix.one
       (capture × x6) ℤ inferInstance _ _)))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := u.toSetup
        let q13 := (z u).L
        have q14 := @HMatrix.instOneElOfZero._proof_1 q13 ℤ instHIdxProdObj instMulZeroClassOfSemiring.toZero Int.instRing.toAddGroupWithOne.toOne
        have q19 := @instHIdxProdObj._proof_2 q4.h.I q4.d.S q4.h.idx q4.d.idx
        have q23 := @HMatrix.instSMulHyEl._proof_1 q13 q13 ℤ ℤ instSMulOfMul (hnatCast 1) 1
        have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4.h.I q2) => have q38 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 q4.d.S q5) => have q36 := (fun (q7 : Reidx q1)
          (q8 : (i : ShelfModel.Sample) → DecidableEq (q2 (q7.run i))) (q9 : Rep q7.stage (I := DecEqObj q4.h.I) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q7.run i))) idxDec q8) => have q34 := (fun (q10 : Reidx q7.stage)
          (q11 : (i : ShelfModel.Sample) → DecidableEq (q5 (q7.run (q10.run i)))) (q12 : Rep q10.stage (I := DecEqObj q4.d.S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q5 (q7.run (q10.run i)))) idxDec q11) =>
          have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4.h.I _ (fun i => q2 (q7.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q7) q10) :);
          have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4.d.S _ (fun i => q5 (q7.run (q10.run i))) q15 (Rep.reidx (Rep.reidx q6 q7) q10) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ (fun i => q2 (q7.run (q10.run i)) × q5 (q7.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) q17 :);
          have q20 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q4.h.I) _ idxDec _ (fun i => q8 (q10.run i)) q16 (Rep.reidx q9 q10) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2)
          (DecEqObj q4.d.S) _ idxDec _ q11 q20 q12 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj q13) _ idxDec _ (fun i => inferInstance) q18 (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q21) :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std q10.stage ℕ 1) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℤ instNatCastInt 1) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ (fun i => q2 (q7.run (q10.run i)) × q5 (q7.run (q10.run i))) q18 q17 :);
          have q27 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast 1) _ (fun i => Nat.cast 1) q26 q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ℤ) (HMatrix q13 q13 ℤ) _ 1 _ (fun i =>
          1) q27 (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q22) :); have q29 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q22) (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q28) :); have q32 := (fun
          (q30 : ShelfModel.Sample) => q0 (q2 (q7.run (q10.run q30))) (q5 (q7.run (q10.run q30))) (q8 (q10.run q30)) (q11 q30) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q29 q32) :) :); (Transfer.discharge _ _
          (DecEqObj q4.d.S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q5 q6 q7))) q34 :) :); (Transfer.discharge _ _
          (DecEqObj q4.h.I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
          (Type 1) Type) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q40 :)
        exact Transfer.doneClose _ _ q42); intro capture capture capture capture); simp
  upper := by
    (suffices q0 : ∀ (capture : Type), ∀ (x6 : Type), ∀ (x7 : DecidableEq capture), ∀ (x8 : DecidableEq x6), ∀ (x9 : capture × x6 → ℕ), ∀ (i : capture × x6), ∀ (j : capture × x6), (@Ne ℤ (@OfNat.ofNat (Matrix (capture × x6)
       (capture × x6) ℤ) (nat_lit 1) (@One.toOfNat1 (Matrix (capture × x6) (capture × x6) ℤ) (@Matrix.one (capture × x6) ℤ inferInstance _ _)) i j) 0) → x9 i ≤ x9 j from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := u.h.I
        let q7 := u.d.S
        let q17 := (z u).L
        let q24 := Line q17
        have q29 := @HMatrix.instOneElOfZero._proof_1 q17 ℤ instHIdxProdObj instMulZeroClassOfSemiring.toZero Int.instRing.toAddGroupWithOne.toOne
        have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q47 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 q7 q5) => have q45 := (fun (q8 : Reidx q1)
          (q9 : (i : ShelfModel.Sample) → DecidableEq (q2 (q8.run i))) (q10 : Rep q8.stage (I := DecEqObj q4) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q8.run i))) idxDec q9) => have q43 := (fun (q11 : Reidx q8.stage)
          (q12 : (i : ShelfModel.Sample) → DecidableEq (q5 (q8.run (q11.run i)))) (q13 : Rep q11.stage (I := DecEqObj q7) (α := fun (i : ShelfModel.Sample) => DecidableEq (q5 (q8.run (q11.run i)))) idxDec q12) =>
          have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q8.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q8) q11) :);
          have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q8.run (q11.run i))) q14 (Rep.reidx (Rep.reidx q6 q8) q11) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q17 _ (fun i => q2 (q8.run (q11.run i)) × q5 (q8.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) q16 :);
          have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q18 (@Transfer.tr_std q11.stage Type ℕ) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :);
          have q42 := (fun (q21 : Reidx q11.stage) (q22 : (i : ShelfModel.Sample) → q2 (q8.run (q11.run (q21.run i))) × q5 (q8.run (q11.run (q21.run i))) → ℕ) (q23 : Rep q21.stage (palIndex u g) q22) =>
          have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q8.run (q11.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q11) q21) :);
          have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q8.run (q11.run (q21.run i)))) q25 (Rep.reidx (Rep.reidx (Rep.reidx q6 q8) q11) q21) :);
          have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((z u).L) _ (fun i => q2 (q8.run (q11.run (q21.run i))) × q5 (q8.run
          (q11.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q4) _ idxDec _ (fun i => q9 (q11.run (q21.run i))) q26 (Rep.reidx
          (Rep.reidx q10 q11) q21) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q7) _ idxDec _ (fun i => q12 (q21.run i)) q30 (Rep.reidx q13 q21) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instHIdxProdObj._proof_2 q4 q7 u.h.idx u.d.idx) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q17 _ (fun i => q2 (q8.run (q11.run (q21.run i))) × q5 (q8.run (q11.run
          (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) q27 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj q17) _ idxDec _ (fun i => inferInstance) q33 q32 :);
          have q35 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℤ) (zMat q17) _ 1 _ (fun i => 1) q28 (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q34) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q24 _
          (palIndex u g) _ q22 q35 q23 :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.1.2), ρ.1.2 i j ≠ 0 → ρ.2 i ≤ ρ.2 j) _ _ q36 :); have q40 := (fun (q38 : ShelfModel.Sample) => q0 (q2 (q8.run (q11.run
          (q21.run q38)))) (q5 (q8.run (q11.run (q21.run q38)))) (q9 (q11.run (q21.run q38))) (q12 (q21.run q38)) (q22 q38) :); (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q37 q40) :) :);
          (Transfer.discharge _ _ q24 _ _ q20 q42 :) :); (Transfer.discharge _ _ (DecEqObj q7) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q7 _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q1 _ _ _ q5 q6 q8))) q43 :) :); (Transfer.discharge _ _ (DecEqObj q4) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q4 _ q2
          (@Transfer.Prog.models_empty q1) q3)) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q49 :)
        exact Transfer.doneClose _ _ q51); intro capture capture capture capture capture)
    intro i j h
    by_cases e : i=j
    · exact e ▸ le_rfl
    exact (h (by simp [e])).elim
  lower := by
    unfold palE palIndex
    (suffices q0 : ∀ (capture capture_1 : Type) (capture_2 : ℕ) (capture_3 : Port (capture × capture_1) (Fin capture_2)) (i j : capture × capture_1), Wear.E capture_3 i j ≠ 0 → (fun i => (capture_3.get i).val) j ≤ (fun i =>
       (capture_3.get i).val) i from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q9 := (z u).L
        let q21 := HP q9 (HFin g.J)
        let q22 := pal u g
        let q52 := zMat q9
        let q53 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun ρ => Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) q21 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Type) q4 (Transfer.Prog.push
          ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty g.J) u.h.I) u.d.S) q22
        have q62 := fun (q27 : ShelfModel.Stage) => have q60 := (fun (q28 : ShelfModel.Sample → Type) (q29 : Rep q27 u.h.I q28) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q28
          (@Transfer.Prog.models_empty q27) q29 :); have q58 := (fun (q30 : ShelfModel.Sample → Type) (q31 : Rep q27 u.d.S q30) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q30 q34 q31 :);
          have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q28 i × q30 i) (@Transfer.Prog.models_empty q27) q36 :); have q56 := (fun
          (q32 : ShelfModel.Sample → ℕ) (q33 : Rep q27 g.J q32) => have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q32 (@Transfer.Prog.models_empty q27) q33 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin g.J) _ (fun i => Fin (q32 i)) q37 q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q40 :); have q55 := (fun
          (q42 : Reidx q27) (q43 : (i : ShelfModel.Sample) → Port (q28 (q42.run i) × q30 (q42.run i)) (Fin (q32 (q42.run i)))) (q44 : Rep q42.stage q22 q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _
          (fun i => q32 (q42.run i)) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx q33 q42) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q28 (q42.run i)) q45 (Rep.reidx q29 q42) :);
          have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q30 (q42.run i)) q46 (Rep.reidx q31 q42) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Port (ρ.1.2 × ρ.2)
          (Fin ρ.1.1.2)) q21 _ q22 _ q43 q47 q44 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q28 (q42.run i) × q30 (q42.run i)) (@Transfer.Prog.models_empty q42.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q42.stage) (Rep.reidx q29 q42)) (Rep.reidx q31 q42))) :);
          have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q28 (q42.run i) × q30 (q42.run i)) q49 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q42.stage) (Rep.reidx q29 q42)) (Rep.reidx q31 q42))) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q50 :);
          have q54 := (@Transfer.Prog.fits q42.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) ℤ) (fun ρ => Wear.E ρ.2) q53 q52 (fun i =>
          ⟨⟨⟨⟨PUnit.unit, q32 (q42.run i)⟩, q28 (q42.run i)⟩, q30 (q42.run i)⟩, q43 i⟩) q48 q51 :); (Transfer.doneBase q42.stage _ q54 :) :); (Transfer.discharge _ _ q21 _ _ q41 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q27 Type ℕ) q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 (Type 1) Type) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 (Type 1) Type) q60 :)
        have q68 := Transfer.doneClose _ _ q62
        let q95 := Line q9
        let q96 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => Port (ρ.1.1.2 × ρ.1.2) (Fin ρ.2)) q21 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty u.h.I) u.d.S) g.J) q22
        have q105 := fun (q70 : ShelfModel.Stage) => have q103 := (fun (q71 : ShelfModel.Sample → Type) (q72 : Rep q70 u.h.I q71) => have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q71
          (@Transfer.Prog.models_empty q70) q72 :); have q101 := (fun (q73 : ShelfModel.Sample → Type) (q74 : Rep q70 u.d.S q73) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q73 q77 q74 :);
          have q79 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q71 i × q73 i) (@Transfer.Prog.models_empty q70) q79 :); have q99 := (fun
          (q75 : ShelfModel.Sample → ℕ) (q76 : Rep q70 g.J q75) => have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q75 (@Transfer.Prog.models_empty q70) q76 :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin g.J) _ (fun i => Fin (q75 i)) q80 q82 :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q83 :); have q98 := (fun
          (q85 : Reidx q70) (q86 : (i : ShelfModel.Sample) → Port (q71 (q85.run i) × q73 (q85.run i)) (Fin (q75 (q85.run i)))) (q87 : Rep q85.stage q22 q86) => have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i =>
          q71 (q85.run i)) (@Transfer.Prog.models_empty q85.stage) (Rep.reidx q72 q85) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q73 (q85.run i)) q88 (Rep.reidx q74 q85) :);
          have q90 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q75 (q85.run i)) q89 (Rep.reidx q76 q85) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Port (ρ.1.1.2 × ρ.1.2)
          (Fin ρ.2)) q21 _ q22 _ q86 q90 q87 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q71 (q85.run i) × q73 (q85.run i)) (@Transfer.Prog.models_empty q85.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q85.stage) (Rep.reidx q72 q85)) (Rep.reidx q74 q85))) :); have q93 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q92 (@Transfer.tr_std q85.stage Type ℕ) :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q93 :); have q97 := (@Transfer.Prog.fits q85.stage
          ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Port (ρ.1.1.2 × ρ.1.2) (Fin ρ.2)) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2 → ℕ) (fun ρ i => (ρ.2.get i).val) q96 q95 (fun i => ⟨⟨⟨⟨PUnit.unit, q71 (q85.run i)⟩, q73 (q85.run i)⟩, q75
          (q85.run i)⟩, q86 i⟩) q91 q94 :); (Transfer.doneBase q85.stage _ q97 :) :); (Transfer.discharge _ _ q21 _ _ q84 q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70 Type ℕ) q99 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70 (Type 1) Type) q101 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70 (Type 1) Type) q103 :)
        have q111 := Transfer.doneClose _ _ q105
        have q125 := fun (q1 : ShelfModel.Stage) => have q123 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q121 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 u.d.S q5) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q5 q10 q6 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q2 i × q5 i) (@Transfer.Prog.models_empty q1) q12 :); have q119 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 g.J q7) =>
          have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q7 (@Transfer.Prog.models_empty q1) q8 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ (HFin g.J) _ (fun i => Fin (q7 i)) q13 q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q16 :); have q118 := (fun (q18 : Reidx q1) (q19 : (i : ShelfModel.Sample) → Port (q2
          (q18.run i) × q5 (q18.run i)) (Fin (q7 (q18.run i)))) (q20 : Rep q18.stage q22 q19) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q18.run i)) (@Transfer.Prog.models_empty q18.stage)
          (Rep.reidx q3 q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q18.run i)) q23 (Rep.reidx q6 q18) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q24 :);
          have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ ((z u).L) _ (fun i => q2 (q18.run i) × q5 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) q25 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ g.J _ (fun i => q7 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q8 q18) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q18.run i)) q63 (Rep.reidx q3 q18) :);
          have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q18.run i)) q64 (Rep.reidx q6 q18) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Port (ρ.1.2 × ρ.2)
          (Fin ρ.1.1.2)) q21 _ q22 _ q19 q65 q20 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ q66 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℤ) q52 _ (Transfer.Prog.read
          ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) ℤ) (fun ρ => Wear.E ρ.2) q53 q52 q68) _ (fun i => Wear.E (q19 i)) q26 q67 :);
          have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q3 q18) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _
          (fun i => q5 (q18.run i)) q106 (Rep.reidx q6 q18) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q7 (q18.run i)) q107 (Rep.reidx q8 q18) :); have q109 := (Transfer.Prog.models_push _
          (fun ρ => Port (ρ.1.1.2 × ρ.1.2) (Fin ρ.2)) q21 _ q22 _ q19 q108 q20 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q105) _ q109 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q95 _
          (Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Port (ρ.1.1.2 × ρ.1.2) (Fin ρ.2)) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2 → ℕ) (fun ρ i => (ρ.2.get i).val) q96 q95 q111) _ (fun i i_1 =>
          ((q19 i).get i_1).val) q69 q110 :); have q113 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.1.2), ρ.1.2 i j ≠ 0 → ρ.2 j ≤ ρ.2 i) _ _ q112 :); have q116 := (fun (q114 : ShelfModel.Sample) => q0 (q2 (q18.run q114)) (q5
          (q18.run q114)) (q7 (q18.run q114)) (q19 q114) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q113 q116) :) :); (Transfer.discharge _ _ q21 _ _ q17 q118 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 Type ℕ) q119 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q123 :)
        exact Transfer.doneClose _ _ q125); intro capture capture capture capture); exact Wear.lower _
  J := fixed Unit
  f := u.palRot g
  label := u.palLabel
  k := u.palK g
  tensor := u.palTensor g p
  order := u.palOrder g

end OAI.NumberTheory.ShaFiniteness.Init.Play
