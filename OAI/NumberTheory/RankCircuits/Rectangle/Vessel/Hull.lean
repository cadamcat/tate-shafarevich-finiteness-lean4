-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Spool
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Moored

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {a b : Mode}

abbrev bowtop (s : Slot) (a : Mode) : z.soil p := z.stroke 2 ◃ z.berth s a
abbrev stern (s : Slot) (a : Mode) : z.soil p := z.stroke 6 ◃ z.berth s a
abbrev baseboard (s : Slot) : z.soil p := z.stroke 8 ◃ z.plain s

lemma ghost_for (s a) (w : z.Wind p) : z.ghost s ≤ w ◃ z.berth s a := by
  rw [← z.ghost_wind s w]; exact w.mono (z.ghost_le ..)

lemma ghost_stern (s a) : z.ghost s ≤ z.stern (p := p) s a := z.ghost_for ..

lemma stroke_four_two (K : z.soil p) : z.stroke 4 ◃ z.stroke 2 ◃ K = z.stroke 6 ◃ K := by
  rw [← Wind.mul, ← stroke_add]; norm_num

open Classical

/-- Double slot: canonical lattice window (strokes 0–8). -/
def hull₂ (s : Slot) (p : HPrime) : z.Stage :=
  z.theater (z.baseboard (p := p) s) (z.plain s)

lemma legal_hull₂ : Legal z.hull₂ := by unfold hull₂; (set_option backward.isDefEq.respectTransparency false in
                                                                rename_i qi1 qi2
                                                                let q11 := z.toParams
                                                                let q12 := q11.toSettings
                                                                let q13 := q12.L
                                                                let q16 := fun (ρ : PUnit.{1}) => StationField
                                                                let q23 := fun (ρ : (_ : (_ : (_ : Sigma q16) × Nat.Primes) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2
                                                                let q51 := (Chassis.H z.toChassis).zoneSpace
                                                                let q52 := Space.prod q51 q51
                                                                exact fun (q1 : Probe) => have q55 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot) (q5 : Plot q4) =>
                                                                  have q53 : (∀ (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : NSA.Obj.El q6.obj → HPrime), Plot (α := fun (i : NSA.Obj.El q6.obj) => HPrime)
                                                                    (S := internalSpace Dyn) q8 → Plot (α := fun (i : NSA.Obj.El q6.obj) => Stage z) (S := q52) fun (i : NSA.Obj.El q6.obj) => theater z (p := q8 i) (baseboard z (q4
                                                                    (ieval q7 i))) ((fun (i : NSA.Obj.El q6.obj) => (Params.plain q11 (q4 (ieval q7 i)) : soil q11 (q8 i))) i)) := (fun (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj))
                                                                  (q8 : NSA.Obj.El q6.obj → HPrime) (q9 : Plot q8) => have q15 := (fun (q10 : NSA.Obj.El q6.obj) => @Rod.send._proof_1 qi1 q11 (q8 q10) q13 q13 (Wind.pen (stroke q11 8))
                                                                  (Params.plain q11 (q4 (ieval q7 q10))) :); have q17 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q16)))) (Transfer.Prog.push PUnit.{1} q16
                                                                  (fixed StationField) Transfer.Prog.empty q11.k) q6 :); have q18 := (Transfer.Prog.plot_push _ (fun ρ => Nat.Primes) q17 q9 :); have q19 := (@legal_auto _ _ _ (instAllLegalEl
                                                                  (fixed ℕ)) q12.n q6 :); have q20 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) q12.bar q6 :); have q21 := (Transfer.Prog.plot_push _ (fun ρ => ℝ)
                                                                  (Transfer.Prog.plot_push _ (fun ρ => ℕ) q18 q19) q20 :); have q22 := (@legal_auto _ _ _ (@instAllLegalEl _) (maps q11) q6 :); have q24 := (@legal_auto _ _ _ (instAllLegalEl
                                                                  (GermKit.U.standard Type)) q13 q6 :); have q25 := (Transfer.Prog.plot_push _ (fun ρ => Type) (Transfer.Prog.plot_push _ q23 q21 q22) q24 :);
                                                                  have q26 := (Transfer.Prog.plot_push _ (fun ρ => Type) q25 q24 :); have q29 := (fun (q27 : NSA.Obj.El q6.obj) => @Wind.pen._proof_1 qi1 q11 (q8 q27) (stroke q11 8) :);
                                                                  have q31 := (fun (q30 : NSA.Obj.El q6.obj) => @gust._proof_1 qi1 q11 (q8 q30) (rhythm q11 8) :); have q33 := (fun (q32 : NSA.Obj.El q6.obj) => @rhythm._proof_1 qi1 q11
                                                                  (q8 q32) 8 :); have q34 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) 8 q6 :); have q35 := (Transfer.Prog.plot_push _ (fun ρ => ℕ)
                                                                  (Transfer.Prog.plot_push _ q23 q21 q22) q34 :); have q36 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) _ _ (fun i => rhythm q11 8)
                                                                  (Transfer.Prog.plot_push _ q23 q21 q22) (@Transfer.Prog.plot_read _ _ _ _ _ _ q33 q35) :); have q37 := (Transfer.Prog.plot_push _ (fun ρ => Type)
                                                                  (Transfer.Prog.plot_push _ q23 q21 q22) q24 :); have q38 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) _ _ (fun i => stroke q11 8) q37
                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q31 q36) :); have q39 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ (fun i => Wind.pen
                                                                  (stroke q11 8)) q26 (@Transfer.Prog.plot_read _ _ _ _ _ _ q29 q38) :); have q42 := (fun (q40 : NSA.Obj.El q6.obj) => @berth._proof_1 qi1 q11 (q8 q40) (q4
                                                                  (ieval q7 q40)) Mode.canon :); have q43 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q6) (plot_id q6) :); have q44 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q37
                                                                  (Plot.app (Plot.asLegal q5 q6) q43) :); have q45 := (@legal_auto _ _ _ (instAllLegalEl (fixed Gauge)) Mode.canon q6 :); have q46 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                  Gauge) q44 q45 :); let q47 : ((i : NSA.Obj.El q6.obj) → soil q11 (q8 i)) := fun i => Params.plain q11 (q4 (ieval q7 i)); have q48 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                                  Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) _ _ q47 q39 (@Transfer.Prog.plot_read _ _ _ _ _ _ q42 q46) :); have q49 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                                  (@legal_theater qi1 _ qi2 q6) q9) (fun i => baseboard z (q4 (ieval q7 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q15 q48) :); (@Plot.app _ _ _ _ _ _ _ _ q49 q47
                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q42 q46) :) :); (@plot_fun q2 (fun i => HPrime) (fun i x => Stage z) (internalSpace Dyn) q52 (fun i =>
                                                                  instLawElInternalSpaceDyn hPrimes) (fun i x => Stage.instLawProdZoneSpaceH) (fun (i : NSA.Obj.El q2.obj) (p : HPrime) => theater z (p := p) (baseboard z (q4 i))
                                                                  (Params.plain q11 (q4 i))) q53 :) :); (@plot_fun q1 (fun i => Slot) (fun i x => HPrime → Stage z) (internalSpace Dyn) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) q52)
                                                                                                           (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q1.obj) (s : Slot)
                                                                                                           (p : HPrime) => theater z (p := p) (baseboard z s) (Params.plain q11 s)) q55 :))

lemma model_hull₂ (hp : z.Has p) (hs : z.Live s) :
    Model (z.hull₂ s p) (z.baseboard (p := p) s) (z.plain s) :=
  z.theater_model hp (z.sea_plain hp hs) (z.gust_le ..) (z.plain_roof (z.ghost_for ..))

/-- Single slot: mode lattice window (strokes 2–6), with fallback
for modes via `stow`, and section replacement outside live range. -/
def hull (s : Slot) (p : HPrime) (a : Mode) : z.Stage :=
  if z.Live s then
    z.theater (z.stern (p := p) s (z.stow a)) (z.bowtop s (z.stow a))
  else z.stageY p s.mu

set_option maxRecDepth 100000 in
lemma legal_hull : Legal z.hull := by unfold hull; (set_option backward.isDefEq.respectTransparency false in
                                                             rename_i qi1 qi2
                                                             let q6 := internalSpace Dyn
                                                             let q26 := z.toParams
                                                             let q28 := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.1.2 ≤ ρ.2
                                                             let q46 := q26.toSettings
                                                             let q47 := q46.L
                                                             let q50 := fun (ρ : PUnit.{1}) => StationField
                                                             let q53 := q46.n
                                                             let q58 := fun (ρ : (_ : (_ : (_ : Sigma q50) × Nat.Primes) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2
                                                             let q75 := fun (ρ : (_ : (_ : Sigma q58) × Type) × Type) => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2
                                                             let q82 : (Hy ℝ) := hnatCast q53
                                                             let q133 := (Chassis.H z.toChassis).zoneSpace
                                                             let q134 := Space.prod q133 q133
                                                             let q138 := Space.hom q6 q134
                                                             exact fun (q1 : Probe) => have q140 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot) (q5 : Plot q4) => have q137 := (fun (q7 : Probe)
                                                               (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → HPrime) (q10 : Plot q9) =>
                                                               have q135 : (∀ (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → Mode), Plot (α := fun (i : NSA.Obj.El q11.obj) => Mode) (S := q6) q13 → Plot
                                                                 (α := fun (i : NSA.Obj.El q11.obj) => Stage z) (S := q134) fun (i : NSA.Obj.El q11.obj) => if Live q26 (q4 (ieval q8 (ieval q12 i))) then theater z (p := q9 (ieval q12 i))
                                                                 (stern z (q4 (ieval q8 (ieval q12 i))) (stow q26 (q13 i))) (bowtop z (q4 (ieval q8 (ieval q12 i))) (stow q26 (q13 i))) else stageY z (q9 (ieval q12 i)) (Slot.mu (q4 (ieval q8
                                                                 (ieval q12 i))))) := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → Mode) (q14 : Plot q13) => have q15 := (@legal_auto _ _ _
                                                               (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q11 :); have q18 := (fun (q16 : NSA.Obj.El q11.obj) => HB.b._proof_1 (Slot.I (q4 (ieval q8 (ieval q12 q16)))) :);
                                                               have q20 := (fun (q19 : NSA.Obj.El q11.obj) => Slot.I._proof_1 (q4 (ieval q8 (ieval q12 q19))) :); have q21 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q11)
                                                               (plot_id q11) :); have q22 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q11) q21 :); have q23 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q15 (Plot.app
                                                               (Plot.asLegal q5 q11) q22) :); have q24 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _ (fun i => Slot.I (q4 (ieval q8 (ieval q12 i)))) q15
                                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q20 q23) :); have q25 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.b (q4 (ieval q8 (ieval q12 i)))) q15
                                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q18 q24) :); have q27 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) (slotCap q26) q11 :); have q29 := (Transfer.Prog.plot_readProp _ q28
                                                               (Transfer.Prog.plot_push _ (fun ρ => ℝ) q25 q27) :); have q32 := (fun (q30 : NSA.Obj.El q11.obj) => @instInvHy._proof_1 ℝ Real.instInv (Slot.a (q4 (ieval q8
                                                               (ieval q12 q30)))) :); have q35 := (fun (q33 : NSA.Obj.El q11.obj) => HB.a._proof_1 (Slot.I (q4 (ieval q8 (ieval q12 q33)))) :); have q36 := (@Transfer.Prog.plot_push _ _
                                                               (fun ρ => ℝ) _ _ (fun i => Slot.a (q4 (ieval q8 (ieval q12 i)))) q15 (@Transfer.Prog.plot_read _ _ _ _ _ _ q35 q24) :); have q37 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q15
                                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q32 q36) :); have q38 := (Transfer.Prog.plot_readProp _ q28 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q37 q27) :); have q40 := (fun
                                                               (q39 : NSA.Obj.El q11.obj) => Slot.t._proof_1 (q4 (ieval q8 (ieval q12 q39))) :); have q41 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.t (q4 (ieval q8
                                                               (ieval q12 i)))) q15 (@Transfer.Prog.plot_read _ _ _ _ _ _ q40 q23) :); have q42 := (Transfer.Prog.plot_readProp _ q28 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q41 q27) :);
                                                               have q43 := (Plot.app (Plot.app (legal_and q11) q29) (Plot.app (Plot.app (legal_and q11) q38) q42) :); have q44 := (Plot.app (@legal_theater qi1 _ qi2 q11) (Plot.app
                                                               (Plot.asLegal q10 q11) q21) :); have q49 := (fun (q45 : NSA.Obj.El q11.obj) => @Rod.send._proof_1 qi1 q26 (q9 (ieval q12 q45)) q47 q47 (Wind.pen (stroke q26 6)) (berth q26 (q4
                                                               (ieval q8 (ieval q12 q45))) (stow q26 (q13 q45))) :); have q51 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q50)))) (Transfer.Prog.push PUnit.{1} q50
                                                               (fixed StationField) Transfer.Prog.empty q26.k) q11 :); have q52 := (Transfer.Prog.plot_push _ (fun ρ => Nat.Primes) q51 (Plot.app (Plot.asLegal q10 q11) q21) :);
                                                               have q54 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) q53 q11 :); have q55 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) q46.bar q11 :);
                                                               have q56 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q52 q54) q55 :); have q57 := (@legal_auto _ _ _ (@instAllLegalEl _)
                                                               (maps q26) q11 :); have q59 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q47 q11 :); have q60 := (Transfer.Prog.plot_push _ (fun ρ => Type)
                                                               (Transfer.Prog.plot_push _ q58 q56 q57) q59 :); have q61 := (Transfer.Prog.plot_push _ (fun ρ => Type) q60 q59 :); have q64 := (fun (q62 : NSA.Obj.El q11.obj) =>
                                                               @Wind.pen._proof_1 qi1 q26 (q9 (ieval q12 q62)) (stroke q26 6) :); have q67 := (fun (q65 : NSA.Obj.El q11.obj) => @gust._proof_1 qi1 q26 (q9 (ieval q12 q65)) (rhythm q26 6) :);
                                                               have q69 := (fun (q68 : NSA.Obj.El q11.obj) => @rhythm._proof_1 qi1 q26 (q9 (ieval q12 q68)) 6 :); have q70 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) 6 q11 :);
                                                               have q71 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) (Transfer.Prog.plot_push _ q58 q56 q57) q70 :); have q72 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Chip
                                                               (ρ.2 ρ.1.1.1.2) → ℕ) _ _ (fun i => rhythm q26 6) (Transfer.Prog.plot_push _ q58 q56 q57) (@Transfer.Prog.plot_read _ _ _ _ _ _ q69 q71) :);
                                                               have q73 := (Transfer.Prog.plot_push _ (fun ρ => Type) (Transfer.Prog.plot_push _ q58 q56 q57) q59 :); have q74 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Wind
                                                               (ρ.1.2 ρ.1.1.1.1.2)) _ _ (fun i => stroke q26 6) q73 (@Transfer.Prog.plot_read _ _ _ _ _ _ q67 q72) :); have q76 := (@Transfer.Prog.plot_push _ _ q75 _ _ (fun i => Wind.pen
                                                               (stroke q26 6)) q61 (@Transfer.Prog.plot_read _ _ _ _ _ _ q64 q74) :); have q79 := (fun (q77 : NSA.Obj.El q11.obj) => @berth._proof_1 qi1 q26 (q9 (ieval q12 q77)) (q4 (ieval q8
                                                               (ieval q12 q77))) (stow q26 (q13 q77)) :); have q80 := (@legal_abs ℝ Real.linearOrder Real.instAddGroup q11 :); have q84 := (fun (q81 : NSA.Obj.El q11.obj) =>
                                                               @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hintCast (Mode.shift (q13 q81))) q82 :); have q87 := (fun (q85 : NSA.Obj.El q11.obj) => @hintCast._proof_1 ℝ Real.instIntCast
                                                               (Mode.shift (q13 q85)) :); have q89 := (fun (q88 : NSA.Obj.El q11.obj) => Mode.shift._proof_1 (q13 q88) :); have q90 := (Transfer.Prog.plot_push _ (fun ρ => Gauge) q15 q14 :);
                                                               have q91 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => Mode.shift (q13 i)) q15 (@Transfer.Prog.plot_read _ _ _ _ _ _ q89 q90) :);
                                                               have q92 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => hintCast (Mode.shift (q13 i))) q15 (@Transfer.Prog.plot_read _ _ _ _ _ _ q87 q91) :);
                                                               have q93 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) q82 q11 :); have q94 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q84 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q92 q93) :);
                                                               have q95 := (@Plot.app _ _ _ _ _ _ _ _ q80 (fun i => load q26 (Mode.shift (q13 i))) q94 :); have q96 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) (Scale.v
                                                               (buoy q26)) q11 :); have q97 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q15 q95) q96 :); have q98 := (@legal_auto _ _ _ (instAllLegalEl
                                                               (fixed Gauge)) Mode.canon q11 :); have q99 := (plot_ite (Transfer.Prog.plot_readProp _ q28 q97) q14 q98 :); have q100 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q73
                                                               (Plot.app (Plot.asLegal q5 q11) q22) :); have q101 := (@Transfer.Prog.plot_push _ _ (fun ρ => Gauge) _ _ (fun i => stow q26 (q13 i)) q100 q99 :);
                                                               let q102 : ((i : NSA.Obj.El q11.obj) → soil q26 (q9 (ieval q12 i))) := fun i => berth q26 (q4 (ieval q8 (ieval q12 i))) (stow q26 (q13 i));
                                                               have q103 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) _ _ q102 q76 (@Transfer.Prog.plot_read _ _ _ _ _ _ q79 q101) :);
                                                               have q104 := (@Plot.app _ _ _ _ _ _ _ _ q44 (fun i => stern z (q4 (ieval q8 (ieval q12 i))) (stow q26 (q13 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q49 q103) :);
                                                               have q107 := (fun (q105 : NSA.Obj.El q11.obj) => @Rod.send._proof_1 qi1 q26 (q9 (ieval q12 q105)) q47 q47 (Wind.pen (stroke q26 2)) (berth q26 (q4 (ieval q8 (ieval q12 q105)))
                                                               (stow q26 (q13 q105))) :); have q110 := (fun (q108 : NSA.Obj.El q11.obj) => @Wind.pen._proof_1 qi1 q26 (q9 (ieval q12 q108)) (stroke q26 2) :); have q113 := (fun
                                                               (q111 : NSA.Obj.El q11.obj) => @gust._proof_1 qi1 q26 (q9 (ieval q12 q111)) (rhythm q26 2) :); have q115 := (fun (q114 : NSA.Obj.El q11.obj) => @rhythm._proof_1 qi1 q26 (q9
                                                               (ieval q12 q114)) 2 :); have q116 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) 2 q11 :); have q117 := (Transfer.Prog.plot_push _ (fun ρ => ℕ)
                                                               (Transfer.Prog.plot_push _ q58 q56 q57) q116 :); have q118 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) _ _ (fun i => rhythm q26 2)
                                                               (Transfer.Prog.plot_push _ q58 q56 q57) (@Transfer.Prog.plot_read _ _ _ _ _ _ q115 q117) :); have q119 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Wind
                                                               (ρ.1.2 ρ.1.1.1.1.2)) _ _ (fun i => stroke q26 2) q73 (@Transfer.Prog.plot_read _ _ _ _ _ _ q113 q118) :); have q120 := (@Transfer.Prog.plot_push _ _ q75 _ _ (fun i => Wind.pen
                                                               (stroke q26 2)) q61 (@Transfer.Prog.plot_read _ _ _ _ _ _ q110 q119) :); have q121 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Land
                                                               (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) _ _ q102 q120 (@Transfer.Prog.plot_read _ _ _ _ _ _ q79 q101) :); have q122 := (@Plot.app _ _ _ _ _ _ _ _ q104 (fun i => bowtop z (q4
                                                               (ieval q8 (ieval q12 i))) (stow q26 (q13 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q107 q121) :); have q123 := (Plot.app (@legal_stageY qi1 _ qi2 q11) (Plot.app
                                                               (Plot.asLegal q10 q11) q21) :); have q126 := (fun (q124 : NSA.Obj.El q11.obj) => @instMulHy._proof_1 ℝ Real.instMul (Slot.t (q4 (ieval q8 (ieval q12 q124)))) (Slot.ell (q4
                                                               (ieval q8 (ieval q12 q124)))) :); have q129 := (fun (q127 : NSA.Obj.El q11.obj) => HB.ell._proof_1 (Slot.I (q4 (ieval q8 (ieval q12 q127)))) :);
                                                               have q130 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.ell (q4 (ieval q8 (ieval q12 i)))) q41 (@Transfer.Prog.plot_read _ _ _ _ _ _ q129 q24) :);
                                                               have q131 := (@Plot.app _ _ _ _ _ _ _ _ q123 (fun i => Slot.mu (q4 (ieval q8 (ieval q12 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q126 q130) :); (@plot_ite _ _ _ _ (fun i =>
                                                               Live q26 (q4 (ieval q8 (ieval q12 i)))) (fun i => propDecidable (Live q26 (q4 (ieval q8 (ieval q12 i))))) _ _ q43 q122 q131 :) :); (@plot_fun q7 (fun i => Mode) (fun i x =>
                                                               Stage z) q6 q134 (fun i => instLawElInternalSpaceDyn (fixed Gauge)) (fun i x => Stage.instLawProdZoneSpaceH) (fun (i : NSA.Obj.El q7.obj) (a : Mode) => if Live q26 (q4
                                                               (ieval q8 i)) then theater z (p := q9 i) (stern z (q4 (ieval q8 i)) (stow q26 a)) (bowtop z (q4 (ieval q8 i)) (stow q26 a)) else stageY z (q9 i) (Slot.mu (q4
                                                               (ieval q8 i)))) q135 :) :); (@plot_fun q2 (fun i => HPrime) (fun i x => Mode → Stage z) q6 q138 (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => instLawForallHom) (fun
                                                               (i : NSA.Obj.El q2.obj) (p : HPrime) (a : Mode) => if Live q26 (q4 i) then theater z (p := p) (stern z (q4 i) (stow q26 a)) (bowtop z (q4 i) (stow q26 a)) else stageY z p
                                                               (Slot.mu (q4 i))) q137 :) :); (@plot_fun q1 (fun i => Slot) (fun i x => HPrime → Mode → Stage z) q6 (Space.hom q6 q138) (fun i => instLawElInternalSpaceDyn (fixed Stamp))
                                                                                                (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q1.obj) (s : Slot) (p : HPrime) (a : Mode) => if Live q26 s then theater z (p := p)
                                                                                                (stern z s (stow q26 a)) (bowtop z s (stow q26 a)) else stageY z p (Slot.mu s)) q140 :))

lemma hull_off (h : ¬ z.Live s) (p a) : z.hull s p a = z.stageY p s.mu := if_neg h

lemma model_hull_any (hp : z.Has p) (hs : z.Live s) (a) :
    Model (z.hull s p a) (z.stern (p := p) s (z.stow a)) (z.bowtop s (z.stow a)) := by
  rw [hull,if_pos hs]
  exact z.theater_model hp
    (z.sea_berth hp hs (z.light_stow a) (by norm_num))
    (z.stroke_anti (by norm_num) _)
    ((z.stroke_le hp hs (z.light_stow a) (by (set_option backward.isDefEq.respectTransparency false in
                                              rename_i qi1 _
                                              let q2 := z.toParams
                                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                              have q7 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v (buoy q2)) (hintCast (Mode.shift Mode.canon) / hnatCast q2.n) (Tropic.Step.one q5)) => Tropic.Step.cmp_z _ _ _ _ q3 (@Tropic.Step.prod_left q5 _ _ _
                                                (@Tropic.Op.divRow q5 _ _) cast_shift_canon)
                                              have q8 := fun (q1 : ¬Light q2 Mode.canon) => q1 (byContradiction q7)
                                              exact byContradiction q8)) (by norm_num)).trans
      (z.plain_roof (z.ghost_stern ..)))

lemma model_hull (hp : z.Has p) (hs : z.Live s) (ha : z.Valid a) :
    Model (z.hull s p a) (z.stern (p := p) s a) (z.bowtop s a) := by
  have := z.model_hull_any hp hs a; rwa [z.stow_valid ha] at this

end Boat
end OAI.NumberTheory.RankCircuits.Square
