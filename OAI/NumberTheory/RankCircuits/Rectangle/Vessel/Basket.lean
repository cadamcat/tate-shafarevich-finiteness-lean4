-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Hoist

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

/-- Tray inside double slot. -/
def basket (s p q a) :=
  tile (z.hull₂ s p) (z.winch (p := p) q ◃ z.bowtop s (z.stow a))

abbrev basketStage (s p q a) := (z.hull₂ s p).sub (z.basket s p q a)

set_option maxRecDepth 100000 in
theorem legal_basket : Legal z.basket := by unfold basket; (set_option backward.isDefEq.respectTransparency false in
                                                                     rename_i qi1 qi2
                                                                     let q6 := internalSpace Dyn
                                                                     let q26 := z.toParams
                                                                     let q27 := q26.toSettings
                                                                     let q28 := q27.L
                                                                     let q31 := fun (ρ : PUnit.{1}) => StationField
                                                                     let q34 := q27.n
                                                                     let q39 := fun (ρ : (_ : (_ : (_ : Sigma q31) × Nat.Primes) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2
                                                                     let q47 := q27.q
                                                                     let q60 := fun (ρ : (_ : (_ : Sigma q39) × Type) × Type) => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2
                                                                     let q84 : (Hy ℝ) := hnatCast q34
                                                                     let q98 := Scale.v (buoy q26)
                                                                     let q110 := (Chassis.H z.toChassis).zoneSpace
                                                                     let q113 := Space.hom q6 q110
                                                                     let q116 := Space.hom q6 q113
                                                                     exact fun (q1 : Probe) => have q118 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot) (q5 : NSA.Plot q4) => have q115 := (fun
                                                                       (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → HPrime) (q10 : NSA.Plot q9) => have q112 := (fun (q11 : Probe) (q12 : NSA.Obj.El
                                                                       (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → NSA.Obj.El (fixed ℕ)) (q14 : NSA.Plot q13) => have q109 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q11.obj))
                                                                       (q17 : NSA.Obj.El q15.obj → Mode) (q18 : NSA.Plot q17) => have q19 := (Plot.app (@legal_ieval_const q15.obj q11.obj q16 q15) (plot_id q15) :); have q20 := (Plot.app
                                                                       (@legal_ieval_const q11.obj q7.obj q12 q15) q19 :); have q21 := (Plot.app (@legal_tile qi1 _ qi2 q15) (Plot.app (Plot.asLegal q10 q15) q20) :); have q22 := (Plot.app
                                                                       (@legal_ieval_const q7.obj q2.obj q8 q15) q20 :); have q23 := (Plot.app (@legal_hull₂ qi1 _ qi2 q15) (Plot.app (Plot.asLegal q5 q15) q22) :); have q24 := (Plot.app q23
                                                                       (Plot.app (Plot.asLegal q10 q15) q20) :); have q30 := (fun (q25 : NSA.Obj.El q15.obj) => @Rod.send._proof_1 qi1 q26 (q9 (ieval q12 (ieval q16 q25))) q28 q28 (Wind.pen
                                                                       (winch z (q13 (ieval q16 q25)))) (bowtop z (q4 (ieval q8 (ieval q12 (ieval q16 q25)))) (stow q26 (q17 q25))) :); have q32 := (@legal_auto _ _ _ (instAllLegalEl (fixed
                                                                       (Option (Sigma q31)))) (Transfer.Prog.push PUnit.{1} q31 (fixed StationField) Transfer.Prog.empty q26.k) q15 :); have q33 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                       Nat.Primes) q32 (Plot.app (Plot.asLegal q10 q15) q20) :); have q35 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) q34 q15 :); have q36 := (@legal_auto _ _ _
                                                                       (instAllLegalEl (fixed ℝ)) q27.bar q15 :); have q37 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q33 q35) q36 :);
                                                                       have q38 := (@legal_auto _ _ _ (@instAllLegalEl _) (maps q26) q15 :); have q40 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q28 q15 :);
                                                                       have q41 := (Transfer.Prog.plot_push _ (fun ρ => Type) (Transfer.Prog.plot_push _ q39 q37 q38) q40 :); have q42 := (Transfer.Prog.plot_push _ (fun ρ => Type) q41 q40 :);
                                                                       have q45 := (fun (q43 : NSA.Obj.El q15.obj) => @Wind.pen._proof_1 qi1 q26 (q9 (ieval q12 (ieval q16 q43))) (winch z (q13 (ieval q16 q43))) :); have q49 := (fun
                                                                       (q46 : NSA.Obj.El q15.obj) => @jib._proof_1 qi1 q26 (q9 (ieval q12 (ieval q16 q46))) q47 (hnatCast (q13 (ieval q16 q46))) :); have q50 := (@legal_auto _ _ _
                                                                       (instAllLegalEl hPrimes) q47 q15 :); have q51 := (Transfer.Prog.plot_push _ (fun ρ => Nat.Primes) (Transfer.Prog.plot_push _ q39 q37 q38) q50 :); have q54 := (fun
                                                                       (q52 : NSA.Obj.El q15.obj) => @hnatCast._proof_1 ℤ instNatCastInt (q13 (ieval q16 q52)) :); have q55 := (@legal_auto _ _ _ (instAllLegalEl (fixed
                                                                       (Option Unit))) Transfer.Prog.empty q15 :); have q56 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) q55 (Plot.app (Plot.asLegal q14 q15) q19) :);
                                                                       have q57 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => hnatCast (q13 (ieval q16 i))) q51 (@Transfer.Prog.plot_read _ _ _ _ _ _ q54 q56) :);
                                                                       have q58 := (Transfer.Prog.plot_push _ (fun ρ => Type) (Transfer.Prog.plot_push _ q39 q37 q38) q40 :); have q59 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Wind
                                                                       (ρ.1.2 ρ.1.1.1.1.2)) _ _ (fun i => winch z (q13 (ieval q16 i))) q58 (@Transfer.Prog.plot_read _ _ _ _ _ _ q49 q57) :); have q61 := (@Transfer.Prog.plot_push _ _ q60 _ _
                                                                       (fun i => Wind.pen (winch z (q13 (ieval q16 i)))) q42 (@Transfer.Prog.plot_read _ _ _ _ _ _ q45 q59) :); have q64 := (fun (q62 : NSA.Obj.El q15.obj) =>
                                                                       @Rod.send._proof_1 qi1 q26 (q9 (ieval q12 (ieval q16 q62))) q28 q28 (Wind.pen (stroke q26 2)) (berth q26 (q4 (ieval q8 (ieval q12 (ieval q16 q62)))) (stow q26
                                                                       (q17 q62))) :); have q67 := (fun (q65 : NSA.Obj.El q15.obj) => @Wind.pen._proof_1 qi1 q26 (q9 (ieval q12 (ieval q16 q65))) (stroke q26 2) :); have q70 := (fun
                                                                       (q68 : NSA.Obj.El q15.obj) => @gust._proof_1 qi1 q26 (q9 (ieval q12 (ieval q16 q68))) (rhythm q26 2) :); have q73 := (fun (q71 : NSA.Obj.El q15.obj) =>
                                                                       @rhythm._proof_1 qi1 q26 (q9 (ieval q12 (ieval q16 q71))) 2 :); have q74 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) 2 q15 :);
                                                                       have q75 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) (Transfer.Prog.plot_push _ q39 q37 q38) q74 :); have q76 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Chip
                                                                       (ρ.2 ρ.1.1.1.2) → ℕ) _ _ (fun i => rhythm q26 2) (Transfer.Prog.plot_push _ q39 q37 q38) (@Transfer.Prog.plot_read _ _ _ _ _ _ q73 q75) :);
                                                                       have q77 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) _ _ (fun i => stroke q26 2) q58 (@Transfer.Prog.plot_read _ _ _ _ _ _ q70 q76) :);
                                                                       have q78 := (@Transfer.Prog.plot_push _ _ q60 _ _ (fun i => Wind.pen (stroke q26 2)) q42 (@Transfer.Prog.plot_read _ _ _ _ _ _ q67 q77) :); have q81 := (fun
                                                                       (q79 : NSA.Obj.El q15.obj) => @berth._proof_1 qi1 q26 (q9 (ieval q12 (ieval q16 q79))) (q4 (ieval q8 (ieval q12 (ieval q16 q79)))) (stow q26 (q17 q79)) :);
                                                                       have q82 := (@legal_abs ℝ Real.linearOrder Real.instAddGroup q15 :); have q86 := (fun (q83 : NSA.Obj.El q15.obj) => @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv
                                                                       (hintCast (Mode.shift (q17 q83))) q84 :); have q89 := (fun (q87 : NSA.Obj.El q15.obj) => @hintCast._proof_1 ℝ Real.instIntCast (Mode.shift (q17 q87)) :);
                                                                       have q91 := (fun (q90 : NSA.Obj.El q15.obj) => Mode.shift._proof_1 (q17 q90) :); have q92 := (Transfer.Prog.plot_push _ (fun ρ => Gauge) q55 q18 :);
                                                                       have q93 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => Mode.shift (q17 i)) q55 (@Transfer.Prog.plot_read _ _ _ _ _ _ q91 q92) :);
                                                                       have q94 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => hintCast (Mode.shift (q17 i))) q55 (@Transfer.Prog.plot_read _ _ _ _ _ _ q89 q93) :);
                                                                       have q95 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) q84 q15 :); have q96 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q86 (Transfer.Prog.plot_push _ (fun ρ =>
                                                                       ℝ) q94 q95) :); have q97 := (@Plot.app _ _ _ _ _ _ _ _ q82 (fun i => load q26 (Mode.shift (q17 i))) q96 :); have q99 := (@legal_auto _ _ _ (instAllLegalEl
                                                                       (fixed ℝ)) q98 q15 :); have q100 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q55 q97) q99 :);
                                                                       have q101 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) q100 :); have q102 := (@legal_auto _ _ _ (instAllLegalEl (fixed Gauge)) Mode.canon q15 :);
                                                                       have q103 := (@plot_ite _ _ _ _ _ (fun i => LinearOrder.toDecidableLE |load q26 (Mode.shift (q17 i))| q98) _ _ q101 q18 q102 :); have q104 := (Transfer.Prog.plot_push _
                                                                       (fun ρ => Stamp) q58 (Plot.app (Plot.asLegal q5 q15) q22) :); have q105 := (@Transfer.Prog.plot_push _ _ (fun ρ => Gauge) _ _ (fun i => stow q26 (q17 i)) q104 q103 :);
                                                                       have q106 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) _ _ (fun i => berth q26 (q4 (ieval q8 (ieval q12 (ieval q16 i))))
                                                                       (stow q26 (q17 i))) q78 (@Transfer.Prog.plot_read _ _ _ _ _ _ q81 q105) :); have q107 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Land
                                                                       (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) _ _ (fun i => bowtop z (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (stow q26 (q17 i))) q61
                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q64 q106) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q21 q24) (fun i => Wind.blow (winch z (q13 (ieval q16 i))) (bowtop z (q4
                                                                       (ieval q8 (ieval q12 (ieval q16 i)))) (stow q26 (q17 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q30 q107) :) :); (@plot_fun q11 (fun i => Mode) (fun i x => Stage.Sub
                                                                       (hull₂ z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)))) q6 q110 (fun i => instLawElInternalSpaceDyn (fixed Gauge)) (fun i x => Obj.Sub.instLawZoneSpace) (fun
                                                                       (i : NSA.Obj.El q11.obj) (a : Mode) => tile (p := q9 (ieval q12 i)) (hull₂ z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i))) (Wind.blow (winch z (q13 i)) (bowtop z (q4
                                                                       (ieval q8 (ieval q12 i))) (stow q26 a)))) q109 :) :); (@plot_fun q7 (fun i => NSA.Obj.El (fixed ℕ)) (fun i x => Mode → Stage.Sub (hull₂ z (q4 (ieval q8 i))
                                                                       (q9 i))) q6 q113 (fun i => instLawElInternalSpaceDyn (fixed ℕ)) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q7.obj) (q : NSA.Obj.El (fixed ℕ)) (a : Mode) => tile
                                                                       (p := q9 i) (hull₂ z (q4 (ieval q8 i)) (q9 i)) (Wind.blow (winch z q) (bowtop z (q4 (ieval q8 i)) (stow q26 a)))) q112 :) :); (@plot_fun q2 (fun i => HPrime) (fun i x =>
                                                                       NSA.Obj.El (fixed ℕ) → Mode → Stage.Sub (hull₂ z (q4 i) x)) q6 q116 (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => instLawForallHom) (fun
                                                                       (i : NSA.Obj.El q2.obj) (p : HPrime) (q : NSA.Obj.El (fixed ℕ)) (a : Mode) => tile (p := p) (hull₂ z (q4 i) p) (Wind.blow (winch z q) (bowtop z (q4 i)
                                                                       (stow q26 a)))) q115 :) :); (@plot_fun q1 (fun i => Slot) (fun i x => (p : HPrime) → NSA.Obj.El (fixed ℕ) → Mode → Stage.Sub (hull₂ z x p)) q6 (Space.hom q6 q116)
                                                                                                      (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q1.obj) (s : Slot) (p : HPrime)
                                                                                                      (q : NSA.Obj.El (fixed ℕ)) (a : Mode) => tile (p := p) (hull₂ z s p) (Wind.blow (winch z q) (bowtop z s (stow q26 a)))) q118 :))
theorem legal_basketStage : Legal z.basketStage := by unfold basketStage; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app
                                                        (Stage.legal_sub J_3) (Plot.app (Plot.app (legal_hull₂ z J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                        (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app
  (Plot.app (Plot.app (Plot.app (legal_basket z J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app
  (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) a_3)

variable {q : ℕˢ}
variable (hp : z.Has p) (hs : z.Live s)

include hp hs

lemma marks_basket_aux (l : z.baseboard s ≤ z.winch (p := p) q ◃ z.bowtop s (z.stow a)) :
    Marks (z.hull₂ s p) (z.basket s p q a) (z.winch (p := p) q ◃ z.bowtop s (z.stow a)) :=
  (z.model_hull₂ hp hs).marks l

lemma model_basket_aux
    (l : z.baseboard s ≤ z.winch (p := p) q ◃ z.bowtop s (z.stow a))
    (u : z.winch (p := p) q ◃ z.bowtop s (z.stow a) ≤ z.plain s) :
    Model (z.basketStage s p q a) (z.baseboard s)
      (z.winch (p := p) q ◃ z.bowtop s (z.stow a)) :=
  (z.model_hull₂ hp hs).sub (z.marks_basket_aux hp hs l) l u

variable (hq : z.Seat q)
include hq

lemma model_basket_any (a) :
    Model (z.basketStage s p q a) (z.baseboard s)
      (z.winch (p := p) q ◃ z.bowtop s (z.stow a)) :=
  let h := z.stirs hp hs hq (z.light_stow a)
  z.model_basket_aux hp hs h.base h.safe

lemma roll_basket (a) : (z.hull₂ s p).obj.rollIm z.B ≤ z.basket s p q a :=
  let h := z.stirs hp hs hq (z.light_stow a)
  ((z.model_hull₂ hp hs).wind (z.plays_bar p)).le
    (z.marks_basket_aux hp hs h.base) (sup_le h.base h.roll)

lemma marks_basket (ha : z.Valid a) :
    Marks (z.hull₂ s p) (z.basket s p q a) (z.winch (p := p) q ◃ z.bowtop s a) := by
  have := z.marks_basket_aux hp hs (z.stirs hp hs hq (z.light_stow a)).base
  rwa [z.stow_valid ha] at this

open Classical in
lemma basket_dim (ha : z.Valid a) :
    (z.basket s p q a).dim / z.unit = 3*z.B/2*z.G.res s.mu + z.wharf s p a -
      (if p = z.q then z.G.res (z.fare z.q q * s.nu) else 0) := by
  have := (z.model_basket_any hp hs hq a).size
  rw [z.stow_valid ha] at this
  exact Scale.R.eq_iff.mpr (this.trans (z.hoist_size hp hs hq ha))

lemma basket_unwind :
    z.basket s p q (z.unwind p q .canon) = (z.hull₂ s p).obj.rollIm (z.B/2) := by
  have d := z.marks_basket hp hs hq (z.valid_unwind' (p := p) hq z.valid_canon)
  rw [winch_bowtop,rewind_unwind] at d
  have r := (z.model_hull₂ hp hs).wind (z.plays_film p)
  rw [sup_of_le_right (z.stroke_anti (by norm_num) _)] at r
  exact d.eq r

omit hp hs hq

/-- Pour to single slot. -/
def drain (s p q a) : (z.basket s p q a).obj ⟶ₕ (z.hull s p a).obj :=
  render
    (z.Live s ∧ z.baseboard s ≤ z.winch (p := p) q ◃ z.bowtop s (z.stow a) ∧
      z.winch (p := p) q ◃ z.bowtop s (z.stow a) ≤ z.plain s)
    (z.basketStage s p q a) _ _ _ _ _ (z.winch q)⁻¹.pen
    (fun h hp => ⟨(z.model_basket_aux hp h.1 h.2.1 h.2.2).fits,z.model_hull_any hp h.1 a⟩)

theorem legal_drain : Legal z.drain := by unfold drain; (set_option backward.isDefEq.respectTransparency false in
                                                         rename_i qi1 qi2
                                                         let q6 := internalSpace Dyn
                                                         let q33 := z.toParams
                                                         let q35 := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.1.2 ≤ ρ.2
                                                         let q53 := fun (ρ : PUnit.{1}) => StationField
                                                         let q56 := q33.toSettings
                                                         let q57 := q56.n
                                                         let q62 := fun (ρ : (_ : (_ : (_ : Sigma q53) × Nat.Primes) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2
                                                         let q63 := q56.L
                                                         let q80 := fun (ρ : Sigma q62) => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ
                                                         let q82 := fun (ρ : (_ : Sigma q62) × Type) => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)
                                                         let q84 := fun (ρ : (_ : (_ : Sigma q62) × Type) × Type) => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2
                                                         let q93 := fun (ρ : Sigma q84) => Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2
                                                         let q95 := fun (ρ : (_ : Sigma q62) × Type) => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2
                                                         let q105 := q56.q
                                                         let q139 : (Hy ℝ) := hnatCast q57
                                                         let q153 := Scale.v (buoy q33)
                                                         let q215 := (Chassis.H z.toChassis).zoneSpace
                                                         have q236 : (∀ (q227 : Slot) (q228 : HPrime) (q229 : NSA.Obj.El (fixed ℕ)) (q230 : Mode), Live q33 q227 ∧ LE.le (α := soil q33 q228) (baseboard z q227) (Wind.blow (winch z q229)
                                                           (bowtop z q227 (stow q33 q230))) ∧ LE.le (α := Land q33 q228 q63) (Wind.blow (winch z q229) (bowtop z q227 (stow q33 q230))) (Params.plain q33 q227) → Settings.Has q56 q228 → Fits
                                                           (p := q228) (basketStage z q227 q228 q229 q230) (baseboard z q227) (Wind.blow (winch z q229) (bowtop z q227 (stow q33 q230))) ∧ Model (p := q228) (hull z q227 q228 q230)
                                                           (stern z q227 (stow q33 q230)) (bowtop z q227 (stow q33 q230))) := fun (q227 : Slot) (q228 : HPrime) (q229 : NSA.Obj.El (fixed ℕ)) (q230 : Mode) =>
                                                           let q232 : (Land q33 q228 q63) := Wind.blow (winch z q229) (bowtop z q227 (stow q33 q230)); fun (q231 : Live q33 q227 ∧ baseboard z q227 ≤ q232 ∧ q232 ≤ Params.plain q33 q227)
                                                           (q233 : Settings.Has q56 q228) => have q234 := (@model_basket_aux qi1 _ qi2 _ _ _ _ q233 (@And.left _ _ q231) (@And.left _ _ (@And.right _ _ q231)) (@And.right _ _
                                                           (@And.right _ _ q231)) :); have q235 := (@model_hull_any qi1 _ qi2 _ _ q233 (@And.left _ _ q231) q230 :); (And.intro (@Model.fits qi1 _ _ _ _ _ q234) q235 :)
                                                         let q239 := Space.hom q6 q215
                                                         let q242 := Space.hom q6 q239
                                                         exact fun (q1 : Probe) => have q244 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot) (q5 : NSA.Plot q4) => have q241 := (fun (q7 : Probe)
                                                           (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → HPrime) (q10 : NSA.Plot q9) => have q238 := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj))
                                                           (q13 : NSA.Obj.El q11.obj → NSA.Obj.El (fixed ℕ)) (q14 : NSA.Plot q13) => have q225 := (fun (q216 : Probe) (q217 : NSA.Obj.El (Arr q216.obj q11.obj))
                                                           (q218 : NSA.Obj.El q216.obj → Mode) (q219 : NSA.Obj.El q216.obj) => fun (q220 : Live q33 (q4 (ieval q8 (ieval q12 (ieval q217 q219)))) ∧ LE.le (α := soil q33 (q9 (ieval q12
                                                           (ieval q217 q219)))) (baseboard z (q4 (ieval q8 (ieval q12 (ieval q217 q219))))) (Wind.blow (winch z (q13 (ieval q217 q219))) (bowtop z (q4 (ieval q8 (ieval q12 (ieval q217 q219))))
                                                           (stow q33 (q218 q219)))) ∧ LE.le (α := Land q33 (q9 (ieval q12 (ieval q217 q219))) q63) (Wind.blow (winch z (q13 (ieval q217 q219))) (bowtop z (q4 (ieval q8 (ieval q12
                                                           (ieval q217 q219)))) (stow q33 (q218 q219)))) (Params.plain q33 (q4 (ieval q8 (ieval q12 (ieval q217 q219)))))) (q221 : Settings.Has q56 (q9 (ieval q12 (ieval q217 q219)))) =>
                                                           have q222 := (@model_basket_aux qi1 _ qi2 _ _ _ _ q221 (@And.left _ _ q220) (@And.left _ _ (@And.right _ _ q220)) (@And.right _ _ (@And.right _ _ q220)) :);
                                                           have q223 := (@model_hull_any qi1 _ qi2 _ _ q221 (@And.left _ _ q220) (q218 q219) :); (And.intro (@Model.fits qi1 _ _ _ _ _ q222) q223 :) :);
                                                           have q226 : (∀ (q15 : Probe), ∀ (q16 : NSA.Obj.El (Arr q15.obj q11.obj)), ∀ (q17 : NSA.Obj.El q15.obj → Mode), (NSA.Plot q17) → @NSA.Plot q15 (fun i => Hom (Stage.obj (basketStage z
                                                             (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q9 (ieval q12 (ieval q16 i))) (q13 (ieval q16 i)) (q17 i))) (Stage.obj (hull z (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q9 (ieval q12
                                                             (ieval q16 i))) (q17 i)))) q215 _ (fun (i : NSA.Obj.El q15.obj) => @render _ z _ (q9 (ieval q12 (ieval q16 i))) (@And (Live q33 (q4 (ieval q8 (ieval q12 (ieval q16 i))))) (@And
                                                             (@Transfer.Prog.readProp ((ρ : Sigma q95) × Atlas.Land (ρ.fst.fst.snd ρ.fst.fst.fst.fst.fst.snd) ρ.fst.snd) (fun (ρ : (ρ : Sigma q95) × Atlas.Land
                                                             (ρ.fst.fst.snd ρ.fst.fst.fst.fst.fst.snd) ρ.fst.snd) => @Atlas.landLe (@Sigma.snd (PUnit.{1}) q53 (@Sigma.fst (Sigma q53) (fun x => Nat.Primes) (@Sigma.fst
                                                             ((_ : Sigma q53) × Nat.Primes) (fun x => ℕ) (@Sigma.fst ((_ : (_ : Sigma q53) × Nat.Primes) × ℕ) (fun x => ℝ) (@Sigma.fst ((_ : (_ : (_ : Sigma q53) × Nat.Primes) × ℕ) × ℝ) q62
                                                             (@Sigma.fst (Sigma q62) (fun x => Type) ρ.fst.fst)))))) (@Sigma.snd (Sigma q53) (fun x => Nat.Primes) (@Sigma.fst ((_ : Sigma q53) × Nat.Primes) (fun x => ℕ) (@Sigma.fst
                                                             ((_ : (_ : Sigma q53) × Nat.Primes) × ℕ) (fun x => ℝ) (@Sigma.fst ((_ : (_ : (_ : Sigma q53) × Nat.Primes) × ℕ) × ℝ) q62 (@Sigma.fst (Sigma q62) (fun x => Type) ρ.fst.fst)))))
                                                             (@Sigma.snd ((_ : Sigma q53) × Nat.Primes) (fun x => ℕ) (@Sigma.fst ((_ : (_ : Sigma q53) × Nat.Primes) × ℕ) (fun x => ℝ) (@Sigma.fst
                                                             ((_ : (_ : (_ : Sigma q53) × Nat.Primes) × ℕ) × ℝ) q62 (@Sigma.fst (Sigma q62) (fun x => Type) ρ.fst.fst)))) (@Sigma.snd ((_ : (_ : Sigma q53) × Nat.Primes) × ℕ) (fun x => ℝ)
                                                             (@Sigma.fst ((_ : (_ : (_ : Sigma q53) × Nat.Primes) × ℕ) × ℝ) q62 (@Sigma.fst (Sigma q62) (fun x => Type) ρ.fst.fst))) (@Sigma.snd
                                                             ((_ : (_ : (_ : Sigma q53) × Nat.Primes) × ℕ) × ℝ) q62 (@Sigma.fst (Sigma q62) (fun x => Type) ρ.fst.fst) (@Sigma.snd (Sigma q53) (fun x => Nat.Primes) (@Sigma.fst
                                                             ((_ : Sigma q53) × Nat.Primes) (fun x => ℕ) (@Sigma.fst ((_ : (_ : Sigma q53) × Nat.Primes) × ℕ) (fun x => ℝ) (@Sigma.fst ((_ : (_ : (_ : Sigma q53) × Nat.Primes) × ℕ) × ℝ) q62
                                                             (@Sigma.fst (Sigma q62) (fun x => Type) ρ.fst.fst)))))) (@Sigma.snd (Sigma q62) (fun x => Type) ρ.fst.fst) ρ.fst.snd ρ.snd) (@Transfer.Prog.push (Sigma q95) (fun ρ => Atlas.Land
                                                             (ρ.fst.fst.snd ρ.fst.fst.fst.fst.fst.snd) ρ.fst.snd) (parcel q33 (q9 (ieval q12 (ieval q16 i))) q33.L) (Transfer.Prog.push ((_ : Sigma q62) × Type) q95 (parcel q33 (q9 (ieval q12
                                                             (ieval q16 i))) q63) (Transfer.Prog.push (Sigma q62) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : Sigma q53) × Nat.Primes) × ℕ) × ℝ) q62
                                                             (atlases q33) (Transfer.Prog.push ((_ : (_ : Sigma q53) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : Sigma q53) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ)
                                                             (Transfer.Prog.push (Sigma q53) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} q53 (fixed StationField) Transfer.Prog.empty q33.k) (q9 (ieval q12
                                                             (ieval q16 i)))) q57) q56.bar) (maps q33)) q63) ((fun i => baseboard z (q4 (ieval q8 (ieval q12 (ieval q16 i))))) i)) ((fun i => Wind.blow (winch z (q13 (ieval q16 i))) (bowtop z
                                                             (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (stow q33 (q17 i)))) i))) (@Transfer.Prog.readProp ((ρ : Sigma q95) × Atlas.Land (ρ.fst.fst.snd ρ.fst.fst.fst.fst.fst.snd) ρ.fst.snd)
                                                             (fun (ρ : (ρ : Sigma q95) × Atlas.Land (ρ.fst.fst.snd ρ.fst.fst.fst.fst.fst.snd) ρ.fst.snd) => @Atlas.landLe (@Sigma.snd (PUnit.{1}) q53 (@Sigma.fst (Sigma q53) (fun x =>
                                                             Nat.Primes) (@Sigma.fst ((_ : Sigma q53) × Nat.Primes) (fun x => ℕ) (@Sigma.fst ((_ : (_ : Sigma q53) × Nat.Primes) × ℕ) (fun x => ℝ) (@Sigma.fst
                                                             ((_ : (_ : (_ : Sigma q53) × Nat.Primes) × ℕ) × ℝ) q62 (@Sigma.fst (Sigma q62) (fun x => Type) ρ.fst.fst)))))) (@Sigma.snd (Sigma q53) (fun x => Nat.Primes) (@Sigma.fst
                                                             ((_ : Sigma q53) × Nat.Primes) (fun x => ℕ) (@Sigma.fst ((_ : (_ : Sigma q53) × Nat.Primes) × ℕ) (fun x => ℝ) (@Sigma.fst ((_ : (_ : (_ : Sigma q53) × Nat.Primes) × ℕ) × ℝ) q62
                                                             (@Sigma.fst (Sigma q62) (fun x => Type) ρ.fst.fst))))) (@Sigma.snd ((_ : Sigma q53) × Nat.Primes) (fun x => ℕ) (@Sigma.fst ((_ : (_ : Sigma q53) × Nat.Primes) × ℕ) (fun x => ℝ)
                                                             (@Sigma.fst ((_ : (_ : (_ : Sigma q53) × Nat.Primes) × ℕ) × ℝ) q62 (@Sigma.fst (Sigma q62) (fun x => Type) ρ.fst.fst)))) (@Sigma.snd ((_ : (_ : Sigma q53) × Nat.Primes) × ℕ)
                                                             (fun x => ℝ) (@Sigma.fst ((_ : (_ : (_ : Sigma q53) × Nat.Primes) × ℕ) × ℝ) q62 (@Sigma.fst (Sigma q62) (fun x => Type) ρ.fst.fst))) (@Sigma.snd
                                                             ((_ : (_ : (_ : Sigma q53) × Nat.Primes) × ℕ) × ℝ) q62 (@Sigma.fst (Sigma q62) (fun x => Type) ρ.fst.fst) (@Sigma.snd (Sigma q53) (fun x => Nat.Primes) (@Sigma.fst
                                                             ((_ : Sigma q53) × Nat.Primes) (fun x => ℕ) (@Sigma.fst ((_ : (_ : Sigma q53) × Nat.Primes) × ℕ) (fun x => ℝ) (@Sigma.fst ((_ : (_ : (_ : Sigma q53) × Nat.Primes) × ℕ) × ℝ) q62
                                                             (@Sigma.fst (Sigma q62) (fun x => Type) ρ.fst.fst)))))) (@Sigma.snd (Sigma q62) (fun x => Type) ρ.fst.fst) ρ.fst.snd ρ.snd) (@Transfer.Prog.push (Sigma q95) (fun ρ => Atlas.Land
                                                             (ρ.fst.fst.snd ρ.fst.fst.fst.fst.fst.snd) ρ.fst.snd) (parcel q33 (q9 (ieval q12 (ieval q16 i))) q33.L) (Transfer.Prog.push ((_ : Sigma q62) × Type) q95 (parcel q33 (q9 (ieval q12
                                                             (ieval q16 i))) q33.L) (Transfer.Prog.push (Sigma q62) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : Sigma q53) × Nat.Primes) × ℕ) × ℝ) q62
                                                             (atlases q33) (Transfer.Prog.push ((_ : (_ : Sigma q53) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : Sigma q53) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ)
                                                             (Transfer.Prog.push (Sigma q53) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} q53 (fixed StationField) Transfer.Prog.empty q33.k) (q9 (ieval q12
                                                             (ieval q16 i)))) q57) q56.bar) (maps q33)) q63) ((fun i => Wind.blow (winch z (q13 (ieval q16 i))) (bowtop z (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (stow q33 (q17 i)))) i))
                                                             (Params.plain q33 (q4 (ieval q8 (ieval q12 (ieval q16 i))))))))) (basketStage z (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q9 (ieval q12 (ieval q16 i))) (q13 (ieval q16 i))
                                                             (q17 i)) (hull z (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q9 (ieval q12 (ieval q16 i))) (q17 i)) ((fun i => baseboard z (q4 (ieval q8 (ieval q12 (ieval q16 i))))) i) ((fun i =>
                                                             Wind.blow (winch z (q13 (ieval q16 i))) (bowtop z (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (stow q33 (q17 i)))) i) (stern z (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (stow q33
                                                             (q17 i))) ((fun i => bowtop z (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (stow q33 (q17 i))) i) (Wind.pen (winch z (q13 (ieval q16 i)))⁻¹) ((fun i =>
                                                             q225 q15 q16 q17 i) i))) := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q11.obj)) (q17 : NSA.Obj.El q15.obj → Mode) (q18 : NSA.Plot q17) => have q19 := (Plot.app
                                                           (@legal_ieval_const q15.obj q11.obj q16 q15) (plot_id q15) :); have q20 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q15) q19 :); have q21 := (Plot.app
                                                           (@legal_render qi1 _ qi2 q15) (Plot.app (Plot.asLegal q10 q15) q20) :); have q22 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q15 :);
                                                           have q25 := (fun (q23 : NSA.Obj.El q15.obj) => HB.b._proof_1 (Slot.I (q4 (ieval q8 (ieval q12 (ieval q16 q23))))) :); have q28 := (fun (q26 : NSA.Obj.El q15.obj) => Slot.I._proof_1
                                                           (q4 (ieval q8 (ieval q12 (ieval q16 q26)))) :); have q29 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q15) q20 :); have q30 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q22
                                                           (Plot.app (Plot.asLegal q5 q15) q29) :); have q31 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _ (fun i => Slot.I (q4 (ieval q8 (ieval q12 (ieval q16 i))))) q22
                                                           (@Transfer.Prog.plot_read _ _ _ _ _ _ q28 q30) :); have q32 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.b (q4 (ieval q8 (ieval q12 (ieval q16 i))))) q22
                                                           (@Transfer.Prog.plot_read _ _ _ _ _ _ q25 q31) :); have q34 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) (slotCap q33) q15 :); have q36 := (Transfer.Prog.plot_readProp _ q35
                                                           (Transfer.Prog.plot_push _ (fun ρ => ℝ) q32 q34) :); have q39 := (fun (q37 : NSA.Obj.El q15.obj) => @instInvHy._proof_1 ℝ Real.instInv (Slot.a (q4 (ieval q8 (ieval q12
                                                           (ieval q16 q37))))) :); have q42 := (fun (q40 : NSA.Obj.El q15.obj) => HB.a._proof_1 (Slot.I (q4 (ieval q8 (ieval q12 (ieval q16 q40))))) :);
                                                           have q43 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.a (q4 (ieval q8 (ieval q12 (ieval q16 i))))) q22 (@Transfer.Prog.plot_read _ _ _ _ _ _ q42 q31) :);
                                                           have q44 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q22 (@Transfer.Prog.plot_read _ _ _ _ _ _ q39 q43) :); have q45 := (Transfer.Prog.plot_readProp _ q35 (Transfer.Prog.plot_push _
                                                           (fun ρ => ℝ) q44 q34) :); have q48 := (fun (q46 : NSA.Obj.El q15.obj) => Slot.t._proof_1 (q4 (ieval q8 (ieval q12 (ieval q16 q46)))) :); have q49 := (@Transfer.Prog.plot_push _ _
                                                           (fun ρ => ℝ) _ _ (fun i => Slot.t (q4 (ieval q8 (ieval q12 (ieval q16 i))))) q22 (@Transfer.Prog.plot_read _ _ _ _ _ _ q48 q30) :); have q50 := (Transfer.Prog.plot_readProp _ q35
                                                           (Transfer.Prog.plot_push _ (fun ρ => ℝ) q49 q34) :); have q51 := (Plot.app (Plot.app (legal_and q15) q36) (Plot.app (Plot.app (legal_and q15) q45) q50) :);
                                                           have q52 := (@Plot.app _ _ _ _ _ _ _ _ (legal_and q15) (fun i => Live q33 (q4 (ieval q8 (ieval q12 (ieval q16 i))))) q51 :); have q54 := (@legal_auto _ _ _ (instAllLegalEl (fixed
                                                           (Option (Sigma q53)))) (Transfer.Prog.push PUnit.{1} q53 (fixed StationField) Transfer.Prog.empty q33.k) q15 :); have q55 := (Transfer.Prog.plot_push _ (fun ρ => Nat.Primes) q54
                                                           (Plot.app (Plot.asLegal q10 q15) q20) :); have q58 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) q57 q15 :); have q59 := (@legal_auto _ _ _ (instAllLegalEl
                                                           (fixed ℝ)) q56.bar q15 :); have q60 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q55 q58) q59 :); have q61 := (@legal_auto _ _ _
                                                           (@instAllLegalEl _) (maps q33) q15 :); have q64 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q63 q15 :); have q65 := (Transfer.Prog.plot_push _ (fun ρ => Type)
                                                           (Transfer.Prog.plot_push _ q62 q60 q61) q64 :); have q68 := (fun (q66 : NSA.Obj.El q15.obj) => @Rod.send._proof_1 qi1 q33 (q9 (ieval q12 (ieval q16 q66))) q63 q63 (Wind.pen
                                                           (stroke q33 8)) (Params.plain q33 (q4 (ieval q8 (ieval q12 (ieval q16 q66))))) :); have q71 := (fun (q69 : NSA.Obj.El q15.obj) => @Wind.pen._proof_1 qi1 q33 (q9 (ieval q12
                                                           (ieval q16 q69))) (stroke q33 8) :); have q74 := (fun (q72 : NSA.Obj.El q15.obj) => @gust._proof_1 qi1 q33 (q9 (ieval q12 (ieval q16 q72))) (rhythm q33 8) :); have q77 := (fun
                                                           (q75 : NSA.Obj.El q15.obj) => @rhythm._proof_1 qi1 q33 (q9 (ieval q12 (ieval q16 q75))) 8 :); have q78 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) 8 q15 :);
                                                           have q79 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) (Transfer.Prog.plot_push _ q62 q60 q61) q78 :); have q81 := (@Transfer.Prog.plot_push _ _ q80 _ _ (fun i => rhythm q33 8)
                                                           (Transfer.Prog.plot_push _ q62 q60 q61) (@Transfer.Prog.plot_read _ _ _ _ _ _ q77 q79) :); have q83 := (@Transfer.Prog.plot_push _ _ q82 _ _ (fun i => stroke q33 8)
                                                           (@Transfer.Prog.plot_push q15 _ _ _ _ _ (Transfer.Prog.plot_push _ q62 q60 q61) q64) (@Transfer.Prog.plot_read _ _ _ _ _ _ q74 q81) :);
                                                           have q85 := (@Transfer.Prog.plot_push _ _ q84 _ _ (fun i => Wind.pen (stroke q33 8)) (@Transfer.Prog.plot_push q15 _ _ _ _ _ q65 q64)
                                                           (@Transfer.Prog.plot_read _ _ _ _ _ _ q71 q83) :); have q88 := (fun (q86 : NSA.Obj.El q15.obj) => @berth._proof_1 qi1 q33 (q9 (ieval q12 (ieval q16 q86))) (q4 (ieval q8 (ieval q12
                                                           (ieval q16 q86)))) Mode.canon :); have q89 := (@legal_auto _ _ _ (instAllLegalEl (fixed Gauge)) Mode.canon q15 :); have q90 := (Transfer.Prog.plot_push _ (fun ρ => Type)
                                                           (Transfer.Prog.plot_push _ q62 q60 q61) q64 :); have q91 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q90 (Plot.app (Plot.asLegal q5 q15) q29) :);
                                                           have q92 := (Transfer.Prog.plot_push _ (fun ρ => Gauge) q91 q89 :); have q94 := (@Transfer.Prog.plot_push _ _ q93 _ _ (fun i => Params.plain q33 (q4 (ieval q8 (ieval q12
                                                           (ieval q16 i))))) q85 (@Transfer.Prog.plot_read _ _ _ _ _ _ q88 q92) :); let q96 := (fun (i : NSA.Obj.El q15.obj) => @baseboard qi1 z (q9 (@ieval q11.obj q7.obj q12
                                                           (@ieval q15.obj q11.obj q16 i))) (q4 (@ieval q7.obj q2.obj q8 (@ieval q11.obj q7.obj q12 (@ieval q15.obj q11.obj q16 i)))) :);
                                                           have q97 := (@Transfer.Prog.plot_push _ _ q95 _ _ q96 q65 (@Transfer.Prog.plot_read _ _ _ _ _ _ q68 q94) :); have q100 := (fun (q98 : NSA.Obj.El q15.obj) =>
                                                           @Rod.send._proof_1 qi1 q33 (q9 (ieval q12 (ieval q16 q98))) q63 q63 (Wind.pen (winch z (q13 (ieval q16 q98)))) (bowtop z (q4 (ieval q8 (ieval q12 (ieval q16 q98)))) (stow q33
                                                           (q17 q98))) :); have q103 := (fun (q101 : NSA.Obj.El q15.obj) => @Wind.pen._proof_1 qi1 q33 (q9 (ieval q12 (ieval q16 q101))) (winch z (q13 (ieval q16 q101))) :); have q107 := (fun
                                                           (q104 : NSA.Obj.El q15.obj) => @jib._proof_1 qi1 q33 (q9 (ieval q12 (ieval q16 q104))) q105 (hnatCast (q13 (ieval q16 q104))) :); have q108 := (@legal_auto _ _ _
                                                           (instAllLegalEl hPrimes) q105 q15 :); have q109 := (Transfer.Prog.plot_push _ (fun ρ => Nat.Primes) (Transfer.Prog.plot_push _ q62 q60 q61) q108 :); have q112 := (fun
                                                           (q110 : NSA.Obj.El q15.obj) => @hnatCast._proof_1 ℤ instNatCastInt (q13 (ieval q16 q110)) :); have q113 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) q22 (Plot.app
                                                           (Plot.asLegal q14 q15) q19) :); have q114 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => hnatCast (q13 (ieval q16 i))) q109
                                                           (@Transfer.Prog.plot_read _ _ _ _ _ _ q112 q113) :); have q115 := (@Transfer.Prog.plot_push _ _ q82 _ _ (fun i => winch z (q13 (ieval q16 i))) q90
                                                           (@Transfer.Prog.plot_read _ _ _ _ _ _ q107 q114) :); have q116 := (@Transfer.Prog.plot_push _ _ q84 _ _ (fun i => Wind.pen (winch z (q13 (ieval q16 i))))
                                                           (@Transfer.Prog.plot_push q15 _ _ _ _ _ q65 q64) (@Transfer.Prog.plot_read _ _ _ _ _ _ q103 q115) :); have q119 := (fun (q117 : NSA.Obj.El q15.obj) => @Rod.send._proof_1 qi1 q33 (q9
                                                           (ieval q12 (ieval q16 q117))) q63 q63 (Wind.pen (stroke q33 2)) (berth q33 (q4 (ieval q8 (ieval q12 (ieval q16 q117)))) (stow q33 (q17 q117))) :); have q122 := (fun
                                                           (q120 : NSA.Obj.El q15.obj) => @Wind.pen._proof_1 qi1 q33 (q9 (ieval q12 (ieval q16 q120))) (stroke q33 2) :); have q125 := (fun (q123 : NSA.Obj.El q15.obj) =>
                                                           @gust._proof_1 qi1 q33 (q9 (ieval q12 (ieval q16 q123))) (rhythm q33 2) :); have q128 := (fun (q126 : NSA.Obj.El q15.obj) => @rhythm._proof_1 qi1 q33 (q9 (ieval q12
                                                           (ieval q16 q126))) 2 :); have q129 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) 2 q15 :); have q130 := (Transfer.Prog.plot_push _ (fun ρ => ℕ)
                                                           (Transfer.Prog.plot_push _ q62 q60 q61) q129 :); have q131 := (@Transfer.Prog.plot_push _ _ q80 _ _ (fun i => rhythm q33 2) (Transfer.Prog.plot_push _ q62 q60 q61)
                                                           (@Transfer.Prog.plot_read _ _ _ _ _ _ q128 q130) :); have q132 := (@Transfer.Prog.plot_push _ _ q82 _ _ (fun i => stroke q33 2) q90
                                                           (@Transfer.Prog.plot_read _ _ _ _ _ _ q125 q131) :); have q133 := (@Transfer.Prog.plot_push _ _ q84 _ _ (fun i => Wind.pen (stroke q33 2))
                                                           (@Transfer.Prog.plot_push q15 _ _ _ _ _ q65 q64) (@Transfer.Prog.plot_read _ _ _ _ _ _ q122 q132) :); have q136 := (fun (q134 : NSA.Obj.El q15.obj) => @berth._proof_1 qi1 q33 (q9
                                                           (ieval q12 (ieval q16 q134))) (q4 (ieval q8 (ieval q12 (ieval q16 q134)))) (stow q33 (q17 q134)) :); have q137 := (@legal_abs ℝ Real.linearOrder Real.instAddGroup q15 :);
                                                           have q141 := (fun (q138 : NSA.Obj.El q15.obj) => @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hintCast (Mode.shift (q17 q138))) q139 :); have q144 := (fun
                                                           (q142 : NSA.Obj.El q15.obj) => @hintCast._proof_1 ℝ Real.instIntCast (Mode.shift (q17 q142)) :); have q146 := (fun (q145 : NSA.Obj.El q15.obj) => Mode.shift._proof_1 (q17 q145) :);
                                                           have q147 := (Transfer.Prog.plot_push _ (fun ρ => Gauge) q22 q18 :); have q148 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => Mode.shift (q17 i)) q22
                                                           (@Transfer.Prog.plot_read _ _ _ _ _ _ q146 q147) :); have q149 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => hintCast (Mode.shift (q17 i))) q22
                                                           (@Transfer.Prog.plot_read _ _ _ _ _ _ q144 q148) :); have q150 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) q139 q15 :); have q151 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q141
                                                           (Transfer.Prog.plot_push _ (fun ρ => ℝ) q149 q150) :); have q152 := (@Plot.app _ _ _ _ _ _ _ _ q137 (fun i => load q33 (Mode.shift (q17 i))) q151 :); have q154 := (@legal_auto _ _ _
                                                           (instAllLegalEl (fixed ℝ)) q153 q15 :); have q155 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q22 q152) q154 :);
                                                           have q156 := (@plot_ite _ _ _ _ _ (fun i => LinearOrder.toDecidableLE |load q33 (Mode.shift (q17 i))| q153) _ _ (Transfer.Prog.plot_readProp _ q35 q155) q18 q89 :);
                                                           have q157 := (@Transfer.Prog.plot_push _ _ (fun ρ => Gauge) _ _ (fun i => stow q33 (q17 i)) q91 q156 :); let q158 := (fun (i : NSA.Obj.El q15.obj) => @berth qi1 q33 (q9
                                                           (@ieval q11.obj q7.obj q12 (@ieval q15.obj q11.obj q16 i))) (q4 (@ieval q7.obj q2.obj q8 (@ieval q11.obj q7.obj q12 (@ieval q15.obj q11.obj q16 i)))) (stow q33 (q17 i)) :);
                                                           have q159 := (@Transfer.Prog.plot_push _ _ q93 _ _ q158 q133 (@Transfer.Prog.plot_read _ _ _ _ _ _ q136 q157) :); let q160 := (fun (i : NSA.Obj.El q15.obj) => @bowtop qi1 z (q9
                                                           (@ieval q11.obj q7.obj q12 (@ieval q15.obj q11.obj q16 i))) (q4 (@ieval q7.obj q2.obj q8 (@ieval q11.obj q7.obj q12 (@ieval q15.obj q11.obj q16 i)))) (stow q33 (q17 i)) :);
                                                           have q161 := (@Transfer.Prog.plot_push _ _ q93 _ _ q160 q116 (@Transfer.Prog.plot_read _ _ _ _ _ _ q119 q159) :); let q162 := (fun (i : NSA.Obj.El q15.obj) => @Wind.blow qi1 q33 (q9
                                                           (@ieval q11.obj q7.obj q12 (@ieval q15.obj q11.obj q16 i))) (@winch qi1 z (q9 (@ieval q11.obj q7.obj q12 (@ieval q15.obj q11.obj q16 i))) (q13 (@ieval q15.obj q11.obj q16 i)))
                                                           (@bowtop qi1 z (q9 (@ieval q11.obj q7.obj q12 (@ieval q15.obj q11.obj q16 i))) (q4 (@ieval q7.obj q2.obj q8 (@ieval q11.obj q7.obj q12 (@ieval q15.obj q11.obj q16 i)))) (stow q33
                                                           (q17 i))) :); have q163 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) _ _ q162 q97 (@Transfer.Prog.plot_read _ _ _ _ _ _ q100 q161) :);
                                                           have q164 := (Transfer.Prog.plot_readProp _ (fun ρ => Atlas.landLe ρ.1.2 ρ.2) q163 :); have q165 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Land
                                                           (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) _ _ (fun i => Params.plain q33 (q4 (ieval q8 (ieval q12 (ieval q16 i))))) (@Transfer.Prog.plot_push q15 _ q95 _ _ q162 q65
                                                           (@Transfer.Prog.plot_read _ _ _ _ _ _ q100 q161)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q88 q92) :); have q166 := (Transfer.Prog.plot_readProp _ (fun ρ =>
                                                           Atlas.landLe ρ.1.2 ρ.2) q165 :); have q167 := (Plot.app q52 (Plot.app (Plot.app (legal_and q15) q164) q166) :); have q168 := (Plot.app (@legal_basketStage qi1 _ qi2 q15) (Plot.app
                                                           (Plot.asLegal q5 q15) q29) :); have q169 := (Plot.app q168 (Plot.app (Plot.asLegal q10 q15) q20) :); have q170 := (Plot.app q169 (Plot.app (Plot.asLegal q14 q15) q19) :);
                                                           have q171 := (Plot.app (@legal_hull qi1 _ qi2 q15) (Plot.app (Plot.asLegal q5 q15) q29) :); have q172 := (Plot.app q171 (Plot.app (Plot.asLegal q10 q15) q20) :);
                                                           have q173 := (Plot.app (Plot.app (Plot.app q21 q167) (Plot.app q170 q18)) (Plot.app q172 q18) :); have q174 := (@Plot.app _ _ _ _ _ _ _ _ q173 q96
                                                           (@Transfer.Prog.plot_read _ _ _ _ _ _ q68 q94) :); have q175 := (@Plot.app _ _ _ _ _ _ _ _ q174 q162 (@Transfer.Prog.plot_read _ _ _ _ _ _ q100 q161) :); have q178 := (fun
                                                           (q176 : NSA.Obj.El q15.obj) => @Rod.send._proof_1 qi1 q33 (q9 (ieval q12 (ieval q16 q176))) q63 q63 (Wind.pen (stroke q33 6)) (berth q33 (q4 (ieval q8 (ieval q12 (ieval q16 q176))))
                                                           (stow q33 (q17 q176))) :); have q181 := (fun (q179 : NSA.Obj.El q15.obj) => @Wind.pen._proof_1 qi1 q33 (q9 (ieval q12 (ieval q16 q179))) (stroke q33 6) :); have q184 := (fun
                                                           (q182 : NSA.Obj.El q15.obj) => @gust._proof_1 qi1 q33 (q9 (ieval q12 (ieval q16 q182))) (rhythm q33 6) :); have q187 := (fun (q185 : NSA.Obj.El q15.obj) => @rhythm._proof_1 qi1 q33
                                                           (q9 (ieval q12 (ieval q16 q185))) 6 :); have q188 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) 6 q15 :); have q189 := (Transfer.Prog.plot_push _ (fun ρ => ℕ)
                                                           (Transfer.Prog.plot_push _ q62 q60 q61) q188 :); have q190 := (@Transfer.Prog.plot_push _ _ q80 _ _ (fun i => rhythm q33 6) (Transfer.Prog.plot_push _ q62 q60 q61)
                                                           (@Transfer.Prog.plot_read _ _ _ _ _ _ q187 q189) :); have q191 := (@Transfer.Prog.plot_push _ _ q82 _ _ (fun i => stroke q33 6) q90
                                                           (@Transfer.Prog.plot_read _ _ _ _ _ _ q184 q190) :); have q192 := (@Transfer.Prog.plot_push _ _ q84 _ _ (fun i => Wind.pen (stroke q33 6))
                                                           (@Transfer.Prog.plot_push q15 _ _ _ _ _ q65 q64) (@Transfer.Prog.plot_read _ _ _ _ _ _ q181 q191) :); have q193 := (@Transfer.Prog.plot_push _ _ q93 _ _ q158 q192
                                                           (@Transfer.Prog.plot_read _ _ _ _ _ _ q136 q157) :); have q194 := (@Plot.app _ _ _ _ _ _ _ _ q175 (fun i => stern z (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (stow q33 (q17 i)))
                                                           (@Transfer.Prog.plot_read _ _ _ _ _ _ q178 q193) :); have q195 := (@Plot.app _ _ _ _ _ _ _ _ q194 q160 (@Transfer.Prog.plot_read _ _ _ _ _ _ q119 q159) :); have q198 := (fun
                                                           (q196 : NSA.Obj.El q15.obj) => @Wind.pen._proof_1 qi1 q33 (q9 (ieval q12 (ieval q16 q196))) ((winch z (q13 (ieval q16 q196)))⁻¹) :); have q201 := (fun (q199 : NSA.Obj.El q15.obj) =>
                                                           @Wind.instInv._proof_1 qi1 q33 (q9 (ieval q12 (ieval q16 q199))) (winch z (q13 (ieval q16 q199))) :); have q202 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q201
                                                           (@Transfer.Prog.plot_push q15 _ _ _ _ _ (Transfer.Prog.plot_push _ q62 q60 q61) (@Transfer.Prog.plot_read _ _ _ _ _ _ q107 q114)) :);
                                                           have q203 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q198 (Transfer.Prog.plot_push _ q82 q90 q202) :); have q204 := (@Plot.app _ _ _ _ _ _ _ _ q195 (fun i => Wind.pen (winch z (q13
                                                           (ieval q16 i)))⁻¹) q203 :); have q213 : (∀ (q205 : NSA.Obj.El q15.obj), Live q33 (q4 (ieval q8 (ieval q12 (ieval q16 q205)))) ∧ LE.le (α := soil q33 (q9 (ieval q12
                                                                                         (ieval q16 q205)))) (baseboard z (q4 (ieval q8 (ieval q12 (ieval q16 q205))))) (Wind.blow (winch z (q13 (ieval q16 q205))) (bowtop z (q4 (ieval q8
                                                                                         (ieval q12 (ieval q16 q205)))) (stow q33 (q17 q205)))) ∧ LE.le (α := Land q33 (q9 (ieval q12 (ieval q16 q205))) q63) (Wind.blow (winch z (q13
                                                                                         (ieval q16 q205))) (bowtop z (q4 (ieval q8 (ieval q12 (ieval q16 q205)))) (stow q33 (q17 q205)))) (Params.plain q33 (q4 (ieval q8 (ieval q12
                                                                                         (ieval q16 q205))))) → Settings.Has q56 (q9 (ieval q12 (ieval q16 q205))) → Fits (p := q9 (ieval q12 (ieval q16 q205))) (basketStage z (q4 (ieval q8
                                                                                         (ieval q12 (ieval q16 q205)))) (q9 (ieval q12 (ieval q16 q205))) (q13 (ieval q16 q205)) (q17 q205)) (baseboard z (q4 (ieval q8 (ieval q12
                                                                                         (ieval q16 q205))))) (Wind.blow (winch z (q13 (ieval q16 q205))) (bowtop z (q4 (ieval q8 (ieval q12 (ieval q16 q205)))) (stow q33 (q17 q205)))) ∧ Model
                                                                                         (p := q9 (ieval q12 (ieval q16 q205))) (hull z (q4 (ieval q8 (ieval q12 (ieval q16 q205)))) (q9 (ieval q12 (ieval q16 q205))) (q17 q205)) (stern z (q4
                                                                                         (ieval q8 (ieval q12 (ieval q16 q205)))) (stow q33 (q17 q205))) (bowtop z (q4 (ieval q8 (ieval q12 (ieval q16 q205)))) (stow q33 (q17 q205)))) := (fun
                                                           (q205 : NSA.Obj.El q15.obj) => let q207 := (q4 (ieval q8 (ieval q12 (ieval q16 q205))) :);
                                                           let q208 : (Land q33 (q9 (ieval q12 (ieval q16 q205))) q63) := Wind.blow (winch z (q13 (ieval q16 q205))) (bowtop z q207 (stow q33 (q17 q205))); (fun
                                                           (q206 : Live q33 q207 ∧ baseboard z q207 ≤ q208 ∧ q208 ≤ Params.plain q33 q207) (q209 : Settings.Has q56 (q9 (ieval q12 (ieval q16 q205)))) =>
                                                           have q210 := (@model_basket_aux qi1 _ qi2 _ _ _ _ q209 (@And.left _ _ q206) (@And.left _ _ (@And.right _ _ q206)) (@And.right _ _ (@And.right _ _ q206)) :);
                                                           have q211 := (@model_hull_any qi1 _ qi2 _ _ q209 (@And.left _ _ q206) (q17 q205) :); (And.intro (@Model.fits qi1 _ _ _ _ _ q210) q211 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ q204 q213
                                                           (@plot_proof q15 _ q213) :) :); (@plot_fun q11 (fun i => Mode) (fun i x => Hom (Stage.obj (basketStage z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i) x)) (Stage.obj
                                                           (hull z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) x))) q6 q215 (fun i => instLawElInternalSpaceDyn (fixed Gauge)) (fun i x => Hom.instLawZoneSpace) (fun i a => render
                                                           (Live q33 (q4 (ieval q8 (ieval q12 i))) ∧ baseboard z (q4 (ieval q8 (ieval q12 i))) ≤ Wind.blow (winch z (q13 i)) (bowtop z (q4 (ieval q8 (ieval q12 i))) (stow q33 a)) ∧ Wind.blow
                                                           (winch z (q13 i)) (bowtop z (q4 (ieval q8 (ieval q12 i))) (stow q33 a)) ≤ Params.plain q33 (q4 (ieval q8 (ieval q12 i)))) (basketStage z (q4 (ieval q8 (ieval q12 i))) (q9
                                                           (ieval q12 i)) (q13 i) a) (hull z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) a) (baseboard z (q4 (ieval q8 (ieval q12 i)))) (Wind.blow (winch z (q13 i)) (bowtop z (q4
                                                           (ieval q8 (ieval q12 i))) (stow q33 a))) (stern z (q4 (ieval q8 (ieval q12 i))) (stow q33 a)) (bowtop z (q4 (ieval q8 (ieval q12 i))) (stow q33 a)) (Wind.pen (winch z (q13 i))⁻¹)
                                                           (q236 (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i) a)) q226 :) :); (@plot_fun q7 (fun i => NSA.Obj.El (fixed ℕ)) (fun i x => (a : Mode) → Hom (Stage.obj (basketStage z
                                                           (q4 (ieval q8 i)) (q9 i) x a)) (Stage.obj (hull z (q4 (ieval q8 i)) (q9 i) a))) q6 q239 (fun i => instLawElInternalSpaceDyn (fixed ℕ)) (fun i x => instLawForallHom) (fun i q a =>
                                                           render (Live q33 (q4 (ieval q8 i)) ∧ baseboard z (q4 (ieval q8 i)) ≤ Wind.blow (winch z q) (bowtop z (q4 (ieval q8 i)) (stow q33 a)) ∧ Wind.blow (winch z q) (bowtop z (q4
                                                           (ieval q8 i)) (stow q33 a)) ≤ Params.plain q33 (q4 (ieval q8 i))) (basketStage z (q4 (ieval q8 i)) (q9 i) q a) (hull z (q4 (ieval q8 i)) (q9 i) a) (baseboard z (q4 (ieval q8 i)))
                                                           (Wind.blow (winch z q) (bowtop z (q4 (ieval q8 i)) (stow q33 a))) (stern z (q4 (ieval q8 i)) (stow q33 a)) (bowtop z (q4 (ieval q8 i)) (stow q33 a)) (Wind.pen (winch z q)⁻¹) (q236
                                                           (q4 (ieval q8 i)) (q9 i) q a)) q238 :) :); (@plot_fun q2 (fun i => HPrime) (fun i x => (q : NSA.Obj.El (fixed ℕ)) → (a : Mode) → Hom (Stage.obj (basketStage z (q4 i) x q a))
                                                           (Stage.obj (hull z (q4 i) x a))) q6 q242 (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => instLawForallHom) (fun i p q a => render (Live q33 (q4 i) ∧ baseboard z
                                                           (q4 i) ≤ Wind.blow (winch z q) (bowtop z (q4 i) (stow q33 a)) ∧ Wind.blow (winch z q) (bowtop z (q4 i) (stow q33 a)) ≤ Params.plain q33 (q4 i)) (basketStage z (q4 i) p q a) (hull z
                                                           (q4 i) p a) (baseboard z (q4 i)) (Wind.blow (winch z q) (bowtop z (q4 i) (stow q33 a))) (stern z (q4 i) (stow q33 a)) (bowtop z (q4 i) (stow q33 a)) (Wind.pen (winch z q)⁻¹) (q236
                                                           (q4 i) p q a)) q241 :) :); (@plot_fun q1 (fun i => Slot) (fun i x => (p : HPrime) → (q : NSA.Obj.El (fixed ℕ)) → (a : Mode) → Hom (Stage.obj (basketStage z x p q a)) (Stage.obj
                                                                                         (hull z x p a))) q6 (Space.hom q6 q242) (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun i s p q a => render
                                                                                         (Live q33 s ∧ baseboard z s ≤ Wind.blow (winch z q) (bowtop z s (stow q33 a)) ∧ Wind.blow (winch z q) (bowtop z s (stow q33 a)) ≤ Params.plain q33 s)
                                                                                         (basketStage z s p q a) (hull z s p a) (baseboard z s) (Wind.blow (winch z q) (bowtop z s (stow q33 a))) (stern z s (stow q33 a)) (bowtop z s
                                                                                         (stow q33 a)) (Wind.pen (winch z q)⁻¹) (q236 s p q a)) q244 :))

include hp hs hq

lemma plot_drain_any (a) :
    Plot (z.basketStage s p q a) (z.hull s p a) (z.drain s p q a)
      (z.baseboard s) (z.winch q ◃ z.bowtop s (z.stow a))
      (z.stern s (z.stow a)) (z.bowtop s (z.stow a)) (z.winch (p := p) q)⁻¹.pen := by
  have h := z.stirs hp hs hq (z.light_stow a)
  exact plot_render ⟨hs,h.base,h.safe⟩ hp
    ((Rod.send_iff _).mp ((Wind.le_right ..).mp h.deep))
    ((Rod.send_iff _).mp (Wind.inv ..).le)

lemma plot_drain (ha : z.Valid a) :
    Plot (z.basketStage s p q a) (z.hull s p a) (z.drain s p q a)
      (z.baseboard s) (z.winch q ◃ z.bowtop s a)
      (z.stern s a) (z.bowtop s a) (z.winch (p := p) q)⁻¹.pen := by
  have := z.plot_drain_any hp hs hq a
  rwa [z.stow_valid ha] at this

lemma drain_surj (a) : (z.drain s p q a).Surjective := by
  refine (z.plot_drain_any hp hs hq a).surj (z.model_basket_any hp hs hq a)
    (z.model_hull_any hp hs a) ?_
  rw [Wind.send,Wind.inv]; exact le_sup_right

lemma drain_ker (a) : (z.drain s p q a).ker = (z.basket s p q a).obj.rollIm z.B := by
  have k := (z.plot_drain_any hp hs hq a).ker
  rw [Wind.pull,inv_inv] at k
  have r := (z.model_basket_any hp hs hq a).wind (z.plays_bar p)
  rw [Wind.swap,bowtop,stroke_four_two,sup_of_le_right (z.stirs hp hs hq (z.light_stow a)).deep] at r
  exact k.eq r

end Boat
end OAI.NumberTheory.RankCircuits.Square
