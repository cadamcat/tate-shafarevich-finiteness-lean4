-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Rebase.Tablet

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

open Classical

def allot (z : Plates true) (q : ℕˢ) (m : Mode) : ℕˢ :=
  if z.Board m ∧ z.Sit q then q else 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem legal_allot (z : Plates true) : Legal (allot z) := by unfold allot; (set_option backward.isDefEq.respectTransparency false in
                                                                                      let q6 := internalSpace Dyn
                                                                                      let q14 := z.toParams
                                                                                      let q15 : (Hy ℝ) := hnatCast q14.n
                                                                                      exact fun (q1 : Probe) => have q55 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (fixed ℕ))
                                                                                        (q5 : Plot q4) => have q53 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → Mode) (q10 : Plot q9) =>
                                                                                        have q11 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q7 :);
                                                                                        have q12 := (@legal_abs ℝ Real.linearOrder Real.instAddGroup q7 :); have q17 := (fun (q13 : NSA.Obj.El q7.obj) =>
                                                                                        @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hintCast (Mode.shift (q9 q13))) q15 :); have q20 := (fun (q18 : NSA.Obj.El q7.obj) =>
                                                                                        @hintCast._proof_1 ℝ Real.instIntCast (Mode.shift (q9 q18)) :); have q22 := (fun (q21 : NSA.Obj.El q7.obj) => Mode.shift._proof_1 (q9 q21) :);
                                                                                        have q23 := (Transfer.Prog.plot_push _ (fun ρ => Gauge) q11 q10 :); have q24 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => Mode.shift
                                                                                        (q9 i)) q11 (@Transfer.Prog.plot_read _ _ _ _ _ _ q22 q23) :); have q25 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => hintCast (Mode.shift
                                                                                        (q9 i))) q11 (@Transfer.Prog.plot_read _ _ _ _ _ _ q20 q24) :); have q26 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) q15 q7 :);
                                                                                        have q27 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q17 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q25 q26) :); have q28 := (@Plot.app _ _ _ _ _ _ _ _ q12
                                                                                        (fun i => Params.load q14 (Mode.shift (q9 i))) q27 :); have q29 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) (Params.ledge q14) q7 :);
                                                                                        have q30 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q11 q28) q29 :); have q31 := (Transfer.Prog.plot_readProp _
                                                                                        (fun ρ => ρ.1.2 ≤ ρ.2) q30 :); have q32 := (@Plot.app _ _ _ _ _ _ _ _ (legal_and q7) (fun i => Params.Board q14 (q9 i)) q31 :); have q35 := (fun
                                                                                        (q33 : NSA.Obj.El q7.obj) => @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hintCast (hnatCast (q4 (ieval q8 q33)))) q15 :); have q38 := (fun
                                                                                        (q36 : NSA.Obj.El q7.obj) => @hintCast._proof_1 ℝ Real.instIntCast (hnatCast (q4 (ieval q8 q36))) :); have q41 := (fun (q39 : NSA.Obj.El q7.obj) =>
                                                                                        @hnatCast._proof_1 ℤ instNatCastInt (q4 (ieval q8 q39)) :); have q42 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q7) (plot_id q7) :);
                                                                                        have q43 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) q11 (Plot.app (Plot.asLegal q5 q7) q42) :); have q44 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                                                        ℤ) _ _ (fun i => hnatCast (q4 (ieval q8 i))) q11 (@Transfer.Prog.plot_read _ _ _ _ _ _ q41 q43) :); have q45 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                                                        ℝ) _ _ (fun i => hintCast (hnatCast (q4 (ieval q8 i)))) q11 (@Transfer.Prog.plot_read _ _ _ _ _ _ q38 q44) :);
                                                                                        have q46 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q35 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q45 q26) :); have q47 := (@Plot.app _ _ _ _ _ _ _ _ q12
                                                                                        (fun i => Params.load q14 (hnatCast (q4 (ieval q8 i)))) q46 :); have q48 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ =>
                                                                                        ℝ) q11 q47) q29 :); have q49 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) q48 :); have q50 := (@Plot.app _ _ _ _ _ _ _ _ q32 (fun i =>
                                                                                        Params.Sit q14 (q4 (ieval q8 i))) q49 :); have q51 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 0 q7 :); (plot_ite q50 (Plot.app
                                                                                        (Plot.asLegal q5 q7) q42) q51 :) :); (@plot_fun q2 (fun i => Mode) (fun i x => NSA.Obj.El (fixed ℕ)) q6 q6 (fun i => instLawElInternalSpaceDyn
                                                                                        (fixed Gauge)) (fun i x => instLawElInternalSpaceDyn (fixed ℕ)) (fun i m => if Params.Board q14 m ∧ Params.Sit q14 (q4 i) then q4 i else 0) q53 :) :);
                                                                                        (@plot_fun q1 (fun i => NSA.Obj.El (fixed ℕ)) (fun i x => Mode → NSA.Obj.El (fixed ℕ)) q6 (Space.hom q6 q6) (fun i => instLawElInternalSpaceDyn
                                                                                           (fixed ℕ)) (fun i x => instLawForallHom) (fun i q m => if Params.Board q14 m ∧ Params.Sit q14 q then q else 0) q55 :))

theorem allot_seat (q m) : z.Seat (allot z q m) := by
  unfold allot
  split
  · exact z.seat ‹_ ∧ _›.2
  · exact z.zero_seat

theorem allot_eq {q m} (hq : b.sheets.Seat q) (hm : b.sheets.Valid m) :
    allot z q m = q :=
  if_pos ⟨b.board hm,b.sit hq⟩

theorem drip_allot {s p U} (u : Sync z U) (hs : z.Live s) (hp : z.Has p) (q m) :
    drip (z.pour s p (allot z q m) m) (z.knot₂ U s p) = z.knot U s p m := by
  unfold allot
  by_cases h : z.Board m ∧ z.Sit q
  · rw [if_pos h]; exact u.drip_pour hs hp (z.seat h.2) (z.valid h.1)
  · rw [if_neg h]; rfl

/-- Rebased tray. `allot` resets shift parameter to zero off-domain. -/
def basin (s p q m) :=
  (b.ry₂ s p).down (z.tray s p (allot z q m) m)

/-- Rebased pour. -/
def spill (s p q m) : (b.basin s p q m).obj ⟶ₕ b.hot s p m :=
  etch ((b.ry₂ s p).on (z.tray s p (allot z q m) m) _) (b.ry s p m)
    (z.pour s p (allot z q m) m) (z.Live s ∧ z.Has p) (by
      rintro ⟨hs,hp⟩
      exact Preserves.between ((b.fy₂ hs hp).on_frames rfl) (b.fy hs hp m)
        (drip_allot b.syncL hs hp q m).le (drip_allot b.syncU hs hp q m).le)

/-- Cost defined via centered tray dimension. -/
def flood (s p m) :=
  if z.Live s ∧ z.Has p then
    (b.basin s p 0 m).dim - (3/4) * (b.hot₂ s p).dim
  else 0

set_option linter.unusedSectionVars false
theorem legal_basin : Legal b.basin := by unfold basin; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app
                                            (Trace.legal_down J_3) (Plot.app (Plot.app (Plates.legal_Y₂ z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                            (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app
                                            (Plot.app (legal_hot₂ b J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                            (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (legal_ry₂ b J_3)
                                            (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app
                                            (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_tray z J_3)
  (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (legal_allot z J_3) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3)
  (plot_id J_3)))) ‹Plot x_3›)) ‹Plot x_3›)
set_option maxRecDepth 100000 in
theorem legal_spill : Legal b.spill := by unfold spill; (set_option backward.isDefEq.respectTransparency false in
                                                                  rename_i qi1
                                                                  let q6 := internalSpace Dyn
                                                                  let q19 := z.toParams
                                                                  let q20 := q19.toSettings
                                                                  let q21 := q20.G
                                                                  let q22 := Chassis.sigX z.toChassis
                                                                  let q23 := Chassis.H z.toChassis
                                                                  have q82 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2)))
                                                                  have q113 := fun (q102 : Slot) (q103 : HPrime) (q104 : NSA.Obj.El (fixed ℕ)) (q105 : Mode) (q106 : Params.Live q19 q102 ∧ Settings.Has q20 q103) => have q111 := (fun
                                                                    (q107 : Params.Live q19 q102) (q108 : Settings.Has q20 q103) => have q109 := (@Frames.on_frames _ _ _ _ _ _ _ _ _ (basin b q102 q103 q104 q105) (@fy₂ _ qi1 b _ _ q107 q108)
                                                                    (@rfl _ _) :); (Preserves.between q109 (@fy _ qi1 b _ _ q107 q108 q105) (@Eq.le _ _ _ _ (@drip_allot z qi1 q102 q103 _ (@syncL z b) q107 q108 q104 q105)) (@Eq.le _ _ _ _
                                                                    (@drip_allot z qi1 q102 q103 _ (@syncU z b) q107 q108 q104 q105)) :) :);
                                                                    (@And.casesOn _ _ (fun x => Preserves (Trace.on (ry₂ b q102 q103) (Plates.tray z q102 q103 (allot z q104 q105) q105) (basin b q102 q103 q104 q105)) (ry b q102 q103 q105)
                                                                       (Plates.pour z q102 q103 (allot z q104 q105) q105)) q106 q111 :)
                                                                  let q116 := Space.hom q6 q23.zoneSpace
                                                                  let q119 := Space.hom q6 q116
                                                                  exact fun (q1 : Probe) => have q121 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot) (q5 : Plot q4) => have q118 := (fun
                                                                    (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → HPrime) (q10 : Plot q9) => have q115 := (fun (q11 : Probe) (q12 : NSA.Obj.El
                                                                    (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → NSA.Obj.El (fixed ℕ)) (q14 : Plot q13) => have q101 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q11.obj))
                                                                    (q17 : NSA.Obj.El q15.obj → Mode) (q18 : Plot q17) => have q24 := (Plot.app (@legal_ieval_const q15.obj q11.obj q16 q15) (plot_id q15) :); have q25 := (Plot.app
                                                                    (@legal_ieval_const q11.obj q7.obj q12 q15) q24 :); have q26 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q15) q25 :); have q27 := (Plot.app
                                                                    (@Plates.legal_Y₂ true z q15) (Plot.app (Plot.asLegal q5 q15) q26) :); have q28 := (Plot.app q27 (Plot.app (Plot.asLegal q10 q15) q25) :); have q29 := (Plot.app
                                                                    (@Plates.legal_tray true z q15) (Plot.app (Plot.asLegal q5 q15) q26) :); have q30 := (Plot.app q29 (Plot.app (Plot.asLegal q10 q15) q25) :); have q31 := (Plot.app
                                                                    (legal_allot z q15) (Plot.app (Plot.asLegal q14 q15) q24) :); have q32 := (Plot.app (Plot.app (@Sub.legal_obj q21 q22 q23 q15) q28) (Plot.app (Plot.app q30
                                                                    (Plot.app q31 q18)) q18) :); have q33 := (Plot.app (@Plates.legal_Y true z q15) (Plot.app (Plot.asLegal q5 q15) q26) :); have q34 := (Plot.app q33 (Plot.app
                                                                    (Plot.asLegal q10 q15) q25) :); have q35 := (Plot.app (Plot.app (@legal_etch q21 q22 q23 q15) q32) (Plot.app q34 q18) :); have q36 := (Plot.app (@legal_hot₂ _ qi1 b q15)
                                                                    (Plot.app (Plot.asLegal q5 q15) q26) :); have q37 := (Plot.app q36 (Plot.app (Plot.asLegal q10 q15) q25) :); have q38 := (Plot.app (@legal_basin _ qi1 b q15) (Plot.app
                                                                    (Plot.asLegal q5 q15) q26) :); have q39 := (Plot.app q38 (Plot.app (Plot.asLegal q10 q15) q25) :); have q40 := (Plot.app q39 (Plot.app (Plot.asLegal q14 q15) q24) :);
                                                                    have q41 := (Plot.app (Plot.app (@Sub.legal_obj q21 q22 q23 q15) q37) (Plot.app q40 q18) :); have q42 := (Plot.app (@legal_hot _ qi1 b q15) (Plot.app
                                                                    (Plot.asLegal q5 q15) q26) :); have q43 := (Plot.app q42 (Plot.app (Plot.asLegal q10 q15) q25) :); have q44 := (Plot.app (Plot.app
                                                                    (@Trace.legal_on q21 q22 q23 q15) q28) q37 :); have q45 := (Plot.app (@legal_ry₂ _ qi1 b q15) (Plot.app (Plot.asLegal q5 q15) q26) :); have q46 := (Plot.app q45 (Plot.app
                                                                    (Plot.asLegal q10 q15) q25) :); have q47 := (Plot.app (Plot.app q44 q46) (Plot.app (Plot.app q30 (Plot.app q31 q18)) q18) :); have q48 := (Plot.app (Plot.app
                                                                    (Plot.app q35 q41) (Plot.app q43 q18)) (Plot.app q47 (Plot.app q40 q18)) :); have q49 := (Plot.app (@legal_ry _ qi1 b q15) (Plot.app (Plot.asLegal q5 q15) q26) :);
                                                                    have q50 := (Plot.app q49 (Plot.app (Plot.asLegal q10 q15) q25) :); have q51 := (Plot.app (@Plates.legal_pour true z q15) (Plot.app (Plot.asLegal q5 q15) q26) :);
                                                                    have q52 := (Plot.app q51 (Plot.app (Plot.asLegal q10 q15) q25) :); have q53 := (Plot.app (Plot.app q48 (Plot.app q50 q18)) (Plot.app (Plot.app q52
                                                                    (Plot.app q31 q18)) q18) :); have q54 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q15 :); have q57 := (fun
                                                                    (q55 : NSA.Obj.El q15.obj) => HB.b._proof_1 (Slot.I (q4 (ieval q8 (ieval q12 (ieval q16 q55))))) :); have q60 := (fun (q58 : NSA.Obj.El q15.obj) => Slot.I._proof_1 (q4
                                                                    (ieval q8 (ieval q12 (ieval q16 q58)))) :); have q61 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q54 (Plot.app (Plot.asLegal q5 q15) q26) :);
                                                                    have q62 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _ (fun i => Slot.I (q4 (ieval q8 (ieval q12 (ieval q16 i))))) q54
                                                                    (@Transfer.Prog.plot_read _ _ _ _ _ _ q60 q61) :); have q63 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.b (q4 (ieval q8 (ieval q12
                                                                    (ieval q16 i))))) q54 (@Transfer.Prog.plot_read _ _ _ _ _ _ q57 q62) :); have q64 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) (Params.slotCap q19) q15 :);
                                                                    have q65 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q63 q64) :); have q68 := (fun (q66 : NSA.Obj.El q15.obj) =>
                                                                    @instInvHy._proof_1 ℝ Real.instInv (Slot.a (q4 (ieval q8 (ieval q12 (ieval q16 q66))))) :); have q71 := (fun (q69 : NSA.Obj.El q15.obj) => HB.a._proof_1 (Slot.I (q4
                                                                    (ieval q8 (ieval q12 (ieval q16 q69))))) :); have q72 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.a (q4 (ieval q8 (ieval q12 (ieval q16 i))))) q54
                                                                    (@Transfer.Prog.plot_read _ _ _ _ _ _ q71 q62) :); have q73 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q54 (@Transfer.Prog.plot_read _ _ _ _ _ _ q68 q72) :);
                                                                    have q74 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q73 q64) :); have q77 := (fun (q75 : NSA.Obj.El q15.obj) =>
                                                                    Slot.t._proof_1 (q4 (ieval q8 (ieval q12 (ieval q16 q75)))) :); have q78 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.t (q4 (ieval q8 (ieval q12
                                                                    (ieval q16 i))))) q54 (@Transfer.Prog.plot_read _ _ _ _ _ _ q77 q61) :); have q79 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push _
                                                                    (fun ρ => ℝ) q78 q64) :); have q80 := (Plot.app (Plot.app (legal_and q15) q65) (Plot.app (Plot.app (legal_and q15) q74) q79) :); have q81 := (@Plot.app _ _ _ _ _ _ _ _
                                                                    (legal_and q15) (fun i => Params.Live q19 (q4 (ieval q8 (ieval q12 (ieval q16 i))))) q80 :); have q83 := (@legal_auto _ _ _ q82 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                                                    (fun ρ => Finset ρ.2) (HFinset hPrimes) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty hPrimes) q20.primes) q15 :);
                                                                    have q84 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q83 (Plot.app (Plot.asLegal q10 q15) q25) :); have q85 := (Transfer.Prog.plot_readProp _ (fun ρ =>
                                                                    ρ.2 ∈ ρ.1.2) q84 :); have q99 : (∀ (q86 : NSA.Obj.El q15.obj), Params.Live q19 (q4 (ieval q8 (ieval q12 (ieval q16 q86)))) ∧ Settings.Has q20 (q9 (ieval q12
                                                                                           (ieval q16 q86))) → Preserves (Trace.on (ry₂ b (q4 (ieval q8 (ieval q12 (ieval q16 q86)))) (q9 (ieval q12 (ieval q16 q86)))) (Plates.tray z (q4
                                                                                           (ieval q8 (ieval q12 (ieval q16 q86)))) (q9 (ieval q12 (ieval q16 q86))) (allot z (q13 (ieval q16 q86)) (q17 q86)) (q17 q86)) (basin b (q4 (ieval q8
                                                                                           (ieval q12 (ieval q16 q86)))) (q9 (ieval q12 (ieval q16 q86))) (q13 (ieval q16 q86)) (q17 q86))) (ry b (q4 (ieval q8 (ieval q12 (ieval q16 q86))))
                                                                                           (q9 (ieval q12 (ieval q16 q86))) (q17 q86)) (Plates.pour z (q4 (ieval q8 (ieval q12 (ieval q16 q86)))) (q9 (ieval q12 (ieval q16 q86))) (allot z (q13
                                                                                           (ieval q16 q86)) (q17 q86)) (q17 q86))) := (fun (q86 : NSA.Obj.El q15.obj) => let q88 := (q4 (ieval q8 (ieval q12 (ieval q16 q86))) :);
                                                                    let q89 := (q9 (ieval q12 (ieval q16 q86)) :); have q96 := (fun (q90 : Params.Live q19 q88) (q91 : Settings.Has q20 q89) => have q92 := (@Frames.on_frames _ _ _ _ _ _ _ _ _
                                                                    (basin b q88 q89 (q13 (ieval q16 q86)) (q17 q86)) (@fy₂ _ qi1 b _ _ q90 q91) (@rfl _ _) :); have q93 := (@drip_allot _ qi1 _ _ _ (@syncL z b) q90 q91 (q13 (ieval q16 q86))
                                                                    (q17 q86) :); have q94 := (@drip_allot _ qi1 _ _ _ (@syncU z b) q90 q91 (q13 (ieval q16 q86)) (q17 q86) :); (Preserves.between q92 (@fy _ qi1 b _ _ q90 q91 (q17 q86))
                                                                    (Eq.le q93) (Eq.le q94) :) :); (fun (q87 : Params.Live q19 q88 ∧ Settings.Has q20 q89) => @And.casesOn _ _ (fun x => Preserves (Trace.on (ry₂ b q88 q89)
                                                                    (Plates.tray z q88 q89 (allot z (q13 (ieval q16 q86)) (q17 q86)) (q17 q86)) (basin b q88 q89 (q13 (ieval q16 q86)) (q17 q86))) (ry b q88 q89 (q17 q86))
                                                                    (Plates.pour z q88 q89 (allot z (q13 (ieval q16 q86)) (q17 q86)) (q17 q86))) q87 q96 :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q53 (Plot.app q81 q85)) q99
                                                                    (@plot_proof q15 _ q99) :) :); (@plot_fun q11 (fun i => Mode) (fun i x => Hom (Sub.obj (basin b (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i) x)) (hot b (q4
                                                                    (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) x)) q6 q23.zoneSpace (fun i => instLawElInternalSpaceDyn (fixed Gauge)) (fun i x => Hom.instLawZoneSpace) (fun i m => etch
                                                                    (Trace.on (ry₂ b (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i))) (Plates.tray z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (allot z (q13 i) m) m) (basin b (q4
                                                                    (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i) m)) (ry b (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) m) (Plates.pour z (q4 (ieval q8 (ieval q12 i))) (q9
                                                                    (ieval q12 i)) (allot z (q13 i) m) m) (Params.Live q19 (q4 (ieval q8 (ieval q12 i))) ∧ Settings.Has q20 (q9 (ieval q12 i))) (q113 (q4 (ieval q8 (ieval q12 i))) (q9
                                                                    (ieval q12 i)) (q13 i) m)) q101 :) :); (@plot_fun q7 (fun i => NSA.Obj.El (fixed ℕ)) (fun i x => (m : Mode) → Hom (Sub.obj (basin b (q4 (ieval q8 i)) (q9 i) x m)) (hot b
                                                                    (q4 (ieval q8 i)) (q9 i) m)) q6 q116 (fun i => instLawElInternalSpaceDyn (fixed ℕ)) (fun i x => instLawForallHom) (fun i q m => etch (Trace.on (ry₂ b (q4 (ieval q8 i))
                                                                    (q9 i)) (Plates.tray z (q4 (ieval q8 i)) (q9 i) (allot z q m) m) (basin b (q4 (ieval q8 i)) (q9 i) q m)) (ry b (q4 (ieval q8 i)) (q9 i) m) (Plates.pour z (q4 (ieval q8 i))
                                                                    (q9 i) (allot z q m) m) (Params.Live q19 (q4 (ieval q8 i)) ∧ Settings.Has q20 (q9 i)) (q113 (q4 (ieval q8 i)) (q9 i) q m)) q115 :) :); (@plot_fun q2 (fun i => HPrime)
                                                                    (fun i x => (q : NSA.Obj.El (fixed ℕ)) → (m : Mode) → Hom (Sub.obj (basin b (q4 i) x q m)) (hot b (q4 i) x m)) q6 q119 (fun i => instLawElInternalSpaceDyn hPrimes)
                                                                    (fun i x => instLawForallHom) (fun i p q m => etch (Trace.on (ry₂ b (q4 i) p) (Plates.tray z (q4 i) p (allot z q m) m) (basin b (q4 i) p q m)) (ry b (q4 i) p m)
                                                                    (Plates.pour z (q4 i) p (allot z q m) m) (Params.Live q19 (q4 i) ∧ Settings.Has q20 p) (q113 (q4 i) p q m)) q118 :) :);
                                                                    (@plot_fun q1 (fun i => Slot) (fun i x => (p : HPrime) → (q : NSA.Obj.El (fixed ℕ)) → (m : Mode) → Hom (Sub.obj (basin b x p q m)) (hot b x p m)) q6 (Space.hom q6 q119)
                                                                       (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun i s p q m => etch (Trace.on (ry₂ b s p) (Plates.tray z s p (allot z q m) m)
                                                                       (basin b s p q m)) (ry b s p m) (Plates.pour z s p (allot z q m) m) (Params.Live q19 s ∧ Settings.Has q20 p) (q113 s p q m)) q121 :))
theorem legal_flood : Legal b.flood := by unfold flood; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_ite (Plot.app (Plot.app (legal_and J_2) (Plot.app (Plot.app (legal_and J_2)
  (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2)
  (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => ρ.2.b) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band)
  (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
  (plot_id J_2))))))))) (legal_auto (Params.slotCap z.toParams) J_2)))) (Plot.app (Plot.app (legal_and J_2) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ)
  (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2⁻¹) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
  (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => ρ.2.a) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read
  ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
  (legal_ieval_const r_1 J_2) (plot_id J_2))))))))))) (legal_auto (Params.slotCap z.toParams) J_2)))) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ)
  (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
  (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))) (legal_auto (Params.slotCap z.toParams) J_2))))))
  (Transfer.Prog.plot_readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) × ρ.1.2) (fun ρ => ρ.2 ∈ ρ.1.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push
  ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset hPrimes) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty hPrimes) z.primes) J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
                                                     (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (Scale.legal_sub J_2) (Plot.app (Plot.app (Sub.legal_dim J_2) (Plot.app (Plot.app (legal_hot₂ b J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_basin b J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (legal_auto 0 J_2)) ‹Plot x_2›))) (Plot.app (Plot.app (Scale.legal_mul J_2) (legal_auto (3 / 4) J_2)) (Plot.app (legal_dim J_2) (Plot.app (Plot.app (legal_hot₂ b J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))) (legal_auto 0 J_2)

theorem pour_port {s p} (hs : z.Live s) (hp : z.Has p) (q m) :
    Ported (b.ry₂ s p) (b.ry s p m) (z.pour s p (allot z q m) m) (b.spill s p q m) :=
  ⟨rfl,etch_spec ⟨hs,hp⟩⟩

end Span

end OAI.NumberTheory.RankCircuits.Square
