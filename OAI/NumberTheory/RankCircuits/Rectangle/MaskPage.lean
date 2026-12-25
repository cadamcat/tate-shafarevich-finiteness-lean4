-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.TrayPage

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096
variable {plain : Bool}

namespace Plates
variable (z : Plates plain)

/-- Cold relation: `ev(v) = A ev(u)` on sections of widths `y` and `x`
(`u` first, `v` second). -/
def MM (s : Slot) (x y : ℝˢ) (A : z.branch) : z.C.Zone (Knobs.prod z.w z.w) :=
  (((z.ev s x).prod (z.ev s y)).preimage (z.br s A).graph).zone

/-- Lens-free mask leakage: the branch escape from canonical into separated. -/
def escape (s : Slot) (p : HPrime) (q : ℕˢ) (A : z.branch) :=
  let c := z.unwind p q .canon
  let m := z.unwind p q .sep
  let U := (z.changeY s p c m).range
  ((z.brY s p m m A).image U).leak U

/-- Operation on a cold two-wire zone. Double-bar reduce → section context
  (both components) → double slot → tray restriction and pour. -/
def emit (s : Slot) (p : HPrime) (q : ℕˢ) (x y : ℝˢ) (m n : Mode)
    (U : z.C.Zone (Knobs.prod z.w z.w)) : (z.Y s p m ×ₕ z.Y s p n).Sub :=
  ((z.pour s p q m).prod (z.pour s p q n)).image <|
  ((z.tray s p q m).inc.prod (z.tray s p q n).inc).preimage <|
  ((z.ey₂ s p x).prod (z.ey₂ s p y)).image <|
  (z.V₂ x p ×ₕ z.V₂ y p).hull (z.red₂ p U)

theorem legal_MM : Legal z.MM := by unfold MM; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Obj.Sub.legal_zone J_3) (Plot.app (Plot.app
                                      (Obj.legal_prod J_3) (Plot.app (Sheets.legal_V z.toSheets J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))
                                      (Plot.app (Sheets.legal_V z.toSheets J_3) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (Plot.app
  (Hom.legal_preimage J_3) (Plot.app (Plot.app (Obj.legal_prod J_3) (Plot.app (Sheets.legal_V z.toSheets J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
  (plot_id J_3)))))) (Plot.app (Sheets.legal_V z.toSheets J_3) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Obj.legal_prod J_3) (Plot.app
  (Sheets.legal_X z.toSheets J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (Plot.app
  (Sheets.legal_X z.toSheets J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))))) (Plot.app (Plot.app (Plot.app
  (Plot.app (Plot.app (Plot.app (Hom.legal_prod J_3) (Plot.app (Sheets.legal_V z.toSheets J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app
  (Sheets.legal_X z.toSheets J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (Plot.app
  (Sheets.legal_V z.toSheets J_3) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Sheets.legal_X z.toSheets J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
  (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (Plot.app (Plot.app (legal_ev z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3)
  (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))
  (Plot.app (Plot.app (legal_ev z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app
  (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (Hom.legal_graph J_3) (Plot.app
  (Sheets.legal_X z.toSheets J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
    (plot_id J_3))))))) (Plot.app (Sheets.legal_X z.toSheets J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (Plot.app (Plot.app (legal_br z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) ‹Plot x_3›)))
set_option maxRecDepth 100000 in
theorem legal_escape : Legal z.escape := by unfold escape; (set_option backward.isDefEq.respectTransparency false in
                                                                     let q6 := internalSpace Dyn
                                                                     let q18 := z.toParams
                                                                     let q19 := Params.branch q18
                                                                     let q21 := q18.toSettings
                                                                     let q22 := q21.G
                                                                     let q23 := Chassis.sigX z.toChassis
                                                                     let q24 := Chassis.H z.toChassis
                                                                     let q32 := q21.q
                                                                     have q37 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Gauge)))
                                                                     let q75 := Space.hom q6 (Space.witness q6)
                                                                     let q78 := Space.hom q6 q75
                                                                     exact fun (q1 : Probe) => have q80 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot) (q5 : Plot q4) => have q77 := (fun
                                                                       (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → HPrime) (q10 : Plot q9) => have q74 := (fun (q11 : Probe) (q12 : NSA.Obj.El
                                                                       (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → NSA.Obj.El (fixed ℕ)) (q14 : Plot q13) =>
                                                                       have q72 : (∀ (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q11.obj)) (q17 : NSA.Obj.El q15.obj → NSA.Obj.El q19), Plot q17 → Plot fun i => Obj.Sub.leak (Hom.image (brY z
                                                                         (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q9 (ieval q12 (ieval q16 i))) ((fun i => Params.unwind q18 (q9 (ieval q12 (ieval q16 i))) (q13 (ieval q16 i)) Mode.sep) i)
                                                                         ((fun i => Params.unwind q18 (q9 (ieval q12 (ieval q16 i))) (q13 (ieval q16 i)) Mode.sep) i) (q17 i)) (Hom.range (changeY z (q4 (ieval q8 (ieval q12 (ieval q16 i))))
                                                                         (q9 (ieval q12 (ieval q16 i))) ((fun i => Params.unwind q18 (q9 (ieval q12 (ieval q16 i))) (q13 (ieval q16 i)) Mode.canon) i) ((fun i => Params.unwind q18 (q9
                                                                         (ieval q12 (ieval q16 i))) (q13 (ieval q16 i)) Mode.sep) i)))) (Hom.range (changeY z (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q9 (ieval q12 (ieval q16 i)))
                                                                         ((fun i => Params.unwind q18 (q9 (ieval q12 (ieval q16 i))) (q13 (ieval q16 i)) Mode.canon) i) ((fun i => Params.unwind q18 (q9 (ieval q12 (ieval q16 i))) (q13
                                                                         (ieval q16 i)) Mode.sep) i)))) := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q11.obj)) (q17 : NSA.Obj.El q15.obj → NSA.Obj.El q19) (q20 : Plot q17) =>
                                                                       have q25 := (Plot.app (@legal_ieval_const q15.obj q11.obj q16 q15) (plot_id q15) :); have q26 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q15) q25 :);
                                                                       have q27 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q15) q26 :); have q28 := (Plot.app (@legal_Y plain z q15) (Plot.app (Plot.asLegal q5 q15) q27) :);
                                                                       have q29 := (Plot.app q28 (Plot.app (Plot.asLegal q10 q15) q26) :); have q30 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) hPrimes q15 :);
                                                                       have q31 := (Plot.app (Plot.app (legal_internal_eq q15) q30) (Plot.app (Plot.asLegal q10 q15) q26) :); have q33 := (@legal_auto _ _ _
                                                                       (instAllLegalEl hPrimes) q32 q15 :); have q36 := (fun (q34 : NSA.Obj.El q15.obj) => Mode.twist._proof_1 Mode.sep (-hnatCast (q13 (ieval q16 q34))) :);
                                                                       have q38 := (@legal_auto _ _ _ q37 (Transfer.Prog.push PUnit.{1} (fun ρ => Gauge) (fixed Gauge) Transfer.Prog.empty Mode.sep) q15 :); have q41 := (fun
                                                                       (q39 : NSA.Obj.El q15.obj) => @instNegHy._proof_1 ℤ Int.instNegInt (hnatCast (q13 (ieval q16 q39))) :); have q42 := (@legal_auto _ _ _ (instAllLegalEl (fixed
                                                                       (Option Unit))) Transfer.Prog.empty q15 :); have q45 := (fun (q43 : NSA.Obj.El q15.obj) => @hnatCast._proof_1 ℤ instNatCastInt (q13 (ieval q16 q43)) :);
                                                                       have q46 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) q42 (Plot.app (Plot.asLegal q14 q15) q25) :); have q47 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i =>
                                                                       hnatCast (q13 (ieval q16 i))) q42 (@Transfer.Prog.plot_read _ _ _ _ _ _ q45 q46) :); have q48 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) q38
                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q41 q47) :); have q49 := (@legal_auto _ _ _ (instAllLegalEl (fixed Gauge)) Mode.sep q15 :); have q50 := (@plot_ite _ _ _ _ _
                                                                       (fun i => Classical.propDecidable (q9 (ieval q12 (ieval q16 i)) = q32)) (fun i => Mode.twist Mode.sep (-hnatCast (q13 (ieval q16 i)))) _ (Plot.app q31 q33)
                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q36 q48) q49 :); let q51 := (fun i => Params.unwind q18 (q9 (ieval q12 (ieval q16 i))) (q13 (ieval q16 i)) Mode.sep :);
                                                                       have q52 := (Plot.app (@Obj.Sub.legal_leak q22 q23 q24 q15) (@Plot.app _ _ _ _ _ _ _ _ q29 q51 q50) :); have q53 := (Plot.app (@Hom.legal_image q22 q23 q24 q15)
                                                                       (@Plot.app _ _ _ _ _ _ _ _ q29 q51 q50) :); have q54 := (Plot.app q53 (@Plot.app _ _ _ _ _ _ _ _ q29 q51 q50) :); have q55 := (Plot.app (@legal_brY plain z q15)
                                                                       (Plot.app (Plot.asLegal q5 q15) q27) :); have q56 := (Plot.app q55 (Plot.app (Plot.asLegal q10 q15) q26) :); have q57 := (@Plot.app _ _ _ _ _ _ _ _
                                                                       (@Plot.app _ _ _ _ _ _ _ _ q56 q51 q50) q51 q50 :); have q60 := (fun (q58 : NSA.Obj.El q15.obj) => Mode.twist._proof_1 Mode.canon (-hnatCast (q13 (ieval q16 q58))) :);
                                                                       have q61 := (@legal_auto _ _ _ q37 (Transfer.Prog.push PUnit.{1} (fun ρ => Gauge) (fixed Gauge) Transfer.Prog.empty Mode.canon) q15 :);
                                                                       have q62 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) q61 (@Transfer.Prog.plot_read _ _ _ _ _ _ q41 q47) :); have q63 := (@legal_auto _ _ _ (instAllLegalEl
                                                                       (fixed Gauge)) Mode.canon q15 :); have q64 := (@plot_ite _ _ _ _ _ (fun i => Classical.propDecidable (q9 (ieval q12 (ieval q16 i)) = q32)) (fun i =>
                                                                       Mode.twist Mode.canon (-hnatCast (q13 (ieval q16 i)))) _ (Plot.app q31 q33) (@Transfer.Prog.plot_read _ _ _ _ _ _ q60 q62) q63 :); let q65 := (fun i => Params.unwind q18
                                                                       (q9 (ieval q12 (ieval q16 i))) (q13 (ieval q16 i)) Mode.canon :); have q66 := (Plot.app (@Hom.legal_range q22 q23 q24 q15) (@Plot.app _ _ _ _ _ _ _ _ q29 q65 q64) :);
                                                                       have q67 := (Plot.app q66 (@Plot.app _ _ _ _ _ _ _ _ q29 q51 q50) :); have q68 := (Plot.app (@legal_changeY plain z q15) (Plot.app (Plot.asLegal q5 q15) q27) :);
                                                                       have q69 := (Plot.app q68 (Plot.app (Plot.asLegal q10 q15) q26) :); have q70 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q69 q65 q64) q51 q50 :);
                                                                       have q71 := (Plot.app (Plot.app q54 (Plot.app q57 q20)) (Plot.app q67 q70) :); (Plot.app (Plot.app q52 q71) (Plot.app q67 q70) :) :); (@plot_fun q11 (fun i =>
                                                                       NSA.Obj.El q19) (fun i x => Scale.R q22) q6 (Space.witness q6) (fun i => instLawElInternalSpaceDyn q19) (fun i x => Scale.instLawRWitnessInternalSpaceDyn q22)
                                                                       (fun i A => have c := Params.unwind q18 (q9 (ieval q12 i)) (q13 i) Mode.canon; have m := Params.unwind q18 (q9 (ieval q12 i)) (q13 i) Mode.sep;
                                                                       have U := Hom.range (changeY z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) c m); Obj.Sub.leak (Hom.image (brY z (q4 (ieval q8 (ieval q12 i))) (q9
                                                                       (ieval q12 i)) m m A) U) U) q72 :) :); (@plot_fun q7 (fun i => NSA.Obj.El (fixed ℕ)) (fun i x => NSA.Obj.El q19 → Scale.R q22) q6 q75 (fun i => instLawElInternalSpaceDyn
                                                                       (fixed ℕ)) (fun i x => instLawForallHom) (fun i q A => have c := Params.unwind q18 (q9 i) q Mode.canon; have m := Params.unwind q18 (q9 i) q Mode.sep;
                                                                       have U := Hom.range (changeY z (q4 (ieval q8 i)) (q9 i) c m); Obj.Sub.leak (Hom.image (brY z (q4 (ieval q8 i)) (q9 i) m m A) U) U) q74 :) :); (@plot_fun q2 (fun i =>
                                                                       HPrime) (fun i x => NSA.Obj.El (fixed ℕ) → NSA.Obj.El q19 → Scale.R q22) q6 q78 (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => instLawForallHom)
                                                                       (fun i p q A => have c := Params.unwind q18 p q Mode.canon; have m := Params.unwind q18 p q Mode.sep; have U := Hom.range (changeY z (q4 i) p c m); Obj.Sub.leak
                                                                       (Hom.image (brY z (q4 i) p m m A) U) U) q77 :) :); (@plot_fun q1 (fun i => Slot) (fun i x => HPrime → NSA.Obj.El (fixed ℕ) → NSA.Obj.El q19 → Scale.R q22) q6
                                                                                                                             (Space.hom q6 q78) (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom)
                                                                                                                             (fun i s p q A => have c := Params.unwind q18 p q Mode.canon; have m := Params.unwind q18 p q Mode.sep;
                                                                                                                             have U := Hom.range (changeY z s p c m); Obj.Sub.leak (Hom.image (brY z s p m m A) U) U) q80 :))
set_option maxRecDepth 100000 in
theorem legal_emit : Legal z.emit := by unfold emit; (set_option backward.isDefEq.respectTransparency false in
                                                               let q6 := internalSpace Dyn
                                                               let q18 := fixed ℝ
                                                               let q35 := z.toSheets
                                                               let q36 := q35.toChassis
                                                               let q37 := q36.G
                                                               let q38 := Chassis.sigX q36
                                                               let q39 := Chassis.C q36
                                                               let q40 := Knobs.prod (Chassis.w q36) (Chassis.w q36)
                                                               let q42 := Chassis.H q36
                                                               let q94 := Space.hom q39.zoneSpace q42.zoneSpace
                                                               let q97 := Space.hom q6 q94
                                                               let q100 := Space.hom q6 q97
                                                               let q103 := Space.hom q6 q100
                                                               let q106 := Space.hom q6 q103
                                                               let q109 := Space.hom q6 q106
                                                               exact fun (q1 : Probe) => have q111 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot) (q5 : Plot q4) => have q108 := (fun (q7 : Probe)
                                                                 (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → HPrime) (q10 : Plot q9) => have q105 := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj))
                                                                 (q13 : NSA.Obj.El q11.obj → NSA.Obj.El (fixed ℕ)) (q14 : Plot q13) => have q102 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q11.obj))
                                                                 (q17 : NSA.Obj.El q15.obj → NSA.Obj.El q18) (q19 : Plot q17) => have q99 := (fun (q20 : Probe) (q21 : NSA.Obj.El (Arr q20.obj q15.obj))
                                                                 (q22 : NSA.Obj.El q20.obj → NSA.Obj.El q18) (q23 : Plot q22) => have q96 := (fun (q24 : Probe) (q25 : NSA.Obj.El (Arr q24.obj q20.obj)) (q26 : NSA.Obj.El q24.obj → Mode)
                                                                 (q27 : Plot q26) => have q93 := (fun (q28 : Probe) (q29 : NSA.Obj.El (Arr q28.obj q24.obj)) (q30 : NSA.Obj.El q28.obj → Mode) (q31 : Plot q30) => have q91 := (fun
                                                                 (q32 : Probe) (q33 : NSA.Obj.El (Arr q32.obj q28.obj)) (q34 : NSA.Obj.El q32.obj → q39.Zone q40) (q41 : Plot q34) => have q43 := (Plot.app
                                                                 (@legal_ieval_const q32.obj q28.obj q33 q32) (plot_id q32) :); have q44 := (Plot.app (@legal_ieval_const q28.obj q24.obj q29 q32) q43 :); have q45 := (Plot.app
                                                                 (@legal_ieval_const q24.obj q20.obj q25 q32) q44 :); have q46 := (Plot.app (@legal_ieval_const q20.obj q15.obj q21 q32) q45 :); have q47 := (Plot.app
                                                                 (@legal_ieval_const q15.obj q11.obj q16 q32) q46 :); have q48 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q32) q47 :); have q49 := (Plot.app
                                                                 (@legal_ieval_const q7.obj q2.obj q8 q32) q48 :); have q50 := (Plot.app (@legal_Y₂ plain z q32) (Plot.app (Plot.asLegal q5 q32) q49) :); have q51 := (Plot.app q50 (Plot.app
                                                                 (Plot.asLegal q10 q32) q48) :); have q52 := (Plot.app (@Obj.Sub.legal_obj q37 q38 q42 q32) q51 :); have q53 := (Plot.app (@legal_tray plain z q32) (Plot.app
                                                                 (Plot.asLegal q5 q32) q49) :); have q54 := (Plot.app q53 (Plot.app (Plot.asLegal q10 q32) q48) :); have q55 := (Plot.app q54 (Plot.app (Plot.asLegal q14 q32) q47) :);
                                                                 have q56 := (Plot.app q55 (Plot.app (Plot.asLegal q27 q32) q44) :); have q57 := (Plot.app (@Obj.legal_prod q37 q38 q42 q32) (Plot.app q52 q56) :); have q58 := (Plot.app q55
                                                                 (Plot.app (Plot.asLegal q31 q32) q43) :); have q59 := (Plot.app (@Hom.legal_image q37 q38 q42 q32) (Plot.app q57 (Plot.app q52 q58)) :); have q60 := (Plot.app
                                                                 (@legal_Y plain z q32) (Plot.app (Plot.asLegal q5 q32) q49) :); have q61 := (Plot.app q60 (Plot.app (Plot.asLegal q10 q32) q48) :); have q62 := (Plot.app q61 (Plot.app
                                                                 (Plot.asLegal q27 q32) q44) :); have q63 := (Plot.app (Plot.app (@Obj.legal_prod q37 q38 q42 q32) q62) (@Plot.app q32 _ _ q6 _ _ _ _ q61 _ (Plot.app
                                                                 (Plot.asLegal q31 q32) q43)) :); have q64 := (Plot.app (@Hom.legal_prod q37 q38 q42 q32) (Plot.app q52 q56) :); have q65 := (Plot.app (Plot.app (Plot.app q64 q62)
                                                                 (Plot.app q52 q58)) (@Plot.app q32 _ _ q6 _ _ _ _ q61 _ (Plot.app (Plot.asLegal q31 q32) q43)) :); have q66 := (Plot.app (@legal_pour plain z q32) (Plot.app
                                                                 (Plot.asLegal q5 q32) q49) :); have q67 := (Plot.app q66 (Plot.app (Plot.asLegal q10 q32) q48) :); have q68 := (Plot.app q67 (Plot.app (Plot.asLegal q14 q32) q47) :);
                                                                 have q69 := (Plot.app q68 (Plot.app (Plot.asLegal q27 q32) q44) :); have q70 := (Plot.app (Plot.app q65 q69) (@Plot.app q32 _ _ q6 _ _ _ _ q68 _ (Plot.app
                                                                 (Plot.asLegal q31 q32) q43)) :); have q71 := (Plot.app (@Hom.legal_preimage q37 q38 q42 q32) (Plot.app q57 (Plot.app q52 q58)) :); have q72 := (Plot.app q71
                                                                 (@Plot.app q32 _ _ _ _ _ _ _ (@Plot.app q32 _ _ _ _ _ _ _ (@Obj.legal_prod q37 q38 q42 q32) _ q51) _ q51) :); have q73 := (Plot.app
                                                                 (@Obj.Sub.legal_inc q37 q38 q42 q32) q51 :); have q74 := (Plot.app (@Plot.app q32 _ _ _ _ _ _ _ (@Plot.app q32 _ _ _ _ _ _ _ (@Plot.app q32 _ _ _ _ _ _ _ q64 _ q51) _
                                                                 (Plot.app q52 q58)) _ q51) (Plot.app q73 q56) :); have q75 := (Plot.app q74 (@Plot.app q32 _ _ _ _ _ _ _ q73 _ q58) :); have q76 := (Plot.app (@Sheets.legal_V₂ plain q35 q32)
                                                                 (Plot.app (Plot.asLegal q19 q32) q46) :); have q77 := (Plot.app q76 (Plot.app (Plot.asLegal q10 q32) q48) :); have q78 := (Plot.app (@Sheets.legal_V₂ plain q35 q32) (Plot.app
                                                                 (Plot.asLegal q23 q32) q45) :); have q79 := (Plot.app q78 (Plot.app (Plot.asLegal q10 q32) q48) :); have q80 := (Plot.app (Plot.app
                                                                 (@Obj.legal_prod q37 q38 q42 q32) q77) q79 :); have q81 := (Plot.app (Plot.app (@Hom.legal_image q37 q38 q42 q32) q80) (@Plot.app q32 _ _ _ _ _ _ _
                                                                 (@Plot.app q32 _ _ _ _ _ _ _ (@Obj.legal_prod q37 q38 q42 q32) _ q51) _ q51) :); have q82 := (Plot.app (@Plot.app q32 _ _ _ _ _ _ _ (@Plot.app q32 _ _ _ _ _ _ _
                                                                 (@Plot.app q32 _ _ _ _ _ _ _ (@Hom.legal_prod q37 q38 q42 q32) _ q77) _ q51) _ q79) q51 :); have q83 := (Plot.app (@legal_ey₂ plain z q32) (Plot.app
                                                                 (Plot.asLegal q5 q32) q49) :); have q84 := (Plot.app q83 (Plot.app (Plot.asLegal q10 q32) q48) :); have q85 := (Plot.app q84 (Plot.app (Plot.asLegal q19 q32) q46) :);
                                                                 have q86 := (Plot.app (Plot.app q82 q85) (@Plot.app q32 _ _ q6 _ _ _ _ q84 _ (Plot.app (Plot.asLegal q23 q32) q45)) :); have q87 := (Plot.app (Chassis.legal_red₂ q36 q32)
                                                                 (Plot.app (Plot.asLegal q10 q32) q48) :); have q88 := (Plot.app q87 (Plot.app (@Obj.legal_wire q37 q38 q42 q32) q80) :); have q89 := (Plot.app (Plot.app
                                                                 (@Obj.legal_hull q37 q38 q42 q32) q80) (Plot.app q88 q41) :); have q90 := (Plot.app (Plot.app q72 q75) (Plot.app (Plot.app q81 q86) q89) :); (Plot.app (Plot.app
                                                                 (Plot.app q59 q63) q70) q90 :) :); (@plot_fun q28 (fun i => q39.Zone q40) (fun i x => Obj.Sub (Obj.prod (Y z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q21 (ieval q25
                                                                 (ieval q29 i))))))) (q9 (ieval q12 (ieval q16 (ieval q21 (ieval q25 (ieval q29 i)))))) (q26 (ieval q29 i))) (Y z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q21 (ieval q25
                                                                 (ieval q29 i))))))) (q9 (ieval q12 (ieval q16 (ieval q21 (ieval q25 (ieval q29 i)))))) (q30 i)))) q39.zoneSpace q42.zoneSpace (fun i => q39.zoneLaw q40) (fun i x =>
                                                                 Obj.Sub.instLawZoneSpace) (fun i U => Hom.image (Hom.prod (pour z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q21 (ieval q25 (ieval q29 i))))))) (q9 (ieval q12 (ieval q16
                                                                 (ieval q21 (ieval q25 (ieval q29 i)))))) (q13 (ieval q16 (ieval q21 (ieval q25 (ieval q29 i))))) (q26 (ieval q29 i))) (pour z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q21
                                                                 (ieval q25 (ieval q29 i))))))) (q9 (ieval q12 (ieval q16 (ieval q21 (ieval q25 (ieval q29 i)))))) (q13 (ieval q16 (ieval q21 (ieval q25 (ieval q29 i))))) (q30 i)))
                                                                 (Hom.preimage (Hom.prod (Obj.Sub.inc (tray z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q21 (ieval q25 (ieval q29 i))))))) (q9 (ieval q12 (ieval q16 (ieval q21 (ieval q25
                                                                 (ieval q29 i)))))) (q13 (ieval q16 (ieval q21 (ieval q25 (ieval q29 i))))) (q26 (ieval q29 i)))) (Obj.Sub.inc (tray z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q21 (ieval q25
                                                                 (ieval q29 i))))))) (q9 (ieval q12 (ieval q16 (ieval q21 (ieval q25 (ieval q29 i)))))) (q13 (ieval q16 (ieval q21 (ieval q25 (ieval q29 i))))) (q30 i)))) (Hom.image (Hom.prod
                                                                 (ey₂ z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q21 (ieval q25 (ieval q29 i))))))) (q9 (ieval q12 (ieval q16 (ieval q21 (ieval q25 (ieval q29 i)))))) (q17 (ieval q21
                                                                 (ieval q25 (ieval q29 i))))) (ey₂ z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q21 (ieval q25 (ieval q29 i))))))) (q9 (ieval q12 (ieval q16 (ieval q21 (ieval q25
                                                                 (ieval q29 i)))))) (q22 (ieval q25 (ieval q29 i))))) (Obj.hull (Obj.prod (Sheets.V₂ q35 (q17 (ieval q21 (ieval q25 (ieval q29 i)))) (q9 (ieval q12 (ieval q16 (ieval q21
                                                                 (ieval q25 (ieval q29 i))))))) (Sheets.V₂ q35 (q22 (ieval q25 (ieval q29 i))) (q9 (ieval q12 (ieval q16 (ieval q21 (ieval q25 (ieval q29 i)))))))) (Chassis.red₂ q36 (q9
                                                                 (ieval q12 (ieval q16 (ieval q21 (ieval q25 (ieval q29 i)))))) U))))) q91 :) :); (@plot_fun q24 (fun i => Mode) (fun i x => q39.Zone q40 → Obj.Sub (Obj.prod (Y z (q4 (ieval q8
                                                                 (ieval q12 (ieval q16 (ieval q21 (ieval q25 i)))))) (q9 (ieval q12 (ieval q16 (ieval q21 (ieval q25 i))))) (q26 i)) (Y z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q21
                                                                 (ieval q25 i)))))) (q9 (ieval q12 (ieval q16 (ieval q21 (ieval q25 i))))) x))) q6 q94 (fun i => instLawElInternalSpaceDyn (fixed Gauge)) (fun i x => instLawForallHom)
                                                                 (fun i n U => Hom.image (Hom.prod (pour z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q21 (ieval q25 i)))))) (q9 (ieval q12 (ieval q16 (ieval q21 (ieval q25 i))))) (q13
                                                                 (ieval q16 (ieval q21 (ieval q25 i)))) (q26 i)) (pour z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q21 (ieval q25 i)))))) (q9 (ieval q12 (ieval q16 (ieval q21
                                                                 (ieval q25 i))))) (q13 (ieval q16 (ieval q21 (ieval q25 i)))) n)) (Hom.preimage (Hom.prod (Obj.Sub.inc (tray z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q21
                                                                 (ieval q25 i)))))) (q9 (ieval q12 (ieval q16 (ieval q21 (ieval q25 i))))) (q13 (ieval q16 (ieval q21 (ieval q25 i)))) (q26 i))) (Obj.Sub.inc (tray z (q4 (ieval q8 (ieval q12
                                                                 (ieval q16 (ieval q21 (ieval q25 i)))))) (q9 (ieval q12 (ieval q16 (ieval q21 (ieval q25 i))))) (q13 (ieval q16 (ieval q21 (ieval q25 i)))) n))) (Hom.image (Hom.prod (ey₂ z
                                                                 (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q21 (ieval q25 i)))))) (q9 (ieval q12 (ieval q16 (ieval q21 (ieval q25 i))))) (q17 (ieval q21 (ieval q25 i)))) (ey₂ z (q4 (ieval q8
                                                                 (ieval q12 (ieval q16 (ieval q21 (ieval q25 i)))))) (q9 (ieval q12 (ieval q16 (ieval q21 (ieval q25 i))))) (q22 (ieval q25 i)))) (Obj.hull (Obj.prod (Sheets.V₂ q35 (q17
                                                                 (ieval q21 (ieval q25 i))) (q9 (ieval q12 (ieval q16 (ieval q21 (ieval q25 i)))))) (Sheets.V₂ q35 (q22 (ieval q25 i)) (q9 (ieval q12 (ieval q16 (ieval q21 (ieval q25 i)))))))
                                                                 (Chassis.red₂ q36 (q9 (ieval q12 (ieval q16 (ieval q21 (ieval q25 i))))) U))))) q93 :) :); (@plot_fun q20 (fun i => Mode) (fun i x => (n : Mode) → q39.Zone q40 → Obj.Sub
                                                                 (Obj.prod (Y z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q21 i))))) (q9 (ieval q12 (ieval q16 (ieval q21 i)))) x) (Y z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q21 i)))))
                                                                 (q9 (ieval q12 (ieval q16 (ieval q21 i)))) n))) q6 q97 (fun i => instLawElInternalSpaceDyn (fixed Gauge)) (fun i x => instLawForallHom) (fun i m n U => Hom.image (Hom.prod
                                                                 (pour z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q21 i))))) (q9 (ieval q12 (ieval q16 (ieval q21 i)))) (q13 (ieval q16 (ieval q21 i))) m) (pour z (q4 (ieval q8 (ieval q12
                                                                 (ieval q16 (ieval q21 i))))) (q9 (ieval q12 (ieval q16 (ieval q21 i)))) (q13 (ieval q16 (ieval q21 i))) n)) (Hom.preimage (Hom.prod (Obj.Sub.inc (tray z (q4 (ieval q8
                                                                 (ieval q12 (ieval q16 (ieval q21 i))))) (q9 (ieval q12 (ieval q16 (ieval q21 i)))) (q13 (ieval q16 (ieval q21 i))) m)) (Obj.Sub.inc (tray z (q4 (ieval q8 (ieval q12 (ieval q16
                                                                 (ieval q21 i))))) (q9 (ieval q12 (ieval q16 (ieval q21 i)))) (q13 (ieval q16 (ieval q21 i))) n))) (Hom.image (Hom.prod (ey₂ z (q4 (ieval q8 (ieval q12 (ieval q16
                                                                 (ieval q21 i))))) (q9 (ieval q12 (ieval q16 (ieval q21 i)))) (q17 (ieval q21 i))) (ey₂ z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q21 i))))) (q9 (ieval q12 (ieval q16
                                                                 (ieval q21 i)))) (q22 i))) (Obj.hull (Obj.prod (Sheets.V₂ q35 (q17 (ieval q21 i)) (q9 (ieval q12 (ieval q16 (ieval q21 i))))) (Sheets.V₂ q35 (q22 i) (q9 (ieval q12 (ieval q16
                                                                 (ieval q21 i)))))) (Chassis.red₂ q36 (q9 (ieval q12 (ieval q16 (ieval q21 i)))) U))))) q96 :) :); (@plot_fun q15 (fun i => NSA.Obj.El q18) (fun i x =>
                                                                 (m n : Mode) → q39.Zone q40 → Obj.Sub (Obj.prod (Y z (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q9 (ieval q12 (ieval q16 i))) m) (Y z (q4 (ieval q8 (ieval q12 (ieval q16 i))))
                                                                 (q9 (ieval q12 (ieval q16 i))) n))) q6 q100 (fun i => instLawElInternalSpaceDyn q18) (fun i x => instLawForallHom) (fun i y m n U => Hom.image (Hom.prod (pour z (q4 (ieval q8
                                                                 (ieval q12 (ieval q16 i)))) (q9 (ieval q12 (ieval q16 i))) (q13 (ieval q16 i)) m) (pour z (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q9 (ieval q12 (ieval q16 i))) (q13
                                                                 (ieval q16 i)) n)) (Hom.preimage (Hom.prod (Obj.Sub.inc (tray z (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q9 (ieval q12 (ieval q16 i))) (q13 (ieval q16 i)) m)) (Obj.Sub.inc
                                                                 (tray z (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q9 (ieval q12 (ieval q16 i))) (q13 (ieval q16 i)) n))) (Hom.image (Hom.prod (ey₂ z (q4 (ieval q8 (ieval q12 (ieval q16 i))))
                                                                 (q9 (ieval q12 (ieval q16 i))) (q17 i)) (ey₂ z (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q9 (ieval q12 (ieval q16 i))) y)) (Obj.hull (Obj.prod (Sheets.V₂ q35 (q17 i) (q9
                                                                 (ieval q12 (ieval q16 i)))) (Sheets.V₂ q35 y (q9 (ieval q12 (ieval q16 i))))) (Chassis.red₂ q36 (q9 (ieval q12 (ieval q16 i))) U))))) q99 :) :); (@plot_fun q11 (fun i =>
                                                                 NSA.Obj.El q18) (fun i x => NSA.Obj.El q18 → (m n : Mode) → q39.Zone q40 → Obj.Sub (Obj.prod (Y z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) m) (Y z (q4 (ieval q8
                                                                 (ieval q12 i))) (q9 (ieval q12 i)) n))) q6 q103 (fun i => instLawElInternalSpaceDyn q18) (fun i x => instLawForallHom) (fun i x y m n U => Hom.image (Hom.prod (pour z (q4
                                                                 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i) m) (pour z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i) n)) (Hom.preimage (Hom.prod (Obj.Sub.inc (tray z (q4
                                                                 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i) m)) (Obj.Sub.inc (tray z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i) n))) (Hom.image (Hom.prod (ey₂ z (q4
                                                                 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) x) (ey₂ z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) y)) (Obj.hull (Obj.prod (Sheets.V₂ q35 x (q9 (ieval q12 i)))
                                                                 (Sheets.V₂ q35 y (q9 (ieval q12 i)))) (Chassis.red₂ q36 (q9 (ieval q12 i)) U))))) q102 :) :); (@plot_fun q7 (fun i => NSA.Obj.El (fixed ℕ)) (fun i x =>
                                                                 NSA.Obj.El q18 → NSA.Obj.El q18 → (m n : Mode) → q39.Zone q40 → Obj.Sub (Obj.prod (Y z (q4 (ieval q8 i)) (q9 i) m) (Y z (q4 (ieval q8 i)) (q9 i) n))) q6 q106 (fun i =>
                                                                 instLawElInternalSpaceDyn (fixed ℕ)) (fun i x => instLawForallHom) (fun i q x y m n U => Hom.image (Hom.prod (pour z (q4 (ieval q8 i)) (q9 i) q m) (pour z (q4 (ieval q8 i))
                                                                 (q9 i) q n)) (Hom.preimage (Hom.prod (Obj.Sub.inc (tray z (q4 (ieval q8 i)) (q9 i) q m)) (Obj.Sub.inc (tray z (q4 (ieval q8 i)) (q9 i) q n))) (Hom.image (Hom.prod (ey₂ z (q4
                                                                 (ieval q8 i)) (q9 i) x) (ey₂ z (q4 (ieval q8 i)) (q9 i) y)) (Obj.hull (Obj.prod (Sheets.V₂ q35 x (q9 i)) (Sheets.V₂ q35 y (q9 i))) (Chassis.red₂ q36 (q9 i) U))))) q105 :) :);
                                                                 (@plot_fun q2 (fun i => HPrime) (fun i x => NSA.Obj.El (fixed ℕ) → NSA.Obj.El q18 → NSA.Obj.El q18 → (m n : Mode) → q39.Zone q40 → Obj.Sub (Obj.prod (Y z (q4 i) x m) (Y z
                                                                 (q4 i) x n))) q6 q109 (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => instLawForallHom) (fun i p q x y m n U => Hom.image (Hom.prod (pour z (q4 i) p q m) (pour z
                                                                 (q4 i) p q n)) (Hom.preimage (Hom.prod (Obj.Sub.inc (tray z (q4 i) p q m)) (Obj.Sub.inc (tray z (q4 i) p q n))) (Hom.image (Hom.prod (ey₂ z (q4 i) p x) (ey₂ z (q4 i) p y))
                                                                 (Obj.hull (Obj.prod (Sheets.V₂ q35 x p) (Sheets.V₂ q35 y p)) (Chassis.red₂ q36 p U))))) q108 :) :);
                                                                 (@plot_fun q1 (fun i => Slot) (fun i x => (p : HPrime) → NSA.Obj.El (fixed ℕ) → NSA.Obj.El q18 → NSA.Obj.El q18 → (m n : Mode) → q39.Zone q40 → Obj.Sub (Obj.prod (Y z x p m)
                                                                    (Y z x p n))) q6 (Space.hom q6 q109) (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun i s p q x y m n U => Hom.image (Hom.prod
                                                                    (pour z s p q m) (pour z s p q n)) (Hom.preimage (Hom.prod (Obj.Sub.inc (tray z s p q m)) (Obj.Sub.inc (tray z s p q n))) (Hom.image (Hom.prod (ey₂ z s p x) (ey₂ z s p y))
                                                                    (Obj.hull (Obj.prod (Sheets.V₂ q35 x p) (Sheets.V₂ q35 y p)) (Chassis.red₂ q36 p U))))) q111 :))

end Plates

/-- Specialization: `emit` sends cold relation `MM` to (a subobject of)
the hot graph. -/
class MaskPage (z : Plates plain) : Prop where

  emit_MM {s p q x y m n A} :
    z.Live s → z.Has p → z.Seat q → z.Width x → z.Width y → z.Valid m → z.Valid n →
    z.CheapB A → z.FliesB s p m n A →
    z.emit s p q x y m n (z.MM s x y A) ≤ (z.brY s p m n A).graph

namespace Plates
export MaskPage (emit_MM)
end Plates

namespace Params
variable (z : Params)

/-- Single common prime exponent for clearing local separation into canonical. -/
def booking : ℕˢ :=
  Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × ℕ) (fun ρ => ℕ) (fun ρ => ⌈(delta% (delta% ρ.1).2) * Nat.cast (delta% ρ.2)⌉₊) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ)
    (fixed ℝ) Transfer.Prog.empty (floorWide z)) (delta% z.toSettings.9)) (fixed ℕ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 (floorWide z) q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (floorWide z) _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 z.n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q4 q6 q5 :); have q8 := (Transfer.Prog.fits _
         (fun ρ => ℕ) (fun ρ => ⌈ρ.1.2 * Nat.cast ρ.2⌉₊) _ (fixed ℕ) _ q7 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q9 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q11 :)
       exact Transfer.doneClose _ _ q13))

/-- Single common multiplier. -/
def bookingNum : ℕˢ :=
  Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × Finset Nat.Primes) × ℝ) × ℕ) (fun ρ => ℕ) (fun ρ => ∏ p ∈ (delta% (delta% (delta% ρ.1).1).2), p.val ^ ⌈(delta% (delta% ρ.1).2) * Nat.cast (delta% ρ.2)⌉₊) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × Finset Nat.Primes) × ℝ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Finset Nat.Primes) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Finset Nat.Primes)
    (HFinset hPrimes) Transfer.Prog.empty (delta% z.toSettings.15)) (floorWide z)) (delta% z.toSettings.9)) (fixed ℕ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Finset Nat.Primes) (q3 : Rep q1 z.primes q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Finset Nat.Primes)
         (HFinset hPrimes) _ z.primes _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q14 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 (floorWide z) q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
         (floorWide z) _ q4 q8 q5 :); have q12 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q9 q7 :); have q11 := (Transfer.Prog.fits _ (fun ρ => ℕ)
         ((fun ρ => ∏ p ∈ ρ.1.1.2, p.val ^ ⌈ρ.1.2 * Nat.cast ρ.2⌉₊ : ((_ : (_ : (_ : PUnit.{1}) × Finset Nat.Primes) × ℝ) × ℕ → ℕ)) :) _ (fixed ℕ) _ q10 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q11 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q14 :) :);
         (Transfer.dischargeFixed _ _ (HFinset hPrimes) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type _))) q16 :)
       exact Transfer.doneClose _ _ q18))

def booked (A : z.branch) : z.branch :=
  z.vert (z.natMat z.bookingNum) * A

end Params

/-- Requisite mask prices in final stations, i.e. unit mass. -/
class PricePage (z : Plates true) : Prop where
  ht_ev {s x} :
    z.Live s → z.Wide x →
    z.height (z.ev s x).ker.zone ≤ z.G.res (x*s.nu + z.K0 * s.self)
  ht_MM {s x y A} :
    z.Live s → z.Wide x → z.Wide y →
    z.Dyad s → z.OkB A → (x + z.htB A + z.logSize z.bookingNum ≤ₐ[z.sharp.v] y) →
    z.height (z.MM s x y (z.booked A)) ≤ z.G.res (y*s.nu + z.K0 * s.self)

namespace Plates
export PricePage (ht_ev ht_MM)
end Plates

end OAI.NumberTheory.RankCircuits.Square
