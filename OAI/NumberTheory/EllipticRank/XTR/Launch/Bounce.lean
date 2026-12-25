-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Rack

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096
open HX.Obj Tally

open Dither

namespace Stock

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C} {V : C.Obj}
variable {T : NSA.Obj.{0}} [HFinite T] [Testable T] [Nonempty T]
    {pos : 0 < V.dim} (z : Stock T pos)

variable (U W : (room T pos).Ray)

/-- Ray → graded ray (per sample, clamp cuts to sector). -/
def bounce : z.tray.lab.Ray :=
  ⟨fun w => (z.piece w).see (U (ifst w)), by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sector.legal_see J) (legal_auto V J)) (Plot.app (legal_piece z J) a)) (Plot.app (Plot.app (Ray.legal_val J) (legal_auto U J))
    (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (room T pos).Ω) Rain) J) a)))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem legal_bounce : Legal z.bounce := by unfold bounce; (set_option backward.isDefEq.respectTransparency false in
                                                                     rename_i qi1 qi2 qi3 qi4
                                                                     let q5 := room T pos
                                                                     let q7 := internalSpace Dyn
                                                                     have q8 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
                                                                     have q9 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q8
                                                                     have q10 := @instHFiniteProdObj _ _ qi2 q9
                                                                     have q11 := @testable_prod _ _ instTestableLevel instTestableJog
                                                                     have q12 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q11)
                                                                     have q13 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
                                                                     have q14 := @instNonemptyElProdObj _ _ instNonemptyElThrow q13
                                                                     have q15 := @instNonemptyElProdObj _ _ qi4 q14
                                                                     let q19 := (Tray.lab (tray z)).Ω
                                                                     have q28 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                                                                     let q29 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                       (GermKit.U.standard Type) Transfer.Prog.empty q5.Ω) Rain
                                                                     let q40 := (Tray.lab (tray z)).Ω
                                                                     have q72 := fun (q56 : Ray q5) (q57 : Probe) => have q70 := (fun (q58 : Probe) (q59 : NSA.Obj.El (Arr q58.obj q57.obj)) (q60 : NSA.Obj.El q58.obj → NSA.Obj.El q40)
                                                                       (q61 : Plot q60) => have q62 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q58 :); have q63 := (Plot.app (@legal_piece _ qi1 _ qi2 qi3 qi4 _ _ _ pos z q58) q61 :);
                                                                       have q64 := (Plot.app (Plot.app (@Sector.legal_see G κ C q58) q62) q63 :); have q65 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C q5) q56 q58 :); have q67 := (fun
                                                                       (q66 : NSA.Obj.El q58.obj) => @ifst._proof_1 q5.Ω Rain (q60 q66) :); have q68 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2)
                                                                       (@legal_auto _ _ _ q28 q29 q58) q61 :); have q69 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Ray.legal_val G κ C q5 q58) q65) (fun i => ifst (q60 i))
                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q67 q68) :); (Plot.app q64 q69 :) :);
                                                                       (@plot_fun q57 (fun i => NSA.Obj.El q40) (fun i x => Obj.Flag (Sector.obj (piece z x))) q7 (Flag.space C) (fun i => instLawElInternalSpaceDyn q40) (fun i x =>
                                                                          Flag.instLawSpace) (fun i w => Sector.see (piece z w) (q56.val (ifst w))) q70 :)
                                                                     exact fun (q1 : Probe) => have q55 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Ray q5) (q6 : Plot q4) => have q32 := (fun
                                                                       (q16 : Probe) (q17 : NSA.Obj.El (Arr q16.obj q2.obj)) (q18 : NSA.Obj.El q16.obj → NSA.Obj.El q19) (q20 : Plot q18) => have q21 := (@legal_auto _ _ _
                                                                       (@Obj.instAllLegal G κ C) V q16 :); have q22 := (Plot.app (@legal_piece _ qi1 _ qi2 qi3 qi4 _ _ _ pos z q16) q20 :); have q23 := (Plot.app (Plot.app
                                                                       (@Sector.legal_see G κ C q16) q21) q22 :); have q24 := (Plot.app (@legal_ieval_const q16.obj q2.obj q17 q16) (plot_id q16) :); have q25 := (Plot.app
                                                                       (@Ray.legal_val G κ C q5 q16) (Plot.app (Plot.asLegal q6 q16) q24) :); have q27 := (fun (q26 : NSA.Obj.El q16.obj) => @ifst._proof_1 q5.Ω Rain (q18 q26) :);
                                                                       have q30 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) (@legal_auto _ _ _ q28 q29 q16) q20 :); have q31 := (@Plot.app _ _ _ _ _ _ _ _ q25 (fun i => ifst (q18 i))
                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q27 q30) :); (Plot.app q23 q31 :) :); have q33 := (@plot_fun q2 (fun i => NSA.Obj.El q19) (fun i x => Obj.Flag (Sector.obj
                                                                       (piece z x))) q7 (Flag.space C) (fun i => instLawElInternalSpaceDyn q19) (fun i x => Flag.instLawSpace) (fun i w => Sector.see (piece z w) ((q4 i).val (ifst w))) q32 :);
                                                                       have q34 := (Plot.app (@Ray.legal_mk G κ C (Tray.lab (tray z)) q2) q33 :); have q53 := (fun (q35 : NSA.Obj.El q2.obj) => fun (q36 : Probe) => have q50 := (fun
                                                                       (q37 : Probe) (q38 : NSA.Obj.El (Arr q37.obj q36.obj)) (q39 : NSA.Obj.El q37.obj → NSA.Obj.El q40) (q41 : Plot q39) => have q42 := (@legal_auto _ _ _
                                                                       (@Obj.instAllLegal G κ C) V q37 :); have q43 := (Plot.app (@legal_piece _ qi1 _ qi2 qi3 qi4 _ _ _ pos z q37) q41 :); have q44 := (Plot.app (Plot.app
                                                                       (@Sector.legal_see G κ C q37) q42) q43 :); have q45 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C q5) (q4 q35) q37 :); have q47 := (fun (q46 : NSA.Obj.El q37.obj) =>
                                                                       @ifst._proof_1 q5.Ω Rain (q39 q46) :); have q48 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) (@legal_auto _ _ _ q28 q29 q37) q41 :);
                                                                       have q49 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Ray.legal_val G κ C q5 q37) q45) (fun i => ifst (q39 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q47 q48) :);
                                                                       (Plot.app q44 q49 :) :); (@plot_fun q36 (fun i => NSA.Obj.El q40) (fun i x => Obj.Flag (Sector.obj (piece z x))) q7 (Flag.space C) (fun i =>
                                                                       instLawElInternalSpaceDyn q40) (fun i x => Flag.instLawSpace) (fun i w => Sector.see (piece z w) ((q4 q35).val (ifst w))) q50 :) :); (@Plot.app _ _ _ _ _ _ _ _ q34 q53
                                                                       (@plot_proof q2 _ q53) :) :); (@plot_fun q1 (fun i => Ray q5) (fun i x => Ray (Tray.lab (tray z))) (Space.hom q7 (Flag.space C)) (Space.hom q7 (Flag.space C)) (fun i =>
                                                                                                        Ray.instLawHomInternalSpaceDynSpace) (fun i x => Ray.instLawHomInternalSpaceDynSpace) (fun i U =>
                                                                                                        { val := fun w => Sector.see (piece z w) (U.val (ifst w)), legal := q72 U }) q55 :))

theorem bounce_val (w) :
    z.bounce U w = (z.piece w).see (U (ifst w)) := rfl

@[simp] theorem bounce_zero : z.bounce 0 = 0 := by
  (suffices q0 : ∀ (w : NSA.Obj.El (Samples T)), Sector.see (piece z w) 0 = 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      have q1 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
      have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q1
      have q3 := @instHFiniteProdObj _ _ qi2 q2
      have q4 := @testable_prod _ _ instTestableLevel instTestableJog
      have q5 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q4)
      have q6 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
      have q7 := @instNonemptyElProdObj _ _ instNonemptyElThrow q6
      have q8 := @instNonemptyElProdObj _ _ qi4 q7
      have q9 := @id (∀ (w : NSA.Obj.El (Tray.lab (tray z)).Ω), (bounce z 0).val w = Ray.val 0 w) q0
      exact Ray.pilot_eq _ _ q9)); intro; exact Sector.see_zero _

theorem bounce_smoke (b) : smoke (z.bounce U) b ≤ smoke U b := by
  refine le_trans (le_of_eq (z.pay_tray_const (l := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_excess J_2) (Plot.app (Plot.app
                                                         (Sector.legal_obj J_2) (legal_auto V J_2)) (Plot.app (Plot.app (Plot.app (legal_part z J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                         (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) a_2))) (Plot.app (Plot.app (Plot.app
                                                         (Sector.legal_see J_2) (legal_auto V J_2)) (Plot.app (Plot.app (Plot.app (legal_part z J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                         (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) a_2)) (Plot.app (Plot.app (Ray.legal_val J_2)
                                                         (legal_auto U J_2)) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))) (Plot.app (Flag.legal_zero J_2)
                                                         (Plot.app (Plot.app (Sector.legal_obj J_2) (legal_auto V J_2)) (Plot.app (Plot.app (Plot.app (legal_part z J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2)
                                                         (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) a_2)))) (legal_auto
    (Scale.res G b) J_2)) (fun t i j =>
    ((z.part t i j).see (U t)).excess 0 (G.res b)))) ?_
  unfold smoke
  (suffices q0 : ∀ (w : NSA.Obj.El T), (ravg fun i => Scale.sum fun j => Flag.excess (Sector.see (part z w i j) (U.val w)) 0 (Scale.res G b)) ≤ Flag.excess (U.val w) 0 (Scale.res G b) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      let q6 : (Space.{1}) := internalSpace Dyn
      let q31 := Space.hom q6 (Space.witness q6)
      have q35 := fun (q1 : Probe) => have q33 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El T) (q5 : Plot q4) => have q30 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj))
        (q9 : NSA.Obj.El q7.obj → NSA.Obj.El Throw) (q10 : Plot q9) => have q28 := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → NSA.Obj.El Level) (q14 : Plot q13) => have q15 := (@legal_auto _ _ _
        (@Obj.instAllLegal G κ C) V q11 :); have q16 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q11) (plot_id q11) :); have q17 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q11) q16 :); have q18 := (Plot.app
        (@legal_part _ qi1 _ qi2 qi3 qi4 _ _ _ pos z q11) (Plot.app (Plot.asLegal q5 q11) q17) :); have q19 := (Plot.app q18 (Plot.app (Plot.asLegal q10 q11) q16) :); have q20 := (Plot.app (Plot.app (@Sector.legal_obj G κ C q11) q15)
        (Plot.app q19 q14) :); have q21 := (Plot.app (Plot.app (@Sector.legal_see G κ C q11) q15) (Plot.app q19 q14) :); have q22 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C (room T pos)) U q11 :); have q23 := (Plot.app
        (@Ray.legal_val G κ C (room T pos) q11) q22 :); have q24 := (Plot.app q23 (Plot.app (Plot.asLegal q5 q11) q17) :); have q25 := (Plot.app (Plot.app (@Flag.legal_excess G κ C q11) q20) (Plot.app q21 q24) :); have q26 := (Plot.app q25
        (Plot.app (@Flag.legal_zero G κ C q11) q20) :); have q27 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (Scale.res G b) q11 :); (Plot.app q26 q27 :) :); (@plot_fun q7 (fun i => NSA.Obj.El Level) (fun i x => Scale.R G) q6
        (Space.witness q6) (fun i => instLawElInternalSpaceDyn Level) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => Flag.excess (Sector.see (part z (q4 (ieval q8 i)) (q9 i) j) (U.val (q4 (ieval q8 i)))) 0
        (Scale.res G b)) q28 :) :); (@plot_fun q2 (fun i => NSA.Obj.El Throw) (fun i x => NSA.Obj.El Level → Scale.R G) q6 q31 (fun i => instLawElInternalSpaceDyn Throw) (fun i x => instLawForallHom) (fun i i_1 j => Flag.excess (Sector.see
        (part z (q4 i) i_1 j) (U.val (q4 i))) 0 (Scale.res G b)) q30 :) :); (@plot_fun q1 (fun i => NSA.Obj.El T) (fun i x => NSA.Obj.El Throw → NSA.Obj.El Level → Scale.R G) q6 (Space.hom q6 q31) (fun i => instLawElInternalSpaceDyn T)
                                                                               (fun i x => instLawForallHom) (fun i t i_1 j => Flag.excess (Sector.see (part z t i_1 j) (U.val t)) 0 (Scale.res G b)) q33 :)
      have q36 := @pay_tray_const._proof_1 _ qi1 _ qi2 qi3 qi4 _ _ _ pos _ q35
      have q37 := eval_stat (@smoke._proof_1 G κ C (room T pos) U b)
      exact Stat.le (eval_stat q36) q37 (id q0))); intro t; (suffices q0 : ∀ (i : NSA.Obj.El Throw), (Scale.sum fun j => Flag.excess (Sector.see (part z t i j) (U.val t)) 0 (Scale.res G b)) ≤ Flag.excess (U.val t) 0 (Scale.res G b) from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                rename_i qi1 qi2 qi3 qi4
                                                                have q24 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Throw) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                  (GermKit.U.standard Type)) Level q1 :); have q6 := (fun (q5 : NSA.Obj.El q1.obj) => @instSmallLevel _ qi1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                                  (@Scale.legal_sum.{0} G q1) q4) q6 (plot_proof q6) :); have q22 := (fun (q8 : Probe) (q9 : NSA.Obj.El (Arr q8.obj q1.obj)) (q10 : NSA.Obj.El q8.obj → NSA.Obj.El Level)
                                                                  (q11 : Plot q10) => have q12 := (Plot.app (@Sector.legal_obj G κ C q8) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q8) :); have q13 := (Plot.app
                                                                  (@legal_part _ qi1 _ qi2 qi3 qi4 _ _ _ pos z q8) (@legal_auto _ _ _ (NSA.instAllLegalEl T) t q8) :); have q14 := (Plot.app (@legal_ieval_const q8.obj q1.obj q9 q8)
                                                                  (plot_id q8) :); have q15 := (Plot.app (Plot.app q13 (Plot.app (Plot.asLegal q3 q8) q14)) q11 :); have q16 := (Plot.app (@Flag.legal_excess G κ C q8) (Plot.app q12 q15) :);
                                                                  have q17 := (Plot.app (@Sector.legal_see G κ C q8) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q8) :); have q18 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C
                                                                  ((room T pos).V t)) (U.val t) q8 :); have q19 := (Plot.app (@Flag.legal_zero G κ C q8) (Plot.app q12 q15) :); have q20 := (Plot.app (Plot.app q16 (Plot.app
                                                                  (Plot.app q17 q15) q18)) q19 :); have q21 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (Scale.res G b) q8 :); (Plot.app q20 q21 :) :); have q23 := (@plot_fun q1 (fun i =>
                                                                  NSA.Obj.El Level) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn Level) (fun i x =>
                                                                  Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => Flag.excess (Sector.see (part z t (q2 i) j) (U.val t)) 0 (Scale.res G b)) q22 :); (Plot.app q7 q23 :)
                                                                have q25 := @instSmallLevel _ qi1
                                                                have q26 := @legal_fun (NSA.Obj.El Throw) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Throw) (fun x =>
                                                                  Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Scale.sum fun j => Flag.excess (Sector.see (part z t i j) (U.val t)) 0 (Scale.res G b)) q24
                                                                have q27 := instHFiniteHFin breadth
                                                                have q28 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif Throw)) instTestableThrow
                                                                have q29 := @instModMassMeasure Throw G (HDist.unif Throw)
                                                                have q30 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Throw) ravg (instSummatorRElReval (HDist.measure (HDist.unif Throw))) (fun i => Scale.sum fun j => Flag.excess
                                                                  (Sector.see (part z t i j) (U.val t)) 0 (Scale.res G b)) q26
                                                                have q31 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q28) (Flag.excess (U.val t) 0 (Scale.res G b)) rfl
                                                                have q32 := @instSupportSupp Throw (HDist.measure (HDist.unif Throw))
                                                                have q33 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q28 q29 _ q32
                                                                have q34 := @Scale.instIsStrictOrderedRingR G
                                                                exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q30 q31 True.intro q0)); intro i
  simpa only [Sector.see_zero] using
    ((bins G).slices i (z.X full t)).excess (U t) 0 (G.res b)

def loss := U.d2 W - (z.bounce U).d2 (z.bounce W)

theorem loss_formula :
    z.loss U W = (room T pos).stat (fun t => (bins G).loss (U t) (W t) (z.X full t)) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Bins.legal_loss (bins G) J) (Plot.app ((room T pos).legal_V J) a))
                                                                                           (Plot.app (Plot.app (Ray.legal_val J) (legal_auto U J)) a)) (Plot.app (Plot.app (Ray.legal_val J) (legal_auto W J)) a)) (Plot.app (Plot.app
      (Ray.legal_val J) (legal_auto (X z full) J)) a)) := by
  have h := z.pay_tray_const (l := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Scale.legal_pow 2 J_2) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_2) (Plot.app (Plot.app
    (Sector.legal_obj J_2) (legal_auto V J_2)) (Plot.app (Plot.app (Plot.app (legal_part z J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app
    (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) a_2))) (Plot.app (Plot.app (Plot.app (Sector.legal_see J_2) (legal_auto V J_2)) (Plot.app (Plot.app (Plot.app (legal_part z J_2) (Plot.app
    (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) a_2)) (Plot.app (Plot.app
    (Ray.legal_val J_2) (legal_auto U J_2)) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))) (Plot.app (Plot.app (Plot.app (Sector.legal_see J_2)
    (legal_auto V J_2)) (Plot.app (Plot.app (Plot.app (legal_part z J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
    (legal_ieval_const r_1 J_2) (plot_id J_2)))) a_2)) (Plot.app (Plot.app (Ray.legal_val J_2) (legal_auto W J_2)) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))))
    (fun t i j =>
    ((z.part t i j).see (U t)).d ((z.part t i j).see (W t)) ^ 2)
  change (z.bounce U).d2 (z.bounce W) = _ at h
  rw [loss,h]
  (suffices q0 : ∀ (w : NSA.Obj.El T), @Eq (Scale.R G) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (@HPow.hPow (Scale.R G) ℕ (Scale.R G) _ (@Flag.d G κ C V (U.val w) (W.val w)) 2) (ravg fun i => Scale.sum fun j => Flag.d (Sector.see
     (part z w i j) (U.val w)) (Sector.see (part z w i j) (W.val w)) ^ 2)) (@Bins.loss G κ C V (bins G) (U.val w) (W.val w) ((X z full).val w)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      let q6 : (Space.{1}) := internalSpace Dyn
      let q31 := Space.witness q6
      let q34 := Space.hom q6 q31
      have q38 := fun (q1 : Probe) => have q36 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El T) (q5 : Plot q4) => have q33 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj))
        (q9 : NSA.Obj.El q7.obj → NSA.Obj.El Throw) (q10 : Plot q9) => have q30 := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → NSA.Obj.El Level) (q14 : Plot q13) => have q15 := (@legal_auto _ _ _
        (@Obj.instAllLegal G κ C) V q11 :); have q16 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q11) (plot_id q11) :); have q17 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q11) q16 :); have q18 := (Plot.app
        (@legal_part _ qi1 _ qi2 qi3 qi4 _ _ _ pos z q11) (Plot.app (Plot.asLegal q5 q11) q17) :); have q19 := (Plot.app q18 (Plot.app (Plot.asLegal q10 q11) q16) :); have q20 := (Plot.app (Plot.app (@Sector.legal_obj G κ C q11) q15)
        (Plot.app q19 q14) :); have q21 := (Plot.app (Plot.app (@Sector.legal_see G κ C q11) q15) (Plot.app q19 q14) :); have q22 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C (room T pos)) U q11 :); have q23 := (Plot.app
        (@Ray.legal_val G κ C (room T pos) q11) q22 :); have q24 := (Plot.app q23 (Plot.app (Plot.asLegal q5 q11) q17) :); have q25 := (Plot.app (Plot.app (@Flag.legal_d G κ C q11) q20) (Plot.app q21 q24) :); have q26 := (@legal_auto _ _ _
        (@Ray.instAllLegal G κ C (room T pos)) W q11 :); have q27 := (Plot.app (@Ray.legal_val G κ C (room T pos) q11) q26 :); have q28 := (Plot.app q27 (Plot.app (Plot.asLegal q5 q11) q17) :); (Plot.app (@Scale.legal_pow G 2 q11)
        (Plot.app q25 (Plot.app q21 q28)) :) :); (@plot_fun q7 (fun i => NSA.Obj.El Level) (fun i x => Scale.R G) q6 q31 (fun i => instLawElInternalSpaceDyn Level) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => Flag.d
        (Sector.see (part z (q4 (ieval q8 i)) (q9 i) j) (U.val (q4 (ieval q8 i)))) (Sector.see (part z (q4 (ieval q8 i)) (q9 i) j) (W.val (q4 (ieval q8 i)))) ^ 2) q30 :) :); (@plot_fun q2 (fun i => NSA.Obj.El Throw) (fun i x =>
        NSA.Obj.El Level → Scale.R G) q6 q34 (fun i => instLawElInternalSpaceDyn Throw) (fun i x => instLawForallHom) (fun i i_1 j => Flag.d (Sector.see (part z (q4 i) i_1 j) (U.val (q4 i))) (Sector.see (part z (q4 i) i_1 j) (W.val
        (q4 i))) ^ 2) q33 :) :); (@plot_fun q1 (fun i => NSA.Obj.El T) (fun i x => NSA.Obj.El Throw → NSA.Obj.El Level → Scale.R G) q6 (Space.hom q6 q34) (fun i => instLawElInternalSpaceDyn T) (fun i x => instLawForallHom) (fun i t i_1 j =>
                                    Flag.d (Sector.see (part z t i_1 j) (U.val t)) (Sector.see (part z t i_1 j) (W.val t)) ^ 2) q36 :)
      have q39 := @pay_tray_const._proof_1 _ qi1 _ qi2 qi3 qi4 _ _ _ pos _ q38
      have q40 := Stat.sub (@Ray.stat_d2 G κ C (room T pos) U W) (eval_stat q39)
      have q56 := fun (q41 : Probe) => have q54 := (fun (q42 : Probe) (q43 : NSA.Obj.El (Arr q42.obj q41.obj)) (q44 : NSA.Obj.El q42.obj → NSA.Obj.El (room T pos).Ω) (q45 : Plot q44) => have q46 := (Plot.app (@Bins.legal_loss G κ C
        (bins G) q42) (Plot.app (@legal_V G κ C (room T pos) q42) q45) :); have q47 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C (room T pos)) U q42 :); have q48 := (Plot.app (@Ray.legal_val G κ C (room T pos) q42) q47 :);
        have q49 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C (room T pos)) W q42 :); have q50 := (Plot.app (@Ray.legal_val G κ C (room T pos) q42) q49 :); have q51 := (Plot.app (Plot.app q46 (Plot.app q48 q45)) (Plot.app q50 q45) :);
        have q52 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C (room T pos)) (X z full) q42 :); have q53 := (Plot.app (@Ray.legal_val G κ C (room T pos) q42) q52 :); (Plot.app q51 (Plot.app q53 q45) :) :);
        (@plot_fun q41 (fun i => NSA.Obj.El (room T pos).Ω) (fun i x => Scale.R G) q6 q31 (fun i => instLawElInternalSpaceDyn (room T pos).Ω) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i t => Bins.loss (bins G) (U.val t)
           (W.val t) ((X z full).val t)) q54 :)
      exact Stat.same q40 (eval_stat q56) (id q0))); intro t
  unfold Bins.loss; (suffices q0 : ∀ (i : NSA.Obj.El Throw), @Eq (Scale.R G) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (@HPow.hPow (Scale.R G) ℕ (Scale.R G) _ (@Flag.d G κ C V (U.val t) (W.val t)) 2) (Scale.sum fun j => Flag.d
                       (Sector.see (part z t i j) (U.val t)) (Sector.see (part z t i j) (W.val t)) ^ 2)) (@Slices.loss G κ C V ((bins G).n + 1) (Bins.instSmallRow (bins G)) (Bins.slices (bins G) i ((X z full).val t)) (U.val t)
                       (W.val t)) from (by
                        set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1 qi2 qi3 qi4
                        let q22 : (Space.{1}) := Space.witness (internalSpace Dyn)
                        have q24 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Throw) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Level q1 :); have q6 := (fun
                          (q5 : NSA.Obj.El q1.obj) => @instSmallLevel _ qi1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Scale.legal_sum.{0} G q1) q4) q6 (plot_proof q6) :); have q21 := (fun (q8 : Probe) (q9 : NSA.Obj.El
                          (Arr q8.obj q1.obj)) (q10 : NSA.Obj.El q8.obj → NSA.Obj.El Level) (q11 : Plot q10) => have q12 := (Plot.app (@Sector.legal_obj G κ C q8) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q8) :); have q13 := (Plot.app
                          (@legal_part _ qi1 _ qi2 qi3 qi4 _ _ _ pos z q8) (@legal_auto _ _ _ (NSA.instAllLegalEl T) t q8) :); have q14 := (Plot.app (@legal_ieval_const q8.obj q1.obj q9 q8) (plot_id q8) :); have q15 := (Plot.app
                          (Plot.app q13 (Plot.app (Plot.asLegal q3 q8) q14)) q11 :); have q16 := (Plot.app (@Flag.legal_d G κ C q8) (Plot.app q12 q15) :); have q17 := (Plot.app (@Sector.legal_see G κ C q8) (@legal_auto _ _ _
                          (@Obj.instAllLegal G κ C) V q8) :); have q18 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C ((room T pos).V t)) (U.val t) q8 :); have q19 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C ((room T pos).V t))
                          (W.val t) q8 :); have q20 := (Plot.app (Plot.app q16 (Plot.app (Plot.app q17 q15) q18)) (Plot.app (Plot.app q17 q15) q19) :); (Plot.app (@Scale.legal_pow G 2 q8) q20 :) :); have q23 := (@plot_fun q1 (fun i =>
                          NSA.Obj.El Level) (fun i x => Scale.R G) (internalSpace Dyn) q22 (fun i => instLawElInternalSpaceDyn Level) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => Flag.d (Sector.see (part z t (q2 i) j)
                          (U.val t)) (Sector.see (part z t (q2 i) j) (W.val t)) ^ 2) q21 :); (Plot.app q7 q23 :)
                        have q25 := @instSmallLevel _ qi1
                        have q26 := @legal_fun (NSA.Obj.El Throw) (fun x => Scale.R G) (internalSpace Dyn) q22 (instLawElInternalSpaceDyn Throw) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Scale.sum fun j => Flag.d
                          (Sector.see (part z t i j) (U.val t)) (Sector.see (part z t i j) (W.val t)) ^ 2) q24
                        have q27 := instHFiniteHFin breadth
                        let q28 := HDist.measure (HDist.unif Throw)
                        have q29 := @HMeasure.slim_of_testable _ q28 instTestableThrow
                        have q30 := @instModMassMeasure Throw G (HDist.unif Throw)
                        have q31 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Throw) ravg (instSummatorRElReval q28) (fun i => Scale.sum fun j => Flag.d (Sector.see (part z t i j) (U.val t)) (Sector.see (part z t i j)
                          (W.val t)) ^ 2) q26
                        have q32 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q29) (Flag.d (U.val t) (W.val t) ^ 2) rfl
                        have q47 := fun (q33 : Probe) (q34 : NSA.Obj.El q33.obj → NSA.Obj.El Throw) (q35 : Plot q34) => have q36 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q33 :); have q37 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                          (fixed ℕ)) ((bins G).n + 1) q33 :); have q38 := (Plot.app (Plot.app (@Slices.legal_loss G κ C q33) q36) q37 :); have q40 := (fun (q39 : NSA.Obj.El q33.obj) => @Bins.instSmallRow G (bins G) :);
                          have q41 := (@Plot.app _ _ _ _ _ _ _ _ q38 q40 (@plot_proof q33 _ q40) :); have q42 := (Plot.app (@Bins.legal_slices G κ C (bins G) q33) q36 :); have q43 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C
                          ((room T pos).V t)) ((X z full).val t) q33 :); have q44 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C ((room T pos).V t)) (U.val t) q33 :); have q45 := (Plot.app (Plot.app q41 (Plot.app
                          (Plot.app q42 q35) q43)) q44 :); have q46 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C ((room T pos).V t)) (W.val t) q33 :); (Plot.app q45 q46 :)
                        have q48 := @Bins.instSmallRow G (bins G)
                        have q49 := @legal_fun (NSA.Obj.El Throw) (fun x => Scale.R G) (internalSpace Dyn) q22 (instLawElInternalSpaceDyn Throw) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Slices.loss (Bins.slices
                          (bins G) i ((X z full).val t)) (U.val t) (W.val t)) q47
                        have q50 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Throw) ravg (instSummatorRElReval q28) (fun i => Slices.loss (Bins.slices (bins G) i ((X z full).val t)) (U.val t) (W.val t)) q49
                        have q51 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q29 q30 _ (@instSupportSupp Throw q28)
                        have q52 := @Scale.instIsStrictOrderedRingR G
                        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ (Sums.sub _ q32 q31) q50 True.intro q0)); intro; rfl

theorem loss_nn : 0 ≤ z.loss U W := by
  rw [z.loss_formula]
  (suffices q0 : ∀ (w : NSA.Obj.El T), @LE.le (Scale.R G) _ 0 (@Bins.loss G κ C V (bins G) (U.val w) (W.val w) ((X z full).val w)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      have q16 := fun (q1 : Probe) => have q14 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (room T pos).Ω) (q5 : Plot q4) => have q6 := (Plot.app (@Bins.legal_loss G κ C (bins G) q2)
        (Plot.app (@legal_V G κ C (room T pos) q2) q5) :); have q7 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C (room T pos)) U q2 :); have q8 := (Plot.app (@Ray.legal_val G κ C (room T pos) q2) q7 :); have q9 := (@legal_auto _ _ _
        (@Ray.instAllLegal G κ C (room T pos)) W q2 :); have q10 := (Plot.app (@Ray.legal_val G κ C (room T pos) q2) q9 :); have q11 := (Plot.app (Plot.app q6 (Plot.app q8 q5)) (Plot.app q10 q5) :); have q12 := (@legal_auto _ _ _
        (@Ray.instAllLegal G κ C (room T pos)) (X z full) q2 :); have q13 := (Plot.app (@Ray.legal_val G κ C (room T pos) q2) q12 :); (Plot.app q11 (Plot.app q13 q5) :) :);
        (@plot_fun q1 (fun i => NSA.Obj.El (room T pos).Ω) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn (room T pos).Ω) (fun i x =>
           Scale.instLawRWitnessInternalSpaceDyn G) (fun i t => Bins.loss (bins G) (U.val t) (W.val t) ((X z full).val t)) q14 :)
      exact Stat.le (@stat_zero G κ C (room T pos)) (eval_stat q16) (id q0))); intro; exact Bins.loss_nonneg ..

theorem bounce_d2 : (z.bounce U).d2 (z.bounce W) ≤ U.d2 W :=
  sub_nonneg.mp (z.loss_nn ..)

theorem bounce_near {p} {U W} (e : U ≈ᵣ[p] W) :
    z.bounce U ≈ᵣ[p] z.bounce W := by (set_option backward.isDefEq.respectTransparency false in
                                       rename_i qi1 qi2 qi3 qi4
                                       have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
                                       have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q2
                                       have q4 := @instHFiniteProdObj _ _ qi2 q3
                                       have q5 := @testable_prod _ _ instTestableLevel instTestableJog
                                       have q6 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q5)
                                       have q7 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
                                       have q8 := @instNonemptyElProdObj _ _ instNonemptyElThrow q7
                                       have q9 := @instNonemptyElProdObj _ _ qi4 q8
                                       have q11 := @Scale.instIsStrictOrderedRingR G
                                       let q12 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q11 }
                                       let q13 := Ray.d2 (bounce z U) (bounce z W)
                                       let q14 := Tropic.Step.one q12
                                       let q15 := Tropic.Op.sub q12 q13 (Ray.d2 U W)
                                       let q16 : (Tropic.Basis q12) := { base := 7, env := Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => Ray.d2 U W) fun h => q14) (Tropic.fork q12 2 (fun h => q13) fun h => q15) }
                                       have q17 := Tropic.spot_intro q12 q16 0 (Ray.d2 U W) 7 rfl rfl
                                       have q18 := @Iff.mp _ (Tropic.Good q12 true true q15) (Tropic.Op.leSub q12 q13 (Ray.d2 U W)) (@bounce_d2 _ qi1 _ _ _ _ qi2 qi3 qi4 pos z U W)
                                       have q19 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q12 q16 3 q15 7 rfl rfl) q18
                                       have q25 := @Iff.mp _ (¬Tropic.Cmp q12 p q14 (Ray.d2 U W)) (Iff.refl (¬Grow p 1 (Ray.d2 U W))) e
                                       have q26 := @Ray.d2_nonneg G κ C (Tray.lab (tray z)) (bounce z U) (bounce z W)
                                       have q35 := Tropic.checked q12 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 7 2)))))) 7 rfl rfl
                                       have q37 := fun (q1 : ¬Ray.Near p (bounce z U) (bounce z W)) => have q24 := (fun (q23 : ¬Tropic.Cmp q12 p q14 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q23) :); have q28 := (fun
                                         (q22 : Tropic.Good q12 true true q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Step.sign_zero q12 q13 q26 q22) :); have q30 := (fun
                                         (q10 : ¬Tropic.Cmp q12 (Tropic.Step.two q12) q13 (Ray.d2 U W)) => have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                         (Tropic.Lin.ofSmall _ _ true _ true _ _ q17 q10) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q19 :); have q21 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 _ _ q13 _
                                         (@Tropic.Lin.radd q12 _ _ _ (@Tropic.spot_intro q12 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q12 _ 0 _ 7 rfl rfl) q13 _ (@Tropic.spot_intro q12 _ 2 q13 7 rfl rfl)
                                         (@Tropic.Op.subRow q12 q13 _))) _ q20 :); (Tropic.Lin.finish q12 q16 true q13 true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro q12 _ 2 q13 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q21 0 (@Tropic.checked q12 q16 _ 7 rfl rfl) q28 :) :); have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24)
                                         (Tropic.Step.cmp_z _ _ _ _ q25) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q31 :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _
                                         (Tropic.spot_intro q12 q16 1 q14 7 rfl rfl) _ _ (Tropic.spot_intro q12 q16 2 q13 7 rfl rfl) (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.rootMark q12 p) :);
                                         have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q16 2 q13 7 rfl rfl) _ _ q17 (Classical.byContradiction q30) q31 (Tropic.Mag.twoMark q12 p) :);
                                         have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ (Tropic.spot_intro q12 q16 1 q14 7 rfl rfl) q25 q32 _ (Tropic.Mag.plus _ _ _ _ q33 _ q34) q35 :); (Tropic.Mag.finish _ _ q36 :)
                                       exact Classical.byContradiction q37)

theorem loss_edge (X Y : (room T pos).Ray) :
    z.loss U W ≤ gap U W X Y + z.loss U X + z.loss W Y := by
  rw [gap_eq,z.loss_formula,z.loss_formula,z.loss_formula]
  (suffices q0 : ∀ (w : NSA.Obj.El T), @LE.le (Scale.R G) _ (@Bins.loss G κ C V (bins G) (U.val w) (W.val w) ((Stock.X z full).val w)) (@HAdd.hAdd (Scale.R G) (Scale.R G) (Scale.R G) _ (@HAdd.hAdd (Scale.R G) (Scale.R G) (Scale.R G) _
     (@Flag.quadGap G κ C V (U.val w) (W.val w) (X.val w) (Y.val w)) (@Bins.loss G κ C V (bins G) (U.val w) (X.val w) ((Stock.X z full).val w))) (@Bins.loss G κ C V (bins G) (W.val w) (Y.val w) ((Stock.X z full).val w))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      let q5 := room T pos
      let q15 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q17 := fun (q1 : Probe) => have q14 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q5.Ω) (q6 : Plot q4) => have q7 := (Plot.app (@Bins.legal_loss G κ C (bins G) q2) (Plot.app
        (@legal_V G κ C q5 q2) q6) :); have q8 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C q5) U q2 :); have q9 := (Plot.app (Plot.app (@Ray.legal_val G κ C q5 q2) q8) q6 :); have q10 := (@legal_auto _ _ _
        (@Ray.instAllLegal G κ C q5) W q2 :); have q11 := (Plot.app (Plot.app (@Ray.legal_val G κ C q5 q2) q10) q6 :); have q12 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C q5) (Stock.X z full) q2 :); have q13 := (Plot.app (Plot.app
        (@Ray.legal_val G κ C q5 q2) q12) q6 :); (Plot.app (Plot.app (Plot.app q7 q9) q11) q13 :) :);
        (@plot_fun q1 (fun i => NSA.Obj.El q5.Ω) (fun i x => Scale.R G) (internalSpace Dyn) q15 (fun i => instLawElInternalSpaceDyn q5.Ω) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i t => Bins.loss (bins G) (U.val t)
           (W.val t) ((Stock.X z full).val t)) q14 :)
      have q32 := fun (q18 : Probe) => have q30 := (fun (q19 : Probe) (q20 : NSA.Obj.El (Arr q19.obj q18.obj)) (q21 : NSA.Obj.El q19.obj → NSA.Obj.El q5.Ω) (q22 : Plot q21) => have q23 := (Plot.app (@Bins.legal_loss G κ C (bins G) q19)
        (Plot.app (@legal_V G κ C q5 q19) q22) :); have q24 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C q5) U q19 :); have q25 := (Plot.app (Plot.app (@Ray.legal_val G κ C q5 q19) q24) q22 :); have q26 := (@legal_auto _ _ _
        (@Ray.instAllLegal G κ C q5) X q19 :); have q27 := (Plot.app (Plot.app (@Ray.legal_val G κ C q5 q19) q26) q22 :); have q28 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C q5) (Stock.X z full) q19 :); have q29 := (Plot.app (Plot.app
        (@Ray.legal_val G κ C q5 q19) q28) q22 :); (Plot.app (Plot.app (Plot.app q23 q25) q27) q29 :) :);
        (@plot_fun q18 (fun i => NSA.Obj.El q5.Ω) (fun i x => Scale.R G) (internalSpace Dyn) q15 (fun i => instLawElInternalSpaceDyn q5.Ω) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i t => Bins.loss (bins G) (U.val t)
           (X.val t) ((Stock.X z full).val t)) q30 :)
      have q33 := Stat.add (eval_stat (@gap_eq._proof_1 G κ C q5 U W X Y)) (eval_stat q32)
      have q48 := fun (q34 : Probe) => have q46 := (fun (q35 : Probe) (q36 : NSA.Obj.El (Arr q35.obj q34.obj)) (q37 : NSA.Obj.El q35.obj → NSA.Obj.El q5.Ω) (q38 : Plot q37) => have q39 := (Plot.app (@Bins.legal_loss G κ C (bins G) q35)
        (Plot.app (@legal_V G κ C q5 q35) q38) :); have q40 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C q5) W q35 :); have q41 := (Plot.app (Plot.app (@Ray.legal_val G κ C q5 q35) q40) q38 :); have q42 := (@legal_auto _ _ _
        (@Ray.instAllLegal G κ C q5) Y q35 :); have q43 := (Plot.app (Plot.app (@Ray.legal_val G κ C q5 q35) q42) q38 :); have q44 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C q5) (Stock.X z full) q35 :); have q45 := (Plot.app (Plot.app
        (@Ray.legal_val G κ C q5 q35) q44) q38 :); (Plot.app (Plot.app (Plot.app q39 q41) q43) q45 :) :);
        (@plot_fun q34 (fun i => NSA.Obj.El q5.Ω) (fun i x => Scale.R G) (internalSpace Dyn) q15 (fun i => instLawElInternalSpaceDyn q5.Ω) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i t => Bins.loss (bins G) (W.val t)
           (Y.val t) ((Stock.X z full).val t)) q46 :)
      exact Stat.le (eval_stat q17) (Stat.add q33 (eval_stat q48)) (id q0))); intro; exact Bins.loss_edge ..

set_option maxHeartbeats 4000000 in
/-- Grading hinge estimate; tails at `spark`, error bill uses cube quad gap
(comparison zero). -/
theorem loss_price :
    z.loss U W ≤
      (16 * G.res spark / (bins G).ht) *
      (1/4 * gap U (z.X full) W 0 +
        (bins G).err * ((U.energy + 1) + (W.energy + 1))) +
      2 * smoke U spark + 2 * smoke W spark := by
  rw [z.loss_formula, gap_eq]
  unfold smoke
  (suffices q0 : ∀ (w : NSA.Obj.El T), Bins.loss (bins G) (U.val w) (W.val w) ((X z full).val w) ≤ 16 * Scale.res G spark / Bins.ht (bins G) * (1 / 4 * Flag.quadGap (U.val w) ((X z full).val w) (W.val w) 0 + Bins.err (bins G) * (Flag.pair
     (U.val w) (U.val w) + dim V + (Flag.pair (W.val w) (W.val w) + dim V))) + 2 * Flag.excess (U.val w) 0 (Scale.res G spark) + 2 * Flag.excess (W.val w) 0 (Scale.res G spark) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      have q16 := fun (q1 : Probe) => have q14 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (room T pos).Ω) (q5 : Plot q4) => have q6 := (Plot.app (@Bins.legal_loss G κ C (bins G) q2)
        (Plot.app (@legal_V G κ C (room T pos) q2) q5) :); have q7 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C (room T pos)) U q2 :); have q8 := (Plot.app (@Ray.legal_val G κ C (room T pos) q2) q7 :); have q9 := (@legal_auto _ _ _
        (@Ray.instAllLegal G κ C (room T pos)) W q2 :); have q10 := (Plot.app (@Ray.legal_val G κ C (room T pos) q2) q9 :); have q11 := (Plot.app (Plot.app q6 (Plot.app q8 q5)) (Plot.app q10 q5) :); have q12 := (@legal_auto _ _ _
        (@Ray.instAllLegal G κ C (room T pos)) (X z full) q2 :); have q13 := (Plot.app (@Ray.legal_val G κ C (room T pos) q2) q12 :); (Plot.app q11 (Plot.app q13 q5) :) :);
        (@plot_fun q1 (fun i => NSA.Obj.El (room T pos).Ω) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn (room T pos).Ω) (fun i x =>
           Scale.instLawRWitnessInternalSpaceDyn G) (fun i t => Bins.loss (bins G) (U.val t) (W.val t) ((X z full).val t)) q14 :)
      have q17 := @gap_eq._proof_1 G κ C (room T pos) U (X z full) W 0
      have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
      have q19 := Stat.mul (@Stat.add G κ C _ _ _ _ _ (@Stat.add G κ C _ _ _ _ _ (@Ray.stat_energy G κ C _ U) (@stat_one G κ C _)) (@Stat.add G κ C _ _ _ _ _ (@Ray.stat_energy G κ C _ W) (@stat_one G κ C _))) (Bins.err (bins G))
      have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
      have q21 := Stat.mul (Stat.add (Stat.mul (eval_stat q17) (1 / 4)) q19) (16 * Scale.res G spark / Bins.ht (bins G))
      have q22 := eval_stat (@smoke._proof_1 G κ C (room T pos) U spark)
      have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q24 := eval_stat (@smoke._proof_1 G κ C (room T pos) W spark)
      have q25 := Stat.add (Stat.add q21 (Stat.mul q22 2)) (Stat.mul q24 2)
      exact Stat.le (eval_stat q16) q25 (id q0))); intro t
  apply ((bins G).loss_zero_bound (U t) (W t) (z.X full t) 0 (by (set_option backward.isDefEq.respectTransparency false in
                                                                  rename_i qi1 _ _ _
                                                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                  let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                  let q5 := Q 509200000
                                                                  let q6 := q5⁻¹
                                                                  let q7 := Tropic.Step.one q4
                                                                  have q8 := @Nat.le_of_ble_eq_true (Nat.succ 509200000) 510000000 rfl
                                                                  have q9 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 510000000) q7) (@Iff.refl _) (Q_gap q8)
                                                                  have q10 := Tropic.Step.cmp_link q4 (Scale.v G) (Q 510000000) q7 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                                  let q11 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (Bins.ht (bins G)))
                                                                  let q12 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => tread - Scale.R.val (Scale.res G tread)) fun h => q7)
                                                                                                     (Tropic.fork q4 2 (fun h => q5) (Tropic.fork q4 3 (fun h => q6) fun h => Tropic.Step.cost q4 q5))) (Tropic.fork q4 7 (Tropic.fork q4 5
                                                                    (fun h => Q 510000000) (Tropic.fork q4 6 (fun h => q11) fun h => Scale.R.val (Bins.ht (bins G)))) (Tropic.fork q4 8 (fun h => Tropic.Step.zero q4) (Tropic.fork q4 9
                                                                    (fun h => Tropic.Op.sub q4 (Scale.R.val (Bins.ht (bins G))) (Scale.R.val (Scale.res G tread))) fun h => Scale.R.val (Scale.res G tread)))) }
                                                                  have q13 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q12 1 q7 15 rfl rfl)
                                                                  have q14 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q13) 2
                                                                  have q19 := fun (q15 : Tropic.Good q4 false false q5) => have q16 := (Iff.mpr (Tropic.Step.inv_good q4 q5 q6 rfl false false) q15 :); have q17 := (Iff.mp
                                                                    (Tropic.Step.inv_good q4 q5 q6 rfl true true) (Tropic.Step.of_zero q4 q6 true q16) :);
                                                                    (@Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _)) q17 :)
                                                                  have q20 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q4 q12 2 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q12 3 q6 15 rfl rfl) rfl q19
                                                                  have q21 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q20)
                                                                  have q22 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q4 q12 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q4 q12 2 q5 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                    (@And.right _ _ (@Q_large _))) q10
                                                                  have q23 := Tropic.Mag.plus _ _ _ _ q14 _ (Tropic.Mag.plus _ _ _ _ q21 _ q22)
                                                                  have q25 := fun (q2 : ¬Tropic.Cmp q4 (Scale.v G) q6 q7) => have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 1 q7 15 rfl rfl) _ _
                                                                    (@Tropic.spot_intro q4 _ 3 q6 15 rfl rfl) q2 q10 _ q23 (@Tropic.checked q4 q12 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q24 :)
                                                                  have q26 := Tropic.Op.impApp _ _ (@Scale.res_approx G tread) (Classical.byContradiction q25)
                                                                  have q27 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q7 (tread - Scale.R.val (Scale.res G tread))) (@Iff.refl _) q26
                                                                  have q29 := Tropic.spot_intro q4 q12 0 (tread - Scale.R.val (Scale.res G tread)) 15 rfl rfl
                                                                  have q30 := Tropic.spot_intro q4 q12 10 (Scale.R.val (Scale.res G tread)) 15 rfl rfl
                                                                  have q31 := Tropic.Op.subRow q4 q6 (Scale.R.val (Scale.res G tread))
                                                                  have q32 := Tropic.Lin.radd _ _ _ _ q29 _ _ q30 _ _ (Tropic.spot_intro q4 q12 3 q6 15 rfl rfl) q31
                                                                  have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 9 _ 15 rfl rfl) _ _
                                                                    (@Tropic.spot_intro q4 q12 10 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 7 _ 15 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ q32
                                                                  have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 q11 _ (@Tropic.spot_intro q4 q12 6 q11 15 rfl rfl) _ _
                                                                    (@Tropic.spot_intro q4 q12 7 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 8 _ 15 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ q33
                                                                  have q35 := Tropic.spot_intro q4 q12 8 (Tropic.Step.zero q4) 15 rfl rfl
                                                                  have q36 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q4))
                                                                  have q37 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q34) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q35 q36)
                                                                  have q40 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q4))
                                                                  have q41 := Tropic.spot_intro q4 q12 7 (Scale.R.val (Bins.ht (bins G))) 15 rfl rfl
                                                                  have q53 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ _) (@Iff.mp _ _ (@RTrop.eq G _ _) (@ht G qi1)))
                                                                  have q54 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro q4 q12 9 _ 15 rfl rfl) q53
                                                                  have q59 := fun (q57 : Tropic.Good q4 true true q6) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _
                                                                    (@Q_large _)) (@Iff.mp _ _ (Tropic.Step.inv_good q4 q5 q6 rfl true true) q57)
                                                                  have q65 := fun (q63 : Tropic.Good q4 false false q6) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _
                                                                    (@Q_large _)) (@Iff.mp _ _ (Tropic.Step.inv_good q4 q5 q6 rfl true true) (@Tropic.Step.of_zero q4 q6 _ q63))
                                                                  have q67 := Tropic.spot_intro q4 q12 4 (Tropic.Step.cost q4 q5) 15 rfl rfl
                                                                  have q68 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v G) q5)
                                                                  have q69 := Tropic.Mag.marked _ _ _ _ _ q67 (Tropic.Mag.rightMark _ _ _ _ q68)
                                                                  have q70 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Scale.v G) q5)
                                                                  have q71 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ (Tropic.spot_intro q4 q12 2 q5 15 rfl rfl) _ _ q67 (Tropic.Step.cost_lb q4 q5) q19 q70
                                                                  have q77 := fun (q1 : ¬0 < Bins.ht (bins G)) => have q44 := (fun (q42 : ¬Tropic.Good q4 true true (Scale.R.val (Bins.ht (bins G)))) => have q43 := (Iff.mpr (@RTrop.lt G 0
                                                                    (Bins.ht (bins G))) (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ _) q42) :); (q1 q43 :) :); have q45 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q41 (Classical.byContradiction q44) :);
                                                                    have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q35 q40) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 15 7))) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q12 _ q11 _ (@Tropic.Lin.radd q4 q12 q11 _
                                                                    (Tropic.spot_intro q4 q12 6 q11 15 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 7 _ 15 rfl rfl) _ _ q35 (@Tropic.Op.subRow q4 _ _))) _ q46 :); have q49 := (fun
                                                                    (q39 : ¬Tropic.Good q4 true false q11) => Tropic.Lin.finish q4 q12 true q11 false (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q4 q12 6 q11 15 rfl rfl)
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 15 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) q47 0
                                                                    (@Tropic.checked q4 q12 _ 15 rfl rfl) q39 :); have q51 := (fun (q38 : Tropic.Promo q4 false q6 q11) => Tropic.Step.promo_sign _ _ _ _ q38
                                                                    (Classical.byContradiction q49) :); have q52 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q12 6 q11 15 rfl rfl) q51 :); have q61 := (fun
                                                                    (q28 : ¬Tropic.Promo q4 true q6 (tread - Scale.R.val (Scale.res G tread))) => have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 9)) q54 (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q29 q28) :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 6)) q52 _ q55 :);
                                                                    (Tropic.Lin.finish q4 q12 true q6 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q4 q12 3 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 15 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 10)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 10)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6))
                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q56) 0
                                                                    (@Tropic.checked q4 q12 _ 15 rfl rfl) q59 :) :); have q62 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q61) :); have q66 := (Tropic.Step.cmp_link _
                                                                    (Tropic.Step.two q4) _ _ q62 q65 :); have q72 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ (Tropic.spot_intro q4 q12 3 q6 15 rfl rfl) _ _ q29 q62 q65 q70 :);
                                                                    have q73 := (Tropic.Mag.plus _ _ _ _ q69 _ (Tropic.Mag.plus _ _ _ _ q71 _ q72) :); have q74 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q12 _ _
                                                                    (@Tropic.Mag.ofUnit q4 q12 _ _ (@Tropic.Mag.negUnit q4 q12 _ q13)) _ (@Tropic.Mag.ofUnit q4 q12 _ _ q20)) _ q73 :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                    (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q27 q66 _ q74 (@Tropic.checked q4 q12 _ 15 rfl rfl) :);
                                                                    have q76 := (Tropic.Mag.joinOut _ _ _ _ q75 (@Tropic.Mag.forceOut q4 q12 _ q5 q7 _ (Tropic.spot_intro q4 q12 1 q7 15 rfl rfl) _ _
                                                                    (@Tropic.spot_intro q4 q12 5 _ 15 rfl rfl) q9 q10 _ (@Tropic.Mag.weak q4 q12 _ _ _ _ (@Tropic.spot_intro q4 q12 5 _ 15 rfl rfl) q7 _
                                                                    (Tropic.spot_intro q4 q12 1 q7 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.leftMark q4 _ _ q5 q68)) (@Tropic.checked q4 q12 _ 15 rfl rfl)) :);
                                                                    (Tropic.Mag.finish _ _ q76 :)
                                                                  exact Classical.byContradiction q77))
    (show 0 ≤ G.res spark by (set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 _ _ _
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              let q5 := Q 509300002
                              let q6 := Tropic.Step.one q4
                              have q7 := @Nat.le_of_ble_eq_true (Nat.succ 509300002) 510000000 rfl
                              have q8 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 510000000) q6) (@Iff.refl _) (Q_gap q7)
                              have q9 := Tropic.Step.cmp_link q4 (Scale.v G) (Q 510000000) q6 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
                              let q10 := spark - Scale.R.val (Scale.res G spark)
                              let q11 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q6) fun h => q5)) (Tropic.fork q4 3 (fun h => Q 510000000) (Tropic.fork q4 4
                                (fun h => Tropic.Step.cost q4 q5) fun h => Scale.R.val (Scale.res G spark))) }
                              have q12 := Tropic.spot_intro q4 q11 3 (Q 510000000) 7 rfl rfl
                              have q13 := Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ (Tropic.spot_intro q4 q11 1 q6 7 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.rightMark q4 _ q5 _ (@Tropic.Mag.rootMark q4 _))
                              have q14 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                              have q15 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q6 7 rfl rfl) _ _ q12 q8 q9 _ q13 q14
                              have q18 := fun (q16 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _))
                                (Tropic.Step.of_zero q4 q5 true q16)
                              have q19 := Tropic.spot_intro q4 q11 4 (Tropic.Step.cost q4 q5) 7 rfl rfl
                              have q20 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 q5 (Scale.v G))
                              let q21 := Tropic.Step.two q4
                              have q22 := Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q4 q11 2 q5 7 rfl rfl) _ _ q19 (Tropic.Step.cost_lb q4 q5) q18 q20
                              have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 q11 _ q5 _ (@Tropic.spot_intro q4 q11 4 _ 7 rfl rfl) (@Tropic.Mag.leftMark q4 _ q5 _ (@Tropic.Mag.rootMark q4 _))) _ q22
                              have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q11 _ _ (@Tropic.Mag.ofOne q4 q11 _ (Tropic.spot_intro q4 q11 1 q6 7 rfl rfl))) _ q23
                              have q27 := fun (q2 : ¬Tropic.Cmp q4 (Scale.v G) q5 q6) => have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q6 7 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 q5 7 rfl rfl) q2 q9 _ q24
                                (@Tropic.checked q4 q11 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q15 q25) :)
                              have q28 := Tropic.Op.impApp _ _ (@Scale.res_approx G spark) (Classical.byContradiction q27)
                              have q29 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q6 q10) (@Iff.refl _) q28
                              have q31 := Tropic.spot_intro q4 q11 5 (Scale.R.val (Scale.res G spark)) 7 rfl rfl
                              have q41 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q4 q11 1 q6 7 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 q5 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q9
                              have q43 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                              have q45 := fun (q1 : ¬0 ≤ Scale.res G spark) => have q33 := (fun (q32 : Tropic.Good q4 true false (Scale.R.val (Scale.res G spark))) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) q32) :);
                                have q34 := (Tropic.Lin.ofGood q4 q11 true q5 true (Scale.R.val (Scale.res G spark)) (Tropic.Pack.spot (Nat.pow 7 5)) q31 (Tropic.Step.sign_cover _ _ q33) :); have q39 := (fun
                                (q30 : ¬Tropic.Promo q4 true q5 q10) => have q35 := (Tropic.Lin.ofNotPromo q4 q11 q5 true q10 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.spot_intro q4 q11 0 q10 7 rfl rfl) q30 :);
                                have q36 := (Tropic.Lin.plus q4 q11 true q5 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5))) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _
                                (@Tropic.Lin.ofZero q4 q11 _ q5 _ (@Tropic.Lin.radd q4 q11 q10 _ (@Tropic.spot_intro q4 q11 0 q10 7 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 5 _ 7 rfl rfl) q5 _ (Tropic.spot_intro q4 q11 2 q5 7 rfl rfl)
                                (@Tropic.Op.subRow q4 q5 _))) _ q36 :); (Tropic.Lin.finish q4 q11 true q5 true (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q4 q11 2 q5 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5))) (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 7 0))))) q37 0 (@Tropic.checked q4 q11 _ 7 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _))) :) :);
                                have q40 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q39) :); have q42 := (Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q4 q11 2 q5 7 rfl rfl) _ _
                                (Tropic.spot_intro q4 q11 0 q10 7 rfl rfl) q40 q18 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q10 7 rfl rfl) _ _
                                (Tropic.spot_intro q4 q11 1 q6 7 rfl rfl) q29 (Tropic.Step.cmp_link _ q21 _ _ q40 q18) _ (Tropic.Mag.plus _ _ _ _ q41 _ q42) q43 :); (Tropic.Mag.finish _ _ q44 :)
                              exact Classical.byContradiction q45))).trans
  rw [← mul_div_assoc, ← div_mul_eq_mul_div, Bins.bill]
  have d (F : (room T pos).Ray) : (F t).d₁ 0 ≤ (F t).pair (F t) + V.dim := by
    (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → |x - 0| ≤ x * x + 1 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3
        let q1 := F.val t
        let q2 := stageOf q1 q1
        have q3 := @Stage.Eval.zero G κ C ((room T pos).V t) q1 q1 q2
        have q4 := Stage.Eval.d₁ (@Stage.Eval.x G κ C ((room T pos).V t) q1 q1 q2) q3
        have q5 := Stage.Eval.pair (@Stage.Eval.x G κ C ((room T pos).V t) q1 q1 q2) (@Stage.Eval.x G κ C ((room T pos).V t) q1 q1 q2)
        have q6 := Stage.Val.add q5 (@Stage.dim G κ C ((room T pos).V t) q1 q1 q2)
        exact Stage.finish _ (Stage.le q4 q6) q0)); intro x; intros
    rw [sub_zero]; exact abs_le.mpr ⟨by nlinarith [sq_nonneg (2*x+1)],by nlinarith [sq_nonneg (2*x-1)]⟩
  rw [div_eq_inv_mul _ (4:G.R), one_div]
  gcongr
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _ _
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
     let q3 := Scale.res G spark
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Q 509300002
     let q8 := Tropic.Step.one q6
     have q9 := @Nat.le_of_ble_eq_true (Nat.succ 509300002) 510000000 rfl
     have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Q 510000000) q8) (@Iff.refl _) (Q_gap q9)
     have q11 := Tropic.Step.cmp_link q6 (Scale.v G) (Q 510000000) q8 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q10)
     let q12 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 16) (Scale.R.val q3)
     let q13 := Scale.R.val (Bins.ht (bins G))
     let q14 := Q 509200000
     let q15 := q14⁻¹
     let q16 := Scale.R.val (16 * q3) / q13
     let q17 : (Tropic.Basis q6) := { base := 99, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => spark - Scale.R.val q3) (Tropic.fork q6 1 (fun h => q8) fun h => q7)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                        Q 510000000) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => q12) fun h => Scale.R.val q3))) (Tropic.fork q6 10 (Tropic.fork q6 8 (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 q13
       (Scale.R.val (Scale.res G tread))) fun h => Scale.R.val (Scale.res G tread)) (Tropic.fork q6 9 (fun h => q13) fun h => tread - Scale.R.val (Scale.res G tread))) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => q15) fun h =>
       Tropic.Op.inv q6 q13) (Tropic.fork q6 13 (fun h => q16) fun h => q14))) }
     have q18 := Tropic.spot_intro q6 q17 3 (Q 510000000) 99 rfl rfl
     have q19 := Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q6 q17 1 q8 99 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.rightMark q6 _ q7 _ (@Tropic.Mag.rootMark q6 _))
     have q20 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 99 3))))) 99 rfl rfl
     have q21 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q8 99 rfl rfl) _ _ q18 q10 q11 _ q19 q20
     have q22 := @Nat.le_of_ble_eq_true (Nat.succ 509200000) 509300002 rfl
     have q23 := @Iff.mp _ (¬Tropic.Cmp q6 q14 q7 q8) (@Iff.refl _) (Q_gap q22)
     let q24 := Tropic.Step.two q6
     have q25 := Tropic.spot_intro q6 q17 4 (Tropic.Step.cost q6 q7) 99 rfl rfl
     have q26 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q7 (Scale.v G))
     have q27 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q6 q17 2 q7 99 rfl rfl) _ _ q25 (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q23) q26
     have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q17 _ q7 _ (@Tropic.spot_intro q6 q17 4 _ 99 rfl rfl) (@Tropic.Mag.leftMark q6 _ q7 _ (@Tropic.Mag.rootMark q6 _))) _ q27
     have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q17 _ _ (@Tropic.Mag.ofOne q6 q17 _ (Tropic.spot_intro q6 q17 1 q8 99 rfl rfl))) _ q28
     have q32 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q7 q8) => have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q8 99 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q7 99 rfl rfl) q4 q11 _ q29
       (@Tropic.checked q6 q17 _ 99 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q21 q30) :)
     have q33 := Tropic.Op.impApp _ _ (@Scale.res_approx G spark) (Classical.byContradiction q32)
     have q34 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q8 (spark - Scale.R.val q3)) (@Iff.refl _) q33
     have q36 := Tropic.spot_intro q6 q17 6 (Scale.R.val q3) 99 rfl rfl
     have q37 := Tropic.Op.scaleMul q6 16 (Scale.R.val q3) q12 1 16 rfl (Tropic.Op.castRow q6 16)
     have q38 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q17 5 q12 99 rfl rfl) _ _ q36 _ _ q37
     have q39 := Tropic.Lin.rzPlus _ _ _ q38 _ (@Tropic.Lin.rzTimes q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 0 _ 99 rfl rfl) _ _ q36 q7 _ (Tropic.spot_intro q6 q17 2 q7 99 rfl rfl) (@Tropic.Op.subRow q6 q7 _)) 16)
     have q41 := Tropic.spot_intro q6 q17 10 (tread - Scale.R.val (Scale.res G tread)) 99 rfl rfl
     have q43 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q17 1 q8 99 rfl rfl)
     have q44 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q43) 2
     have q49 := fun (q45 : Tropic.Good q6 false false q14) => have q46 := (Iff.mpr (Tropic.Step.inv_good q6 q14 q15 rfl false false) q45 :); have q47 := (Iff.mp (Tropic.Step.inv_good q6 q14 q15 rfl true true)
       (Tropic.Step.of_zero q6 q15 true q46) :); (@Iff.mp (0 < q14) (¬Tropic.Good q6 true true q14) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q14) (@And.left _ _ (@Q_large _)) q47 :)
     have q50 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q17 14 q14 99 rfl rfl) _ _ (Tropic.spot_intro q6 q17 11 q15 99 rfl rfl) rfl q49
     have q51 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q50)
     have q52 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q17 1 q8 99 rfl rfl) _ _ (Tropic.spot_intro q6 q17 14 q14 99 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q11
     have q53 := Tropic.Mag.plus _ _ _ _ q44 _ (Tropic.Mag.plus _ _ _ _ q51 _ q52)
     have q55 := fun (q42 : ¬Tropic.Cmp q6 (Scale.v G) q15 q8) => have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q8 99 rfl rfl) _ _ (Tropic.spot_intro q6 q17 11 q15 99 rfl rfl) q42 q11 _ q53
       (@Tropic.checked q6 q17 _ 99 rfl rfl) :); (Tropic.Mag.finish _ _ q54 :)
     have q56 := Tropic.Op.impApp _ _ (@Scale.res_approx G tread) (Classical.byContradiction q55)
     have q57 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q8 (tread - Scale.R.val (Scale.res G tread))) (@Iff.refl _) q56
     have q59 := Tropic.spot_intro q6 q17 8 (Scale.R.val (Scale.res G tread)) 99 rfl rfl
     have q60 := Tropic.Op.subRow q6 q15 (Scale.R.val (Scale.res G tread))
     have q61 := Tropic.Lin.radd _ _ _ _ q41 _ _ q59 _ _ (Tropic.spot_intro q6 q17 11 q15 99 rfl rfl) q60
     have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 7 _ 99 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 8 _ 99 rfl rfl) q13 _ (Tropic.spot_intro q6 q17 9 q13 99 rfl rfl)
       (@Tropic.Op.subRow q6 q13 _))) _ q61
     have q63 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q13 _) (@Iff.mp _ _ (@RTrop.eq G _ _) (@ht G qi1)))
     have q64 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q6 q17 7 _ 99 rfl rfl) q63
     have q65 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q62) (Tropic.Pack.spot (Nat.pow 99 7)) q64
     have q68 := fun (q66 : ¬Tropic.Good q6 true false q15) => @Iff.mp (0 < q14) (¬Tropic.Good q6 true true q14) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q14) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
       (Tropic.Step.inv_good q6 q14 q15 rfl true true) (@Tropic.Step.sign_cover q6 q15 q66))
     have q69 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q6 q17 11 q15 99 rfl rfl) (Classical.byContradiction q68)
     have q82 := Tropic.Step.inv_good q6 q13 (Tropic.Op.inv q6 q13) rfl false false
     have q86 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q43)
     have q87 := Tropic.spot_intro q6 q17 12 (Tropic.Op.inv q6 q13) 99 rfl rfl
     have q97 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q17 1 q8 99 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q7 99 rfl rfl) q23 q11
     have q104 := Tropic.spot_intro q6 q17 0 (spark - Scale.R.val q3) 99 rfl rfl
     have q113 := fun (q1 : ¬0 ≤ 16 * q3 / Bins.ht (bins G)) => have q85 := (fun (q81 : Tropic.Good q6 false false q13) => have q83 := (Tropic.Step.prod_right _ q12 _ q16 (Tropic.Op.divRow q6 q12 q13) (Iff.mpr q82 q81) :);
       have q84 := (@Iff.mpr _ (Tropic.Good q6 true false q16) (@RTrop.le G 0 (16 * q3 / Bins.ht (bins G))) (Tropic.Step.of_zero q6 q16 false q83) :); (q1 q84 :) :); have q88 := (Tropic.Mag.ofInv _ _ _ _
       (Tropic.spot_intro q6 q17 9 q13 99 rfl rfl) _ _ q87 rfl q85 :); have q91 := (fun (q89 : Tropic.Good q6 false false q16) => have q90 := (@Iff.mpr _ (Tropic.Good q6 true false q16) (@RTrop.le G 0 (16 * q3 / Bins.ht (bins G)))
       (Tropic.Step.of_zero q6 q16 false q89) :); (q1 q90 :) :); have q92 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q17 5 q12 99 rfl rfl) _ _ q87 _ _ (Tropic.spot_intro q6 q17 13 q16 99 rfl rfl)
       (Tropic.Op.divRow q6 q12 q13) q91 :); have q93 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q92) :); have q94 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q88 :); have q95 := (Tropic.Mag.plus _ _ _ _ q86 _
       (Tropic.Mag.plus _ _ _ _ q94 _ q93) :); have q96 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 13 q16 99 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q8 99 rfl rfl) (@Scale.R.mod G (16 * q3 / Bins.ht (bins G))) q91
       (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q102 := (fun (q40 : Tropic.Promo q6 true q7 q12) => have q74 := (fun (q72 : ¬Tropic.Good q6 true false q12) => Tropic.Step.promo_sign _ _ _ _ q40 (Tropic.Step.sign_cover _ _ q72) :);
       have q77 := (fun (q71 : Tropic.Good q6 true false q13) => have q75 := (Tropic.Step.prod_sign q6 q12 (Tropic.Op.inv q6 q13) q16 (Tropic.Op.divRow q6 q12 q13) false false (Classical.byContradiction q74) (@Iff.mpr _ _
       (@Tropic.Step.inv_good q6 q13 _ rfl _ _) q71) :); have q76 := (@Iff.mpr _ (Tropic.Good q6 true false q16) (@RTrop.le G 0 (16 * q3 / Bins.ht (bins G))) q75 :); (q1 q76 :) :); have q79 := (fun (q58 : ¬Tropic.Promo q6 true q13
       (tread - Scale.R.val (Scale.res G tread))) => have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 99 11)) q69 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 10))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q41 q58) :);
       (Tropic.Lin.finish q6 q17 true q13 false (Tropic.Pack.spot (Nat.pow 99 9)) (Tropic.spot_intro q6 q17 9 q13 99 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 99 7)) (Tropic.Pack.spot (Nat.pow 99 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 10)) (Tropic.Pack.spot (Nat.pow 99 8)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 11))))) (Tropic.Pack.spot (Nat.pow 99 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 10)))))
       (Tropic.Lin.plus _ _ _ _ _ q65 _ q70) 0 (@Tropic.checked q6 q17 _ 99 rfl rfl) q77 :) :); have q80 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q79) :); have q98 := (Tropic.Mag.weak _ _ _ q24 _ _
       (Tropic.spot_intro q6 q17 2 q7 99 rfl rfl) _ _ (Tropic.spot_intro q6 q17 5 q12 99 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q40) (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.twoMark q6 (Scale.v G)) :);
       have q99 := (Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q6 q17 9 q13 99 rfl rfl) _ _ q41 q80 q85 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q100 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q96 _ q97) _
       (Tropic.Mag.plus _ _ _ _ q98 _ q99) :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ (Tropic.spot_intro q6 q17 1 q8 99 rfl rfl) q57 (Tropic.Step.cmp_link _ q24 _ _ q80 q85) _ (Tropic.Mag.plus _ _ _ _ q95 _ q100)
       (@Tropic.checked q6 q17 _ 99 rfl rfl) :); (Tropic.Mag.finish _ _ q101 :) :); have q103 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 5 q12 99 rfl rfl) q102 :); have q109 := (fun (q35 : ¬Tropic.Promo q6 true q7
       (spark - Scale.R.val q3)) => have q105 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q104 q35) 16 :); have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 99 5))) q103 _ q105 :); have q107 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q39) _ q106 :); (Tropic.Lin.finish q6 q17 true q7 true (Tropic.Pack.spot (Nat.pow 99 2))
       (Tropic.spot_intro q6 q17 2 q7 99 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 99 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 99 6)) 16)))
       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 0)) (Tropic.Pack.spot (Nat.pow 99 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 2)))) 16)) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 99 5))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 0))) 16))) q107 15 (@Tropic.checked q6 q17 _ 99 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q7) (@And.left _ _
       (@Q_large _))) :) :); have q110 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q109) :); have q111 := (Tropic.Step.cmp_link _ q24 _ _ q110 (Tropic.Step.cmp_z _ _ _ _ q23) :);
       have q112 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 99 rfl rfl) q34 q111 _ (@Tropic.Mag.plus q6 q17 _ _ q97 _ (@Tropic.Mag.weak q6 q17 _ q24 q7 _
       (Tropic.spot_intro q6 q17 2 q7 99 rfl rfl) _ _ q104 q110 (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.twoMark q6 (Scale.v G)))) (@Tropic.checked q6 q17 _ 99 rfl rfl) :); (Tropic.Mag.finish _ _ q112 :)
     exact Classical.byContradiction q113)
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _ _
     let q2 : (Hy ℝ) := hnatCast breadth
     let q3 := tread / q2
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Tropic.Step.one q6
     have q8 := @Nat.le_of_ble_eq_true (Nat.succ 509600000) 510000000 rfl
     let q9 := Q 509600000
     have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q9 (Q 510000000) q7) (@Iff.refl _) (Q_gap q8)
     have q11 := Tropic.Step.cmp_link q6 (Scale.v G) (Q 510000000) q7 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q10)
     let q12 := q3 - Scale.R.val (Scale.res G q3)
     let q13 := Scale.R.val (Bins.err (bins G))
     let q14 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q13
     let q15 := Q 509200000
     let q16 := q15⁻¹
     let q17 := Tropic.Op.inv q6 q2
     let q18 := Tropic.Step.zero q6
     let q19 : (Tropic.Basis q6) := { base := 19, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q12) (Tropic.fork q6 1 (fun h => q7) fun h => q14)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q13) fun h => q3)
                                        (Tropic.fork q6 5 (fun h => q15) fun h => q16))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q2) (Tropic.fork q6 8 (fun h => q17) fun h => q9)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h =>
       Tropic.Op.sub q6 q2 q9) fun h => Tropic.Op.sub q6 q13 (Scale.R.val (Scale.res G q3))) (Tropic.fork q6 12 (fun h => Scale.R.val (Scale.res G q3)) fun h => q18))) }
     have q20 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q19 1 q7 19 rfl rfl)
     have q21 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q20) 3
     have q26 := fun (q22 : Tropic.Good q6 false false q15) => have q23 := (Iff.mpr (Tropic.Step.inv_good q6 q15 q16 rfl false false) q22 :); have q24 := (Iff.mp (Tropic.Step.inv_good q6 q15 q16 rfl true true)
       (Tropic.Step.of_zero q6 q16 true q23) :); (@Iff.mp (0 < q15) (¬Tropic.Good q6 true true q15) (Tropic.Op.ltNot q6 q18 q15) (@And.left _ _ (@Q_large _)) q24 :)
     have q27 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q19 5 q15 19 rfl rfl) _ _ (Tropic.spot_intro q6 q19 6 q16 19 rfl rfl) rfl q26
     have q28 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q27)
     let q30 := Tropic.Step.two q6
     have q31 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 10 _ 19 rfl rfl) q9 _ (Tropic.spot_intro q6 q19 9 q9 19 rfl rfl) q2 _
       (Tropic.spot_intro q6 q19 7 q2 19 rfl rfl) (@Tropic.Op.subRow q6 q2 q9)))
     have q33 := Tropic.spot_intro q6 q19 10 (Tropic.Op.sub q6 q2 q9) 19 rfl rfl
     have q34 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 q9) (@QN_cast _))
     have q37 := fun (q29 : ¬Tropic.Cmp q6 q30 q9 q2) => have q32 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q19 7 q2 19 rfl rfl) q29 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 19 7))) q32 (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q33 q34) :);
       (Tropic.Lin.finish q6 q19 true q9 true (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q6 q19 9 q9 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10))
          (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.spot (Nat.pow 19 10))))
          (Tropic.Lin.plus _ _ _ _ _ q31 _ q35) 0 (@Tropic.checked q6 q19 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 q18 q9) (@And.left _ _ (@Q_large _))) :)
     have q38 := @Nat.le_of_ble_eq_true (Nat.succ 509200000) 509600000 rfl
     have q39 := @Iff.mp _ (¬Tropic.Cmp q6 q15 q9 q7) (@Iff.refl _) (Q_gap q38)
     have q40 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q39)
     have q41 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q19 7 q2 19 rfl rfl) _ _ (Tropic.spot_intro q6 q19 8 q17 19 rfl rfl) rfl q40
     have q42 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q41)
     have q43 := Tropic.Mag.plus _ _ _ _ q21 _ (Tropic.Mag.plus _ _ _ _ q28 _ q42)
     have q46 := fun (q44 : Tropic.Good q6 false false q16) => @Iff.mp (0 < q15) (¬Tropic.Good q6 true true q15) (Tropic.Op.ltNot q6 q18 q15) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (Tropic.Step.inv_good q6 q15 q16 rfl true true)
       (@Tropic.Step.of_zero q6 q16 _ q44))
     have q49 := fun (q47 : Tropic.Good q6 false false q17) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q39) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q2 q17 rfl _ _) q47)
     have q50 := Tropic.Step.prod_nz q6 q16 q17 q3 (Tropic.Op.divRow q6 q16 q2) q46 q49
     have q51 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q19 6 q16 19 rfl rfl) _ _ (Tropic.spot_intro q6 q19 8 q17 19 rfl rfl) _ _ (Tropic.spot_intro q6 q19 4 q3 19 rfl rfl) (Tropic.Op.divRow q6 q16 q2) q50
     have q52 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q19 1 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q19 5 q15 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q11
     have q53 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q51
     have q54 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q19 1 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q19 9 q9 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q11
     have q55 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 9 q9 19 rfl rfl) _ _ (Tropic.spot_intro q6 q19 7 q2 19 rfl rfl) (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.twoMark q6 (Scale.v G))
     have q56 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q53 _ q52) _ (Tropic.Mag.plus _ _ _ _ q54 _ q55)
     have q58 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q3 q7) => have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q7 19 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 q3 19 rfl rfl) q4 q11 _
       (Tropic.Mag.plus _ _ _ _ q43 _ q56) (@Tropic.checked q6 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q57 :)
     have q59 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q58)
     have q60 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q12) (@Iff.refl _) q59
     have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 11 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 12 _ 19 rfl rfl) q13 _ (Tropic.spot_intro q6 q19 3 q13 19 rfl rfl)
       (@Tropic.Op.subRow q6 q13 _))) _ (@Tropic.Lin.radd q6 q19 q12 _ (@Tropic.spot_intro q6 q19 0 q12 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 12 _ 19 rfl rfl) q3 _ (Tropic.spot_intro q6 q19 4 q3 19 rfl rfl) (@Tropic.Op.subRow q6 q3 _))
     have q63 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q13 _) (@Iff.mp _ _ (@RTrop.eq G _ _) (@err G qi1)))
     have q64 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q6 q19 11 _ 19 rfl rfl) q63
     have q65 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q62) (Tropic.Pack.spot (Nat.pow 19 11)) q64
     have q68 := fun (q66 : ¬Tropic.Good q6 true false q16) => @Iff.mp (0 < q15) (¬Tropic.Good q6 true true q15) (Tropic.Op.ltNot q6 q18 q15) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (Tropic.Step.inv_good q6 q15 q16 rfl true true)
       (@Tropic.Step.sign_cover q6 q16 q66))
     have q69 := Tropic.Step.prod_sign q6 q16 q17 q3 (Tropic.Op.divRow q6 q16 q2) false false (Classical.byContradiction q68) (@Iff.mpr _ _ (@Tropic.Step.inv_good q6 q2 q17 rfl _ _) (@trop_hnatCast _))
     have q70 := Tropic.Lin.ofGood _ _ _ q13 false _ _ (Tropic.spot_intro q6 q19 4 q3 19 rfl rfl) q69
     have q82 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q13))
     have q93 := Tropic.Lin.ofZero _ _ false q14 _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 q14 _ (Tropic.spot_intro q6 q19 2 q14 19 rfl rfl) q13 _ (Tropic.spot_intro q6 q19 3 q13 19 rfl rfl) q18 _
       (@Tropic.spot_intro q6 q19 13 q18 19 rfl rfl) (@Tropic.Op.subRow q6 q18 q13)))
     have q94 := Tropic.Lin.ofGood _ _ false q14 true _ _ (Tropic.spot_intro q6 q19 13 q18 19 rfl rfl) rfl
     have q102 := Tropic.checked q6 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))))) 19 rfl rfl
     have q104 := fun (q1 : ¬0 ≤ Bins.err (bins G)) => have q74 := (fun (q73 : Tropic.Good q6 true false q13) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) q73) :); have q76 := (fun (q61 : ¬Tropic.Promo q6 true q13 q12) =>
       have q71 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q12 19 rfl rfl) q61 :); have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 4)) q70 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 19 0))) q71 :); (Tropic.Lin.finish q6 q19 true q13 false (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q6 q19 3 q13 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot
       (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))))
       (Tropic.Lin.plus _ _ _ _ _ q65 _ q72) 0 (@Tropic.checked q6 q19 _ 19 rfl rfl) q74 :) :); have q77 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q76) :); have q80 := (fun (q78 : Tropic.Good q6 false false q13) =>
       have q79 := (@Iff.mpr _ (Tropic.Good q6 true false q13) (@RTrop.le G 0 (Bins.err (bins G))) (Tropic.Step.of_zero q6 q13 false q78) :); (q1 q79 :) :); have q86 := (fun (q83 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q13) =>
       have q84 := (Tropic.Step.of_zero q6 q13 false (@Iff.mp _ _ (@Tropic.Op.eqZero q6 q13) q83) :); have q85 := (@Iff.mpr _ (Tropic.Good q6 true false q13) (@RTrop.le G 0 (Bins.err (bins G))) q84 :); (q1 q85 :) :);
       have q87 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 (Bins.err (bins G))) (Iff.mpr q82 q86) :); have q89 := (fun (q81 : ¬Tropic.Cmp q6 (Scale.v G) q7 q14) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q14) (@Iff.refl _) q87 (@Iff.mpr _ _
       (@Iff.refl _) q81) :); have q90 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q19 2 q14 19 rfl rfl) (Classical.byContradiction q89) q11 (Tropic.Mag.rootMark q6 (Scale.v G)) :);
       have q91 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q6 q19 3 q13 19 rfl rfl) _ _ (Tropic.spot_intro q6 q19 0 q12 19 rfl rfl) q77 q80 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q97 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q89) q11 :); have q99 := (fun (q92 : ¬Tropic.Cmp q6 q30 q14 q13) => have q95 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q19 3 q13 19 rfl rfl) q92 :);
       have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) q94 (Tropic.Pack.spot (Nat.pow 19 3)) q95 :); (Tropic.Lin.finish q6 q19 false q14 true (Tropic.Pack.spot (Nat.pow 19 2))
       (Tropic.spot_intro q6 q19 2 q14 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 19 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Lin.plus _ _ _ _ _ q93 _ q96) 0 (@Tropic.checked q6 q19 _ 19 rfl rfl) q97 :) :);
       have q100 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 2 q14 19 rfl rfl) _ _ (Tropic.spot_intro q6 q19 3 q13 19 rfl rfl) (Classical.byContradiction q99) q97 (Tropic.Mag.twoMark q6 (Scale.v G)) :);
       have q101 := (Tropic.Mag.plus _ _ _ _ q90 _ (Tropic.Mag.plus _ _ _ _ q91 _ q100) :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q12 19 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q7 19 rfl rfl) q60
       (Tropic.Step.cmp_link _ q30 _ _ q77 q80) _ q101 q102 :); (Tropic.Mag.finish _ _ q103 :)
     exact Classical.byContradiction q104)
  · exact d U
  · exact d W

set_option maxHeartbeats 4000000 in
/-- Preserve distances through ruby between antipodes. -/
theorem light_pair (a) :
    z.loss (z.X a) (z.X (oppSet a)) ≺ₐ[ruby G] 1 := by
  have r : Rect a full (oppSet a) ∅ := by simpa [full] using rect_oppSet a full
  have h := (z.thin r).cheap
  rw [z.empty] at h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @instHFiniteProdObj _ _ (@instHFiniteFixedOfFinite _ Bool.instFinite) (instHFiniteHFin N)
   let q3 := X z (oppSet a)
   let q4 := loss z (X z a) q3
   have q5 := @Nat.le_of_ble_eq_true (Nat.succ 509600000) 509999900 rfl
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Q 509600000
   let q9 := Tropic.Step.one q7
   have q10 := @Iff.mp _ (¬Tropic.Cmp q7 q8 (Q 509999900) q9) (@Iff.refl _) (Q_gap q5)
   let q11 := Scale.v locTier
   have q12 := Tropic.Step.cmp_link q7 q11 (Q 509999900) q9 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
   have q13 := @Nat.le_of_ble_eq_true (Nat.succ 509999900) 510000000 rfl
   have q14 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 509999900) (Q 510000000) q9) (@Iff.refl _) (Q_gap q13)
   let q15 := Q 506000000
   let q16 := Scale.R.val (Scale.res G q15)
   let q17 := q15 - q16
   let q18 := Tropic.Step.cost q7 q16
   let q19 := Q 509200000
   let q20 := Q 509300000
   let q21 := Q 509300002
   let q22 := Scale.R.val (Scale.res G q20)
   let q23 := Tropic.Step.cost q7 q22
   let q24 := Scale.R.val q4
   let q25 := Scale.R.val (Bins.ht (bins G))
   let q26 := Tropic.Op.inv q7 q25
   have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
   let q28 := Scale.R.val (Scale.res G spark)
   let q29 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 16) q28
   let q30 := Scale.R.val (16 * Scale.res G spark) / q25
   let q31 := Scale.R.val (Bins.err (bins G))
   let q32 := Ray.energy q3
   let q33 := Scale.R.val (Ray.energy (X z a) + 1) + Scale.R.val (q32 + 1)
   let q34 := Ray.energy (X z a) + 1 + (q32 + 1)
   let q35 := q31 * Scale.R.val q34
   have q36 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q37 := gap (X z a) (X z full) q3 0
   let q38 := 1 / 4 * q37
   let q39 := Bins.err (bins G) * q34
   let q40 := Scale.R.val q38 + Scale.R.val q39
   let q41 := 16 * Scale.res G spark / Bins.ht (bins G)
   let q42 := q38 + q39
   let q43 := Scale.R.val q41 * Scale.R.val q42
   let q44 : (Hy ℝ) := hnatCast breadth
   let q45 := Tropic.Op.inv q7 q44
   let q46 := q19⁻¹
   let q47 := tread / q44
   let q48 := q20 - q22
   let q49 := smoke (X z a) spark
   let q50 := Scale.R.val q49
   let q51 := Scale.R.val (smoke q3 spark)
   let q52 := Tropic.Step.cost q7 q11
   let q53 := Scale.R.val (Scale.res G q11)
   let q54 := Scale.R.val q37
   let q55 := q11 - q53
   let q56 := tread - Scale.R.val (Scale.res G tread)
   let q57 := spark - q28
   let q58 := Scale.R.val (Ray.energy (X z a))
   let q59 := Scale.R.val q32
   let q60 := Scale.R.val (Scale.res G q47)
   let q61 := q47 - q60
   have q62 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                         (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                         Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                         Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                         fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                         q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 1 (Q 510000000) 43 rfl rfl
   have q63 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                         (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                         Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                         Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                         fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                         q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 0 q9 43 rfl rfl
   let q64 := Tropic.Step.two q7
   let q65 := Tropic.Mag.join q7 q64 (Scale.v G)
   have q66 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q65)
   have q67 := Tropic.Mag.weak _ _ _ _ _ _ q62 _ _ q63 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) q66
   have q68 := @Iff.mp _ (¬Tropic.Cmp q7 q64 (Q 510000000) q9) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q69 := Tropic.checked q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                      (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h => Tropic.Step.cost q7 q20))
                                      (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 q8)
                                      (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15) fun h => q23)))
                                      (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h => q30)))))
                                      (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40) (Tropic.fork q7 28 (fun h =>
     q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h => q50)))) (Tropic.fork q7 41
     (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54))) (Tropic.fork q7 44
     (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))))) 43 rfl rfl
   have q70 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q62 q68 q12 _ q67 q69
   have q72 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q64 q15) q19) q20) q21) q8) (Q 509999900)) (Scale.v G))
   have q73 := Tropic.Mag.weak _ _ _ _ _ _ q62 _ _ q63 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.rightMark _ _ _ _ q72)
   have q74 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q62 q68 q12 _ q73 q69
   have q75 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 _ _ q8 (@Tropic.Mag.leftMark q7 _ _ _ (@Tropic.Mag.leftMark q7 _ _ _ q72)))
   have q76 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q75)
   have q77 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                         (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                         Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                         Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                         fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                         q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 6 (Tropic.Step.cost q7 q19) 43 rfl rfl
   have q78 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509200000 rfl
   have q79 := @Iff.mp _ (¬Tropic.Cmp q7 q15 q19 q9) (@Iff.refl _) (Q_gap q78)
   have q80 := Tropic.Mag.weak _ _ _ q64 _ _ (@Tropic.spot_intro q7 _ 5 q19 43 rfl rfl) _ _ q77 (Tropic.Step.cost_lb q7 q19) (Tropic.Step.cmp_z _ _ _ _ q79) (@Tropic.Mag.leftMark q7 _ q64 q15 (@Tropic.Mag.leftMark q7 _ _ q19
     (Tropic.Mag.leftMark _ _ _ _ q75)))
   have q81 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q77 q76) _ q80
   have q82 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ q81
   have q83 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                         (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                         Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                         Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                         fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                         q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 5 q19 43 rfl rfl
   have q84 := Tropic.checked q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                      (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h => Tropic.Step.cost q7 q20))
                                      (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 q8)
                                      (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15) fun h => q23)))
                                      (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h => q30)))))
                                      (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40) (Tropic.fork q7 28 (fun h =>
     q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h => q50)))) (Tropic.fork q7 41
     (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54))) (Tropic.fork q7 44
     (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))))))) 43 rfl rfl
   have q85 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q83 q79 q12 _ q82 q84
   have q86 := @Nat.le_of_ble_eq_true (Nat.succ 509200000) 509300000 rfl
   have q87 := @Iff.mp _ (¬Tropic.Cmp q7 q19 q20 q9) (@Iff.refl _) (Q_gap q86)
   have q88 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                         (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                         Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                         Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                         fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                         q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 7 q20 43 rfl rfl
   have q89 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                         (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                         Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                         Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                         fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                         q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 8 (Tropic.Step.cost q7 q20) 43 rfl rfl
   have q90 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 _ _ q19 (Tropic.Mag.leftMark _ _ _ _ q75))
   have q91 := Tropic.Mag.weak _ _ _ q64 _ _ q88 _ _ q89 (Tropic.Step.cost_lb q7 q20) (Tropic.Step.cmp_z _ _ _ _ q87) q90
   have q92 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ q20 _ (@Tropic.spot_intro q7 _ 8 _ 43 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q20 q75)) _ q91
   have q93 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ q92
   have q94 := Tropic.checked q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                      (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h => Tropic.Step.cost q7 q20))
                                      (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 q8)
                                      (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15) fun h => q23)))
                                      (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h => q30)))))
                                      (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40) (Tropic.fork q7 28 (fun h =>
     q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h => q50)))) (Tropic.fork q7 41
     (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54))) (Tropic.fork q7 44
     (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))))))) 43 rfl rfl
   have q95 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q88 q87 q12 _ q93 q94
   have q96 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q74 q85) q95
   have q97 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 _ _ q8 (@Tropic.Mag.leftMark q7 _ _ _ (@Tropic.Mag.leftMark q7 _ _ _ q72)))
   have q98 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                         (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                         Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                         Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                         fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                         q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 10 (Tropic.Step.cost q7 q21) 43 rfl rfl
   have q99 := @Nat.le_of_ble_eq_true (Nat.succ 509300000) 509300002 rfl
   have q100 := @Iff.mp _ (¬Tropic.Cmp q7 q20 q21 q9) (@Iff.refl _) (Q_gap q99)
   have q101 := Tropic.Mag.weak _ _ _ q64 _ _ (@Tropic.spot_intro q7 _ 9 q21 43 rfl rfl) _ _ q98 (Tropic.Step.cost_lb q7 q21) (Tropic.Step.cmp_z _ _ _ _ q100) q90
   have q102 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q98 q97) _ q101
   have q103 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ q102
   have q104 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                          (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                          Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                          Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                          fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                          q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 9 q21 43 rfl rfl
   have q105 := Tropic.checked q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                       (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                       Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                       Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                       fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                       q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40) (Tropic.fork q7 28
     (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h => q50))))
     (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))))))) 43 rfl rfl
   have q106 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q104 q100 q12 _ q103 q105
   have q107 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                          (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                          Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                          Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                          fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                          q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 12 (Tropic.Step.cost q7 q8) 43 rfl rfl
   have q108 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 _ _ _ (@Tropic.Mag.leftMark q7 _ _ _ q72))
   have q109 := @Nat.le_of_ble_eq_true (Nat.succ 509300002) 509600000 rfl
   have q110 := @Iff.mp _ (¬Tropic.Cmp q7 q21 q8 q9) (@Iff.refl _) (Q_gap q109)
   have q111 := Tropic.Mag.weak _ _ _ q64 _ _ (@Tropic.spot_intro q7 _ 11 q8 43 rfl rfl) _ _ q107 (Tropic.Step.cost_lb q7 q8) (Tropic.Step.cmp_z _ _ _ _ q110) q90
   have q112 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q107 q108) _ q111
   have q113 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ q112
   have q114 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                          (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                          Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                          Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                          fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                          q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 11 q8 43 rfl rfl
   have q115 := Tropic.checked q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                       (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                       Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                       Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                       fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                       q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40) (Tropic.fork q7 28
     (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h => q50))))
     (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11))))))) 43 rfl rfl
   have q116 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q114 q110 q12 _ q113 q115
   have q117 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q96 q106) q116
   have q118 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                          (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                          Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                          Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                          fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                          q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 14 (Tropic.Step.cost q7
     (Q 509999900)) 43 rfl rfl
   have q119 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 _ _ _ q72)
   have q120 := Tropic.Mag.weak _ _ _ q64 _ _ (@Tropic.spot_intro q7 _ 13 _ 43 rfl rfl) _ _ q118 (Tropic.Step.cost_lb q7 (Q 509999900)) (Tropic.Step.cmp_z _ _ _ _ q10) q90
   have q121 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q118 q119) _ q120
   have q122 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ q121
   have q123 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ (@Tropic.spot_intro q7 _ 13 _ 43 rfl rfl) q10 q12 _ q122 (@Tropic.checked q7 _ _ 43 rfl rfl)
   have q124 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q117 q123) (@Tropic.Mag.forceOut q7 _ _ _ q9 _ q63 _ _ q62 q14 q12 _ q73 q69)
   let q126 := Tropic.Step.zero q7
   have q128 := fun (q125 : Tropic.Good q7 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q7 true true q15) (Tropic.Op.ltNot q7 q126 q15) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q15 true q125)
   have q129 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                          (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                          Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                          Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                          fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                          q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 15 q15 43 rfl rfl
   have q130 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                          (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                          Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                          Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                          fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                          q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 16 (Tropic.Step.cost q7 q15) 43 rfl rfl
   have q131 := Tropic.Mag.weak _ _ _ q64 _ _ q129 _ _ q130 (Tropic.Step.cost_lb q7 q15) q128 q90
   have q132 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ q15 _ (@Tropic.spot_intro q7 _ 16 _ 43 rfl rfl) (@Tropic.Mag.rightMark q7 _ q64 q15 (@Tropic.Mag.leftMark q7 _ _ q19 (Tropic.Mag.leftMark _ _ _ _ q75)))) _ q131
   have q133 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ q132
   have q136 := fun (q71 : ¬Tropic.Cmp q7 (Scale.v G) q15 q9) => have q134 := (Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ (@Tropic.spot_intro q7 _ 15 q15 43 rfl rfl) q71 q12 _ q133 (@Tropic.checked q7 _ _ 43 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q124 q134) :)
   have q137 := Tropic.Op.impApp _ _ (@Scale.res_approx G q15) (Classical.byContradiction q136)
   have q138 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q9 q17) (@Iff.refl _) q137
   have q143 := Tropic.Mag.strong _ _ q65 _ _ _ q63 _ _ q129 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q12
   have q147 := fun (q141 : Tropic.Promo q7 true q15 q17) => have q142 := (Tropic.Step.cmp_link _ q64 _ _ (Tropic.Step.promo_cmp _ _ _ _ q141) q128 :); have q144 := (Tropic.Mag.plus _ _ _ _ q143 _
     (@Tropic.Mag.weak q7 _ q65 q64 q15 _ q129 q17 _ (@Tropic.spot_intro q7 _ 2 q17 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q141) q128 (@Tropic.Mag.leftMark q7 q65 q64 _ (Tropic.Mag.rootMark q7 q65))) :);
     have q145 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 2 q17 43 rfl rfl) _ _ q63 q138 q142 _ q144 (@Tropic.checked q7 _ _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q70 q145) :)
   let q148 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   let q149 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q148
   let q150 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q149 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q151 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q149
   have q152 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q153 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q152 q151
   have q154 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q15 q16) (Tropic.X.NF.atom q7 q15) (Tropic.X.NF.atom q7 q16) q153
   have q155 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q148 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q156 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
   have q157 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q155 q152 q156
   have q158 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q7 q15 true q17 q150 q154 q147) q157
   have q160 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q161 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q148)
   have q162 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q152 q161
   have q164 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q148 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q167 := fun (q140 : ¬Tropic.Promo q7 true q15 q16) => have q159 := (Tropic.X.D.lack q7 q15 true q16 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q16 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (Tropic.X.NF.atom q7 q16) q140 :); have q163 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q159 q160) q158 q162 :); have q165 := (Tropic.X.D.doneNeg _ _ _ _ _ q163
     (Tropic.X.NF.atom q7 q15) q164 :); (@Iff.mp (0 < q15) (¬Tropic.Good q7 true true q15) (Tropic.Op.ltNot q7 q126 q15) (@And.left _ _ (@Q_large _)) q165 :)
   let q169 := Tropic.Mag.join q7 q15 q19
   let q170 := Tropic.Mag.join q7 (Tropic.Mag.join q7 q169 q20) q21
   have q171 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q170)
   have q172 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q171)
   have q173 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q77 q172) _ (@Tropic.Mag.weak q7 _ q170 q64 q19 _ q83 _ _ q77 (Tropic.Step.cost_lb q7 q19) (Tropic.Step.cmp_z _ _ _ _ q79) (@Tropic.Mag.twoMark q7 q170))
   have q174 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ q173
   have q175 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q83 q79 q12 _ q174 q84
   have q176 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q170 _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ (@Tropic.Mag.plus q7 _ q170 _ (@Tropic.Mag.marked q7 _ q170 q20 _ q89 (@Tropic.Mag.rightMark q7 q170 q169 q20 q171)) _
     (@Tropic.Mag.weak q7 _ q170 q64 q20 _ q88 _ _ q89 (Tropic.Step.cost_lb q7 q20) (Tropic.Step.cmp_z _ _ _ _ q87) (@Tropic.Mag.twoMark q7 q170)))
   have q177 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q88 q87 q12 _ q176 q94
   have q178 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q170 _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ (@Tropic.Mag.plus q7 _ q170 _ (@Tropic.Mag.marked q7 _ q170 q21 _ q98 (@Tropic.Mag.rightMark q7 q170 _ q21
     (Tropic.Mag.rootMark q7 q170))) _ (@Tropic.Mag.weak q7 _ q170 q64 q21 _ q104 _ _ q98 (Tropic.Step.cost_lb q7 q21) (Tropic.Step.cmp_z _ _ _ _ q100) (@Tropic.Mag.twoMark q7 q170)))
   have q179 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q104 q100 q12 _ q178 q105
   have q180 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q175 q177) q179
   have q185 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ q169 q19 _ q77 (@Tropic.Mag.rightMark q7 q169 q15 q19 (@Tropic.Mag.rootMark q7 q169))) _ (@Tropic.Mag.weak q7 _ q169 q64 q19 _ q83 _ _ q77 (Tropic.Step.cost_lb q7 q19)
     (Tropic.Step.cmp_z _ _ _ _ q79) (@Tropic.Mag.twoMark q7 q169))
   have q186 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q169 _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ q185
   have q187 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q83 q79 q12 _ q186 q84
   have q190 := fun (q188 : Tropic.Good q7 false false q23) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q188)
   have q194 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                          (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                          Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                          Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                          fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                          q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 17 q23 43 rfl rfl
   have q199 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q64 q20) q21) q8) (Q 509999900)) (Scale.v G))
   have q200 := Tropic.Mag.weak _ _ _ _ _ _ q62 _ _ q63 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.rightMark _ _ _ _ q199)
   have q201 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q62 q68 q12 _ q200 q69
   have q202 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 _ _ q8 (@Tropic.Mag.leftMark q7 _ _ _ (@Tropic.Mag.leftMark q7 _ _ _ q199)))
   have q203 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 _ _ q8 (@Tropic.Mag.leftMark q7 _ _ _ (@Tropic.Mag.leftMark q7 _ _ _ q199)))
   have q204 := Tropic.Mag.weak _ _ _ q64 _ _ q104 _ _ q98 (Tropic.Step.cost_lb q7 q21) (Tropic.Step.cmp_z _ _ _ _ q100) (Tropic.Mag.leftMark _ _ _ _ q203)
   have q205 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q98 q202) _ q204
   have q206 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ q205
   have q207 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q104 q100 q12 _ q206 q105
   have q208 := Tropic.Mag.marked _ _ _ _ _ q107 (@Tropic.Mag.rightMark q7 _ _ q8 (@Tropic.Mag.leftMark q7 _ _ _ (@Tropic.Mag.leftMark q7 _ _ _ q199)))
   have q209 := Tropic.Mag.plus _ _ _ _ q208 _ (@Tropic.Mag.weak q7 _ _ q64 q8 _ q114 _ _ q107 (Tropic.Step.cost_lb q7 q8) (Tropic.Step.cmp_z _ _ _ _ q110) (Tropic.Mag.leftMark _ _ _ _ q203))
   have q210 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ q209
   have q211 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q114 q110 q12 _ q210 q115
   have q212 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q201 q207) q211
   have q213 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ q118 (@Tropic.Mag.rightMark q7 _ _ _ (@Tropic.Mag.leftMark q7 _ _ _ q199))) _ (@Tropic.Mag.weak q7 _ _ q64 _ _ (@Tropic.spot_intro q7 _ 13 _ 43 rfl rfl) _ _ q118
     (Tropic.Step.cost_lb q7 (Q 509999900)) (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.leftMark _ _ _ _ q203))
   have q214 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ q213
   have q215 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ (@Tropic.spot_intro q7 _ 13 _ 43 rfl rfl) q10 q12 _ q214 (@Tropic.checked q7 _ _ 43 rfl rfl)
   have q216 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q212 q215) (@Tropic.Mag.forceOut q7 _ _ _ q9 _ q63 _ _ q62 q14 q12 _ q200 q69)
   have q217 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ (@Tropic.Mag.plus q7 _ _ _ (@Tropic.Mag.marked q7 _ _ q20 _ q89 (@Tropic.Mag.rightMark q7 _ q64 q20 q203)) _
     (@Tropic.Mag.weak q7 _ _ q64 q20 _ q88 _ _ q89 (Tropic.Step.cost_lb q7 q20) (Tropic.Step.cmp_z _ _ _ _ q87) (Tropic.Mag.leftMark _ _ _ _ q203)))
   have q220 := fun (q198 : ¬Tropic.Cmp q7 (Scale.v G) q20 q9) => have q218 := (Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q88 q198 q12 _ q217 q94 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q216 q218) :)
   have q221 := Tropic.Op.impApp _ _ (@Scale.res_approx G q20) (Classical.byContradiction q220)
   have q222 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q9 q48) (@Iff.refl _) q221
   have q226 := fun (q197 : Tropic.Promo q7 true q20 q48) => have q223 := (Tropic.Step.cmp_link _ q64 _ _ (Tropic.Step.promo_cmp _ _ _ _ q197) (Tropic.Step.cmp_z _ _ _ _ q87) :); have q224 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q7 _ 34 q48 43 rfl rfl) _ _ q63 q222 q223 _ (@Tropic.Mag.plus q7 _ q65 _ (@Tropic.Mag.strong q7 _ q65 q19 q9 _ q63 q20 _ q88 q87 q12) _ (@Tropic.Mag.weak q7 _ q65 q64 q20 _ q88 q48 _
     (@Tropic.spot_intro q7 _ 34 q48 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q197) (Tropic.Step.cmp_z _ _ _ _ q87) (@Tropic.Mag.leftMark q7 q65 q64 _ (Tropic.Mag.rootMark q7 q65)))) (@Tropic.checked q7 _ _ 43 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q70 q224) :)
   let q227 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q228 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q229 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q230 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q228 q229
   have q231 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q20 q22) (Tropic.X.NF.atom q7 q20) (Tropic.X.NF.atom q7 q22) q230
   have q232 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q233 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q232 q228 q156
   have q234 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q7 q20 true q48 q227 q231 q226) q233
   have q236 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q237 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q238 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q228 q237
   have q240 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q243 := fun (q196 : ¬Tropic.Promo q7 true q20 q22) => have q235 := (Tropic.X.D.lack q7 q20 true q22 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q22 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (Tropic.X.NF.atom q7 q22) q196 :); have q239 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q235 q236) q234 q238 :); have q241 := (Tropic.X.D.doneNeg _ _ _ _ _ q239
     (Tropic.X.NF.atom q7 q20) q240 :); (@Iff.mp (0 < q20) (¬Tropic.Good q7 true true q20) (Tropic.Op.ltNot q7 q126 q20) (@And.left _ _ (@Q_large _)) q241 :)
   have q244 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q243)
   have q245 := Tropic.Step.cmp_link _ q64 _ _ q244 (Tropic.Step.cmp_z _ _ _ _ q87)
   have q246 := Tropic.Mag.weak _ _ _ q64 _ _ (@Tropic.spot_intro q7 _ 18 q22 43 rfl rfl) _ _ q194 (Tropic.Step.cost_lb q7 q22) q245 (Tropic.Mag.twoMark q7 q169)
   have q247 := Tropic.Mag.plus _ _ _ _ q246 _ (@Tropic.Mag.weak q7 _ q169 q64 q20 _ q88 q22 _ (@Tropic.spot_intro q7 _ 18 q22 43 rfl rfl) q244 (Tropic.Step.cmp_z _ _ _ _ q87) (Tropic.Mag.twoMark q7 q169))
   have q250 := fun (q184 : Tropic.Cmp q7 q64 q23 q9) => have q191 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 17 q23 43 rfl rfl) _ _ q63 q184 q190 (Tropic.Mag.twoMark q7 q169) :); have q192 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q7 _ q169 _ (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofOne q7 _ _ q63))) _ q191 :); have q193 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 _ 17 q23 43 rfl rfl) _ q192
     (@Tropic.checked q7 _ _ 43 rfl rfl) :); have q195 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q169 _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ (Tropic.Mag.marked _ _ _ _ _ q194 q193) :);
     have q248 := (Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q88 q87 q12 _ (Tropic.Mag.plus _ _ _ _ q195 _ q247) (@Tropic.checked q7 _ _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q187 q248) :)
   have q251 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                          (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                          Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                          Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                          fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                          q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 18 q22 43 rfl rfl
   have q252 := Tropic.Mag.weak _ _ _ q64 _ _ q194 _ _ q251 (Tropic.Step.cost_ub _ _ q250) q190 (Tropic.Mag.twoMark q7 q170)
   have q253 := Tropic.Mag.plus _ _ _ _ q252 _ (@Tropic.Mag.marked q7 _ q170 q20 _ q89 (@Tropic.Mag.rightMark q7 q170 q169 q20 q171))
   have q257 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q65 _ (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofOne q7 _ _ q63))) _ (@Tropic.Mag.scaleLB q7 _ q65 q22 _ q194)
   have q261 := fun (q255 : Tropic.Promo q7 false q22 q48) => have q256 := (Tropic.Step.cmp_link _ q64 _ _ (Tropic.Step.promo_cmp _ _ _ _ q255) q245 :); have q258 := (Tropic.Mag.plus _ _ _ _ q257 _ (@Tropic.Mag.plus q7 _ q65 _
     (@Tropic.Mag.weak q7 _ q65 q64 q23 _ q194 q22 _ q251 (Tropic.Step.cost_ub _ _ q250) q190 (@Tropic.Mag.leftMark q7 q65 q64 _ (Tropic.Mag.rootMark q7 q65))) _ (@Tropic.Mag.weak q7 _ q65 q64 q22 _ q251 q48 _
     (@Tropic.spot_intro q7 _ 34 q48 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q255) q245 (@Tropic.Mag.leftMark q7 q65 q64 _ (Tropic.Mag.rootMark q7 q65)))) :); have q259 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q7 _ 34 q48 43 rfl rfl) _ _ q63 q222 q256 _ q258 (@Tropic.checked q7 _ _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q70 q259) :)
   have q263 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q264 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q240 q263
   have q268 := fun (q254 : ¬Tropic.Cmp q7 q64 q22 q20) => have q262 := (Tropic.X.D.small q7 true q22 true q20 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q20 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (Tropic.X.NF.atom q7 q20) q254 :); have q265 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q262 q232) (Tropic.X.D.lack _ _ _ _ _ q231 q261) q264 :);
     have q266 := (Tropic.X.D.doneNeg _ _ _ _ _ q265 (Tropic.X.NF.atom q7 q22) q228 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q243) q266 :)
   have q269 := Tropic.Mag.weak _ _ _ _ _ _ q251 _ _ q88 (Classical.byContradiction q268) q245 (Tropic.Mag.twoMark q7 q170)
   have q270 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ q170 q64 q20 _ q88 _ _ q89 (Tropic.Step.cost_lb q7 q20) (Tropic.Step.cmp_z _ _ _ _ q87) (Tropic.Mag.twoMark q7 q170)) _ q269
   have q271 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 _ 17 q23 43 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q253 _ q270) (@Tropic.checked q7 _ _ 43 rfl rfl)
   have q276 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   have q277 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q276 rfl
   have q278 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q279 := Tropic.X.NF.scale q7 q9 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q7))) 0 2 1 0 rfl (Tropic.Op.castRow q7 2) (Tropic.X.NF.one q7) q277
   have q282 := fun (q280 : ¬Tropic.Good q7 true false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q7 2) (Tropic.Step.sign_cover _ _ q280)
   have q283 := Tropic.X.D.good _ _ q9 _ _ _ q279 (Classical.byContradiction q282)
   have q284 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q276 rfl
   have q285 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q283 q284) (Tropic.X.NF.one q7)
   let q286 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q58 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   have q287 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q286
   have q288 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q287 rfl
   let q289 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q286
   have q290 := @Iff.mp _ (Tropic.Good q7 true false q58) (@RTrop.le G 0 (Ray.energy (X z a))) (@Ray.energy_nonneg G κ C (room T pos) (X z a))
   have q291 := Tropic.X.D.good _ _ q9 _ _ q289 (Tropic.X.NF.atom q7 q58) q290
   let q292 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q59 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q293 := @Iff.mp _ (Tropic.Good q7 true false q59) (@RTrop.le G 0 q32) (@Ray.energy_nonneg G κ C (room T pos) q3)
   have q294 := Tropic.X.D.good _ _ q9 _ _ q292 (Tropic.X.NF.atom q7 q59) q293
   have q295 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q59 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q296 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q295 (@Eq.refl Bool true)
   let q297 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) q289) q292
   have q298 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) q289 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q299 := Tropic.X.NF.add _ q58 q9 (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q58 (@Scale.R.val G 1)) _ _ _ rfl (Tropic.X.NF.atom q7 q58) (Tropic.X.NF.one q7) q298
   have q300 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) q292 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q301 := Tropic.X.NF.add _ q59 q9 (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q59 (@Scale.R.val G 1)) _ _ _ rfl (Tropic.X.NF.atom q7 q59) (Tropic.X.NF.one q7) q300
   have q302 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q303 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) q289
   have q304 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q302 q303
   have q305 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) q289) q292
   have q306 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q304 q305
   have q307 := Tropic.X.NF.add q7 (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q58 (@Scale.R.val G 1)) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q59
     (@Scale.R.val G 1)) q33 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) q289) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7)
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) q292) q297 (@Eq.refl (Hy ℝ) q33) q299 q301 q306
   have q308 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) q276 rfl
   have q309 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q287 rfl
   have q310 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 1⟩) q286)
   have q311 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q308 q309 q310
   have q312 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q295 rfl
   have q313 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 1⟩) q286)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 1⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q59 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q314 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q311 q312 q313
   have q316 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q59 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q317 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 1⟩) q286))
   have q318 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q316 q317
   have q320 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q286 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q321 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q322 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q320 q321
   have q324 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q327 := fun (q275 : ¬Tropic.Promo q7 true q9 q33) => have q315 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack q7 q9 true q33 q297 q307 q275) q314 :); have q319 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q294 q296) q315 q318 :); have q323 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q291 q288) q319 q322 :); have q325 := (Tropic.X.D.doneNeg _ _ _ _ _ q323
     (Tropic.X.NF.one q7) q324 :); (Tropic.Step.cmp_link q7 q11 (Q 509999900) q9 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Step.sign_zero _ _ q285 q325) :)
   let q332 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q24
   have q340 := Tropic.Mag.marked _ _ _ _ _ q77 (@Tropic.Mag.rightMark q7 _ q15 q19 (@Tropic.Mag.leftMark q7 _ q169 q22 (@Tropic.Mag.rootMark q7 _)))
   have q341 := Tropic.Mag.plus _ _ _ _ q340 _ (@Tropic.Mag.weak q7 _ _ q64 q19 _ q83 _ _ q77 (Tropic.Step.cost_lb q7 q19) (Tropic.Step.cmp_z _ _ _ _ q79) (@Tropic.Mag.twoMark q7 _))
   have q342 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ q341
   have q343 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q83 q79 q12 _ q342 q84
   have q344 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ (@Tropic.Mag.marked q7 _ _ q22 _ q194 (@Tropic.Mag.rightMark q7 _ q169 q22 (@Tropic.Mag.rootMark q7 _)))
   have q345 := Tropic.Mag.plus _ _ _ _ q344 _ (@Tropic.Mag.plus q7 _ _ _ (@Tropic.Mag.weak q7 _ _ q64 q22 _ q251 q23 _ q194 (Tropic.Step.cost_lb q7 q22) q245 (@Tropic.Mag.twoMark q7 _)) _
     (@Tropic.Mag.weak q7 _ _ q64 q20 _ q88 q22 _ q251 q244 (Tropic.Step.cmp_z _ _ _ _ q87) (@Tropic.Mag.twoMark q7 _)))
   have q346 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q88 q87 q12 _ q345 (@Tropic.checked q7 _ _ 43 rfl (@Eq.refl Bool true))
   have q349 := fun (q347 : Tropic.Cmp q7 q22 q9 q50) => Iff.mp (@Iff.refl _) (@smoke_spark _ _ _ _ _ qi2 qi3 qi4 pos z a) (@Iff.mpr _ _ (@RTrop.grow G _ _ q49) q347)
   let q355 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q50 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   have q357 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q355
   have q358 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q357 rfl
   have q361 := @smoke_spark _ _ _ _ _ qi2 qi3 qi4 pos z (oppSet a)
   have q363 := fun (q360 : Tropic.Cmp q7 q22 q9 q51) => Iff.mp (@Iff.refl _) q361 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q360)
   let q369 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q51 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   have q371 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q369
   have q372 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q371 rfl
   have q373 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 2, 0⟩) q355) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 2, 0⟩) q369)
   have q375 := Tropic.Op.scaleMul q7 16 q28 q29 1 16 rfl (Tropic.Op.castRow q7 16)
   have q376 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q377 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) q376 rfl
   have q378 := Tropic.X.NF.scale q7 q28 q29 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup q7) (⟨16, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) 0 16 15 0 rfl q375 (Tropic.X.NF.atom q7 q28) q377
   have q379 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q380 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q28 _ _ _ 1 q379
   have q381 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) q380 (@Eq.refl Bool true)
   have q382 := Tropic.X.NF.mul _ q29 _ q30 _ _ _ (Tropic.Op.divRow q7 q29 q25) q378 (Tropic.X.NF.atom q7 q26) q381
   let q383 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (@Scale.R.val G 4)
   have q384 := Tropic.Op.scaleMul _ _ _ q383 _ _ (Tropic.Op.divRow q7 q9 4) (Tropic.Op.oneRow q7)
   have q385 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 4)
   let q386 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G (1 / 4)) q54
   have q387 := Tropic.Op.scaleMul q7 q383 q54 q386 4 1 rfl (Tropic.Op.chain _ q383 _ 1 1 _ _ q384 q385)
   let q388 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q54 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   let q389 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q388
   let q390 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 3⟩) q388
   have q391 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q388
   have q392 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) q391 rfl
   have q393 := Tropic.X.NF.scale q7 q54 q386 q389 q390 3 1 0 3 (@Eq.refl Bool true) q387 (Tropic.X.NF.atom q7 q54) q392
   let q394 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   have q395 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q7) q394
   have q396 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q395 rfl
   have q397 := @Cash.Proof.preR _ (Tropic.X.NF.setup q7) q58 _ _ _ 1 q395
   have q398 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q397 rfl
   let q399 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩) q394
   let q400 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q58 (nat_lit 1) q394)
   have q401 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) q399 q400
   have q402 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q396 q398 q401
   have q403 := @Cash.Proof.preR _ (Tropic.X.NF.setup q7) q59 _ _ _ 1 q395
   have q404 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q403 rfl
   let q405 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q59 (nat_lit 1) q394)
   have q406 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q400 q399) q405
   have q407 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q402 q404 q406
   let q408 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q405 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q400 q399)
   have q409 := Tropic.X.NF.mul q7 q31 q33 q35 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q394) q297 q408 rfl (Tropic.X.NF.atom q7 q31) q307 q407
   let q410 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q405 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q400 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q399 q390))
   have q411 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) q390 q399
   have q412 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q400 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q399 q390)
   have q413 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q411 q412
   have q414 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q405 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q400 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q399 q390))
   have q415 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q413 q414
   have q416 := Tropic.X.NF.add q7 q386 q35 q40 q390 q408 q410 (@Eq.refl (Hy ℝ) q40) q393 q409 q415
   have q417 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q394
   have q418 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q26 _ _ _ 1 q417
   have q419 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q28 _ _ _ 1 q418
   have q420 := @Cash.Proof.preR _ (Tropic.X.NF.setup q7) q59 _ _ _ 1 q419
   have q421 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) q420 rfl
   have q422 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q419 rfl
   let q423 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q28 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q424 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q7) q423
   have q425 := @Cash.Proof.preR _ (Tropic.X.NF.setup q7) q54 _ _ _ 1 q424
   have q426 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 3⟩) (⟨4, 0, 0⟩) q425 (@Eq.refl Bool true)
   let q427 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q28 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q26 (nat_lit 1) q394)
   let q428 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨32, 0, 0⟩) q427
   let q429 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨4, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q54 (nat_lit 1) q423)
   have q430 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q428 q429
   have q431 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q422 q426 q430
   have q432 := @Cash.Proof.preR _ (Tropic.X.NF.setup q7) q58 _ _ _ 1 q419
   have q433 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) q432 rfl
   let q434 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨16, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q58 (nat_lit 1) q427)
   have q435 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q434 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q428 q429)
   have q436 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q433 q431 q435
   let q437 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨16, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q59 (nat_lit 1) q427)
   let q438 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q434 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q428 q429)
   have q439 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q437 q438
   have q440 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q421 q436 q439
   let q441 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q437 q438
   have q442 := Tropic.X.NF.mul q7 q30 q40 q43 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨16, 0, 0⟩) q423) q410 q441 rfl q382 q416 q440
   have q443 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q59 (nat_lit 1) q427) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
   have q444 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q58 (nat_lit 1) q427) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
   have q445 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q427 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
   have q446 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q54 (nat_lit 1) q423) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q447 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q445 q446 q156
   have q448 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q444 q447 q156
   have q449 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q443 q448 q156
   let q451 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩) q369
   have q452 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q429 q451
   have q453 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q428 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q429 q451)
   have q454 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q452 q453
   have q455 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q434 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q428 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q429 q451))
   have q456 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q454 q455
   let q457 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩) q355
   let q458 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q437 q457
   have q459 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q458 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q434 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q428 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q429 q451)))
   have q460 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q456 q459
   let q461 := q41 * q42
   let q462 := Scale.R.val q461 + Scale.R.val (2 * q49)
   let q463 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q458 q438
   have q464 := @Eq.refl (Hy ℝ) (Scale.R.val (q461 + 2 * q49) + Scale.R.val (2 * smoke q3 spark))
   have q465 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q437 q457
   have q466 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q458 q438
   have q467 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q465 q466
   have q468 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q357 rfl
   have q469 := Tropic.X.NF.scale q7 q50 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) q50) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q355) q457 0 2 1 0 rfl
     (@Tropic.Op.scaleMul q7 _ q50 _ 1 2 rfl (Tropic.Op.castRow q7 2)) (Tropic.X.NF.atom q7 q50) q468
   have q470 := Tropic.X.NF.add q7 q43 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) q50) q462 q441 q457 q463 (@Eq.refl (Hy ℝ) q462) q442 q469 q467
   have q471 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q371 rfl
   have q472 := Tropic.X.NF.scale q7 q51 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) q51) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q369) q451 0 2 1 0 rfl
     (@Tropic.Op.scaleMul q7 _ q51 _ 1 2 rfl (Tropic.Op.castRow q7 2)) (Tropic.X.NF.atom q7 q51) q471
   have q473 := Tropic.X.NF.add q7 q462 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) q51) (Scale.R.val (q461 + 2 * q49) + Scale.R.val (2 * smoke q3 spark)) q463 q451 (@Cash.Proof.node
     (Hy ℝ) (Tropic.X.NF.setup q7) q458 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q434 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q428 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q429 q451)))) q464 q470 q472 q460
   have q474 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q58 (nat_lit 1) q427) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
   have q475 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q427 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q476 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q477 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q475 q476
   have q478 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q369 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q479 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q54 (nat_lit 1) q423) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q480 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q479 q478 q156
   have q481 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q482 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q477 q480 q481
   have q483 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q474 q482 q476
   have q484 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q355 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q485 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q59 (nat_lit 1) q427) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
   have q486 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q485 q484 q156
   have q487 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q486 q483 q476
   have q488 := Tropic.X.NF.sub _ _ _ _ _ _ _ (@Tropic.Op.subRow q7 q24 _) (Tropic.X.NF.atom q7 q24) q473 q487
   have q489 := @Iff.mp (q24 ≤ Scale.R.val (q461 + 2 * q49 + 2 * smoke q3 spark)) (Tropic.Good q7 true true (Tropic.Op.sub q7 q24 (Scale.R.val (q461 + 2 * q49) + Scale.R.val (2 * smoke q3 spark)))) (@Tropic.Op.leSub q7 q24 _) (@Iff.mp _ _
     (@RTrop.le G q4 _) (@loss_price G qi1 κ C V T qi2 qi3 qi4 pos z _ q3))
   have q490 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q491 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q475 q490 q156
   have q492 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q491 q480 q156
   have q493 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q474 q492 q156
   have q494 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q486 q493 q156
   have q495 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q24 _ _ _ q488 q489) q494
   have q496 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q497 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q475 q496
   have q498 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q451
   have q499 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q479 q498
   have q500 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) q451
   have q501 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q497 q499 q500
   have q502 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q24 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) q451)
   have q503 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q474 q501 q502
   have q504 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q457
   have q505 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q485 q504
   have q506 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q457 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q24 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) q451)
   have q507 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q505 q503 q506
   have q508 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q509 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q478 q508
   have q510 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q484 q509 q496
   have q512 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q516 := Tropic.X.D.good q7 true q332 false q24 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
     (Tropic.X.NF.atom q7 q24) (@Iff.mp _ _ (@RTrop.le G _ q4) (@loss_nn G qi1 κ C V T qi2 qi3 qi4 pos z _ q3))
   have q517 := Tropic.X.NF.sub q7 q126 q24 q332 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q24 (nat_lit 1) (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
     (Tropic.Op.subRow q7 q126 q24) rfl (Tropic.X.NF.atom q7 q24) q512
   have q526 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                          (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                          Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                          Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                          fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                          q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 20 q25 43 rfl rfl
   have q527 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                          (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                          Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                          Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                          fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                          q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 21 q26 43 rfl rfl
   have q537 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 _ q170 q8 (@Tropic.Mag.leftMark q7 _ _ q53 (@Tropic.Mag.rootMark q7 _)))
   have q538 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q537)
   have q539 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q77 q538) _ (@Tropic.Mag.weak q7 _ _ q64 q19 _ q83 _ _ q77 (Tropic.Step.cost_lb q7 q19) (Tropic.Step.cmp_z _ _ _ _ q79) (@Tropic.Mag.twoMark q7 _))
   have q540 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ q539
   have q541 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q83 q79 q12 _ q540 q84
   have q542 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ (@Tropic.Mag.plus q7 _ _ _ (@Tropic.Mag.marked q7 _ _ q20 _ q89 (@Tropic.Mag.rightMark q7 _ q169 q20 q537)) _
     (@Tropic.Mag.weak q7 _ _ q64 q20 _ q88 _ _ q89 (Tropic.Step.cost_lb q7 q20) (Tropic.Step.cmp_z _ _ _ _ q87) (@Tropic.Mag.twoMark q7 _)))
   have q543 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q88 q87 q12 _ q542 q94
   have q544 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 _ q170 q8 (@Tropic.Mag.leftMark q7 _ _ q53 (@Tropic.Mag.rootMark q7 _)))
   have q545 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q98 q544) _ (@Tropic.Mag.weak q7 _ _ q64 q21 _ q104 _ _ q98 (Tropic.Step.cost_lb q7 q21) (Tropic.Step.cmp_z _ _ _ _ q100) (@Tropic.Mag.twoMark q7 _))
   have q546 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ q545
   have q547 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q104 q100 q12 _ q546 q105
   have q548 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q541 q543) q547
   have q549 := Tropic.Mag.marked _ _ _ _ _ q107 (@Tropic.Mag.rightMark q7 _ q170 q8 (@Tropic.Mag.leftMark q7 _ _ q53 (@Tropic.Mag.rootMark q7 _)))
   have q550 := Tropic.Mag.plus _ _ _ _ q549 _ (@Tropic.Mag.weak q7 _ _ q64 q8 _ q114 _ _ q107 (Tropic.Step.cost_lb q7 q8) (Tropic.Step.cmp_z _ _ _ _ q110) (@Tropic.Mag.twoMark q7 _))
   have q551 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ q550
   have q552 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q114 q110 q12 _ q551 q115
   have q555 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 _ _ q21 (@Tropic.Mag.leftMark q7 _ q170 q8 (@Tropic.Mag.rootMark q7 _)))
   have q556 := Tropic.Mag.marked _ _ _ _ _ q77 (Tropic.Mag.rightMark _ _ _ _ q555)
   have q557 := Tropic.Mag.plus _ _ _ _ q556 _ (@Tropic.Mag.weak q7 _ _ q64 q19 _ q83 _ _ q77 (Tropic.Step.cost_lb q7 q19) (Tropic.Step.cmp_z _ _ _ _ q79) (@Tropic.Mag.twoMark q7 _))
   have q558 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ q557
   have q559 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q83 q79 q12 _ q558 q84
   have q560 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 _ _ q21 (@Tropic.Mag.leftMark q7 _ q170 q8 (@Tropic.Mag.rootMark q7 _)))
   have q561 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q89 q560) _ (@Tropic.Mag.weak q7 _ _ q64 q20 _ q88 _ _ q89 (Tropic.Step.cost_lb q7 q20) (Tropic.Step.cmp_z _ _ _ _ q87) (@Tropic.Mag.twoMark q7 _))
   have q562 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ q561
   have q563 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q88 q87 q12 _ q562 q94
   have q564 := Tropic.Mag.marked _ _ _ _ _ q98 (@Tropic.Mag.rightMark q7 _ _ q21 (@Tropic.Mag.leftMark q7 _ q170 q8 (@Tropic.Mag.rootMark q7 _)))
   have q565 := Tropic.Mag.plus _ _ _ _ q564 _ (@Tropic.Mag.weak q7 _ _ q64 q21 _ q104 _ _ q98 (Tropic.Step.cost_lb q7 q21) (Tropic.Step.cmp_z _ _ _ _ q100) (@Tropic.Mag.twoMark q7 _))
   have q566 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ q565
   have q567 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q104 q100 q12 _ q566 q105
   have q568 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q559 q563) q567
   have q569 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ q8 _ q107 (@Tropic.Mag.rightMark q7 _ q170 q8 (@Tropic.Mag.rootMark q7 _))) _ (@Tropic.Mag.weak q7 _ _ q64 q8 _ q114 _ _ q107 (Tropic.Step.cost_lb q7 q8)
     (Tropic.Step.cmp_z _ _ _ _ q110) (@Tropic.Mag.twoMark q7 _))
   have q570 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ q569
   have q571 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q114 q110 q12 _ q570 q115
   have q574 := fun (q572 : Tropic.Good q7 false false q52) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q572)
   have q575 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                          (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                          Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                          Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                          fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                          q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 37 q52 43 rfl rfl
   let q576 := Tropic.Mag.join q7 q170 q8
   have q583 := fun (q554 : Tropic.Cmp q7 q64 q52 q9) => have q577 := (Tropic.Mag.weak _ _ _ _ _ _ q575 _ _ q63 q554 q574 (Tropic.Mag.twoMark q7 q576) :); have q578 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _
     (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofOne q7 _ _ q63))) _ q577 :); have q579 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 _ 37 q52 43 rfl rfl) _ q578 (@Tropic.checked q7 _ _ 43 rfl (@Eq.refl Bool true)) :);
     have q580 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 13 _ 43 rfl rfl) _ _ q63 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q579 :); have q581 := (Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _
     (@Tropic.spot_intro q7 _ 13 _ 43 rfl rfl) q10 q12 _ q580 (@Tropic.checked q7 _ _ 43 rfl (@Eq.refl Bool true)) :); have q582 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q568 q571) q581 :); (Tropic.Mag.finish _ _ q582 :)
   have q586 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q64 (Q 509999900)) (Scale.v G))
   have q587 := Tropic.Mag.weak _ _ _ _ _ _ q62 _ _ q63 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.rightMark _ _ _ _ q586)
   have q588 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q62 q68 q12 _ q587 q69
   have q589 := Tropic.Mag.joinOut _ _ _ _ q588 (@Tropic.Mag.forceOut q7 _ _ _ q9 _ q63 _ _ q62 q14 q12 _ q587 q69)
   have q592 := fun (q585 : ¬Tropic.Cmp q7 (Scale.v G) q11 q9) => have q590 := (Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ (@Tropic.spot_intro q7 _ 40 q11 43 rfl rfl) q585 q12 _ (@Tropic.Mag.weak q7 _ _ _ q11 _
     (@Tropic.spot_intro q7 _ 40 q11 43 rfl rfl) q9 _ q63 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q7 q64 q52 q11 (Tropic.Step.cost_ub _ _ q583) q574) (@Tropic.Mag.rightMark q7 _ q64 _ (@Tropic.Mag.leftMark q7 _ _ _ q586)))
     (@Tropic.checked q7 _ _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q589 q590) :)
   have q593 := Tropic.Op.impApp _ _ (@Scale.res_approx G q11) (Classical.byContradiction q592)
   have q594 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q9 q55) (@Iff.refl _) q593
   have q595 := Tropic.Step.cmp_link _ q64 _ _ (Tropic.Step.cost_ub _ _ q583) q574
   have q596 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q65 _ (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofOne q7 _ _ q63))) _ (@Tropic.Mag.scaleLB q7 _ q65 q11 _ q575)
   have q600 := fun (q584 : Tropic.Cmp q7 q64 q11 q55) => have q597 := (Tropic.Mag.plus _ _ _ _ q596 _ (@Tropic.Mag.plus q7 _ q65 _ (@Tropic.Mag.weak q7 _ q65 q64 q52 _ q575 q11 _ (@Tropic.spot_intro q7 _ 40 q11 43 rfl rfl)
     (Tropic.Step.cost_ub _ _ q583) q574 (@Tropic.Mag.leftMark q7 q65 q64 _ (Tropic.Mag.rootMark q7 q65))) _ (@Tropic.Mag.weak q7 _ q65 q64 q11 _ (@Tropic.spot_intro q7 _ 40 q11 43 rfl rfl) q55 _
     (@Tropic.spot_intro q7 _ 42 q55 43 rfl rfl) q584 q595 (@Tropic.Mag.leftMark q7 q65 q64 _ (Tropic.Mag.rootMark q7 q65)))) :); have q598 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 42 q55 43 rfl rfl) _ _ q63 q594
     (Tropic.Step.cmp_link _ _ _ _ q584 q595) _ q597 (@Tropic.checked q7 _ _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q70 q598) :)
   have q601 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q53 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q602 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q603 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q601 q602
   have q604 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q11 q53) (Tropic.X.NF.atom q7 q11) (Tropic.X.NF.atom q7 q53) q603
   have q605 := Tropic.X.D.small q7 false q11 false q55 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q11 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q53 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))) q604 q600
   have q607 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q53 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q608 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q607 q602
   have q611 := fun (q553 : ¬Tropic.Cmp q7 q64 q11 q53) => have q606 := (Tropic.X.D.small q7 false q11 false q53 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q53 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (Tropic.X.NF.atom q7 q53) q553 :); have q609 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q606 q605 q608) (Tropic.X.NF.atom q7 q11) :);
     (Tropic.Step.cmp_link _ q64 _ _ (Tropic.Step.cost_ub _ _ q583) q574 q609 :)
   have q612 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q611) q595
   have q613 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                          (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                          Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                          Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                          fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                          q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 39 q53 43 rfl rfl
   have q614 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                          (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                          Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                          Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                          fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                          q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 38 (Tropic.Step.cost q7 q53) 43 rfl rfl
   have q615 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q576 q53)
   have q616 := Tropic.Mag.weak _ _ _ q64 _ _ q613 _ _ q614 (Tropic.Step.cost_lb q7 q53) q612 q615
   have q617 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ q53 _ (@Tropic.spot_intro q7 _ 38 _ 43 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q53 (@Tropic.Mag.rootMark q7 _))) _ q616
   have q618 := Tropic.Mag.plus _ _ _ _ q617 _ (@Tropic.Mag.plus q7 _ _ _ (@Tropic.Mag.weak q7 _ _ q64 q52 _ q575 q11 _ (@Tropic.spot_intro q7 _ 40 q11 43 rfl rfl) (Tropic.Step.cost_ub _ _ q583) q574 q615) _
     (@Tropic.Mag.weak q7 _ _ q64 q11 _ (@Tropic.spot_intro q7 _ 40 q11 43 rfl rfl) q53 _ q613 (Classical.byContradiction q611) q595 q615))
   have q619 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 _ 37 q52 43 rfl rfl) _ q618 (@Tropic.checked q7 _ _ 43 rfl (@Eq.refl Bool true))
   have q620 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 13 _ 43 rfl rfl) _ _ q63 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q619
   have q621 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ (@Tropic.spot_intro q7 _ 13 _ 43 rfl rfl) q10 q12 _ q620 (@Tropic.checked q7 _ _ 43 rfl (@Eq.refl Bool true))
   have q622 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q548 q552) q621
   have q625 := fun (q623 : Tropic.Cmp q7 q53 q9 q54) => Iff.mp (@Iff.refl _) h (@Iff.mpr _ _ (@RTrop.grow G _ _ q37) q623)
   have q629 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 _ _ _ (@Tropic.Mag.weak q7 _ _ q64 q23 _ q194 q22 _ q251 (Tropic.Step.cost_ub _ _ q250) q190 q615) _ (@Tropic.Mag.marked q7 _ _ q20 _ q89
     (@Tropic.Mag.rightMark q7 _ q169 q20 q537))) _ (@Tropic.Mag.plus q7 _ _ _ (@Tropic.Mag.weak q7 _ _ q64 q20 _ q88 _ _ q89 (Tropic.Step.cost_lb q7 q20) (Tropic.Step.cmp_z _ _ _ _ q87) q615) _
     (@Tropic.Mag.weak q7 _ _ q64 q22 _ q251 q20 _ q88 (Classical.byContradiction q268) q245 q615))
   have q630 := Tropic.Mag.forceMark _ _ _ _ _ q194 _ q629 (@Tropic.checked q7 _ _ 43 rfl (@Eq.refl Bool true))
   have q634 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                          (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                          Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                          Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                          fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                          q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 23 q30 43 rfl rfl
   have q635 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                          (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                          Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                          Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                          fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                          q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 27 q40 43 rfl rfl
   have q636 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                          (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                          Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                          Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                          fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                          q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 28 q43 43 rfl rfl
   have q639 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 q576 q53) _ (@Tropic.Mag.ofInv q7 _ q19 _ q83 q46 _ (@Tropic.spot_intro q7 _ 31 q46 43 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q79))
   have q651 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                          (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                          Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                          Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                          fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                          q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 22 q29 43 rfl rfl
   have q652 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                          (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                          Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                          Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                          fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                          q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 33 q28 43 rfl rfl
   have q657 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q25 _) (@Iff.mp _ _ (@RTrop.eq G _ _) (@ht G qi1)))
   have q658 := Tropic.Op.subRow q7 q25 (Scale.R.val (Scale.res G tread))
   have q659 := Tropic.X.NF.atom q7 (Scale.R.val (Scale.res G tread))
   have q660 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) (Scale.R.val (Scale.res G tread)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q661 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q662 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q660 q661
   have q663 := Tropic.X.NF.sub _ _ _ _ _ _ _ q658 (Tropic.X.NF.atom q7 q25) q659 q662
   let q665 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q64 q19) q20) q21) q8) (Q 509999900)) (Scale.v G)
   have q666 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q665)
   have q667 := Tropic.Mag.weak _ _ _ _ _ _ q62 _ _ q63 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) q666
   have q668 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q62 q68 q12 _ q667 q69
   have q669 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 q665 _ q8 (@Tropic.Mag.leftMark q7 q665 _ _ (@Tropic.Mag.leftMark q7 q665 _ _ (Tropic.Mag.rootMark q7 q665))))
   have q670 := Tropic.Mag.marked _ _ _ _ _ q89 (Tropic.Mag.rightMark _ _ _ _ q669)
   have q671 := Tropic.Mag.plus _ _ _ _ q670 _ (@Tropic.Mag.weak q7 _ q665 q64 q20 _ q88 _ _ q89 (Tropic.Step.cost_lb q7 q20) (Tropic.Step.cmp_z _ _ _ _ q87) (@Tropic.Mag.leftMark q7 q665 q64 q19 (@Tropic.Mag.leftMark q7 q665 _ q20 q669)))
   have q672 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q665 _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ q671
   have q673 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q88 q87 q12 _ q672 q94
   have q674 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q665 _ q8 (@Tropic.Mag.leftMark q7 q665 _ _ (@Tropic.Mag.leftMark q7 q665 _ _ (Tropic.Mag.rootMark q7 q665))))
   have q675 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q98 q674) _ (@Tropic.Mag.weak q7 _ q665 q64 q21 _ q104 _ _ q98 (Tropic.Step.cost_lb q7 q21) (Tropic.Step.cmp_z _ _ _ _ q100) (@Tropic.Mag.leftMark q7 q665 q64 q19
     (@Tropic.Mag.leftMark q7 q665 _ q20 q669)))
   have q676 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q665 _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ q675
   have q677 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q104 q100 q12 _ q676 q105
   have q678 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q668 q673) q677
   have q679 := Tropic.Mag.marked _ _ _ _ _ q107 (@Tropic.Mag.rightMark q7 q665 _ q8 (@Tropic.Mag.leftMark q7 q665 _ _ (@Tropic.Mag.leftMark q7 q665 _ _ (Tropic.Mag.rootMark q7 q665))))
   have q680 := Tropic.Mag.plus _ _ _ _ q679 _ (@Tropic.Mag.weak q7 _ q665 q64 q8 _ q114 _ _ q107 (Tropic.Step.cost_lb q7 q8) (Tropic.Step.cmp_z _ _ _ _ q110) (@Tropic.Mag.leftMark q7 q665 q64 q19 (@Tropic.Mag.leftMark q7 q665 _ q20 q669)))
   have q681 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q665 _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ q680
   have q682 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q114 q110 q12 _ q681 q115
   have q683 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ q665 _ _ q118 (@Tropic.Mag.rightMark q7 q665 _ _ (@Tropic.Mag.leftMark q7 q665 _ _ (Tropic.Mag.rootMark q7 q665)))) _ (@Tropic.Mag.weak q7 _ q665 q64 _ _
     (@Tropic.spot_intro q7 _ 13 _ 43 rfl rfl) _ _ q118 (Tropic.Step.cost_lb q7 (Q 509999900)) (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.leftMark q7 q665 q64 q19 (@Tropic.Mag.leftMark q7 q665 _ q20 q669)))
   have q684 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q665 _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ q683
   have q685 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ (@Tropic.spot_intro q7 _ 13 _ 43 rfl rfl) q10 q12 _ q684 (@Tropic.checked q7 _ _ 43 rfl (@Eq.refl Bool true))
   have q686 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q678 q682) q685
   have q687 := Tropic.Mag.joinOut _ _ _ _ q686 (@Tropic.Mag.forceOut q7 _ q665 _ q9 _ q63 _ _ q62 q14 q12 _ q667 q69)
   have q689 := Tropic.Mag.ofUnit _ _ q65 _ (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofInv q7 _ q19 _ q83 q46 _ (@Tropic.spot_intro q7 _ 31 q46 43 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q79)))
   have q690 := Tropic.Mag.plus _ _ _ _ q689 _ (@Tropic.Mag.strong q7 _ q65 q15 q9 _ q63 q19 _ q83 q79 q12)
   have q691 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 _ q65 _ (@Tropic.Mag.ofUnit q7 _ q65 _ (@Tropic.Mag.ofOne q7 _ _ q63)) 2) _ q690
   have q694 := fun (q688 : ¬Tropic.Cmp q7 (Scale.v G) q46 q9) => have q692 := (Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ (@Tropic.spot_intro q7 _ 31 q46 43 rfl rfl) q688 q12 _ q691 (@Tropic.checked q7 _ _ 43 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q70 q692) :)
   have q695 := Tropic.Op.impApp _ _ (@Scale.res_approx G tread) (Classical.byContradiction q694)
   have q696 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q9 q56) (@Iff.refl _) q695
   have q699 := fun (q697 : Tropic.Good q7 false false q46) => Tropic.Step.cmp_z _ _ _ _ q79 (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q19 q46 rfl _ _) q697)
   have q701 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q665 _ (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofOne q7 _ _ q63))) _ (@Tropic.Mag.ofUnit q7 _ q665 _ (@Tropic.Mag.ofInv q7 _ q19 _ q83 q46 _
     (@Tropic.spot_intro q7 _ 31 q46 43 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q79)))
   have q706 := fun (q664 : Tropic.Promo q7 true q46 q56) => have q700 := (Tropic.Step.cmp_link _ q64 _ _ (Tropic.Step.promo_cmp _ _ _ _ q664) q699 :); have q702 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ q665 q64 q19 _ q83 _ _ q77
     (Tropic.Step.cost_lb q7 q19) (Tropic.Step.cmp_z _ _ _ _ q79) (@Tropic.Mag.leftMark q7 q665 q64 q19 (@Tropic.Mag.leftMark q7 q665 _ q20 q669))) _ (@Tropic.Mag.weak q7 _ q665 q64 q46 _ (@Tropic.spot_intro q7 _ 31 q46 43 rfl rfl) q56 _
     (@Tropic.spot_intro q7 _ 43 q56 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q664) q699 (@Tropic.Mag.leftMark q7 q665 q64 q19 (@Tropic.Mag.leftMark q7 q665 _ q20 q669))) :); have q703 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.marked q7 _ q665 q19 _ q77 (@Tropic.Mag.rightMark q7 q665 q64 q19 (@Tropic.Mag.leftMark q7 q665 _ q20 q669))) _ q702 :); have q704 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q7 _ 43 q56 43 rfl rfl) _ _ q63 q696 q700 _ (Tropic.Mag.plus _ _ _ _ q701 _ q703) (@Tropic.checked q7 _ _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q687 q704) :)
   have q707 := Tropic.Op.subRow q7 q46 (Scale.R.val (Scale.res G tread))
   have q708 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q46 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q709 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q660 q708
   have q710 := Tropic.X.NF.sub _ _ _ _ _ _ _ q707 (Tropic.X.NF.atom q7 q46) q659 q709
   have q711 := Tropic.X.D.lack q7 q46 true q56 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q46 (nat_lit 1) (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) (Scale.R.val (Scale.res G tread)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q7))))) q710 q706
   have q712 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q46 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q713 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q712 q660 q156
   have q714 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q46 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q715 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q25 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q46 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))))
   have q716 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q714 q660 q715
   have q717 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q46 _ _ _ q663 q657) (Tropic.X.D.negate _ _ _ _ _ q711 q713) q716
   have q718 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q720 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q721 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q46 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q722 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q720 q721
   have q723 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q46 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q727 := fun (q656 : ¬Tropic.Promo q7 true q46 q25) => have q719 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q7 q46 _ q25 _ (Tropic.X.NF.atom q7 q25) q656) q718 :); have q724 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q719 q717 q722) (Tropic.X.NF.atom q7 q46) q723 :); have q725 := (Iff.mp (Tropic.Step.inv_good q7 q19 q46 rfl true true) q724 :);
     (@Iff.mp (0 < q19) (¬Tropic.Good q7 true true q19) (Tropic.Op.ltNot q7 q126 q19) (@And.left _ _ (@Q_large _)) q725 :)
   have q728 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q727)
   have q729 := Tropic.Mag.weak _ _ _ q64 _ _ (@Tropic.spot_intro q7 _ 31 q46 43 rfl rfl) _ _ q526 q728 q699 q615
   have q734 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q64 q21) q8) (Q 509999900)) (Scale.v G))
   have q735 := Tropic.Mag.weak _ _ _ _ _ _ q62 _ _ q63 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.rightMark _ _ _ _ q734)
   have q736 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q62 q68 q12 _ q735 q69
   have q737 := Tropic.Mag.marked _ _ _ _ _ q107 (@Tropic.Mag.rightMark q7 _ _ q8 (@Tropic.Mag.leftMark q7 _ _ _ (@Tropic.Mag.leftMark q7 _ _ _ q734)))
   have q738 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 _ _ q8 (@Tropic.Mag.leftMark q7 _ _ _ (@Tropic.Mag.leftMark q7 _ _ _ q734)))
   have q739 := Tropic.Mag.weak _ _ _ q64 _ _ q114 _ _ q107 (Tropic.Step.cost_lb q7 q8) (Tropic.Step.cmp_z _ _ _ _ q110) q738
   have q740 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ (Tropic.Mag.plus _ _ _ _ q737 _ q739)
   have q741 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q114 q110 q12 _ q740 q115
   have q742 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ q118 (@Tropic.Mag.rightMark q7 _ _ _ (@Tropic.Mag.leftMark q7 _ _ _ q734))) _ (@Tropic.Mag.weak q7 _ _ q64 _ _ (@Tropic.spot_intro q7 _ 13 _ 43 rfl rfl) _ _ q118
     (Tropic.Step.cost_lb q7 (Q 509999900)) (Tropic.Step.cmp_z _ _ _ _ q10) q738)
   have q743 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ q742
   have q744 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ (@Tropic.spot_intro q7 _ 13 _ 43 rfl rfl) q10 q12 _ q743 (@Tropic.checked q7 _ _ 43 rfl (@Eq.refl Bool true))
   have q745 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q736 q741) q744
   have q746 := Tropic.Mag.joinOut _ _ _ _ q745 (@Tropic.Mag.forceOut q7 _ _ _ q9 _ q63 _ _ q62 q14 q12 _ q735 q69)
   have q747 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 _ _ q8 (@Tropic.Mag.leftMark q7 _ _ _ (@Tropic.Mag.leftMark q7 _ _ _ q734)))
   have q748 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q98 q747) _ (@Tropic.Mag.weak q7 _ _ q64 q21 _ q104 _ _ q98 (Tropic.Step.cost_lb q7 q21) (Tropic.Step.cmp_z _ _ _ _ q100) q738)
   have q749 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ q748
   have q752 := fun (q733 : ¬Tropic.Cmp q7 (Scale.v G) q21 q9) => have q750 := (Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q104 q733 q12 _ q749 q105 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q746 q750) :)
   have q753 := Tropic.Op.impApp _ _ (@Scale.res_approx G spark) (Classical.byContradiction q752)
   have q754 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q9 q57) (@Iff.refl _) q753
   have q760 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q761 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q762 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q760 q761
   have q763 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q21 q28) (Tropic.X.NF.atom q7 q21) (Tropic.X.NF.atom q7 q28) q762
   have q765 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q766 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q760 q765 q156
   have q768 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q769 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q765 q768
   have q788 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                          (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                          Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                          Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                          fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                          q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 24 q31 43 rfl rfl
   have q789 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                          (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                          Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                          Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                          fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                          q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 25 q33 43 rfl rfl
   have q790 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                          (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                          Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                          Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                          fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                          q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 26 q35 43 rfl rfl
   have q794 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q795 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q44 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q796 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q794 q795
   have q797 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q44 q8) (Tropic.X.NF.atom q7 q44) (Tropic.X.NF.atom q7 q8) q796
   have q798 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q44 q8) (@QN_cast _))
   have q799 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q44 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q801 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q44 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q802 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q803 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q801 q802
   have q807 := fun (q793 : ¬Tropic.Cmp q7 q64 q8 q44) => have q800 := (Tropic.X.D.small q7 true q8 true q44 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q44 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (Tropic.X.NF.atom q7 q44) q793 :); have q804 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q800 q799) (Tropic.X.D.good _ _ q8 _ _ _ q797 q798) q803 :);
     have q805 := (Tropic.X.D.doneNeg _ _ _ _ _ q804 (Tropic.X.NF.atom q7 q8) q794 :); (@Iff.mp (0 < q8) (¬Tropic.Good q7 true true q8) (Tropic.Op.ltNot q7 q126 q8) (@And.left _ _ (@Q_large _)) q805 :)
   have q808 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q807) (Tropic.Step.cmp_z _ _ _ _ q110)
   have q809 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                          (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                          Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                          Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                          fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                          q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 29 q44 43 rfl rfl
   have q810 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                          (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                          Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                          Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                          fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                          q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 30 q45 43 rfl rfl
   have q811 := Tropic.Mag.ofInv _ _ _ _ q809 _ _ q810 (@Eq.refl (Hy ℝ) q45) q808
   have q812 := Tropic.Mag.ofUnit _ _ q170 _ (Tropic.Mag.negUnit _ _ _ q811)
   have q815 := fun (q813 : Tropic.Good q7 false false q45) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q807) (Tropic.Step.cmp_z _ _ _ _ q110) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q44 q45 (@Eq.refl (Hy ℝ) q45) _ _) q813)
   have q816 := Tropic.Step.prod_nz q7 q46 q45 q47 (Tropic.Op.divRow q7 q46 q44) q699 q815
   have q817 := Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q7 _ 31 q46 43 rfl rfl) _ _ q810 _ _ (@Tropic.spot_intro q7 _ 32 q47 43 rfl rfl) (Tropic.Op.divRow q7 q46 q44) q816
   have q818 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q170 _ q817) _ (@Tropic.Mag.marked q7 _ q170 q21 _ q98 (@Tropic.Mag.rightMark q7 q170 _ q21 (Tropic.Mag.rootMark q7 q170)))
   have q823 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q60 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q824 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q394)
   have q825 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q823 q824
   have q826 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q31 q60) (Tropic.X.NF.atom q7 q31) (Tropic.X.NF.atom q7 q60) q825
   have q827 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q31 q60)) (Tropic.Op.eqSub q7 q31 q60) (@Iff.mp _ _ (@RTrop.eq G _ _) (@err G qi1))
   have q828 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q45 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q829 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q46 _ _ _ 1 q828
   have q830 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q829 (@Eq.refl Bool true)
   have q831 := Tropic.X.NF.mul _ q46 _ q47 _ _ _ (Tropic.Op.divRow q7 q46 q44) (Tropic.X.NF.atom q7 q46) (Tropic.X.NF.atom q7 q45) q830
   let q832 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q46 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q45 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q7))))
   have q844 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q65)
   have q850 := fun (q835 : ¬Tropic.Cmp q7 (Scale.v G) q47 q9) => have q839 := (fun (q836 : Tropic.Good q7 false false q44) => have q837 := (Iff.mpr (Tropic.Step.inv_good q7 q44 q45 rfl false false) q836 :);
     have q838 := (Tropic.Step.prod_right _ q46 _ q47 (Tropic.Op.divRow q7 q46 q44) q837 :); (Tropic.Step.cmp_z _ _ _ _ q835 q838 :) :); have q840 := (Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q809 _ _ q810 rfl q839) :);
     have q841 := (Tropic.Mag.plus _ _ _ _ q689 _ (Tropic.Mag.ofUnit _ _ q65 _ q840) :); have q842 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 _ q65 _ (@Tropic.Mag.ofUnit q7 _ q65 _ (@Tropic.Mag.ofOne q7 _ _ q63)) 3) _ q841 :);
     have q843 := (Tropic.X.Gap.lower _ _ (Tropic.X.G.gap _ _ _ (XRTrop.hnat breadth) rfl) q839 :); have q845 := (Tropic.Mag.weak _ _ _ q64 _ _ q63 _ _ q809 q843 q12 q844 :); have q846 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.strong q7 _ q65 q15 q9 _ q63 q19 _ q83 q79 q12) _ q845 :); have q847 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q65 _ (@Tropic.Mag.ofMul q7 _ q46 _ (@Tropic.spot_intro q7 _ 31 q46 43 rfl rfl) q45 _ q810 q47 _
     (@Tropic.spot_intro q7 _ 32 q47 43 rfl rfl) (Tropic.Op.divRow q7 q46 q44) (@Tropic.Step.cmp_z q7 _ q47 q9 q835))) _ q846 :); have q848 := (Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ (@Tropic.spot_intro q7 _ 32 q47 43 rfl rfl) q835 q12 _
     (Tropic.Mag.plus _ _ _ _ q842 _ q847) (@Tropic.checked q7 _ _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q70 q848) :)
   have q851 := Tropic.Op.impApp _ _ (@Scale.res_approx G q47) (Classical.byContradiction q850)
   have q852 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q9 q61) (@Iff.refl _) q851
   have q856 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ q665 q64 q23 _ q194 q22 _ q251 (Tropic.Step.cost_ub _ _ q250) q190 (@Tropic.Mag.leftMark q7 q665 q64 q19 (@Tropic.Mag.leftMark q7 q665 _ q20 q669))) _ q670
   have q857 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ q665 q64 q20 _ q88 _ _ q89 (Tropic.Step.cost_lb q7 q20) (Tropic.Step.cmp_z _ _ _ _ q87) (@Tropic.Mag.leftMark q7 q665 q64 q19 (@Tropic.Mag.leftMark q7 q665 _ q20 q669))) _
     (@Tropic.Mag.weak q7 _ q665 q64 q22 _ q251 q20 _ q88 (Classical.byContradiction q268) q245 (@Tropic.Mag.leftMark q7 q665 q64 q19 (@Tropic.Mag.leftMark q7 q665 _ q20 q669)))
   have q858 := Tropic.Mag.forceMark _ _ _ _ _ q194 _ (Tropic.Mag.plus _ _ _ _ q856 _ q857) (@Tropic.checked q7 _ _ 43 rfl (@Eq.refl Bool true))
   have q862 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q665 _ (@Tropic.Mag.ofInv q7 _ q19 _ q83 q46 _ (@Tropic.spot_intro q7 _ 31 q46 43 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q79))) _ (@Tropic.Mag.marked q7 _ q665 q19 _ q77
     (@Tropic.Mag.rightMark q7 q665 q64 q19 (@Tropic.Mag.leftMark q7 q665 _ q20 q669)))
   have q863 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ q665 _ q33 _ q789 q9 _ q63 (@Tropic.X.G.upper q7 _ q33 (@XRTrop.val G q34) (@Eq.refl Bool true)) (@Tropic.Step.cmp_link q7 q64 q9 q33 (@Tropic.Step.promo_cmp q7 q9 q33 _
     (Classical.byContradiction q327)) q12) q666) _ q862
   have q865 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ q665 q64 q19 _ q83 _ _ q77 (Tropic.Step.cost_lb q7 q19) (Tropic.Step.cmp_z _ _ _ _ q79) (@Tropic.Mag.leftMark q7 q665 q64 q19 (@Tropic.Mag.leftMark q7 q665 _ q20 q669))) _
     (Tropic.Mag.marked _ _ _ _ _ q98 q674)
   have q875 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q832
   have q876 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q823 q875
   have q877 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q47 q60) q831 (Tropic.X.NF.atom q7 q60) q876
   have q879 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q46 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q45 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q880 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q879 q823 q156
   have q881 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q60 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q882 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q879 q881
   have q896 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q276 rfl
   have q898 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q327)
   have q903 := fun (q901 : Tropic.Good q7 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q901)
   have q907 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                          (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                          Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                          Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                          fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                          q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 3 q18 43 rfl rfl
   have q909 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ q64 q64 q16 _ (@Tropic.spot_intro q7 _ 4 q16 43 rfl rfl) q18 _ q907 (@Tropic.Step.cost_lb q7 q16) (@Tropic.Step.cmp_link q7 q64 q15 q16 (@Tropic.Step.promo_cmp q7 q15 q16 _
     (Classical.byContradiction q167)) q128) (Tropic.Mag.rootMark q7 q64)) _ (@Tropic.Mag.weak q7 _ q64 q64 q15 _ q129 q16 _ (@Tropic.spot_intro q7 _ 4 q16 43 rfl rfl) (@Tropic.Step.promo_cmp q7 q15 q16 _
     (Classical.byContradiction q167)) q128 (Tropic.Mag.rootMark q7 q64))
   have q910 := @Iff.mp _ (¬Tropic.Cmp q7 q64 q15 q9) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q911 := Tropic.checked q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                       (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                       Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                       Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                       fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                       q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40) (Tropic.fork q7 28
     (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h => q50))))
     (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))))))) 43 rfl rfl
   have q913 := fun (q900 : Tropic.Cmp q7 q64 q18 q9) => have q904 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 3 q18 43 rfl rfl) _ _ q63 q900 q903 (Tropic.Mag.rootMark q7 q64) :); have q905 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q7 _ q64 _ (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofOne q7 _ _ q63))) _ q904 :); have q906 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 _ 3 q18 43 rfl rfl) _ q905 (@Tropic.checked q7 _ _ 43 rfl
     (@Eq.refl Bool true)) :); have q908 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q64 _ (@Tropic.Mag.ofOne q7 _ _ q63)) _ (Tropic.Mag.marked _ _ _ _ _ q907 q906) :);
     have q912 := (Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q129 q910 q12 _ (Tropic.Mag.plus _ _ _ _ q908 _ q909) q911 :); (Tropic.Mag.finish _ _ q912 :)
   have q914 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                          (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                          Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                          Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                          fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                          q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 4 q16 43 rfl rfl
   have q915 := Tropic.Mag.weak _ _ _ q64 _ _ q907 _ _ q914 (Tropic.Step.cost_ub _ _ q913) q903 (Tropic.Mag.twoMark q7 q170)
   have q916 := Tropic.Mag.plus _ _ _ _ q915 _ (@Tropic.Mag.marked q7 _ q170 q15 _ q130 (@Tropic.Mag.leftMark q7 q170 q15 q19 (Tropic.Mag.leftMark _ _ _ _ q171)))
   have q919 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                          (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                          Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                          Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                          fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                          q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 45 q58 43 rfl rfl
   have q920 := @Iff.mp _ (Tropic.Cmp q7 q16 q58 q9) (@RTrop.grow G (nGoal G) (Ray.energy (X z a)) 1) (@mild _ _ _ _ _ qi2 qi3 qi4 pos z qi1 a)
   have q932 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q286 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q934 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q59 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q935 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q286) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q59
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q937 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 2, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q286)
   have q938 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 2, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q286)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q59 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q939 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q937 q938
   have q941 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q942 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q286 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q943 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q941 q942 q156
   have q944 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q59 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q945 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q943 q944 q156
   have q949 := Tropic.spot_intro q7 ({ base := 43, env := Tropic.fork q7 23 (Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q7 3
                                          (fun h => q18) (Tropic.fork q7 4 (fun h => q16) fun h => q19))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 7 (fun h => q20) fun h =>
                                          Tropic.Step.cost q7 q20)) (Tropic.fork q7 9 (fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                                          Tropic.Step.cost q7 q8) (Tropic.fork q7 13 (fun h => Q 509999900) fun h => Tropic.Step.cost q7 (Q 509999900))) (Tropic.fork q7 15 (fun h => q15) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q15)
                                          fun h => q23))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q24) fun h => q25)) (Tropic.fork q7 21 (fun h => q26) (Tropic.fork q7 22 (fun h => q29) fun h =>
                                          q30))))) (Tropic.fork q7 35 (Tropic.fork q7 29 (Tropic.fork q7 26 (Tropic.fork q7 24 (fun h => q31) (Tropic.fork q7 25 (fun h => q33) fun h => q35)) (Tropic.fork q7 27 (fun h => q40)
     (Tropic.fork q7 28 (fun h => q43) fun h => q44))) (Tropic.fork q7 32 (Tropic.fork q7 30 (fun h => q45) (Tropic.fork q7 31 (fun h => q46) fun h => q47)) (Tropic.fork q7 33 (fun h => q28) (Tropic.fork q7 34 (fun h => q48) fun h =>
     q50)))) (Tropic.fork q7 41 (Tropic.fork q7 38 (Tropic.fork q7 36 (fun h => q51) (Tropic.fork q7 37 (fun h => q52) fun h => Tropic.Step.cost q7 q53)) (Tropic.fork q7 39 (fun h => q53) (Tropic.fork q7 40 (fun h => q11) fun h => q54)))
     (Tropic.fork q7 44 (Tropic.fork q7 42 (fun h => q55) (Tropic.fork q7 43 (fun h => q56) fun h => q57)) (Tropic.fork q7 45 (fun h => q58) (Tropic.fork q7 46 (fun h => q59) fun h => q61))))) }) 46 q59 43 rfl rfl
   have q950 := @Iff.mp _ (Tropic.Cmp q7 q16 q59 q9) (@RTrop.grow G (nGoal G) q32 1) (@mild _ _ _ _ _ qi2 qi3 qi4 pos z qi1 (oppSet a))
   have q960 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q961 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q164 q960
   have q967 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q167)
   have q969 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q65 _ (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofOne q7 _ _ q63))) _ (@Tropic.Mag.scaleLB q7 _ q65 q16 _ q907)
   have q973 := fun (q1 : ¬Much (ruby G) q4 1) => have q182 := (fun (q181 : ¬Grow (ruby G) 1 q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q181) :); have q183 := (@Iff.mp _ (Tropic.Cmp q7 q22 q9 q24) (@RTrop.grow G (ruby G) 1 q4)
     (Classical.byContradiction q182) :); have q272 := (Tropic.Mag.weak _ _ _ _ _ _ q63 _ _ (@Tropic.spot_intro q7 _ 19 q24 43 rfl rfl) q183 q12 q271 :); have q273 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q170 _
     (@Tropic.Mag.ofOne q7 _ _ q63)) _ q272 :); have q335 := (fun (q333 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q24) => Tropic.Step.cmp_link _ _ _ _ q183 q12 (@Iff.mp _ _ (@Tropic.Op.eqZero q7 q24) q333) :);
     have q336 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q4) (Iff.mpr (@Iff.refl _) q335) :); have q338 := (fun (q331 : ¬Tropic.Cmp q7 (Scale.v G) q9 q332) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q332) (@Iff.refl _) q336 (@Iff.mpr _ _
     (@Iff.refl _) q331) :); have q354 := (fun (q339 : Tropic.Cmp q7 q64 q24 q50) => have q350 := (Tropic.Step.cmp_link _ _ _ _ q339 (Tropic.Step.cmp_link _ _ _ _ q183 q12) :); have q351 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q7 _ _ q22 q9 _ q63 q24 _ (@Tropic.spot_intro q7 _ 19 q24 43 rfl rfl) q183 q12 (@Tropic.Mag.rightMark q7 _ q169 q22 (@Tropic.Mag.rootMark q7 _))) _ (@Tropic.Mag.weak q7 _ _ q64 q24 _
     (@Tropic.spot_intro q7 _ 19 q24 43 rfl rfl) q50 _ (@Tropic.spot_intro q7 _ 35 q50 43 rfl rfl) q339 (Tropic.Step.cmp_link _ _ _ _ q183 q12) (@Tropic.Mag.twoMark q7 _)) :); have q352 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q7 _ 35 q50 43 rfl rfl) _ _ q63 q349 q350 _ q351 (@Tropic.checked q7 _ _ 43 rfl (@Eq.refl Bool true)) :); have q353 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q343 q346) q352 :);
     (Tropic.Mag.finish _ _ q353 :) :); have q356 := (Tropic.X.D.small q7 true q24 true q50 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q355) (Tropic.X.NF.atom q7 q50) q354 :); have q368 := (fun
     (q359 : Tropic.Cmp q7 q64 q24 q51) => have q364 := (Tropic.Step.cmp_link _ _ _ _ q359 (Tropic.Step.cmp_link _ _ _ _ q183 q12) :); have q365 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ _ q22 q9 _ q63 q24 _
     (@Tropic.spot_intro q7 _ 19 q24 43 rfl rfl) q183 q12 (@Tropic.Mag.rightMark q7 _ q169 q22 (@Tropic.Mag.rootMark q7 _))) _ (@Tropic.Mag.weak q7 _ _ q64 q24 _ (@Tropic.spot_intro q7 _ 19 q24 43 rfl rfl) q51 _
     (@Tropic.spot_intro q7 _ 36 q51 43 rfl rfl) q359 (Tropic.Step.cmp_link _ _ _ _ q183 q12) (@Tropic.Mag.twoMark q7 _)) :); have q366 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 36 q51 43 rfl rfl) _ _ q63 q363 q364 _ q365
     (@Tropic.checked q7 _ _ 43 rfl (@Eq.refl Bool true)) :); have q367 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q343 q346) q366 :); (Tropic.Mag.finish _ _ q367 :) :); have q370 := (Tropic.X.D.small q7 true q24 true q51
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q369) (Tropic.X.NF.atom q7 q51) q368 :); have q374 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q356 q358)
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q370 q372) q373 :); have q520 := (fun (q330 : ¬Tropic.Promo q7 true q24 q43) => have q450 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q7 q24 true q43 q441 q442 q330) q449 :);
     have q511 := (Tropic.X.D.plus _ _ _ _ _ _ q374 (Tropic.X.D.plus _ _ _ _ _ _ q450 q495 q507) q510 :); have q513 := (Tropic.X.D.doneNeg _ _ _ _ _ q511 (Tropic.X.NF.atom q7 q24) q512 :); have q514 := (Tropic.X.D.good q7 true q332 true q24
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (Tropic.X.NF.atom q7 q24) q513 :);
     have q515 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q514 q490) (@Tropic.X.NF.sub q7 q126 q24 q332 _ _ _ (@Tropic.Op.subRow q7 q126 q24) rfl (Tropic.X.NF.atom q7 q24) q512) :);
     have q518 := (Tropic.Step.sign_zero _ _ q515 (Tropic.X.D.doneNeg _ _ _ _ _ q516 q517 q490) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q338) q12 q518 :) :); have q521 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q520) :); have q525 := (fun (q329 : Tropic.Good q7 false false q25) => have q522 := (Iff.mpr (Tropic.Step.inv_good q7 q25 q26 rfl false false) q329 :); have q523 := (Tropic.Step.prod_right _ q29 _ q30
     (Tropic.Op.divRow q7 q29 q25) q522 :); (Tropic.Step.cmp_link _ q64 _ _ q521 (Tropic.Step.cmp_link _ _ _ _ q183 q12) (Tropic.Step.prod_left q7 q30 q40 q43 rfl q523) :) :); have q528 := (Tropic.Mag.ofInv _ _ _ _ q526 _ _ q527 (@Eq.refl
     (Hy ℝ) q26) q525 :); have q529 := (Tropic.Mag.ofUnit _ _ q170 _ (Tropic.Mag.negUnit _ _ _ q528) :); have q532 := (fun (q530 : Tropic.Good q7 false false q30) => Tropic.Step.cmp_link _ q64 _ _ q521
     (Tropic.Step.cmp_link _ _ _ _ q183 q12) (Tropic.Step.prod_left q7 q30 q40 q43 rfl q530) :); have q533 := (Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q7 _ 22 q29 43 rfl rfl) _ _ q527 _ _ (@Tropic.spot_intro q7 _ 23 q30 43 rfl rfl)
     (Tropic.Op.divRow q7 q29 q25) q532 :); have q534 := (Tropic.Mag.plus _ _ _ _ q529 _ (Tropic.Mag.ofUnit _ _ q170 _ q533) :); have q628 := (fun (q626 : Tropic.Good q7 false false q40) => Tropic.Step.cmp_link _ q64 _ _ q521
     (Tropic.Step.cmp_link _ _ _ _ q183 q12) (Tropic.Step.prod_right q7 q30 q40 q43 rfl q626) :); have q631 := (Tropic.Mag.weak _ _ _ _ _ _ q63 _ _ (@Tropic.spot_intro q7 _ 19 q24 43 rfl rfl) q183 q12 q630 :);
     have q632 := (Tropic.Mag.plus _ _ _ _ q631 _ (@Tropic.Mag.plus q7 _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (Tropic.Mag.negUnit _ _ _ q528)) _ (@Tropic.Mag.ofUnit q7 _ _ _ q533)) :); have q633 := (Tropic.Step.cmp_link _ q64 _ _ q521
     (Tropic.Step.cmp_link _ _ _ _ q183 q12) :); have q637 := (Tropic.Mag.ofMul _ _ _ _ q634 _ _ q635 _ _ q636 (@Eq.refl (Hy ℝ) q43) q633 :); have q638 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 q576 q53) _ q637 :);
     have q640 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q638 _ q639) _ q539 :); have q646 := (fun (q641 : ¬Tropic.Cmp q7 q64 q29 q28) => have q642 := (Tropic.X.D.small q7 false q29 false q28 (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (Tropic.X.NF.atom q7 q28) q641 :); have q643 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q642 q377) q378 :); have q644 := (Tropic.Step.prod_left q7 q29 q26 q30 (Tropic.Op.divRow q7 q29 q25) q643 :); (Tropic.Step.cmp_link _ q64 _ _ q521 (Tropic.Step.cmp_link _ _ _ _ q183 q12)
     (Tropic.Step.prod_left q7 q30 q40 q43 rfl q644) :) :); have q650 := (fun (q647 : Tropic.Good q7 false false q29) => have q648 := (Tropic.Step.prod_left q7 q29 q26 q30 (Tropic.Op.divRow q7 q29 q25) q647 :);
     (Tropic.Step.cmp_link _ q64 _ _ q521 (Tropic.Step.cmp_link _ _ _ _ q183 q12) (Tropic.Step.prod_left q7 q30 q40 q43 rfl q648) :) :); have q653 := (Tropic.Mag.weak _ _ _ _ _ _ q651 _ _ q652 (Classical.byContradiction q646) q650 q615 :);
     have q654 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ _ q64 q21 _ q104 _ _ q98 (Tropic.Step.cost_lb q7 q21) (Tropic.Step.cmp_z _ _ _ _ q100) q615) _ q653 :); have q655 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.marked _ _ _ _ _ q98 q544) _ q654 :); have q730 := (Tropic.Mag.plus _ _ _ _ q729 _ (@Tropic.Mag.weak q7 _ _ q64 q24 _ (@Tropic.spot_intro q7 _ 19 q24 43 rfl rfl) q43 _ q636 q521
     (Tropic.Step.cmp_link _ _ _ _ q183 q12) q615) :); have q755 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q646) q650 :); have q759 := (fun (q732 : Tropic.Cmp q7 q64 q28 q57) => have q756 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q7 _ q65 _ q9 _ q63 q28 _ q652 (@Tropic.X.G.lower q7 _ q28 (@XRTrop.val G _) (@Eq.refl Bool true) q755) q12 q66) _ (@Tropic.Mag.weak q7 _ q65 q64 q28 _ q652 q57 _ (@Tropic.spot_intro q7 _ 44 q57 43 rfl rfl) q732 q755
     (@Tropic.Mag.leftMark q7 q65 q64 _ (Tropic.Mag.rootMark q7 q65))) :); have q757 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 44 q57 43 rfl rfl) _ _ q63 q754 (Tropic.Step.cmp_link _ _ _ _ q732 q755) _ q756
     (@Tropic.checked q7 _ _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q70 q757) :) :); have q764 := (Tropic.X.D.small q7 false q28 true q57 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7)
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))) q763 q759 :); have q773 := (fun (q731 : ¬Tropic.Cmp q7 q64 q28 q21) =>
     have q767 := (Tropic.X.D.small q7 false q28 false q21 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
     (Tropic.X.NF.atom q7 q21) q731 :); have q770 := (Tropic.X.D.plus _ _ _ _ _ _ q767 (Tropic.X.D.negate _ _ _ _ _ q764 q766) q769 :); have q771 := (Tropic.X.D.donePos _ _ _ _ q770 (Tropic.X.NF.atom q7 q28) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q646) q650 q771 :) :); have q774 := (Tropic.Mag.weak _ _ _ _ _ _ q652 _ _ q104 (Classical.byContradiction q773) q755 q615 :); have q780 := (fun
     (q536 : Tropic.Cmp q7 q64 q40 q54) => have q775 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ _ q64 q40 _ q635 q54 _ (@Tropic.spot_intro q7 _ 41 q54 43 rfl rfl) q536 q628 q615) _ q774 :);
     have q776 := (Tropic.Mag.plus _ _ _ _ q655 _ (Tropic.Mag.plus _ _ _ _ q730 _ q775) :); have q777 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q632 _ q640) _ q776 :); have q778 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q7 _ 41 q54 43 rfl rfl) _ _ q63 q625 (Tropic.Step.cmp_link _ _ _ _ q536 q628) _ q777 (@Tropic.checked q7 _ _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q622 q778) :) :);
     have q781 := (Tropic.X.D.small q7 false q40 false q54 q389 (Tropic.X.NF.atom q7 q54) q780 :); have q786 := (fun (q535 : ¬Tropic.Cmp q7 q64 q40 q35) => have q782 := (Tropic.X.D.small q7 false q40 false q35 q408 q409 q535 :);
     have q783 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q781 q392) q782 q415 :); have q784 := (Tropic.Step.prod_right q7 q30 q40 q43 rfl (Tropic.X.D.donePos _ _ _ _ q783 q416) :);
     (Tropic.Step.cmp_link _ q64 _ _ q521 (Tropic.Step.cmp_link _ _ _ _ q183 q12) q784 :) :); have q787 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q786) q628 :); have q791 := (Tropic.Mag.ofMul _ _ _ _ q788 _ _ q789 _ _ q790
     (@Eq.refl (Hy ℝ) q35) q787 :); have q792 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q170 _ q791) _ (@Tropic.Mag.ofUnit q7 _ q170 _ q637) :); have q819 := (Tropic.Mag.plus _ _ _ _ q792 _ (Tropic.Mag.plus _ _ _ _ q812 _ q818) :);
     have q820 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q273 _ q534) _ q819 :); have q821 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 _ q170 _ (@Tropic.Mag.weak q7 _ q170 q64 q21 _ q104 _ _ q98 (Tropic.Step.cost_lb q7 q21)
     (Tropic.Step.cmp_z _ _ _ _ q100) (Tropic.Mag.twoMark q7 q170)) _ (@Tropic.Mag.weak q7 _ q170 q64 q29 _ q651 q28 _ q652 (Classical.byContradiction q646) q650 (Tropic.Mag.twoMark q7 q170))) _ (@Tropic.Mag.plus q7 _ q170 _
     (@Tropic.Mag.weak q7 _ q170 q64 q46 _ (@Tropic.spot_intro q7 _ 31 q46 43 rfl rfl) q25 _ q526 q728 q699 (Tropic.Mag.twoMark q7 q170)) _ (@Tropic.Mag.weak q7 _ q170 q64 q24 _ (@Tropic.spot_intro q7 _ 19 q24 43 rfl rfl) q43 _ q636 q521
     (Tropic.Step.cmp_link _ _ _ _ q183 q12) (Tropic.Mag.twoMark q7 q170))) :); have q855 := (fun (q853 : Tropic.Good q7 false false q31) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q786) q628
     (Tropic.Step.prod_left q7 q31 q33 q35 rfl q853) :); have q859 := (Tropic.Mag.weak _ _ _ _ _ _ q63 _ _ (@Tropic.spot_intro q7 _ 19 q24 43 rfl rfl) q183 q12 q858 :); have q860 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q665 _
     (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofOne q7 _ _ q63))) _ q859 :); have q861 := (Tropic.Mag.plus _ _ _ _ q860 _ (@Tropic.Mag.plus q7 _ q665 _ (@Tropic.Mag.ofUnit q7 _ q665 _ (Tropic.Mag.negUnit _ _ _ q528)) _
     (@Tropic.Mag.ofUnit q7 _ q665 _ q533)) :); have q864 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 _ q665 _ (@Tropic.Mag.ofUnit q7 _ q665 _ q791) _ (@Tropic.Mag.ofUnit q7 _ q665 _ q637)) _ q863 :);
     have q866 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ q665 q64 q21 _ q104 _ _ q98 (Tropic.Step.cost_lb q7 q21) (Tropic.Step.cmp_z _ _ _ _ q100) (@Tropic.Mag.leftMark q7 q665 q64 q19 (@Tropic.Mag.leftMark q7 q665 _ q20 q669))) _
     (@Tropic.Mag.weak q7 _ q665 q64 q29 _ q651 q28 _ q652 (Classical.byContradiction q646) q650 (@Tropic.Mag.leftMark q7 q665 q64 q19 (@Tropic.Mag.leftMark q7 q665 _ q20 q669))) :); have q867 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q7 _ q665 q64 q46 _ (@Tropic.spot_intro q7 _ 31 q46 43 rfl rfl) q25 _ q526 q728 q699 (@Tropic.Mag.leftMark q7 q665 q64 q19 (@Tropic.Mag.leftMark q7 q665 _ q20 q669))) _ (@Tropic.Mag.weak q7 _ q665 q64 q24 _
     (@Tropic.spot_intro q7 _ 19 q24 43 rfl rfl) q43 _ q636 q521 (Tropic.Step.cmp_link _ _ _ _ q183 q12) (@Tropic.Mag.leftMark q7 q665 q64 q19 (@Tropic.Mag.leftMark q7 q665 _ q20 q669))) :); have q874 := (fun
     (q834 : Tropic.Cmp q7 q64 q31 q61) => have q868 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ q665 q64 q28 _ q652 q21 _ q104 (Classical.byContradiction q773) q755 (@Tropic.Mag.leftMark q7 q665 q64 q19
     (@Tropic.Mag.leftMark q7 q665 _ q20 q669))) _ (@Tropic.Mag.weak q7 _ q665 q64 q31 _ q788 q61 _ (@Tropic.spot_intro q7 _ 47 q61 43 rfl rfl) q834 q855 (@Tropic.Mag.leftMark q7 q665 q64 q19 (@Tropic.Mag.leftMark q7 q665 _ q20 q669))) :);
     have q869 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ q665 q64 q40 _ q635 q35 _ q790 (Classical.byContradiction q786) q628 (@Tropic.Mag.leftMark q7 q665 q64 q19 (@Tropic.Mag.leftMark q7 q665 _ q20 q669))) _ q868 :);
     have q870 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q865 _ q866) _ (Tropic.Mag.plus _ _ _ _ q867 _ q869) :); have q871 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q861 _ q864) _ q870 :);
     have q872 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 47 q61 43 rfl rfl) _ _ q63 q852 (Tropic.Step.cmp_link _ _ _ _ q834 q855) _ q871 (@Tropic.checked q7 _ _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q687 q872) :) :); have q878 := (Tropic.X.D.small q7 false q31 true q61 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q832 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q7) q60 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))) q877 q874 :); have q887 := (fun (q822 : ¬Tropic.Cmp q7 q64 q31 q47) => have q833 := (Tropic.X.D.small q7 false q31 false q47 q832 q831 q822 :);
     have q883 := (Tropic.X.D.plus _ _ _ _ _ _ q833 (Tropic.X.D.negate _ _ _ _ _ q878 q880) q882 :); have q884 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q31 _ _ _ q826 q827) q883 q825 :);
     have q885 := (Tropic.X.D.donePos _ _ _ _ q884 (Tropic.X.NF.atom q7 q31) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q786) q628 (Tropic.Step.prod_left q7 q31 q33 q35 rfl q885) :) :);
     have q888 := (Tropic.Mag.weak _ _ _ _ _ _ q788 _ _ (@Tropic.spot_intro q7 _ 32 q47 43 rfl rfl) (Classical.byContradiction q887) q855 (Tropic.Mag.twoMark q7 q170) :); have q894 := (fun (q328 : Tropic.Cmp q7 q64 q33 q9) =>
     have q889 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ q170 q64 q33 _ q789 q9 _ q63 q328 (@Tropic.Step.cmp_link q7 q64 q9 q33 (@Tropic.Step.promo_cmp q7 q9 q33 _ (Classical.byContradiction q327)) q12)
     (Tropic.Mag.twoMark q7 q170)) _ (@Tropic.Mag.weak q7 _ q170 q64 q8 _ q114 q44 _ q809 (Classical.byContradiction q807) (Tropic.Step.cmp_z _ _ _ _ q110) (Tropic.Mag.twoMark q7 q170)) :); have q890 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q7 _ q170 _ (@Tropic.Mag.weak q7 _ q170 q64 q40 _ q635 q35 _ q790 (Classical.byContradiction q786) q628 (Tropic.Mag.twoMark q7 q170)) _ (@Tropic.Mag.weak q7 _ q170 q64 q28 _ q652 q21 _ q104
     (Classical.byContradiction q773) q755 (Tropic.Mag.twoMark q7 q170))) _ (Tropic.Mag.plus _ _ _ _ q888 _ q889) :); have q891 := (Tropic.Mag.plus _ _ _ _ q820 _ (Tropic.Mag.plus _ _ _ _ q821 _ q890) :);
     have q892 := (Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q114 q110 q12 _ q891 (@Tropic.checked q7 _ _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q180 q892) :) :);
     have q895 := (Tropic.X.D.small _ true _ true q9 _ (Tropic.X.NF.one q7) q894 :); have q924 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ q170 q64 q29 _ q651 q28 _ q652 (Classical.byContradiction q646) q650
     (Tropic.Mag.twoMark q7 q170)) _ (@Tropic.Mag.plus q7 _ q170 _ (@Tropic.Mag.weak q7 _ q170 q64 q46 _ (@Tropic.spot_intro q7 _ 31 q46 43 rfl rfl) q25 _ q526 q728 q699 (Tropic.Mag.twoMark q7 q170)) _ (@Tropic.Mag.weak q7 _ q170 q64 q24 _
     (@Tropic.spot_intro q7 _ 19 q24 43 rfl rfl) q43 _ q636 q521 (Tropic.Step.cmp_link _ _ _ _ q183 q12) (Tropic.Mag.twoMark q7 q170))) :); have q925 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 _ q170 _
     (@Tropic.Mag.marked q7 _ q170 q21 _ q98 (@Tropic.Mag.rightMark q7 q170 _ q21 (Tropic.Mag.rootMark q7 q170))) _ (@Tropic.Mag.weak q7 _ q170 q64 q21 _ q104 _ _ q98 (Tropic.Step.cost_lb q7 q21) (Tropic.Step.cmp_z _ _ _ _ q100)
     (Tropic.Mag.twoMark q7 q170))) _ q924 :); have q958 := (fun (q168 : Tropic.Cmp q7 q64 q16 q15) => have q917 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ q170 q64 q15 _ q129 _ _ q130 (Tropic.Step.cost_lb q7 q15) q128
     (Tropic.Mag.twoMark q7 q170)) _ (@Tropic.Mag.weak q7 _ q170 q64 q16 _ q914 q15 _ q129 q168 (@Tropic.Step.cmp_link q7 q64 q15 q16 (@Tropic.Step.promo_cmp q7 q15 q16 _ (Classical.byContradiction q167)) q128)
     (Tropic.Mag.twoMark q7 q170)) :); have q918 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 _ 3 q18 43 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q916 _ q917) (@Tropic.checked q7 _ _ 43 rfl (@Eq.refl Bool true)) :);
     have q930 := (fun (q897 : Tropic.Cmp q7 q64 q33 q58) => have q899 := (Tropic.Step.cmp_link _ _ _ _ q897 (Tropic.Step.cmp_link _ q64 _ _ q898 q12) :); have q921 := (Tropic.Mag.weak _ _ _ _ _ _ q919 _ _ q63 q920 q899 q918 :);
     have q922 := (Tropic.Mag.plus _ _ _ _ q273 _ (Tropic.Mag.plus _ _ _ _ q921 _ q529) :); have q923 := (Tropic.Mag.plus _ _ _ _ q922 _ (@Tropic.Mag.plus q7 _ q170 _ (@Tropic.Mag.plus q7 _ q170 _ (Tropic.Mag.ofUnit _ _ q170 _ q533) _
     (Tropic.Mag.ofUnit _ _ q170 _ q791)) _ (@Tropic.Mag.plus q7 _ q170 _ (@Tropic.Mag.ofUnit q7 _ q170 _ q637) _ (@Tropic.Mag.plus q7 _ q170 _ q812 _ (Tropic.Mag.ofUnit _ _ q170 _ q817)))) :); have q926 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q7 _ q170 _ (@Tropic.Mag.weak q7 _ q170 q64 q40 _ q635 q35 _ q790 (Classical.byContradiction q786) q628 (Tropic.Mag.twoMark q7 q170)) _ (@Tropic.Mag.weak q7 _ q170 q64 q28 _ q652 q21 _ q104
     (Classical.byContradiction q773) q755 (Tropic.Mag.twoMark q7 q170))) _ (@Tropic.Mag.plus q7 _ q170 _ q888 _ (@Tropic.Mag.plus q7 _ q170 _ (@Tropic.Mag.weak q7 _ q170 q64 q33 _ q789 q58 _ q919 q897
     (Tropic.Step.cmp_link _ q64 _ _ q898 q12) (Tropic.Mag.twoMark q7 q170)) _ (@Tropic.Mag.weak q7 _ q170 q64 q8 _ q114 q44 _ q809 (Classical.byContradiction q807) (Tropic.Step.cmp_z _ _ _ _ q110) (Tropic.Mag.twoMark q7 q170)))) :);
     have q927 := (Tropic.Mag.plus _ _ _ _ q923 _ (Tropic.Mag.plus _ _ _ _ q925 _ q926) :); have q928 := (Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q114 q110 q12 _ q927 (@Tropic.checked q7 _ _ 43 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q180 q928) :) :); have q931 := (Tropic.X.D.small q7 true q33 true q58 q289 (Tropic.X.NF.atom q7 q58) q930 :); have q947 := (fun (q274 : ¬Tropic.Cmp q7 q64 q33 q59) =>
     have q933 := (Tropic.X.D.small q7 true q33 true q59 q292 (Tropic.X.NF.atom q7 q59) q274 :); have q936 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q931 q932) (Tropic.X.D.negate _ _ _ _ _ q933 q934) q935 :);
     have q940 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q895 q896) q936 q939 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q327) (Tropic.X.D.doneNeg _ _ _ _ _ q940 q307 q945) :) :);
     have q948 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q947) (Tropic.Step.cmp_link _ q64 _ _ q898 q12) :); have q951 := (Tropic.Mag.weak _ _ _ _ _ _ q949 _ _ q63 q950 q948 q918 :);
     have q952 := (Tropic.Mag.plus _ _ _ _ q273 _ (Tropic.Mag.plus _ _ _ _ q951 _ q529) :); have q953 := (Tropic.Mag.plus _ _ _ _ q952 _ (@Tropic.Mag.plus q7 _ q170 _ (@Tropic.Mag.plus q7 _ q170 _ (Tropic.Mag.ofUnit _ _ q170 _ q533) _
     (Tropic.Mag.ofUnit _ _ q170 _ q791)) _ (@Tropic.Mag.plus q7 _ q170 _ (@Tropic.Mag.ofUnit q7 _ q170 _ q637) _ (@Tropic.Mag.plus q7 _ q170 _ q812 _ (Tropic.Mag.ofUnit _ _ q170 _ q817)))) :); have q954 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q7 _ q170 _ (@Tropic.Mag.weak q7 _ q170 q64 q40 _ q635 q35 _ q790 (Classical.byContradiction q786) q628 (Tropic.Mag.twoMark q7 q170)) _ (@Tropic.Mag.weak q7 _ q170 q64 q28 _ q652 q21 _ q104
     (Classical.byContradiction q773) q755 (Tropic.Mag.twoMark q7 q170))) _ (@Tropic.Mag.plus q7 _ q170 _ q888 _ (@Tropic.Mag.plus q7 _ q170 _ (@Tropic.Mag.weak q7 _ q170 q64 q33 _ q789 q59 _ q949 (Classical.byContradiction q947)
     (Tropic.Step.cmp_link _ q64 _ _ q898 q12) (Tropic.Mag.twoMark q7 q170)) _ (@Tropic.Mag.weak q7 _ q170 q64 q8 _ q114 q44 _ q809 (Classical.byContradiction q807) (Tropic.Step.cmp_z _ _ _ _ q110) (Tropic.Mag.twoMark q7 q170)))) :);
     have q955 := (Tropic.Mag.plus _ _ _ _ q953 _ (Tropic.Mag.plus _ _ _ _ q925 _ q954) :); have q956 := (Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q114 q110 q12 _ q955 (@Tropic.checked q7 _ _ 43 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q180 q956) :) :); have q959 := (Tropic.X.D.small q7 true q16 true q15 q149 (Tropic.X.NF.atom q7 q15) q958 :); have q965 := (fun (q139 : ¬Tropic.Promo q7 false q16 q17) =>
     have q962 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q959 q155) (Tropic.X.D.lack _ _ _ _ _ q154 q139) q961 :); have q963 := (Tropic.X.D.doneNeg _ _ _ _ _ q962 (Tropic.X.NF.atom q7 q16) q152 :);
     (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q167) q963 :) :); have q966 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q965) :); have q968 := (Tropic.Step.cmp_link _ q64 _ _ q966
     (Tropic.Step.cmp_link _ q64 _ _ q967 q128) :); have q970 := (Tropic.Mag.plus _ _ _ _ q969 _ (@Tropic.Mag.plus q7 _ q65 _ (@Tropic.Mag.weak q7 _ q65 q64 q18 _ q907 q16 _ q914 (Tropic.Step.cost_ub _ _ q913) q903 q844) _
     (@Tropic.Mag.weak q7 _ q65 q64 q16 _ q914 q17 _ (@Tropic.spot_intro q7 _ 2 q17 43 rfl rfl) q966 (Tropic.Step.cmp_link _ q64 _ _ q967 q128) q844)) :); have q971 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q7 _ 2 q17 43 rfl rfl) _ _ q63 q138 q968 _ q970 (@Tropic.checked q7 _ _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q70 q971) :)
   exact Classical.byContradiction q973)

abbrev cast (r : Reads) := z.bounce (z.X r)

theorem legal_cast : Legal z.cast := by unfold cast; exact fun I => plot_fun fun J r x a => Plot.app (legal_bounce z J) (Plot.app (legal_X z J) a)
@[simp] theorem cast_empty : z.cast ∅ = 0 := by simp [cast]

set_option maxHeartbeats 4000000 in
/-- Preserve distances through ruby between arbitrary vertices,
since edge loss costs at most quad gap plus diagonal losses. -/
theorem cast_pair (a b) : (z.cast a).d2 (z.cast b) =ₐ[ruby G] (z.X a).d2 (z.X b) := by
  have h := (z.thin (rect_oppSet a b)).cheap
  have g : z.loss (z.X a) (z.X b) ≺ₐ[ruby G] 1 := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4
     let q2 := loss z (X z a) (X z b)
     let q3 := Q 509300000
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Tropic.Step.one q6
     have q8 := @Nat.le_of_ble_eq_true (Nat.succ 509300000) 509999900 rfl
     have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q3 (Q 509999900) q7) (@Iff.refl _) (Q_gap q8)
     let q10 := Scale.v locTier
     have q11 := Tropic.Step.cmp_link q6 q10 (Q 509999900) q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
     have q12 := @Nat.le_of_ble_eq_true (Nat.succ 509999900) 510000000 rfl
     have q13 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509999900) (Q 510000000) q7) (@Iff.refl _) (Q_gap q12)
     let q14 := Scale.R.val (Scale.res G q3)
     let q15 := q3 - q14
     let q16 := Tropic.Step.cost q6 q14
     let q17 := Tropic.Step.cost q6 q10
     let q18 := Scale.R.val (Scale.res G q10)
     have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q20 := Tropic.Op.sub q6 2 q10
     have q21 := @instHFiniteProdObj _ _ (@instHFiniteFixedOfFinite _ Bool.instFinite) (instHFiniteHFin N)
     let q22 := Scale.R.val (gap (X z a) (X z b) (X z (oppSet a)) (X z (oppSet b)))
     let q23 := Scale.R.val q2
     let q24 := q10 - q18
     let q25 := Scale.R.val (loss z (X z a) (X z (oppSet a)))
     let q26 := Scale.R.val (loss z (X z b) (X z (oppSet b)))
     let q27 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q25
     let q28 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q26
     let q29 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q15) (Tropic.fork q6 1 (fun h => q7) fun h => q16)) (Tropic.fork q6 3 (fun h => q14)
                                        (Tropic.fork q6 4 (fun h => Q 510000000) fun h => q3))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q3) (Tropic.fork q6 7 (fun h => Q 509999900) fun h => Tropic.Step.cost q6
                                        (Q 509999900))) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q17) fun h => Tropic.Step.cost q6 q18) (Tropic.fork q6 11 (fun h => q18) fun h => q10)))) (Tropic.fork q6 18 (Tropic.fork q6 15
       (Tropic.fork q6 13 (fun h => q20) (Tropic.fork q6 14 (fun h => q22) fun h => q23)) (Tropic.fork q6 16 (fun h => 2) (Tropic.fork q6 17 (fun h => q24) fun h => q25))) (Tropic.fork q6 21 (Tropic.fork q6 19 (fun h => q22 + q25)
       (Tropic.fork q6 20 (fun h => q26) fun h => Scale.R.val (gap (X z a) (X z b) (X z (oppSet a)) (X z (oppSet b)) + loss z (X z a) (X z (oppSet a))) + q26)) (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => Tropic.Op.sub q6 q23
       (Scale.R.val (gap (X z a) (X z b) (X z (oppSet a)) (X z (oppSet b)) + loss z (X z a) (X z (oppSet a))) + q26)) fun h => q27) (Tropic.fork q6 24 (fun h => Tropic.Step.zero q6) fun h => q28)))) }
     have q30 := Tropic.spot_intro q6 q29 4 (Q 510000000) 23 rfl rfl
     have q31 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Q 509999900) (Scale.v G)) q3)
     have q32 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q31)
     have q33 := Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) q32
     have q34 := Tropic.checked q6 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 4))))) 23 rfl rfl
     have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) _ _ q30 q13 q11 _ q33 q34
     have q38 := fun (q36 : Tropic.Good q6 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q3 true q36)
     let q39 := Tropic.Step.two q6
     have q40 := Tropic.spot_intro q6 q29 6 (Tropic.Step.cost q6 q3) 23 rfl rfl
     have q41 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Q 509999900) (Scale.v G)) q3)
     have q42 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q6 q29 5 q3 23 rfl rfl) _ _ q40 (Tropic.Step.cost_lb q6 q3) q38 q41
     have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q29 _ q3 _ (@Tropic.spot_intro q6 q29 6 _ 23 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q3 q31)) _ q42
     have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q29 _ _ (@Tropic.Mag.ofOne q6 q29 _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl))) _ q43
     have q46 := Tropic.spot_intro q6 q29 7 (Q 509999900) 23 rfl rfl
     have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q29 _ _ (@Tropic.Mag.ofOne q6 q29 _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl))) _ (@Tropic.Mag.plus q6 q29 _ _ (@Tropic.Mag.marked q6 q29 _ _ _
       (@Tropic.spot_intro q6 q29 8 _ 23 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q31))) _ (@Tropic.Mag.weak q6 q29 _ q39 _ _ q46 _ _ (@Tropic.spot_intro q6 q29 8 _ 23 rfl rfl) (@Tropic.Step.cost_lb q6 _)
       (Tropic.Step.cmp_z _ _ _ _ q9) q41))
     have q48 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) _ _ q46 q9 q11 _ q47 (@Tropic.checked q6 q29 _ 23 rfl rfl)
     have q50 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q3 q7) => have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q29 5 q3 23 rfl rfl) q4 q11 _ q44
       (@Tropic.checked q6 q29 _ 23 rfl rfl) :); have q49 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q35 q45) q48 :); (Tropic.Mag.finish _ _ q49 :)
     have q51 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q50)
     have q52 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q15) (@Iff.refl _) q51
     have q54 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q6 q29 _ (@Tropic.Lin.radd q6 q29 q15 _ (@Tropic.spot_intro q6 q29 0 q15 23 rfl rfl) q14 _ (Tropic.spot_intro q6 q29 3 q14 23 rfl rfl) q3 _
       (Tropic.spot_intro q6 q29 5 q3 23 rfl rfl) (@Tropic.Op.subRow q6 q3 q14)))
     have q57 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q29 16 2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) _ _ (Tropic.Op.castRow q6 2)
     have q58 := Tropic.Lin.rzPlus _ _ _ q57 _ (@Tropic.Lin.rzPlus q6 q29 _ (@Tropic.Lin.radd q6 q29 q24 _ (@Tropic.spot_intro q6 q29 17 q24 23 rfl rfl) q18 _ (Tropic.spot_intro q6 q29 11 q18 23 rfl rfl) q10 _
       (@Tropic.spot_intro q6 q29 12 q10 23 rfl rfl) (@Tropic.Op.subRow q6 q10 q18)) _ (@Tropic.Lin.radd q6 q29 q20 _ (Tropic.spot_intro q6 q29 13 q20 23 rfl rfl) q10 _ (@Tropic.spot_intro q6 q29 12 q10 23 rfl rfl) _ _
       (Tropic.spot_intro q6 q29 16 2 23 rfl rfl) (@Tropic.Op.subRow q6 _ q10)))
     have q61 := fun (q59 : ¬Tropic.Good q6 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q59)
     have q62 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) (Classical.byContradiction q61)
     have q63 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 1)) q62 2
     have q64 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q58) _ q63
     have q68 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Q 509999900) (Scale.v G))
     have q69 := Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.rightMark _ _ _ _ q68)
     have q70 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) _ _ q30 q13 q11 _ q69 q34
     have q72 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl)
     have q73 := Tropic.Mag.ofUnit _ _ q3 _ (Tropic.Mag.negUnit _ _ _ q72)
     have q76 := fun (q74 : Tropic.Good q6 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q74)
     have q81 := fun (q71 : Tropic.Cmp q6 q39 q17 q7) => have q77 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 9 q17 23 rfl rfl) _ _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) q71 q76 (Tropic.Mag.twoMark q6 q3) :);
       have q78 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q29 9 q17 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q73 _ q77) (@Tropic.checked q6 q29 _ 23 rfl rfl) :); have q79 := (Tropic.Mag.weak _ _ _ _ _ _ q46 _ _
       (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q78 :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) _ _ q46 q9 q11 _ q79
       (@Tropic.checked q6 q29 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q80 :)
     have q82 := Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.cost_ub _ _ q81) q76
     have q83 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 12 q10 23 rfl rfl) _ _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) (@And.left _ _ (@QS_cmp _)) q82 (@Tropic.Mag.leftMark q6 _ _ _ q68)
     have q86 := fun (q67 : ¬Tropic.Cmp q6 (Scale.v G) q10 q7) => have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q29 12 q10 23 rfl rfl) q67 q11 _ q83
       (@Tropic.checked q6 q29 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q70 q84) :)
     have q87 := Tropic.Op.impApp _ _ (@Scale.res_approx G q10) (Classical.byContradiction q86)
     have q88 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q24) (@Iff.refl _) q87
     have q90 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q29 _ q57) _ (@Tropic.Lin.rzNeg q6 q29 _ (@Tropic.Lin.radd q6 q29 q20 _ (Tropic.spot_intro q6 q29 13 q20 23 rfl rfl) q10 _ (Tropic.spot_intro q6 q29 12 q10 23 rfl rfl) _ _
       (Tropic.spot_intro q6 q29 16 2 23 rfl rfl) (@Tropic.Op.subRow q6 _ q10)))
     have q95 := fun (q91 : Tropic.Cmp q6 q39 q10 q7) => have q92 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q29 9 q17 23 rfl rfl) _ (@Tropic.Mag.plus q6 q29 q3 _ q73 _ (@Tropic.Mag.plus q6 q29 q3 _
       (@Tropic.Mag.weak q6 q29 q3 q39 q17 _ (Tropic.spot_intro q6 q29 9 q17 23 rfl rfl) q10 _ (Tropic.spot_intro q6 q29 12 q10 23 rfl rfl) (Tropic.Step.cost_ub _ _ q81) q76 (Tropic.Mag.twoMark q6 q3)) _
       (@Tropic.Mag.weak q6 q29 q3 q39 q10 _ (Tropic.spot_intro q6 q29 12 q10 23 rfl rfl) q7 _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) q91 q82 (Tropic.Mag.twoMark q6 q3)))) (@Tropic.checked q6 q29 _ 23 rfl rfl) :);
       have q93 := (Tropic.Mag.weak _ _ _ _ _ _ q46 _ _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q92 :); have q94 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) _ _ q46 q9 q11 _ q93 (@Tropic.checked q6 q29 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q94 :)
     have q96 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) q95
     have q97 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q96 2
     have q102 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q29 _ q57 _ (@Tropic.Lin.radd q6 q29 q20 _ (Tropic.spot_intro q6 q29 13 q20 23 rfl rfl) q10 _ (Tropic.spot_intro q6 q29 12 q10 23 rfl rfl) _ _
       (Tropic.spot_intro q6 q29 16 2 23 rfl rfl) (@Tropic.Op.subRow q6 _ q10)))
     have q104 := @Iff.mp _ (Tropic.Good q6 true true q20) (Tropic.Op.leSub q6 2 q10) (Scale.two_le (QS 509999900))
     have q105 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q29 13 q20 23 rfl rfl) q104
     have q108 := fun (q101 : ¬Tropic.Promo q6 true q7 q10) => have q103 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q29 12 q10 23 rfl rfl) q101 :); have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 12))) q103 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q105 :); (Tropic.Lin.finish q6 q29 true q7 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot
                                                                                                (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Lin.plus _ _ _ _ _ q102 _ q106) 1
                                                                                                (@Tropic.checked q6 q29 _ 23 rfl rfl) (Tropic.Step.pos_one q6) :)
     have q109 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q108)
     have q111 := fun (q89 : ¬Tropic.Cmp q6 q39 q10 q20) => have q98 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q29 13 q20 23 rfl rfl) q89 :); have q99 := (Tropic.Lin.plus _ _ _ _ _ q97 (Tropic.Pack.spot
       (Nat.pow 23 13)) q98 :); have q100 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q90) _ q99 :);
       (Tropic.Lin.finish q6 q29 true q10 true (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.spot_intro q6 q29 12 q10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 23 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 12)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) 2) (Tropic.Pack.spot (Nat.pow 23 13)))) q100 0
          (@Tropic.checked q6 q29 _ 23 rfl rfl) q109 :)
     have q112 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q111) q82
     have q114 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q72)
     have q115 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q6 q29 9 q17 23 rfl rfl)
     have q116 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q6 q29 9 q17 23 rfl rfl) _ _ (Tropic.spot_intro q6 q29 12 q10 23 rfl rfl) (Tropic.Step.cost_ub _ _ q81) q76 (Tropic.Mag.twoMark q6 (Scale.v G))
     have q120 := fun (q66 : Tropic.Promo q6 true q20 q24) => have q113 := (Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q66) q112 :); have q117 := (Tropic.Mag.plus _ _ _ _ q116 _ (@Tropic.Mag.plus q6 q29 _ _
       (@Tropic.Mag.weak q6 q29 _ q39 q10 _ (Tropic.spot_intro q6 q29 12 q10 23 rfl rfl) q20 _ (Tropic.spot_intro q6 q29 13 q20 23 rfl rfl) (Classical.byContradiction q111) q82 (Tropic.Mag.twoMark q6 (Scale.v G))) _
       (@Tropic.Mag.weak q6 q29 _ q39 q20 _ (Tropic.spot_intro q6 q29 13 q20 23 rfl rfl) q24 _ (Tropic.spot_intro q6 q29 17 q24 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q66) q112 (Tropic.Mag.twoMark q6 (Scale.v G)))) :);
       have q118 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q114 _ q115) _ q117 :); have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 17 q24 23 rfl rfl) _ _
       (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) q88 q113 _ q118 (@Tropic.checked q6 q29 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q119 :)
     have q121 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q29 17 q24 23 rfl rfl) q120
     have q125 := fun (q123 : Tropic.Good q6 true false q20) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q111) q82 (Tropic.Step.sign_zero _ _ q123 q104)
     have q127 := fun (q56 : ¬Tropic.Promo q6 true q20 q18) => have q65 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q29 11 q18 23 rfl rfl) q56 :); have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 11))) q65 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) q121 :); (Tropic.Lin.finish q6 q29 true q20 false (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.spot_intro q6 q29 13 q20 23 rfl rfl) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 16)) 1) (Tropic.Pack.swap
                                                                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                               (Nat.pow 23 17)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                               (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))))))
                                                                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))
                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))))) (Tropic.Lin.plus _ _ _ _ _ q64 _ q122) 0 (@Tropic.checked q6 q29 _ 23 rfl rfl) q125 :)
     have q128 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q127)
     have q129 := Tropic.spot_intro q6 q29 10 (Tropic.Step.cost q6 q18) 23 rfl rfl
     have q130 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q3 q18)
     have q131 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q6 q29 11 q18 23 rfl rfl) _ _ q129 (Tropic.Step.cost_lb q6 q18) (Tropic.Step.cmp_link _ q39 _ _ q128 q112) q130
     have q132 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q29 _ q18 _ (@Tropic.spot_intro q6 q29 10 _ 23 rfl rfl) (@Tropic.Mag.rightMark q6 _ q3 q18 (@Tropic.Mag.rootMark q6 _))) _ q131
     have q133 := Tropic.Mag.plus _ _ _ _ q132 _ (@Tropic.Mag.plus q6 q29 _ _ (@Tropic.Mag.weak q6 q29 _ q39 q17 _ (Tropic.spot_intro q6 q29 9 q17 23 rfl rfl) q10 _ (Tropic.spot_intro q6 q29 12 q10 23 rfl rfl)
       (Tropic.Step.cost_ub _ _ q81) q76 q130) _ (@Tropic.Mag.plus q6 q29 _ _ (@Tropic.Mag.weak q6 q29 _ q39 q10 _ (Tropic.spot_intro q6 q29 12 q10 23 rfl rfl) q20 _ (Tropic.spot_intro q6 q29 13 q20 23 rfl rfl)
       (Classical.byContradiction q111) q82 q130) _ (@Tropic.Mag.weak q6 q29 _ q39 q20 _ (Tropic.spot_intro q6 q29 13 q20 23 rfl rfl) q18 _ (Tropic.spot_intro q6 q29 11 q18 23 rfl rfl) q128 q112 q130)))
     have q134 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q29 9 q17 23 rfl rfl) _ q133 (@Tropic.checked q6 q29 _ 23 rfl rfl)
     have q135 := Tropic.Mag.weak _ _ _ _ _ _ q46 _ _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q134
     have q136 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) _ _ q46 q9 q11 _ q135 (@Tropic.checked q6 q29 _ 23 rfl rfl)
     have q139 := fun (q137 : Tropic.Cmp q6 q18 q7 q22) => Iff.mp (@Iff.refl _) h (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q137)
     have q141 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q29 _ (@Tropic.Lin.radd q6 q29 q27 _ (@Tropic.spot_intro q6 q29 23 q27 23 rfl rfl) q25 _ (@Tropic.spot_intro q6 q29 18 q25 23 rfl rfl) _ _
       (@Tropic.spot_intro q6 q29 24 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ q25))) _ (@Tropic.Lin.rzNeg q6 q29 _ (@Tropic.Lin.radd q6 q29 q28 _ (@Tropic.spot_intro q6 q29 25 q28 23 rfl rfl) q26 _
       (@Tropic.spot_intro q6 q29 20 q26 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 24 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ q26)))
     have q142 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q29 _ _ (@Tropic.spot_intro q6 q29 22 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 21 _ 23 rfl rfl) q23 _ (Tropic.spot_intro q6 q29 15 q23 23 rfl rfl)
       (@Tropic.Op.subRow q6 q23 _)) _ q141
     have q143 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q29 _ (@Tropic.Lin.radd q6 q29 q22 _ (Tropic.spot_intro q6 q29 14 q22 23 rfl rfl) q25 _ (@Tropic.spot_intro q6 q29 18 q25 23 rfl rfl) _ _
       (@Tropic.spot_intro q6 q29 19 _ 23 rfl rfl) rfl) _ (@Tropic.Lin.radd q6 q29 _ _ (@Tropic.spot_intro q6 q29 19 _ 23 rfl rfl) q26 _ (@Tropic.spot_intro q6 q29 20 q26 23 rfl rfl) _ _
       (@Tropic.spot_intro q6 q29 21 _ 23 rfl rfl) rfl)) _ q142
     have q144 := Tropic.spot_intro q6 q29 24 (Tropic.Step.zero q6) 23 rfl rfl
     have q145 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
     have q146 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24))) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q144 q145) 2
     have q150 := Tropic.spot_intro q6 q29 22 (Tropic.Op.sub q6 q23 (Scale.R.val (gap (X z a) (X z b) (X z (oppSet a)) (X z (oppSet b)) + loss z (X z a) (X z (oppSet a))) + q26)) 23 rfl rfl
     have q151 := @Iff.mp (q23 ≤ Scale.R.val (gap (X z a) (X z b) (X z (oppSet a)) (X z (oppSet b)) + loss z (X z a) (X z (oppSet a)) + loss z (X z b) (X z (oppSet b)))) (Tropic.Good q6 true true (Tropic.Op.sub q6 q23 (Scale.R.val (gap
       (X z a) (X z b) (X z (oppSet a)) (X z (oppSet b)) + loss z (X z a) (X z (oppSet a))) + q26))) (@Tropic.Op.leSub q6 q23 _) (@Iff.mp _ _ (@RTrop.le G q2 _) (@loss_edge G qi1 κ C V T qi2 qi3 qi4 pos z _ _ _ _))
     have q155 := fun (q153 : Tropic.Cmp q6 q14 q7 q25) => Iff.mp (@Iff.refl _) (@light_pair _ qi1 _ _ _ _ qi2 qi3 qi4 pos z a) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q153)
     have q157 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
     have q176 := fun (q174 : Tropic.Cmp q6 q14 q7 q26) => Iff.mp (@Iff.refl _) (@light_pair _ qi1 _ _ _ _ qi2 qi3 qi4 pos z b) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q174)
     have q192 := @loss_nn _ qi1 _ _ _ _ qi2 qi3 qi4 pos z (X z a) (X z b)
     have q193 := @Iff.mp _ (Tropic.Good q6 true false q23) (@RTrop.le G 0 q2) q192
     have q200 := Tropic.Mag.ofUnit _ _ q39 _ (Tropic.Mag.negUnit _ _ _ q72)
     have q203 := fun (q201 : Tropic.Good q6 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q201)
     have q212 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q29 5 q3 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q11
     have q215 := fun (q210 : Tropic.Promo q6 true q3 q15) => have q211 := (Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q210) q38 :); have q213 := (Tropic.Mag.weak _ _ _ q39 _ _
       (Tropic.spot_intro q6 q29 5 q3 23 rfl rfl) _ _ (Tropic.spot_intro q6 q29 0 q15 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q210) q38 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q214 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q6 q29 0 q15 23 rfl rfl) _ _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) q52 q211 _ (Tropic.Mag.plus _ _ _ _ q212 _ q213) (@Tropic.checked q6 q29 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q214 :)
     have q216 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q15 23 rfl rfl) q215
     have q220 := fun (q208 : ¬Tropic.Promo q6 true q3 q14) => have q209 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q29 3 q14 23 rfl rfl) q208 :); have q217 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 3))) q209 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q216 :); have q218 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q29 _ q3 _ (@Tropic.Lin.radd q6 q29 q15 _
       (@Tropic.spot_intro q6 q29 0 q15 23 rfl rfl) q14 _ (Tropic.spot_intro q6 q29 3 q14 23 rfl rfl) q3 _ (Tropic.spot_intro q6 q29 5 q3 23 rfl rfl) (@Tropic.Op.subRow q6 q3 q14))) _ q217 :);
       (Tropic.Lin.finish q6 q29 true q3 true (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q6 q29 5 q3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot
          (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) q218 0
          (@Tropic.checked q6 q29 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3) (@And.left _ _ (@Q_large _))) :)
     have q221 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q220)
     have q222 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q6 q29 3 q14 23 rfl rfl) _ _ (Tropic.spot_intro q6 q29 2 q16 23 rfl rfl) (Tropic.Step.cost_lb q6 q14) (Tropic.Step.cmp_link _ q39 _ _ q221 q38) (Tropic.Mag.rootMark q6 q39)
     have q223 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q6 q29 5 q3 23 rfl rfl) _ _ (Tropic.spot_intro q6 q29 3 q14 23 rfl rfl) q221 q38 (Tropic.Mag.rootMark q6 q39)
     have q225 := @Iff.mp _ (¬Tropic.Cmp q6 q39 q3 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q226 := Tropic.checked q6 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))))) 23 rfl rfl
     have q228 := fun (q199 : Tropic.Cmp q6 q39 q16 q7) => have q204 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 2 q16 23 rfl rfl) _ _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) q199 q203 (Tropic.Mag.rootMark q6 q39) :);
       have q205 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q29 2 q16 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q200 _ q204) (@Tropic.checked q6 q29 _ 23 rfl rfl) :); have q206 := (Tropic.Mag.marked _ _ _ _ _
       (Tropic.spot_intro q6 q29 2 q16 23 rfl rfl) q205 :); have q207 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q39 _ q72) _ q206 :); have q224 := (Tropic.Mag.plus _ _ _ _ q207 _ (Tropic.Mag.plus _ _ _ _ q222 _ q223) :);
       have q227 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q29 5 q3 23 rfl rfl) q225 q11 _ q224 q226 :); (Tropic.Mag.finish _ _ q227 :)
     have q229 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q6 q29 2 q16 23 rfl rfl) _ _ (Tropic.spot_intro q6 q29 3 q14 23 rfl rfl) (Tropic.Step.cost_ub _ _ q228) q203 q130
     have q230 := Tropic.Mag.plus _ _ _ _ q229 _ (@Tropic.Mag.marked q6 q29 _ q3 _ q40 (@Tropic.Mag.leftMark q6 _ q3 q18 (@Tropic.Mag.rootMark q6 _)))
     have q241 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q220)
     have q247 := fun (q1 : ¬Much (ruby G) q2 1) => have q164 := (fun (q163 : ¬Grow (ruby G) 1 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q163) :); have q165 := (@Iff.mp _ (Tropic.Cmp q6 q14 q7 q23) (@RTrop.grow G (ruby G) 1 q2)
       (Classical.byContradiction q164) :); have q168 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q29 15 q23 23 rfl rfl) q165 q11 (Tropic.Mag.rootMark q6 q14) :); have q171 := (fun
       (q152 : Tropic.Promo q6 false q23 q27) => have q162 := (fun (q156 : ¬Tropic.Cmp q6 q39 q27 q25) => have q158 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q29 18 q25 23 rfl rfl) q156 :);
       have q159 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 24)) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q144 q157) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))) q158 :); have q160 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q6 q29 _ q27 _ (@Tropic.Lin.radd q6 q29 q27 _ (Tropic.spot_intro q6 q29 23 q27 23 rfl rfl) q25 _ (Tropic.spot_intro q6 q29 18 q25 23 rfl rfl) _ _ q144 (@Tropic.Op.subRow q6 _ q25))) _ q159 :);
       (Tropic.Lin.finish q6 q29 true q27 false (Tropic.Pack.spot (Nat.pow 23 23)) (Tropic.spot_intro q6 q29 23 q27 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 23)) (Tropic.Pack.spot
       (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))))) q160 0 (@Tropic.checked q6 q29 _ 23 rfl rfl)
       (Tropic.Step.promo_sign _ _ _ _ q152) :) :); have q166 := (Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q152) (Tropic.Step.cmp_link _ _ _ _ q165 q11) :); have q167 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q162) q166 :); have q169 := (Tropic.Mag.plus _ _ _ _ q168 _ (@Tropic.Mag.plus q6 q29 q14 _ (@Tropic.Mag.weak q6 q29 q14 q39 q23 _ (Tropic.spot_intro q6 q29 15 q23 23 rfl rfl) q27 _
       (Tropic.spot_intro q6 q29 23 q27 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q152) (Tropic.Step.cmp_link _ _ _ _ q165 q11) (@Tropic.Mag.twoMark q6 q14)) _ (@Tropic.Mag.weak q6 q29 q14 q39 q27 _
       (Tropic.spot_intro q6 q29 23 q27 23 rfl rfl) q25 _ (Tropic.spot_intro q6 q29 18 q25 23 rfl rfl) (Classical.byContradiction q162) q166 (@Tropic.Mag.twoMark q6 q14))) :); have q170 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q6 q29 18 q25 23 rfl rfl) _ _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) q155 q167 _ q169 (@Tropic.checked q6 q29 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q170 :) :); have q172 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q6 q29 23 q27 23 rfl rfl) q171 :); have q187 := (fun (q173 : Tropic.Promo q6 false q23 q28) => have q182 := (fun (q177 : ¬Tropic.Cmp q6 q39 q28 q26) => have q178 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q6 q29 20 q26 23 rfl rfl) q177 :); have q179 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 24)) (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q144 q157) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 20))) q178 :); have q180 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q29 _ q28 _ (@Tropic.Lin.radd q6 q29 q28 _ (Tropic.spot_intro q6 q29 25 q28 23 rfl rfl) q26 _
       (Tropic.spot_intro q6 q29 20 q26 23 rfl rfl) _ _ q144 (@Tropic.Op.subRow q6 _ q26))) _ q179 :); (Tropic.Lin.finish q6 q29 true q28 false (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.spot_intro q6 q29 25 q28 23 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.Pack.spot (Nat.pow 23 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 24))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20))))) q180 0 (@Tropic.checked q6 q29 _ 23 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q173) :) :); have q183 := (Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q173)
       (Tropic.Step.cmp_link _ _ _ _ q165 q11) :); have q184 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q182) q183 :); have q185 := (Tropic.Mag.plus _ _ _ _ q168 _ (@Tropic.Mag.plus q6 q29 q14 _
       (@Tropic.Mag.weak q6 q29 q14 q39 q23 _ (Tropic.spot_intro q6 q29 15 q23 23 rfl rfl) q28 _ (Tropic.spot_intro q6 q29 25 q28 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q173) (Tropic.Step.cmp_link _ _ _ _ q165 q11)
       (@Tropic.Mag.twoMark q6 q14)) _ (@Tropic.Mag.weak q6 q29 q14 q39 q28 _ (Tropic.spot_intro q6 q29 25 q28 23 rfl rfl) q26 _ (Tropic.spot_intro q6 q29 20 q26 23 rfl rfl) (Classical.byContradiction q182) q183
       (@Tropic.Mag.twoMark q6 q14))) :); have q186 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 20 q26 23 rfl rfl) _ _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) q176 q184 _ q185 (@Tropic.checked q6 q29 _ 23 rfl rfl) :);
       (Tropic.Mag.finish _ _ q186 :) :); have q188 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q29 25 q28 23 rfl rfl) q187 :); have q189 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 23)) q172 (Tropic.Pack.spot
       (Nat.pow 23 25)) q188 :); have q190 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 22))) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q150 q151) _ q189 :); have q195 := (fun (q191 : Tropic.Good q6 true true q23) =>
       Tropic.Step.cmp_link _ _ _ _ q165 q11 (Tropic.Step.sign_zero _ _ q193 q191) :); have q197 := (fun (q140 : ¬Tropic.Cmp q6 q39 q23 q22) => have q147 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q6 q29 14 q22 23 rfl rfl) q140 :); have q148 := (Tropic.Lin.plus _ _ _ _ _ q146 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q147 :); have q149 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q23 _ q143) _ q148 :); (Tropic.Lin.finish q6 q29 true q23 true (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.spot_intro q6 q29 15 q23 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 23 19)) (Tropic.Pack.spot (Nat.pow 23 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 22)) (Tropic.Pack.spot (Nat.pow 23 21)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 23)) (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 24))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.Pack.spot (Nat.pow 23 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24)))))))) (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 22))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 23 23)) (Tropic.Pack.spot (Nat.pow 23 25))))) (Tropic.Lin.plus _ _ _ _ _ q149 _ q190) 0 (@Tropic.checked q6 q29 _ 23 rfl rfl) q195 :) :); have q198 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q197) (Tropic.Step.cmp_link _ _ _ _ q165 q11) :); have q237 := (fun (q55 : Tropic.Cmp q6 q39 q14 q3) => have q231 := (Tropic.Mag.plus _ _ _ _ q230 _ (@Tropic.Mag.plus q6 q29 _ _
       (@Tropic.Mag.weak q6 q29 _ q39 q3 _ (Tropic.spot_intro q6 q29 5 q3 23 rfl rfl) _ _ q40 (Tropic.Step.cost_lb q6 q3) q38 q130) _ (@Tropic.Mag.weak q6 q29 _ q39 q14 _ (Tropic.spot_intro q6 q29 3 q14 23 rfl rfl) q3 _
       (Tropic.spot_intro q6 q29 5 q3 23 rfl rfl) q55 (Tropic.Step.cmp_link _ q39 _ _ q221 q38) q130)) :); have q232 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q29 2 q16 23 rfl rfl) _ q231
       (@Tropic.checked q6 q29 _ 23 rfl rfl) :); have q233 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q29 15 q23 23 rfl rfl) q165 q11 q232 :);
       have q234 := (Tropic.Mag.plus _ _ _ _ q233 _ (@Tropic.Mag.weak q6 q29 _ q39 q23 _ (Tropic.spot_intro q6 q29 15 q23 23 rfl rfl) q22 _ (Tropic.spot_intro q6 q29 14 q22 23 rfl rfl) (Classical.byContradiction q197)
       (Tropic.Step.cmp_link _ _ _ _ q165 q11) q130) :); have q235 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 14 q22 23 rfl rfl) _ _ (Tropic.spot_intro q6 q29 1 q7 23 rfl rfl) q139 q198 _ q234
       (@Tropic.checked q6 q29 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q136 q235) :) :); have q238 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q29 5 q3 23 rfl rfl) q237 :); have q243 := (fun
       (q53 : ¬Tropic.Promo q6 false q14 q15) => have q239 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q15 23 rfl rfl) q53 :); have q240 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 5))) q238 (Tropic.Pack.spot (Nat.pow 23 0)) q239 :); (Tropic.Lin.finish q6 q29 true q14 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q6 q29 3 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))
       (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q240) 0 (@Tropic.checked q6 q29 _ 23 rfl rfl) q241 :) :); have q244 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q243) :);
       have q245 := (Tropic.Step.cmp_link _ q39 _ _ q244 (Tropic.Step.cmp_link _ q39 _ _ q221 q38) :); have q246 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _
       (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) q52 q245 _ (@Tropic.Mag.plus q6 q29 _ _ (@Tropic.Mag.plus q6 q29 _ _ q114 _ (@Tropic.Mag.scaleLB q6 q29 _ q14 _ (Tropic.spot_intro q6 q29 2 q16 23 rfl rfl))) _ (@Tropic.Mag.plus q6 q29 _ _
       (@Tropic.Mag.weak q6 q29 _ q39 q16 _ (Tropic.spot_intro q6 q29 2 q16 23 rfl rfl) q14 _ (Tropic.spot_intro q6 q29 3 q14 23 rfl rfl) (Tropic.Step.cost_ub _ _ q228) q203 (Tropic.Mag.twoMark q6 (Scale.v G))) _
       (@Tropic.Mag.weak q6 q29 _ q39 q14 _ (Tropic.spot_intro q6 q29 3 q14 23 rfl rfl) q15 _ (Tropic.spot_intro q6 q29 0 q15 23 rfl rfl) q244 (Tropic.Step.cmp_link _ q39 _ _ q221 q38) (Tropic.Mag.twoMark q6 (Scale.v G)))))
       (@Tropic.checked q6 q29 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q246 :)
     exact Classical.byContradiction q247)
  unfold loss at g; unfold cast; (set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1 qi2 qi3 qi4
                                  have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
                                  have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q2
                                  have q4 := @instHFiniteProdObj _ _ qi2 q3
                                  have q5 := @testable_prod _ _ instTestableLevel instTestableJog
                                  have q6 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q5)
                                  have q7 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
                                  have q8 := @instNonemptyElProdObj _ _ instNonemptyElThrow q7
                                  have q9 := @instNonemptyElProdObj _ _ qi4 q8
                                  let q10 := Ray.d2 (bounce z (X z a)) (bounce z (X z b))
                                  let q11 := Ray.d2 (X z a) (X z b)
                                  have q13 := @Scale.instIsStrictOrderedRingR G
                                  let q14 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q13 }
                                  let q15 := q10 - q11
                                  let q16 := q11 - q10
                                  let q17 := Tropic.Step.one q14
                                  let q18 : (Tropic.Basis q14) := { base := 9, env := Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q16) fun h => q17) (Tropic.fork q14 2 (fun h => q15) (Tropic.fork q14 3 (fun h => q11) fun h => q10)) }
                                  have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q14 q18 2 q15 9 rfl rfl) _ _ (Tropic.spot_intro q14 q18 3 q11 9 rfl rfl) _ _ (Tropic.spot_intro q14 q18 4 q10 9 rfl rfl) (Tropic.Op.subRow q14 q10 q11)
                                  have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q14 q18 0 q16 9 rfl rfl) _ _ (Tropic.spot_intro q14 q18 4 q10 9 rfl rfl) _ _ (Tropic.spot_intro q14 q18 3 q11 9 rfl rfl) (Tropic.Op.subRow q14 q11 q10)
                                  have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ (Tropic.Lin.rzNeg _ _ _ q20)
                                  have q23 := Tropic.Lin.ofZero _ _ false q15 _ q21
                                  let q26 := Scale.res G (Q 509300000)
                                  have q28 := @Iff.mp _ (¬Tropic.Cmp q14 q26 q17 q16) (@Iff.refl _) g
                                  have q35 := Tropic.checked q14 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))))) 9 rfl rfl
                                  have q37 := fun (q1 : ¬AlmostEq (ruby G) q10 q11) => have q27 := (fun (q25 : ¬Tropic.Cmp q14 q26 q17 q15) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :); have q29 := (Tropic.Step.cmp_link _ _ _ _
                                    (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q28) :); have q31 := (fun (q12 : ¬Tropic.Cmp q14 (Tropic.Step.two q14) q15 q16) => have q22 := (Tropic.Lin.ofSmall q14 q18 false q15 false q16
                                    (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.spot_intro q14 q18 0 q16 9 rfl rfl) q12 :); have q24 := (Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.spot (Nat.pow 9 0)) q22 :);
                                    (Tropic.Lin.finish q14 q18 false q15 true (Tropic.Pack.spot (Nat.pow 9 2)) (@Tropic.spot_intro q14 _ 2 q15 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))))) (Tropic.Pack.spot (Nat.pow 9 0))) q24 0
                                    (@Tropic.checked q14 q18 _ 9 rfl rfl) q29 :) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q29 :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _
                                    (Tropic.spot_intro q14 q18 1 q17 9 rfl rfl) _ _ (Tropic.spot_intro q14 q18 2 q15 9 rfl rfl) (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q28) (Tropic.Mag.rootMark q14 q26) :);
                                    have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q18 2 q15 9 rfl rfl) _ _ (Tropic.spot_intro q14 q18 0 q16 9 rfl rfl) (Classical.byContradiction q31) q29 (Tropic.Mag.twoMark q14 q26) :);
                                    have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q18 0 q16 9 rfl rfl) _ _ (Tropic.spot_intro q14 q18 1 q17 9 rfl rfl) q28 q32 _ (Tropic.Mag.plus _ _ _ _ q33 _ q34) q35 :);
                                    (Tropic.Mag.finish _ _ q36 :)
                                  exact Classical.byContradiction q37)

theorem cast_energy (a) : (z.cast a).energy =ₐ[ruby G] (z.X a).energy := by
  simpa using z.cast_pair a ∅

set_option maxHeartbeats 4000000 in
theorem cast_thin {a b c d} (r : Rect a b c d) :
    Thin (pearl G) (z.cast a) (z.cast b) (z.cast c) (z.cast d) := by
  have h := (z.thin r).cheap
  constructor; unfold gap at *
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
   have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q2
   have q4 := @instHFiniteProdObj _ _ qi2 q3
   have q5 := @testable_prod _ _ instTestableLevel instTestableJog
   have q6 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q5)
   have q7 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
   have q8 := @instNonemptyElProdObj _ _ instNonemptyElThrow q7
   have q9 := @instNonemptyElProdObj _ _ qi4 q8
   let q10 := cast z a
   let q11 := cast z c
   let q12 := Ray.d2 q10 (cast z b) + Ray.d2 (cast z b) q11 + Ray.d2 q11 (cast z d) + Ray.d2 (cast z d) q10 - Ray.d2 q10 q11
   let q13 := Ray.d2 (cast z b) (cast z d)
   let q14 := q12 - q13
   let q15 := Q 509100000
   have q17 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q18 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q17 }
   let q19 := Tropic.Step.one q18
   have q20 := @Nat.le_of_ble_eq_true (Nat.succ 509300000) 509999900 rfl
   let q21 := Q 509300000
   have q22 := @Iff.mp _ (¬Tropic.Cmp q18 q21 (Q 509999900) q19) (@Iff.refl _) (Q_gap q20)
   let q23 := Scale.v locTier
   have q24 := Tropic.Step.cmp_link q18 q23 (Q 509999900) q19 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q22)
   have q25 := @Nat.le_of_ble_eq_true (Nat.succ 509999900) 510000000 rfl
   have q26 := @Iff.mp _ (¬Tropic.Cmp q18 (Q 509999900) (Q 510000000) q19) (@Iff.refl _) (Q_gap q25)
   have q27 := Tropic.Mag.rootMark q18 (Tropic.Mag.join q18 (Tropic.Mag.join q18 (Tropic.Mag.join q18 (Q 509999900) (Scale.v G)) q15) q21)
   have q28 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q27)
   let q29 := Scale.R.val (Scale.res G q15)
   let q30 := q15 - q29
   let q31 := Tropic.Step.cost q18 q29
   let q32 := Scale.R.val (Ray.d2 q10 (cast z b)) - Scale.R.val (Ray.d2 (X z a) (X z b))
   let q33 := Scale.R.val q12 - Scale.R.val q13
   let q34 := Scale.R.val (Scale.res G q21)
   let q35 := Scale.R.val (Ray.d2 (cast z b) q11) - Scale.R.val (Ray.d2 (X z b) (X z c))
   let q36 := Scale.R.val (Ray.d2 q11 (cast z d)) - Scale.R.val (Ray.d2 (X z c) (X z d))
   let q37 := Scale.R.val (Ray.d2 (cast z d) q10) - Scale.R.val (Ray.d2 (X z d) (X z a))
   let q38 := Scale.R.val (Ray.d2 q10 q11) - Scale.R.val (Ray.d2 (X z a) (X z c))
   let q39 := Tropic.Step.cost q18 q23
   let q40 := Scale.R.val (Scale.res G q23)
   let q41 := Scale.R.val (Ray.d2 (X z a) (X z b) + Ray.d2 (X z b) (X z c) + Ray.d2 (X z c) (X z d) + Ray.d2 (X z d) (X z a) - Ray.d2 (X z a) (X z c)) - Scale.R.val (Ray.d2 (X z b) (X z d))
   have q42 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q43 := Tropic.Op.sub q18 2 q23
   let q44 := Scale.R.val q13 - Scale.R.val (Ray.d2 (X z b) (X z d))
   let q45 := q21 - q34
   let q46 := q23 - q40
   let q47 : (Tropic.Basis q18) := { base := 57, env := Tropic.fork q18 23 (Tropic.fork q18 11 (Tropic.fork q18 5 (Tropic.fork q18 2 (Tropic.fork q18 0 (fun h => q30) (Tropic.fork q18 1 (fun h => q19) fun h => q31)) (Tropic.fork q18 3
                                       (fun h => q29) (Tropic.fork q18 4 (fun h => Q 510000000) fun h => q15))) (Tropic.fork q18 8 (Tropic.fork q18 6 (fun h => Tropic.Step.cost q18 q15) (Tropic.fork q18 7 (fun h => q21) fun h =>
                                       Tropic.Step.cost q18 q21)) (Tropic.fork q18 9 (fun h => Q 509999900) (Tropic.fork q18 10 (fun h => Tropic.Step.cost q18 (Q 509999900)) fun h => q32)))) (Tropic.fork q18 17 (Tropic.fork q18 14
                                       (Tropic.fork q18 12 (fun h => q33) (Tropic.fork q18 13 (fun h => Tropic.Step.cost q18 q34) fun h => q34)) (Tropic.fork q18 15 (fun h => q35) (Tropic.fork q18 16 (fun h => q36) fun h => q37)))
                                       (Tropic.fork q18 20 (Tropic.fork q18 18 (fun h => q38) (Tropic.fork q18 19 (fun h => q39) fun h => Tropic.Step.cost q18 q40)) (Tropic.fork q18 21 (fun h => q40) (Tropic.fork q18 22 (fun h => q23)
                                       fun h => q41))))) (Tropic.fork q18 35 (Tropic.fork q18 29 (Tropic.fork q18 26 (Tropic.fork q18 24 (fun h => 2) (Tropic.fork q18 25 (fun h => q43) fun h => Scale.R.val (Ray.d2 q10 (cast z b))))
     (Tropic.fork q18 27 (fun h => Scale.R.val (Ray.d2 (cast z b) q11)) (Tropic.fork q18 28 (fun h => Scale.R.val (Ray.d2 q10 (cast z b)) + Scale.R.val (Ray.d2 (cast z b) q11)) fun h => Scale.R.val (Ray.d2 q11 (cast z d)))))
     (Tropic.fork q18 32 (Tropic.fork q18 30 (fun h => Scale.R.val (Ray.d2 q10 (cast z b) + Ray.d2 (cast z b) q11) + Scale.R.val (Ray.d2 q11 (cast z d))) (Tropic.fork q18 31 (fun h => Scale.R.val (Ray.d2 (cast z d) q10)) fun h =>
     Scale.R.val (Ray.d2 q10 (cast z b) + Ray.d2 (cast z b) q11 + Ray.d2 q11 (cast z d)) + Scale.R.val (Ray.d2 (cast z d) q10))) (Tropic.fork q18 33 (fun h => Scale.R.val (Ray.d2 q10 (cast z b) + Ray.d2 (cast z b) q11 + Ray.d2 q11
     (cast z d) + Ray.d2 (cast z d) q10) - Scale.R.val (Ray.d2 q10 q11)) (Tropic.fork q18 34 (fun h => Scale.R.val (Ray.d2 q10 q11)) fun h => Scale.R.val q13)))) (Tropic.fork q18 41 (Tropic.fork q18 38 (Tropic.fork q18 36 (fun h =>
     Scale.R.val (Ray.d2 (X z a) (X z b))) (Tropic.fork q18 37 (fun h => Scale.R.val (Ray.d2 (X z b) (X z c))) fun h => Scale.R.val (Ray.d2 (X z a) (X z b)) + Scale.R.val (Ray.d2 (X z b) (X z c)))) (Tropic.fork q18 39 (fun h => Scale.R.val
     (Ray.d2 (X z c) (X z d))) (Tropic.fork q18 40 (fun h => Scale.R.val (Ray.d2 (X z a) (X z b) + Ray.d2 (X z b) (X z c)) + Scale.R.val (Ray.d2 (X z c) (X z d))) fun h => Scale.R.val (Ray.d2 (X z d) (X z a))))) (Tropic.fork q18 44
     (Tropic.fork q18 42 (fun h => Scale.R.val (Ray.d2 (X z a) (X z b) + Ray.d2 (X z b) (X z c) + Ray.d2 (X z c) (X z d)) + Scale.R.val (Ray.d2 (X z d) (X z a))) (Tropic.fork q18 43 (fun h => Scale.R.val (Ray.d2 (X z a) (X z b) + Ray.d2
     (X z b) (X z c) + Ray.d2 (X z c) (X z d) + Ray.d2 (X z d) (X z a)) - Scale.R.val (Ray.d2 (X z a) (X z c))) fun h => Scale.R.val (Ray.d2 (X z a) (X z c)))) (Tropic.fork q18 46 (Tropic.fork q18 45 (fun h => Scale.R.val (Ray.d2 (X z b)
     (X z d))) fun h => q44) (Tropic.fork q18 47 (fun h => q45) fun h => q46))))) }
   have q48 := Tropic.spot_intro q18 q47 4 (Q 510000000) 57 rfl rfl
   have q49 := Tropic.Mag.weak _ _ _ _ _ _ q48 _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.rightMark _ _ _ _ q28)
   have q50 := Tropic.checked q18 q47 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 57 4))))) 57 rfl rfl
   have q51 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) _ _ q48 q26 q24 _ q49 q50
   have q54 := fun (q52 : Tropic.Good q18 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q18 true true q15) (Tropic.Op.ltNot q18 (Tropic.Step.zero q18) q15) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q18 q15 true q52)
   let q55 := Tropic.Step.two q18
   have q56 := Tropic.spot_intro q18 q47 6 (Tropic.Step.cost q18 q15) 57 rfl rfl
   have q57 := Tropic.Mag.twoMark q18 (Tropic.Mag.join q18 (Tropic.Mag.join q18 (Tropic.Mag.join q18 (Q 509999900) (Scale.v G)) q15) q21)
   have q58 := Tropic.Mag.weak _ _ _ q55 _ _ (Tropic.spot_intro q18 q47 5 q15 57 rfl rfl) _ _ q56 (Tropic.Step.cost_lb q18 q15) q54 q57
   have q59 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q18 q47 _ q15 _ (@Tropic.spot_intro q18 q47 6 _ 57 rfl rfl) (@Tropic.Mag.rightMark q18 _ _ q15 (Tropic.Mag.leftMark _ _ _ _ q27))) _ q58
   have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q18 q47 _ _ (@Tropic.Mag.ofOne q18 q47 _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl))) _ q59
   have q62 := @Nat.le_of_ble_eq_true (Nat.succ 509100000) 509300000 rfl
   have q63 := @Iff.mp _ (¬Tropic.Cmp q18 q15 q21 q19) (@Iff.refl _) (Q_gap q62)
   have q64 := Tropic.Mag.weak _ _ _ q55 _ _ (Tropic.spot_intro q18 q47 7 q21 57 rfl rfl) _ _ (@Tropic.spot_intro q18 q47 8 _ 57 rfl rfl) (Tropic.Step.cost_lb q18 q21) (Tropic.Step.cmp_z _ _ _ _ q63) q57
   have q65 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q18 q47 _ q21 _ (@Tropic.spot_intro q18 q47 8 _ 57 rfl rfl) (@Tropic.Mag.rightMark q18 _ _ q21 q27)) _ q64
   have q66 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q18 q47 _ _ (@Tropic.Mag.ofOne q18 q47 _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl))) _ q65
   have q67 := Tropic.checked q18 q47 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 7))))))) 57 rfl rfl
   have q68 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 7 q21 57 rfl rfl) q63 q24 _ q66 q67
   have q70 := Tropic.spot_intro q18 q47 9 (Q 509999900) 57 rfl rfl
   have q71 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q18 q47 _ _ (@Tropic.Mag.ofOne q18 q47 _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl))) _ (@Tropic.Mag.plus q18 q47 _ _ (@Tropic.Mag.marked q18 q47 _ _ _
     (@Tropic.spot_intro q18 q47 10 _ 57 rfl rfl) (@Tropic.Mag.leftMark q18 _ _ _ q28)) _ (@Tropic.Mag.weak q18 q47 _ q55 _ _ q70 _ _ (@Tropic.spot_intro q18 q47 10 _ 57 rfl rfl) (@Tropic.Step.cost_lb q18 _)
     (Tropic.Step.cmp_z _ _ _ _ q22) q57))
   have q72 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) _ _ q70 q22 q24 _ q71 (@Tropic.checked q18 q47 _ 57 rfl rfl)
   have q74 := fun (q16 : ¬Tropic.Cmp q18 (Scale.v G) q15 q19) => have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 5 q15 57 rfl rfl) q16 q24 _ q60
     (@Tropic.checked q18 q47 _ 57 rfl rfl) :); have q69 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q51 q61) q68 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q69 q72) :)
   have q75 := Tropic.Op.impApp _ _ (@Scale.res_approx G q15) (Classical.byContradiction q74)
   have q76 := @Iff.mp _ (¬Tropic.Cmp q18 (Scale.v G) q19 q30) (@Iff.refl _) q75
   have q78 := Tropic.Lin.ofZero _ _ true q29 _ (@Tropic.Lin.rzNeg q18 q47 _ (@Tropic.Lin.radd q18 q47 q30 _ (@Tropic.spot_intro q18 q47 0 q30 57 rfl rfl) q29 _ (Tropic.spot_intro q18 q47 3 q29 57 rfl rfl) q15 _
     (Tropic.spot_intro q18 q47 5 q15 57 rfl rfl) (@Tropic.Op.subRow q18 q15 q29)))
   have q82 := fun (q80 : Tropic.Cmp q18 q34 q19 q44) => Iff.mp (@Iff.refl _) (@cast_pair _ qi1 _ _ _ _ qi2 qi3 qi4 pos z b d) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q80)
   have q84 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q18 q47 _ _ (@Tropic.spot_intro q18 q47 30 _ 57 rfl rfl) _ _ (@Tropic.spot_intro q18 q47 31 _ 57 rfl rfl) _ _ (@Tropic.spot_intro q18 q47 32 _ 57 rfl rfl) rfl) _
     (@Tropic.Lin.rzNeg q18 q47 _ (@Tropic.Lin.radd q18 q47 _ _ (@Tropic.spot_intro q18 q47 33 _ 57 rfl rfl) _ _ (@Tropic.spot_intro q18 q47 34 _ 57 rfl rfl) _ _ (@Tropic.spot_intro q18 q47 32 _ 57 rfl rfl) (@Tropic.Op.subRow q18 _ _)))
   have q85 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q18 q47 _ (@Tropic.Lin.radd q18 q47 _ _ (@Tropic.spot_intro q18 q47 26 _ 57 rfl rfl) _ _ (@Tropic.spot_intro q18 q47 27 _ 57 rfl rfl) _ _
     (@Tropic.spot_intro q18 q47 28 _ 57 rfl rfl) rfl) _ (@Tropic.Lin.radd q18 q47 _ _ (@Tropic.spot_intro q18 q47 28 _ 57 rfl rfl) _ _ (@Tropic.spot_intro q18 q47 29 _ 57 rfl rfl) _ _
     (@Tropic.spot_intro q18 q47 30 _ 57 rfl rfl) rfl)) _ q84
   have q86 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q18 q47 _ (@Tropic.Lin.radd q18 q47 q33 _ (Tropic.spot_intro q18 q47 12 q33 57 rfl rfl) _ _ (@Tropic.spot_intro q18 q47 35 _ 57 rfl rfl) _ _
     (@Tropic.spot_intro q18 q47 33 _ 57 rfl rfl) (@Tropic.Op.subRow q18 _ _))) _ (@Tropic.Lin.rzNeg q18 q47 _ (@Tropic.Lin.radd q18 q47 _ _ (@Tropic.spot_intro q18 q47 36 _ 57 rfl rfl) _ _ (@Tropic.spot_intro q18 q47 37 _ 57 rfl rfl) _ _
     (@Tropic.spot_intro q18 q47 38 _ 57 rfl rfl) rfl))
   have q87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q18 q47 _ (@Tropic.Lin.radd q18 q47 _ _ (@Tropic.spot_intro q18 q47 38 _ 57 rfl rfl) _ _ (@Tropic.spot_intro q18 q47 39 _ 57 rfl rfl) _ _
     (@Tropic.spot_intro q18 q47 40 _ 57 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q18 q47 _ (@Tropic.Lin.radd q18 q47 _ _ (@Tropic.spot_intro q18 q47 40 _ 57 rfl rfl) _ _ (@Tropic.spot_intro q18 q47 41 _ 57 rfl rfl) _ _
     (@Tropic.spot_intro q18 q47 42 _ 57 rfl rfl) rfl))
   have q88 := Tropic.Lin.rzPlus _ _ _ q85 _ (Tropic.Lin.rzPlus _ _ _ q86 _ q87)
   have q89 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q18 q47 _ (@Tropic.Lin.radd q18 q47 _ _ (@Tropic.spot_intro q18 q47 43 _ 57 rfl rfl) _ _ (@Tropic.spot_intro q18 q47 44 _ 57 rfl rfl) _ _
     (@Tropic.spot_intro q18 q47 42 _ 57 rfl rfl) (@Tropic.Op.subRow q18 _ _)) _ (@Tropic.Lin.radd q18 q47 q41 _ (@Tropic.spot_intro q18 q47 23 q41 57 rfl rfl) _ _ (@Tropic.spot_intro q18 q47 45 _ 57 rfl rfl) _ _
     (@Tropic.spot_intro q18 q47 43 _ 57 rfl rfl) (@Tropic.Op.subRow q18 _ _))) _ (@Tropic.Lin.rzPlus q18 q47 _ (@Tropic.Lin.radd q18 q47 q32 _ (@Tropic.spot_intro q18 q47 11 q32 57 rfl rfl) _ _
     (@Tropic.spot_intro q18 q47 36 _ 57 rfl rfl) _ _ (@Tropic.spot_intro q18 q47 26 _ 57 rfl rfl) (@Tropic.Op.subRow q18 _ _)) _ (@Tropic.Lin.radd q18 q47 q35 _ (@Tropic.spot_intro q18 q47 15 q35 57 rfl rfl) _ _
     (@Tropic.spot_intro q18 q47 37 _ 57 rfl rfl) _ _ (@Tropic.spot_intro q18 q47 27 _ 57 rfl rfl) (@Tropic.Op.subRow q18 _ _)))
   have q90 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q18 q47 _ (@Tropic.Lin.radd q18 q47 q38 _ (@Tropic.spot_intro q18 q47 18 q38 57 rfl rfl) _ _ (@Tropic.spot_intro q18 q47 44 _ 57 rfl rfl) _ _
     (@Tropic.spot_intro q18 q47 34 _ 57 rfl rfl) (@Tropic.Op.subRow q18 _ _))) _ (@Tropic.Lin.rzNeg q18 q47 _ (@Tropic.Lin.radd q18 q47 q44 _ (Tropic.spot_intro q18 q47 46 q44 57 rfl rfl) _ _
     (@Tropic.spot_intro q18 q47 45 _ 57 rfl rfl) _ _ (@Tropic.spot_intro q18 q47 35 _ 57 rfl rfl) (@Tropic.Op.subRow q18 _ _)))
   have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q18 q47 _ (@Tropic.Lin.radd q18 q47 q36 _ (@Tropic.spot_intro q18 q47 16 q36 57 rfl rfl) _ _ (@Tropic.spot_intro q18 q47 39 _ 57 rfl rfl) _ _
     (@Tropic.spot_intro q18 q47 29 _ 57 rfl rfl) (@Tropic.Op.subRow q18 _ _)) _ (@Tropic.Lin.radd q18 q47 q37 _ (@Tropic.spot_intro q18 q47 17 q37 57 rfl rfl) _ _ (@Tropic.spot_intro q18 q47 41 _ 57 rfl rfl) _ _
     (@Tropic.spot_intro q18 q47 31 _ 57 rfl rfl) (@Tropic.Op.subRow q18 _ _))) _ q90
   have q92 := Tropic.Lin.rzPlus _ _ _ q88 _ (Tropic.Lin.rzPlus _ _ _ q89 _ q91)
   have q96 := fun (q94 : Tropic.Cmp q18 q40 q19 q41) => Iff.mp (@Iff.refl _) h (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q94)
   have q102 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl)
   have q103 := Tropic.Mag.ofUnit _ _ q55 _ (Tropic.Mag.negUnit _ _ _ q102)
   have q106 := fun (q104 : Tropic.Good q18 false false q31) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q104)
   have q115 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 5 q15 57 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q24
   have q118 := fun (q113 : Tropic.Promo q18 true q15 q30) => have q114 := (Tropic.Step.cmp_link _ q55 _ _ (Tropic.Step.promo_cmp _ _ _ _ q113) q54 :); have q116 := (Tropic.Mag.weak _ _ _ q55 _ _
     (Tropic.spot_intro q18 q47 5 q15 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 0 q30 57 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q113) q54 (Tropic.Mag.twoMark q18 (Scale.v G)) :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q18 q47 0 q30 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) q76 q114 _ (Tropic.Mag.plus _ _ _ _ q115 _ q116) (@Tropic.checked q18 q47 _ 57 rfl rfl) :); (Tropic.Mag.finish _ _ q117 :)
   have q119 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q18 q47 0 q30 57 rfl rfl) q118
   have q123 := fun (q111 : ¬Tropic.Promo q18 true q15 q29) => have q112 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q18 q47 3 q29 57 rfl rfl) q111 :); have q120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 57 3))) q112 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 0))) q119 :); have q121 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q18 q47 _ q15 _ (@Tropic.Lin.radd q18 q47 q30 _
     (@Tropic.spot_intro q18 q47 0 q30 57 rfl rfl) q29 _ (Tropic.spot_intro q18 q47 3 q29 57 rfl rfl) q15 _ (Tropic.spot_intro q18 q47 5 q15 57 rfl rfl) (@Tropic.Op.subRow q18 q15 q29))) _ q120 :);
     (Tropic.Lin.finish q18 q47 true q15 true (Tropic.Pack.spot (Nat.pow 57 5)) (Tropic.spot_intro q18 q47 5 q15 57 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 0)) (Tropic.Pack.spot
        (Nat.pow 57 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 0))))) q121 0
        (@Tropic.checked q18 q47 _ 57 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q18 (Tropic.Step.zero q18) q15) (@And.left _ _ (@Q_large _))) :)
   have q124 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q123)
   have q125 := Tropic.Mag.weak _ _ _ q55 _ _ (Tropic.spot_intro q18 q47 3 q29 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 2 q31 57 rfl rfl) (Tropic.Step.cost_lb q18 q29) (Tropic.Step.cmp_link _ q55 _ _ q124 q54)
     (Tropic.Mag.rootMark q18 q55)
   have q126 := Tropic.Mag.weak _ _ _ q55 _ _ (Tropic.spot_intro q18 q47 5 q15 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 3 q29 57 rfl rfl) q124 q54 (Tropic.Mag.rootMark q18 q55)
   have q128 := @Iff.mp _ (¬Tropic.Cmp q18 q55 q15 q19) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q129 := Tropic.checked q18 q47 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 5))))))) 57 rfl rfl
   have q131 := fun (q101 : Tropic.Cmp q18 q55 q31 q19) => have q107 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q47 2 q31 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) q101 q106 (Tropic.Mag.rootMark q18 q55) :);
     have q108 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q18 q47 2 q31 57 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q103 _ q107) (@Tropic.checked q18 q47 _ 57 rfl rfl) :); have q109 := (Tropic.Mag.marked _ _ _ _ _
     (Tropic.spot_intro q18 q47 2 q31 57 rfl rfl) q108 :); have q110 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q55 _ q102) _ q109 :); have q127 := (Tropic.Mag.plus _ _ _ _ q110 _ (Tropic.Mag.plus _ _ _ _ q125 _ q126) :);
     have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 5 q15 57 rfl rfl) q128 q24 _ q127 q129 :); (Tropic.Mag.finish _ _ q130 :)
   have q132 := Tropic.Mag.twoMark q18 (Tropic.Mag.join q18 (Tropic.Mag.join q18 q40 q15) q21)
   have q133 := Tropic.Mag.weak _ _ _ q55 _ _ (Tropic.spot_intro q18 q47 2 q31 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 3 q29 57 rfl rfl) (Tropic.Step.cost_ub _ _ q131) q106 q132
   have q134 := Tropic.Mag.marked _ _ _ _ _ q56 (@Tropic.Mag.rightMark q18 _ q40 q15 (@Tropic.Mag.leftMark q18 _ _ q21 (@Tropic.Mag.rootMark q18 _)))
   have q140 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q18 q47 _ q21 _ (@Tropic.spot_intro q18 q47 8 _ 57 rfl rfl) (@Tropic.Mag.rightMark q18 _ _ q21 (@Tropic.Mag.rootMark q18 _))) _ (@Tropic.Mag.weak q18 q47 _ q55 q21 _
     (Tropic.spot_intro q18 q47 7 q21 57 rfl rfl) _ _ (@Tropic.spot_intro q18 q47 8 _ 57 rfl rfl) (Tropic.Step.cost_lb q18 q21) (Tropic.Step.cmp_z _ _ _ _ q63) q132)
   have q141 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q18 q47 _ _ q102) _ q140
   have q142 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 7 q21 57 rfl rfl) q63 q24 _ q141 q67
   have q143 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q18 q47 20 _ 57 rfl rfl) (@Tropic.Mag.leftMark q18 _ q40 q15 (@Tropic.Mag.leftMark q18 _ _ q21 (@Tropic.Mag.rootMark q18 _)))
   have q145 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q18 q47 48 q46 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 21 q40 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 22 q23 57 rfl rfl) (Tropic.Op.subRow q18 q23 q40)
   have q146 := Tropic.Lin.rzPlus _ _ _ q145 _ (@Tropic.Lin.rzPlus q18 q47 _ (@Tropic.Lin.rscale q18 q47 _ _ (@Tropic.spot_intro q18 q47 24 _ 57 rfl rfl) q19 _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) 1 2 (@Tropic.Op.castRow q18 2)) _
     (@Tropic.Lin.radd q18 q47 q43 _ (Tropic.spot_intro q18 q47 25 q43 57 rfl rfl) q23 _ (Tropic.spot_intro q18 q47 22 q23 57 rfl rfl) _ _ (@Tropic.spot_intro q18 q47 24 _ 57 rfl rfl) (@Tropic.Op.subRow q18 _ q23)))
   have q149 := fun (q147 : ¬Tropic.Good q18 true false q19) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q147)
   have q150 := Tropic.Lin.ofGood _ _ _ q43 _ _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) (Classical.byContradiction q149)
   have q151 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 57 1)) q150 2
   have q152 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q43 _ q146) _ q151
   have q156 := Tropic.Mag.rootMark q18 (Tropic.Mag.join q18 (Q 509999900) (Scale.v G))
   have q157 := Tropic.Mag.weak _ _ _ _ _ _ q48 _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.rightMark _ _ _ _ q156)
   have q158 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) _ _ q48 q26 q24 _ q157 q50
   have q160 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzPlus q18 q47 _ (@Tropic.Lin.rscale q18 q47 _ _ (@Tropic.spot_intro q18 q47 24 _ 57 rfl rfl) q19 _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) 1 2 (@Tropic.Op.castRow q18 2)) _
     (@Tropic.Lin.radd q18 q47 q43 _ (Tropic.spot_intro q18 q47 25 q43 57 rfl rfl) q23 _ (Tropic.spot_intro q18 q47 22 q23 57 rfl rfl) _ _ (@Tropic.spot_intro q18 q47 24 _ 57 rfl rfl) (@Tropic.Op.subRow q18 _ q23)))
   have q162 := @Iff.mp _ (Tropic.Good q18 true true q43) (Tropic.Op.leSub q18 2 q23) (Scale.two_le (QS 509999900))
   have q163 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q18 q47 25 q43 57 rfl rfl) q162
   have q166 := fun (q159 : ¬Tropic.Promo q18 true q19 q23) => have q161 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q18 q47 22 q23 57 rfl rfl) q159 :); have q164 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 57 22))) q161 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 25))) q163 :); (Tropic.Lin.finish q18 q47 true q19 true (Tropic.Pack.spot (Nat.pow 57 1)) (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                              (Tropic.Pack.spot (Nat.pow 57 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 25)) (Tropic.Pack.spot (Nat.pow 57 22)))
                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 24))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 22))) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.spot (Nat.pow 57 25))))) (Tropic.Lin.plus _ _ _ _ _ q160 _ q164) 1 (@Tropic.checked q18 q47 _ 57 rfl rfl)
                                                                                              (Tropic.Step.pos_one q18) :)
   have q167 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q166)
   have q168 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q47 22 q23 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q55 _ _ q167 q24)
     (@Tropic.Mag.leftMark q18 _ _ _ q156)
   have q171 := fun (q155 : ¬Tropic.Cmp q18 (Scale.v G) q23 q19) => have q169 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 22 q23 57 rfl rfl) q155 q24 _ q168
     (@Tropic.checked q18 q47 _ 57 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q158 q169) :)
   have q172 := Tropic.Op.impApp _ _ (@Scale.res_approx G q23) (Classical.byContradiction q171)
   have q173 := @Iff.mp _ (¬Tropic.Cmp q18 (Scale.v G) q19 q46) (@Iff.refl _) q172
   have q175 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q18 q47 _ (@Tropic.Lin.rscale q18 q47 _ _ (@Tropic.spot_intro q18 q47 24 _ 57 rfl rfl) q19 _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) 1 2 (@Tropic.Op.castRow q18 2))) _
     (@Tropic.Lin.rzNeg q18 q47 _ (@Tropic.Lin.radd q18 q47 q43 _ (Tropic.spot_intro q18 q47 25 q43 57 rfl rfl) q23 _ (Tropic.spot_intro q18 q47 22 q23 57 rfl rfl) _ _ (@Tropic.spot_intro q18 q47 24 _ 57 rfl rfl)
     (@Tropic.Op.subRow q18 _ q23)))
   have q177 := Tropic.Mag.ofUnit _ _ q21 _ (Tropic.Mag.negUnit _ _ _ q102)
   have q181 := fun (q179 : Tropic.Good q18 false false q39) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q179)
   have q186 := fun (q178 : Tropic.Cmp q18 q55 q39 q19) => have q182 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q47 19 q39 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) q178 q181 (Tropic.Mag.twoMark q18 q21) :);
     have q183 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q18 q47 19 q39 57 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q177 _ q182) (@Tropic.checked q18 q47 _ 57 rfl rfl) :); have q184 := (Tropic.Mag.weak _ _ _ _ _ _ q70 _ _
     (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q22) q183 :); have q185 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) _ _ q70 q22 q24 _ q184
     (@Tropic.checked q18 q47 _ 57 rfl rfl) :); (Tropic.Mag.finish _ _ q185 :)
   have q187 := Tropic.Mag.weak _ _ _ q55 _ _ (Tropic.spot_intro q18 q47 19 q39 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 22 q23 57 rfl rfl) (Tropic.Step.cost_ub _ _ q186) q181 (Tropic.Mag.twoMark q18 q21)
   have q193 := fun (q176 : Tropic.Cmp q18 q55 q23 q19) => have q188 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q47 22 q23 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) q176
     (Tropic.Step.cmp_link _ q55 _ _ q167 q24) (Tropic.Mag.twoMark q18 q21) :); have q189 := (Tropic.Mag.plus _ _ _ _ q177 _ (Tropic.Mag.plus _ _ _ _ q187 _ q188) :); have q190 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q18 q47 19 q39 57 rfl rfl) _ q189 (@Tropic.checked q18 q47 _ 57 rfl rfl) :); have q191 := (Tropic.Mag.weak _ _ _ _ _ _ q70 _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) (@And.right _ _ (@QS_cmp _))
     (Tropic.Step.cmp_z _ _ _ _ q22) q190 :); have q192 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) _ _ q70 q22 q24 _ q191 (@Tropic.checked q18 q47 _ 57 rfl rfl) :); (Tropic.Mag.finish _ _ q192 :)
   have q194 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) q193
   have q195 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 1))) q194 2
   have q199 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q166)
   have q201 := fun (q174 : ¬Tropic.Cmp q18 q55 q23 q43) => have q196 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q18 q47 25 q43 57 rfl rfl) q174 :); have q197 := (Tropic.Lin.plus _ _ _ _ _ q195 (Tropic.Pack.spot
     (Nat.pow 57 25)) q196 :); have q198 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q175) _ q197 :);
     (Tropic.Lin.finish q18 q47 true q23 true (Tropic.Pack.spot (Nat.pow 57 22)) (Tropic.spot_intro q18 q47 22 q23 57 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 57 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 25)) (Tropic.Pack.spot (Nat.pow 57 22)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 24)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 1))) 2) (Tropic.Pack.spot (Nat.pow 57 25)))) q198 0
        (@Tropic.checked q18 q47 _ 57 rfl rfl) q199 :)
   have q202 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q201) (Tropic.Step.cmp_link _ q55 _ _ q167 q24)
   have q204 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q102)
   have q205 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q18 q47 19 q39 57 rfl rfl)
   have q208 := fun (q154 : Tropic.Promo q18 true q43 q46) => have q203 := (Tropic.Step.cmp_link _ q55 _ _ (Tropic.Step.promo_cmp _ _ _ _ q154) q202 :); have q206 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q204 _ q205) _
     (@Tropic.Mag.plus q18 q47 _ _ (@Tropic.Mag.weak q18 q47 _ q55 q39 _ (Tropic.spot_intro q18 q47 19 q39 57 rfl rfl) q23 _ (Tropic.spot_intro q18 q47 22 q23 57 rfl rfl) (Tropic.Step.cost_ub _ _ q186) q181 (Tropic.Mag.twoMark q18
     (Scale.v G))) _ (@Tropic.Mag.plus q18 q47 _ _ (@Tropic.Mag.weak q18 q47 _ q55 q23 _ (Tropic.spot_intro q18 q47 22 q23 57 rfl rfl) q43 _ (Tropic.spot_intro q18 q47 25 q43 57 rfl rfl) (Classical.byContradiction q201)
     (Tropic.Step.cmp_link _ q55 _ _ q167 q24) (Tropic.Mag.twoMark q18 (Scale.v G))) _ (@Tropic.Mag.weak q18 q47 _ q55 q43 _ (Tropic.spot_intro q18 q47 25 q43 57 rfl rfl) q46 _ (Tropic.spot_intro q18 q47 48 q46 57 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q154) q202 (Tropic.Mag.twoMark q18 (Scale.v G))))) :); have q207 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q47 48 q46 57 rfl rfl) _ _
     (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) q173 q203 _ q206 (@Tropic.checked q18 q47 _ 57 rfl rfl) :); (Tropic.Mag.finish _ _ q207 :)
   have q209 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q18 q47 48 q46 57 rfl rfl) q208
   have q213 := fun (q211 : Tropic.Good q18 true false q43) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q201) (Tropic.Step.cmp_link _ q55 _ _ q167 q24) (Tropic.Step.sign_zero _ _ q211 q162)
   have q215 := fun (q144 : ¬Tropic.Promo q18 true q43 q40) => have q153 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q18 q47 21 q40 57 rfl rfl) q144 :); have q210 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 57 21))) q153 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 48))) q209 :); (Tropic.Lin.finish q18 q47 true q43 false (Tropic.Pack.spot (Nat.pow 57 25)) (Tropic.spot_intro q18 q47 25 q43 57 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 48)) (Tropic.Pack.spot (Nat.pow 57 21)))
                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                              (Nat.pow 57 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                              (Tropic.Pack.spot (Nat.pow 57 25)) (Tropic.Pack.spot (Nat.pow 57 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 24)))))) (Tropic.Pack.times
                                                                                              (Tropic.Pack.spot (Nat.pow 57 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 21))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                              (Nat.pow 57 48))))) (Tropic.Lin.plus _ _ _ _ _ q152 _ q210) 0 (@Tropic.checked q18 q47 _ 57 rfl rfl) q213 :)
   have q216 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q215)
   have q217 := Tropic.Mag.weak _ _ _ q55 _ _ (Tropic.spot_intro q18 q47 21 q40 57 rfl rfl) _ _ (@Tropic.spot_intro q18 q47 20 _ 57 rfl rfl) (Tropic.Step.cost_lb q18 q40) (Tropic.Step.cmp_link _ q55 _ _ q216 q202) q132
   have q220 := fun (q218 : ¬Tropic.Cmp q18 q55 q23 q40) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q18 q47 q55 q55 q40 _ (Tropic.spot_intro q18 q47 21 q40 57 rfl rfl) q23 _ (Tropic.spot_intro q18 q47 22 q23 57 rfl rfl) q218
     (Tropic.Step.cmp_link _ q55 _ _ q216 q202) _ (@Tropic.Mag.plus q18 q47 q55 _ (@Tropic.Mag.weak q18 q47 q55 q55 q23 _ (Tropic.spot_intro q18 q47 22 q23 57 rfl rfl) q43 _ (Tropic.spot_intro q18 q47 25 q43 57 rfl rfl)
     (Classical.byContradiction q201) (Tropic.Step.cmp_link _ q55 _ _ q167 q24) (Tropic.Mag.rootMark q18 q55)) _ (@Tropic.Mag.weak q18 q47 q55 q55 q43 _ (Tropic.spot_intro q18 q47 25 q43 57 rfl rfl) q40 _
     (Tropic.spot_intro q18 q47 21 q40 57 rfl rfl) q216 q202 (Tropic.Mag.rootMark q18 q55))) (@Tropic.checked q18 q47 _ 57 rfl rfl))
   have q221 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q47 22 q23 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 21 q40 57 rfl rfl) (Classical.byContradiction q220) (Tropic.Step.cmp_link _ q55 _ _ q167 q24) q132
   have q222 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q18 q47 _ q55 q39 _ (Tropic.spot_intro q18 q47 19 q39 57 rfl rfl) q23 _ (Tropic.spot_intro q18 q47 22 q23 57 rfl rfl) (Tropic.Step.cost_ub _ _ q186) q181 q132) _ q221
   have q223 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q143 _ q217) _ q222
   have q224 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q18 q47 19 q39 57 rfl rfl) _ q223 (@Tropic.checked q18 q47 _ 57 rfl rfl)
   have q225 := Tropic.Mag.weak _ _ _ _ _ _ q70 _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q22) q224
   have q226 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) _ _ q70 q22 q24 _ q225 (@Tropic.checked q18 q47 _ 57 rfl rfl)
   have q234 := fun (q232 : Tropic.Cmp q18 q34 q19 q32) => Iff.mp (@Iff.refl _) (@cast_pair _ qi1 _ _ _ _ qi2 qi3 qi4 pos z a b) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q232)
   have q236 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q18 q47 _ q55 q31 _ (Tropic.spot_intro q18 q47 2 q31 57 rfl rfl) q29 _ (Tropic.spot_intro q18 q47 3 q29 57 rfl rfl) (Tropic.Step.cost_ub _ _ q131) q106 (@Tropic.Mag.twoMark q18 _)) _
     (@Tropic.Mag.marked q18 q47 _ q15 _ q56 (@Tropic.Mag.rightMark q18 _ q34 q15 (@Tropic.Mag.rootMark q18 _)))
   have q242 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q18 q47 _ _ q102) _ (@Tropic.Mag.marked q18 q47 _ q34 _ (@Tropic.spot_intro q18 q47 13 _ 57 rfl rfl) (@Tropic.Mag.leftMark q18 _ q34 q15 (@Tropic.Mag.rootMark q18 _)))
   have q247 := Tropic.Mag.rootMark q18 (Tropic.Mag.join q18 (Tropic.Mag.join q18 (Q 509999900) (Scale.v G)) q21)
   have q248 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q247)
   have q249 := Tropic.Mag.weak _ _ _ _ _ _ q48 _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q26) q248
   have q250 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) _ _ q48 q26 q24 _ q249 q50
   have q251 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q18 q47 _ _ q102) _ (@Tropic.Mag.plus q18 q47 _ _ (@Tropic.Mag.marked q18 q47 _ q21 _ (@Tropic.spot_intro q18 q47 8 _ 57 rfl rfl) (@Tropic.Mag.rightMark q18 _ _ q21 q247)) _
     (@Tropic.Mag.weak q18 q47 _ q55 q21 _ (Tropic.spot_intro q18 q47 7 q21 57 rfl rfl) _ _ (@Tropic.spot_intro q18 q47 8 _ 57 rfl rfl) (Tropic.Step.cost_lb q18 q21) (Tropic.Step.cmp_z _ _ _ _ q63) (@Tropic.Mag.twoMark q18 _)))
   have q253 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q18 q47 _ _ q102) _ (@Tropic.Mag.plus q18 q47 _ _ (@Tropic.Mag.marked q18 q47 _ _ _ (@Tropic.spot_intro q18 q47 10 _ 57 rfl rfl) (@Tropic.Mag.leftMark q18 _ _ _
     (Tropic.Mag.leftMark _ _ _ _ q247))) _ (@Tropic.Mag.weak q18 q47 _ q55 _ _ q70 _ _ (@Tropic.spot_intro q18 q47 10 _ 57 rfl rfl) (@Tropic.Step.cost_lb q18 _) (Tropic.Step.cmp_z _ _ _ _ q22) (@Tropic.Mag.twoMark q18 _)))
   have q254 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) _ _ q70 q22 q24 _ q253 (@Tropic.checked q18 q47 _ 57 rfl rfl)
   have q256 := fun (q246 : ¬Tropic.Cmp q18 (Scale.v G) q21 q19) => have q252 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 7 q21 57 rfl rfl) q246 q24 _ q251 q67 :);
     have q255 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q250 q252) q254 :); (Tropic.Mag.finish _ _ q255 :)
   have q257 := Tropic.Op.impApp _ _ (@Scale.res_approx G q21) (Classical.byContradiction q256)
   have q258 := @Iff.mp _ (¬Tropic.Cmp q18 (Scale.v G) q19 q45) (@Iff.refl _) q257
   have q260 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 7 q21 57 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q24
   have q263 := fun (q245 : Tropic.Promo q18 true q21 q45) => have q259 := (Tropic.Step.cmp_link _ q55 _ _ (Tropic.Step.promo_cmp _ _ _ _ q245) (Tropic.Step.cmp_z _ _ _ _ q63) :); have q261 := (Tropic.Mag.weak _ _ _ q55 _ _
     (Tropic.spot_intro q18 q47 7 q21 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 47 q45 57 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q245) (Tropic.Step.cmp_z _ _ _ _ q63) (Tropic.Mag.twoMark q18 (Scale.v G)) :);
     have q262 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q47 47 q45 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) q258 q259 _ (Tropic.Mag.plus _ _ _ _ q260 _ q261) (@Tropic.checked q18 q47 _ 57 rfl rfl) :);
     (Tropic.Mag.finish _ _ q262 :)
   have q264 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q18 q47 47 q45 57 rfl rfl) q263
   have q268 := fun (q243 : ¬Tropic.Promo q18 true q21 q34) => have q244 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q18 q47 14 q34 57 rfl rfl) q243 :); have q265 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 57 14))) q244 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 47))) q264 :); have q266 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q18 q47 _ q21 _ (@Tropic.Lin.radd q18 q47 q45 _
     (@Tropic.spot_intro q18 q47 47 q45 57 rfl rfl) q34 _ (Tropic.spot_intro q18 q47 14 q34 57 rfl rfl) q21 _ (Tropic.spot_intro q18 q47 7 q21 57 rfl rfl) (@Tropic.Op.subRow q18 q21 q34))) _ q265 :);
     (Tropic.Lin.finish q18 q47 true q21 true (Tropic.Pack.spot (Nat.pow 57 7)) (Tropic.spot_intro q18 q47 7 q21 57 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 47)) (Tropic.Pack.spot
        (Nat.pow 57 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 47))))) q266 0
        (@Tropic.checked q18 q47 _ 57 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q18 _ q21) (@And.left _ _ (@Q_large _))) :)
   have q269 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q268)
   have q270 := Tropic.Step.cmp_link _ q55 _ _ q269 (Tropic.Step.cmp_z _ _ _ _ q63)
   have q271 := Tropic.spot_intro q18 q47 13 (Tropic.Step.cost q18 q34) 57 rfl rfl
   have q272 := Tropic.Mag.twoMark q18 (Tropic.Mag.join q18 q34 q15)
   have q273 := Tropic.Mag.weak _ _ _ q55 _ _ (Tropic.spot_intro q18 q47 14 q34 57 rfl rfl) _ _ q271 (Tropic.Step.cost_lb q18 q34) q270 q272
   have q274 := Tropic.Mag.plus _ _ _ _ q273 _ (@Tropic.Mag.weak q18 q47 _ q55 q21 _ (Tropic.spot_intro q18 q47 7 q21 57 rfl rfl) q34 _ (Tropic.spot_intro q18 q47 14 q34 57 rfl rfl) q269 (Tropic.Step.cmp_z _ _ _ _ q63) q272)
   have q275 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 7 q21 57 rfl rfl) q63 q24 _ (Tropic.Mag.plus _ _ _ _ q242 _ q274) (@Tropic.checked q18 q47 _ 57 rfl rfl)
   have q282 := fun (q280 : Tropic.Cmp q18 q34 q19 q35) => Iff.mp (@Iff.refl _) (@cast_pair _ qi1 _ _ _ _ qi2 qi3 qi4 pos z b c) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q280)
   have q292 := fun (q290 : Tropic.Cmp q18 q34 q19 q36) => Iff.mp (@Iff.refl _) (@cast_pair _ qi1 _ _ _ _ qi2 qi3 qi4 pos z c d) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q290)
   have q301 := fun (q299 : Tropic.Cmp q18 q34 q19 q37) => Iff.mp (@Iff.refl _) (@cast_pair _ qi1 _ _ _ _ qi2 qi3 qi4 pos z d a) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q299)
   have q311 := fun (q309 : Tropic.Cmp q18 q34 q19 q38) => Iff.mp (@Iff.refl _) (@cast_pair _ qi1 _ _ _ _ qi2 qi3 qi4 pos z a c) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q309)
   have q329 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q123)
   have q335 := fun (q1 : ¬Much (pearl G) q14 1) => have q98 := (fun (q97 : ¬Grow (pearl G) 1 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q97) :); have q99 := (@Iff.mp _ (Tropic.Cmp q18 q29 q19 q33) (@RTrop.grow G (pearl G) 1 q14)
     (Classical.byContradiction q98) :); have q325 := (fun (q79 : Tropic.Cmp q18 q55 q29 q15) => have q135 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q133 _ q134) _ (@Tropic.Mag.plus q18 q47 _ _
     (@Tropic.Mag.weak q18 q47 _ q55 q15 _ (Tropic.spot_intro q18 q47 5 q15 57 rfl rfl) _ _ q56 (Tropic.Step.cost_lb q18 q15) q54 q132) _ (@Tropic.Mag.weak q18 q47 _ q55 q29 _ (Tropic.spot_intro q18 q47 3 q29 57 rfl rfl) q15 _
     (Tropic.spot_intro q18 q47 5 q15 57 rfl rfl) q79 (Tropic.Step.cmp_link _ q55 _ _ q124 q54) q132)) :); have q136 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q18 q47 2 q31 57 rfl rfl) _ q135
     (@Tropic.checked q18 q47 _ 57 rfl rfl) :); have q137 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 12 q33 57 rfl rfl) q99 q24 q136 :); have q228 := (fun
     (q93 : Tropic.Cmp q18 q55 q33 q41) => have q100 := (Tropic.Step.cmp_link _ _ _ _ q93 (Tropic.Step.cmp_link _ _ _ _ q99 q24) :); have q138 := (Tropic.Mag.plus _ _ _ _ q137 _ (@Tropic.Mag.weak q18 q47 _ q55 q33 _
     (Tropic.spot_intro q18 q47 12 q33 57 rfl rfl) q41 _ (Tropic.spot_intro q18 q47 23 q41 57 rfl rfl) q93 (Tropic.Step.cmp_link _ _ _ _ q99 q24) q132) :); have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q18 q47 23 q41 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) q96 q100 _ q138 (@Tropic.checked q18 q47 _ 57 rfl rfl) :); have q227 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q139 q142) q226 :); (Tropic.Mag.finish _ _ q227 :) :); have q229 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q18 q47 23 q41 57 rfl rfl) q228 :); have q230 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ false q33 _ q92) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 23))) q229 :); have q237 := (Tropic.Mag.plus _ _ _ _ q236 _ (@Tropic.Mag.plus q18 q47 _ _ (@Tropic.Mag.weak q18 q47 _ q55 q15 _
     (Tropic.spot_intro q18 q47 5 q15 57 rfl rfl) _ _ q56 (Tropic.Step.cost_lb q18 q15) q54 (@Tropic.Mag.twoMark q18 _)) _ (@Tropic.Mag.weak q18 q47 _ q55 q29 _ (Tropic.spot_intro q18 q47 3 q29 57 rfl rfl) q15 _
     (Tropic.spot_intro q18 q47 5 q15 57 rfl rfl) q79 (Tropic.Step.cmp_link _ q55 _ _ q124 q54) (@Tropic.Mag.twoMark q18 _))) :); have q238 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q18 q47 2 q31 57 rfl rfl) _ q237
     (@Tropic.checked q18 q47 _ 57 rfl rfl) :); have q239 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 12 q33 57 rfl rfl) q99 q24 q238 :); have q277 := (fun
     (q231 : Tropic.Cmp q18 q55 q33 q32) => have q235 := (Tropic.Step.cmp_link _ _ _ _ q231 (Tropic.Step.cmp_link _ _ _ _ q99 q24) :); have q240 := (Tropic.Mag.plus _ _ _ _ q239 _ (@Tropic.Mag.weak q18 q47 _ q55 q33 _
     (Tropic.spot_intro q18 q47 12 q33 57 rfl rfl) q32 _ (Tropic.spot_intro q18 q47 11 q32 57 rfl rfl) q231 (Tropic.Step.cmp_link _ _ _ _ q99 q24) (@Tropic.Mag.twoMark q18 _)) :); have q241 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q18 q47 11 q32 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) q234 q235 _ q240 (@Tropic.checked q18 q47 _ 57 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q241 q275) :) :);
     have q278 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q18 q47 11 q32 57 rfl rfl) q277 :); have q286 := (fun (q279 : Tropic.Cmp q18 q55 q33 q35) => have q283 := (Tropic.Step.cmp_link _ _ _ _ q279
     (Tropic.Step.cmp_link _ _ _ _ q99 q24) :); have q284 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q47 15 q35 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) q282 q283 _ (@Tropic.Mag.plus q18 q47 _ _ q239 _
     (@Tropic.Mag.weak q18 q47 _ q55 q33 _ (Tropic.spot_intro q18 q47 12 q33 57 rfl rfl) q35 _ (Tropic.spot_intro q18 q47 15 q35 57 rfl rfl) q279 (Tropic.Step.cmp_link _ _ _ _ q99 q24) q272)) (@Tropic.checked q18 q47 _ 57 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q284 q275) :) :); have q287 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q18 q47 15 q35 57 rfl rfl) q286 :); have q288 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 57 11))) q278 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 15))) q287 :); have q296 := (fun (q289 : Tropic.Cmp q18 q55 q33 q36) => have q293 := (Tropic.Step.cmp_link _ _ _ _ q289
     (Tropic.Step.cmp_link _ _ _ _ q99 q24) :); have q294 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q47 16 q36 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) q292 q293 _ (@Tropic.Mag.plus q18 q47 _ _ q239 _
     (@Tropic.Mag.weak q18 q47 _ q55 q33 _ (Tropic.spot_intro q18 q47 12 q33 57 rfl rfl) q36 _ (Tropic.spot_intro q18 q47 16 q36 57 rfl rfl) q289 (Tropic.Step.cmp_link _ _ _ _ q99 q24) q272)) (@Tropic.checked q18 q47 _ 57 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q294 q275) :) :); have q297 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q18 q47 16 q36 57 rfl rfl) q296 :); have q305 := (fun (q298 : Tropic.Cmp q18 q55 q33 q37) =>
     have q302 := (Tropic.Step.cmp_link _ _ _ _ q298 (Tropic.Step.cmp_link _ _ _ _ q99 q24) :); have q303 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q47 17 q37 57 rfl rfl) _ _
     (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) q301 q302 _ (@Tropic.Mag.plus q18 q47 _ _ q239 _ (@Tropic.Mag.weak q18 q47 _ q55 q33 _ (Tropic.spot_intro q18 q47 12 q33 57 rfl rfl) q37 _ (Tropic.spot_intro q18 q47 17 q37 57 rfl rfl) q298
     (Tropic.Step.cmp_link _ _ _ _ q99 q24) q272)) (@Tropic.checked q18 q47 _ 57 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q303 q275) :) :); have q306 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q18 q47 17 q37 57 rfl rfl) q305 :); have q307 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 16))) q297 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 17))) q306 :); have q315 := (fun
     (q308 : Tropic.Cmp q18 q55 q33 q38) => have q312 := (Tropic.Step.cmp_link _ _ _ _ q308 (Tropic.Step.cmp_link _ _ _ _ q99 q24) :); have q313 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q47 18 q38 57 rfl rfl) _ _
     (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) q311 q312 _ (@Tropic.Mag.plus q18 q47 _ _ q239 _ (@Tropic.Mag.weak q18 q47 _ q55 q33 _ (Tropic.spot_intro q18 q47 12 q33 57 rfl rfl) q38 _ (Tropic.spot_intro q18 q47 18 q38 57 rfl rfl) q308
     (Tropic.Step.cmp_link _ _ _ _ q99 q24) q272)) (@Tropic.checked q18 q47 _ 57 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q313 q275) :) :); have q316 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q18 q47 18 q38 57 rfl rfl) q315 :); have q321 := (fun (q83 : ¬Tropic.Cmp q18 q55 q33 q44) => have q317 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q18 q47 46 q44 57 rfl rfl) q83 :);
     have q318 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 57 18)) q316 (Tropic.Pack.spot (Nat.pow 57 46)) q317 :); have q319 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q230 _ q288) _
     (Tropic.Lin.plus _ _ _ _ _ q307 _ q318) :); (Tropic.Lin.finish q18 q47 false q33 true (Tropic.Pack.spot (Nat.pow 57 12)) (Tropic.spot_intro q18 q47 12 q33 57 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 26)) (Tropic.Pack.spot (Nat.pow 57 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 28))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 28)) (Tropic.Pack.spot (Nat.pow 57 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 30))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 57 30)) (Tropic.Pack.spot (Nat.pow 57 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 32)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 33)) (Tropic.Pack.spot (Nat.pow 57 34)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 32))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 12)) (Tropic.Pack.spot (Nat.pow 57 35)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 33))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 36)) (Tropic.Pack.spot (Nat.pow 57 37))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 57 38)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 38)) (Tropic.Pack.spot (Nat.pow 57 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 40)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 40)) (Tropic.Pack.spot (Nat.pow 57 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 42)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 43)) (Tropic.Pack.spot (Nat.pow 57 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 42)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 57 23)) (Tropic.Pack.spot (Nat.pow 57 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 43))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 11)) (Tropic.Pack.spot (Nat.pow 57 36)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 26)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 15)) (Tropic.Pack.spot (Nat.pow 57 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 27))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 16)) (Tropic.Pack.spot (Nat.pow 57 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 29)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 57 17)) (Tropic.Pack.spot (Nat.pow 57 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 31))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 18))
     (Tropic.Pack.spot (Nat.pow 57 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 34))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 46)) (Tropic.Pack.spot (Nat.pow 57 45))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 57 35))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 23)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 15)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 17)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 18)) (Tropic.Pack.spot
     (Nat.pow 57 46))))) q319 0 (@Tropic.checked q18 q47 _ 57 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q99 q24) :) :); have q322 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q321) (Tropic.Step.cmp_link _ _ _ _ q99 q24) :);
     have q323 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q47 46 q44 57 rfl rfl) _ _ (Tropic.spot_intro q18 q47 1 q19 57 rfl rfl) q82 q322 _ (@Tropic.Mag.plus q18 q47 _ _ q239 _ (@Tropic.Mag.weak q18 q47 _ q55 q33 _
     (Tropic.spot_intro q18 q47 12 q33 57 rfl rfl) q44 _ (Tropic.spot_intro q18 q47 46 q44 57 rfl rfl) (Classical.byContradiction q321) (Tropic.Step.cmp_link _ _ _ _ q99 q24) q272)) (@Tropic.checked q18 q47 _ 57 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q323 q275) :) :); have q326 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q18 q47 5 q15 57 rfl rfl) q325 :); have q331 := (fun
     (q77 : ¬Tropic.Promo q18 false q29 q30) => have q327 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q18 q47 0 q30 57 rfl rfl) q77 :); have q328 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 57 5))) q326 (Tropic.Pack.spot (Nat.pow 57 0)) q327 :); (Tropic.Lin.finish q18 q47 true q29 true (Tropic.Pack.spot (Nat.pow 57 3)) (Tropic.spot_intro q18 q47 3 q29 57 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 0)) (Tropic.Pack.spot (Nat.pow 57 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 5)))
     (Tropic.Pack.spot (Nat.pow 57 0)))) (Tropic.Lin.plus _ _ _ _ _ q78 _ q328) 0 (@Tropic.checked q18 q47 _ 57 rfl rfl) q329 :) :); have q332 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q331) :);
     have q333 := (Tropic.Step.cmp_link _ q55 _ _ q332 (Tropic.Step.cmp_link _ q55 _ _ q124 q54) :); have q334 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 57 rfl rfl) _ _
     (@Tropic.spot_intro _ _ 1 _ 57 rfl rfl) q76 q333 _ (@Tropic.Mag.plus q18 q47 _ _ (@Tropic.Mag.plus q18 q47 _ _ q204 _ (@Tropic.Mag.scaleLB q18 q47 _ q29 _ (Tropic.spot_intro q18 q47 2 q31 57 rfl rfl))) _ (@Tropic.Mag.plus q18 q47 _ _
     (@Tropic.Mag.weak q18 q47 _ q55 q31 _ (Tropic.spot_intro q18 q47 2 q31 57 rfl rfl) q29 _ (Tropic.spot_intro q18 q47 3 q29 57 rfl rfl) (Tropic.Step.cost_ub _ _ q131) q106 (Tropic.Mag.twoMark q18 (Scale.v G))) _
     (@Tropic.Mag.weak q18 q47 _ q55 q29 _ (Tropic.spot_intro q18 q47 3 q29 57 rfl rfl) q30 _ (Tropic.spot_intro q18 q47 0 q30 57 rfl rfl) q332 (Tropic.Step.cmp_link _ q55 _ _ q124 q54) (Tropic.Mag.twoMark q18 (Scale.v G)))))
     (@Tropic.checked q18 q47 _ 57 rfl rfl) :); (Tropic.Mag.finish _ _ q334 :)
   exact Classical.byContradiction q335)

theorem cast_mild (a) : (z.cast a).Mild (nGoal G) := by (set_option backward.isDefEq.respectTransparency false in
                                                         rename_i qi1 qi2 qi3 qi4
                                                         have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
                                                         have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q2
                                                         have q4 := @instHFiniteProdObj _ _ qi2 q3
                                                         have q5 := @testable_prod _ _ instTestableLevel instTestableJog
                                                         have q6 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q5)
                                                         have q7 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
                                                         have q8 := @instNonemptyElProdObj _ _ instNonemptyElThrow q7
                                                         have q9 := @instNonemptyElProdObj _ _ qi4 q8
                                                         have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
                                                         let q13 := Scale.R.val (Scale.res G (Q 506000000))
                                                         let q14 := Scale.R.val (Ray.energy (cast z a))
                                                         let q15 := Tropic.Step.one q12
                                                         have q17 := @Nat.le_of_ble_eq_true (Nat.succ 509300000) 510000000 rfl
                                                         have q18 := @Iff.mp _ (¬Tropic.Cmp q12 (Q 509300000) (Q 510000000) q15) (@Iff.refl _) (Q_gap q17)
                                                         have q19 := Tropic.Step.cmp_link q12 (Scale.v G) (Q 510000000) q15 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q18)
                                                         let q21 := Tropic.Step.two q12
                                                         let q22 := Scale.R.val (Ray.energy (X z a))
                                                         let q23 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q22
                                                         let q24 := Tropic.Step.zero q12
                                                         let q25 := q14 - q22
                                                         let q26 : (Tropic.Basis q12) := { base := 11, env := Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q15) (Tropic.fork q12 1 (fun h => q14) fun h => q22)) (Tropic.fork q12 3 (fun h =>
                                                           q23) (Tropic.fork q12 4 (fun h => q24) fun h => q25)) }
                                                         have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q26 3 q23 11 rfl rfl) _ _ (Tropic.spot_intro q12 q26 2 q22 11 rfl rfl) _ _ (Tropic.spot_intro q12 q26 4 q24 11 rfl rfl)
                                                           (Tropic.Op.subRow q12 q24 q22)
                                                         have q28 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q24)
                                                         have q29 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q12 q26 4 q24 11 rfl rfl) q28
                                                         have q34 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzPlus q12 q26 _ (@Tropic.Lin.radd q12 q26 q25 _ (@Tropic.spot_intro q12 q26 5 q25 11 rfl rfl) q22 _
                                                           (Tropic.spot_intro q12 q26 2 q22 11 rfl rfl) q14 _ (Tropic.spot_intro q12 q26 1 q14 11 rfl rfl) (@Tropic.Op.subRow q12 q14 q22)) _ (@Tropic.Lin.rzNeg q12 q26 _ q27))
                                                         have q35 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q24)
                                                         have q36 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q12 q26 4 q24 11 rfl rfl) q35
                                                         have q37 := Tropic.Lin.plus _ _ _ _ _ q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q36
                                                         have q41 := fun (q39 : Tropic.Cmp q12 (Scale.R.val (Scale.res G (Q 509300000))) q15 q25) => Iff.mp (@Iff.refl _) (@cast_energy _ qi1 _ _ _ _ qi2 qi3 qi4 pos z a) (@Iff.mpr _ _
                                                           (@RTrop.grow G _ _ _) q39)
                                                         have q51 := @Ray.energy_nonneg G κ C (Tray.lab (tray z)) (cast z a)
                                                         have q52 := @Iff.mp _ (Tropic.Good q12 true false q14) (@RTrop.le G 0 (Ray.energy (cast z a))) q51
                                                         have q63 := @Iff.mp _ (Tropic.Cmp q12 q13 q22 q15) (@RTrop.grow G (nGoal G) (Ray.energy (X z a)) 1) (@mild _ _ _ _ _ qi2 qi3 qi4 pos z qi1 a)
                                                         have q67 := fun (q1 : ¬Ray.Mild (nGoal G) (cast z a)) => have q16 := (fun (q10 : Tropic.Cmp q12 q13 q14 q15) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q10) :); have q46 := (fun
                                                           (q38 : Tropic.Promo q12 true q14 q25) => have q42 := (Tropic.Step.cmp_link _ q21 _ _ (Tropic.Step.promo_cmp _ _ _ _ q38) (Tropic.Step.cmp_z _ _ _ _ q16) :);
                                                           have q43 := (Tropic.Mag.strong _ _ q13 _ _ _ (Tropic.spot_intro q12 q26 5 q25 11 rfl rfl) _ _ (Tropic.spot_intro q12 q26 0 q15 11 rfl rfl) q41 q42 :);
                                                           have q44 := (Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q12 q26 1 q14 11 rfl rfl) _ _ (Tropic.spot_intro q12 q26 5 q25 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q38)
                                                           (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Mag.twoMark q12 q13) :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q26 0 q15 11 rfl rfl) _ _
                                                           (Tropic.spot_intro q12 q26 1 q14 11 rfl rfl) q16 q19 _ (Tropic.Mag.plus _ _ _ _ q43 _ q44) (@Tropic.checked q12 q26 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q45 :) :);
                                                           have q47 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q26 5 q25 11 rfl rfl) q46 :); have q54 := (fun (q50 : Tropic.Good q12 true true q14) =>
                                                           Tropic.Step.cmp_z _ _ _ _ q16 (Tropic.Step.sign_zero _ _ q52 q50) :); have q56 := (fun (q33 : ¬Tropic.Promo q12 false q14 q23) => have q48 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                           (Tropic.spot_intro q12 q26 3 q23 11 rfl rfl) q33 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q47 (Tropic.Pack.spot
                                                           (Nat.pow 11 3)) q48 :); (Tropic.Lin.finish q12 q26 true q14 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q12 q26 1 q14 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))
                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))))
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.spot (Nat.pow 11 3))))
                                                           (Tropic.Lin.plus _ _ _ _ _ q37 _ q49) 0 (@Tropic.checked q12 q26 _ 11 rfl rfl) q54 :) :); have q57 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q56) :);
                                                           have q59 := (fun (q20 : ¬Tropic.Cmp q12 q21 q23 q22) => have q30 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q26 2 q22 11 rfl rfl) q20 :);
                                                           have q31 := (Tropic.Lin.plus q12 q26 true q23 (Tropic.Pack.spot (Nat.pow 11 4)) q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q30 :);
                                                           have q32 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q27) _ q31 :); (Tropic.Lin.finish q12 q26 true q23 false (Tropic.Pack.spot (Nat.pow 11 3))
                                                           (@Tropic.spot_intro q12 _ 3 q23 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2)))
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) q32 0
                                                           (@Tropic.checked q12 q26 _ 11 rfl rfl) q57 :) :); have q60 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56) :); have q61 := (Tropic.Step.cmp_link _ q21 _ _ q60
                                                           (Tropic.Step.cmp_z _ _ _ _ q16) :); have q62 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q59) q61 :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _
                                                           (Tropic.spot_intro q12 q26 2 q22 11 rfl rfl) _ _ (Tropic.spot_intro q12 q26 0 q15 11 rfl rfl) q63 q62 (Tropic.Mag.rootMark q12 q13) :); have q65 := (Tropic.Mag.plus _ _ _ _ q64 _
                                                           (@Tropic.Mag.plus q12 q26 q13 _ (@Tropic.Mag.weak q12 q26 q13 q21 q14 _ (Tropic.spot_intro q12 q26 1 q14 11 rfl rfl) q23 _ (Tropic.spot_intro q12 q26 3 q23 11 rfl rfl) q60
                                                           (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Mag.twoMark q12 q13)) _ (@Tropic.Mag.weak q12 q26 q13 q21 q23 _ (Tropic.spot_intro q12 q26 3 q23 11 rfl rfl) q22 _
                                                           (Tropic.spot_intro q12 q26 2 q22 11 rfl rfl) (Classical.byContradiction q59) q61 (Tropic.Mag.twoMark q12 q13))) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                           (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q16 q19 _ q65 (@Tropic.checked q12 q26 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :)
                                                         exact Classical.byContradiction q67)

/-- Trim raw total. -/
def trim : (room T pos).Ray :=
  ⟨fun t => (bins G).trim (z.X full t), by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Bins.legal_trim (bins G) J) (Plot.app ((room T pos).legal_V J) a)) (Plot.app (Plot.app (Ray.legal_val J) (legal_auto (X z full) J)) a)⟩
theorem trim_val (t) : z.trim t = (bins G).trim (z.X full t) := rfl

set_option maxHeartbeats 4000000 in
theorem trim_near : z.X full ≈ᵣ[ruby G] z.trim := by
  have h : (z.X full).d2 z.trim ≤ smoke (z.X full) spark := by
    unfold smoke; (suffices q0 : ∀ (w : NSA.Obj.El T), Flag.d ((X z full).val w) (Bins.trim (bins G) ((X z full).val w)) ^ 2 ≤ Flag.excess ((X z full).val w) 0 (Scale.res G spark) from (by
                      set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1 qi2 qi3 qi4
                      have q1 := @Ray.stat_d2 G κ C (room T pos) (X z full) (trim z)
                      have q2 := @smoke._proof_1 G κ C (room T pos) (X z full) spark
                      have q3 := @id (∀ (w : NSA.Obj.El (room T pos).Ω), Flag.d ((X z full).val w) ((trim z).val w) ^ 2 ≤ Flag.excess ((X z full).val w) 0 (Scale.res G spark)) q0
                      exact Stat.le q1 (eval_stat q2) q3)); intro t
    unfold Bins.trim Flag.excess
    rw [show G.res spark = G.res' spark (by (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1 _ _ _
                                             have q2 := @Nat.le_of_ble_eq_true (Nat.succ 509300002) 510000000 rfl
                                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                             let q5 := Q 509300002
                                             have q6 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 510000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q2)
                                             have q7 := Tropic.Step.cmp_link q4 (Scale.v G) (Q 510000000) (Tropic.Step.one q4) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q6)
                                             have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                               Tropic.Step.cost q4 q5) }) 0 (Tropic.Step.one q4) 7 rfl rfl
                                             have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                               Tropic.Step.cost q4 q5) }) 1 (Q 510000000) 7 rfl rfl
                                             have q10 := Tropic.Mag.weak _ _ _ _ _ _ q9 _ _ q8 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q6) (@Tropic.Mag.rightMark q4 _ q5 _ (@Tropic.Mag.rootMark q4 _))
                                             have q11 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                               Tropic.Step.cost q4 q5) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                             have q12 := Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q9 q6 q7 _ q10 q11
                                             have q15 := fun (q13 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _))
                                               (Tropic.Step.of_zero q4 q5 true q13)
                                             have q16 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                               Tropic.Step.cost q4 q5) }) 2 q5 7 rfl rfl
                                             have q17 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                               Tropic.Step.cost q4 q5) }) 3 (Tropic.Step.cost q4 q5) 7 rfl rfl
                                             have q18 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 q5 (Scale.v G))
                                             have q19 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q16 _ _ q17 (Tropic.Step.cost_lb q4 q5) q15 q18
                                             have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ q5 _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) (@Tropic.Mag.leftMark q4 _ q5 _ (@Tropic.Mag.rootMark q4 _))) _ q19
                                             have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q8)) _ q20
                                             have q24 := fun (q1 : ¬Scale.Mod G spark) => have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ (@Tropic.spot_intro q4 _ 2 q5 7 rfl rfl) q1 q7 _ q21 (@Tropic.checked q4 _ _ 7 rfl rfl) :);
                                               (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q12 q22) :)
                                             exact Classical.byContradiction q24)) from rfl]
    (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → (x - min (max x (-depth)) (Bins.b (bins G))) ^ 2 ≤ max (x + -spark - 0) 0 ^ 2 + max (0 + -spark - x) 0 ^ 2 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3 qi4
        have q2 := @Nat.le_of_ble_eq_true (Nat.succ 509300002) 510000000 rfl
        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
        let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
        let q5 := Q 509300002
        have q6 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 510000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q2)
        have q7 := Tropic.Step.cmp_link q4 (Scale.v G) (Q 510000000) (Tropic.Step.one q4) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q6)
        have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q5) fun h => Tropic.Step.cost q4 q5) }) 0
          (Tropic.Step.one q4) 7 rfl rfl
        have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q5) fun h => Tropic.Step.cost q4 q5) }) 1
          (Q 510000000) 7 rfl rfl
        have q10 := Tropic.Mag.weak _ _ _ _ _ _ q9 _ _ q8 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q6) (@Tropic.Mag.rightMark q4 _ q5 _ (@Tropic.Mag.rootMark q4 _))
        have q11 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q5) fun h => Tropic.Step.cost q4 q5) }) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
        have q12 := Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q9 q6 q7 _ q10 q11
        have q15 := fun (q13 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q5 true q13)
        have q16 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q5) fun h => Tropic.Step.cost q4 q5) }) 2 q5 7 rfl rfl
        have q17 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q5) fun h => Tropic.Step.cost q4 q5) }) 3
          (Tropic.Step.cost q4 q5) 7 rfl rfl
        have q18 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 q5 (Scale.v G))
        have q19 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q16 _ _ q17 (Tropic.Step.cost_lb q4 q5) q15 q18
        have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ q5 _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) (@Tropic.Mag.leftMark q4 _ q5 _ (@Tropic.Mag.rootMark q4 _))) _ q19
        have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q8)) _ q20
        have q24 := fun (q1 : ¬Scale.Mod G spark) => have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ (@Tropic.spot_intro q4 _ 2 q5 7 rfl rfl) q1 q7 _ q21 (@Tropic.checked q4 _ _ 7 rfl rfl) :);
          (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q12 q22) :)
        have q25 := Stage.scalar_rep _ (Classical.byContradiction q24)
        have q26 := @Stage.Eval.x G κ C ((room T pos).V t) ((X z full).val t) ((X z full).val t) (stageOf ((X z full).val t) ((X z full).val t))
        have q27 := @Stage.Eval.zero G κ C ((room T pos).V t) ((X z full).val t) ((X z full).val t) (stageOf ((X z full).val t) ((X z full).val t))
        have q28 := Stage.Val.add (Stage.Eval.tail q26 q27 (Stage.Scalar.neg q25)) (@Stage.Eval.tail G κ C _ _ _ _ _ _ _ _ q27 q26 _ _ (Stage.Scalar.neg q25))
        have q29 := Stage.Eval.clamp q26 _ _ (@Bins.ma G (bins G)) (@Bins.mb G (bins G))
        exact Stage.finish _ (Stage.le (Stage.Eval.d q26 q29) q28) (id q0))); intro x; intros
    rw [right_edge]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _ _ _ _ _
     let q2 := fixed ℝ
     let q3 := -depth
     let q4 := max x q3
     let q5 := min q4 depth
     let q6 := x - q5
     let q7 := q6 ^ 2
     let q8 := x + -spark
     let q9 := q8 - 0
     let q10 := max q9 0
     let q11 := q10 ^ 2
     let q12 := 0 + -spark
     let q13 := q12 - x
     let q14 := max q13 0
     let q15 := q14 ^ 2
     let q16 := q11 + q15
     have q18 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q19 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q18 }
     let q20 := Tropic.Step.two q19
     let q21 := Tropic.Op.sub q19 q7 q16
     have q22 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q19))
     have q23 := @Cash.Proof.preB _ (Tropic.X.NF.setup q19) q5 _ _ _ 1 1 q22
     have q24 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q23 rfl
     let q25 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q5 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q19))
     have q26 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q25
     have q27 := @Cash.Proof.preR _ (Tropic.X.NF.setup q19) x _ _ _ 1 q26
     have q28 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q27 (@Eq.refl Bool true)
     let q29 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q5 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q19))
     let q30 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q29
     let q31 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q19) x (nat_lit 1) q25
     let q32 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q31
     have q33 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q30 q32
     have q34 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q24 q28 q33
     have q35 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q25
     have q36 := @Cash.Proof.preL _ (Tropic.X.NF.setup q19) x _ _ _ 1 q35
     have q37 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q36 rfl
     have q38 := @Cash.Proof.preB _ (Tropic.X.NF.setup q19) x _ _ _ 1 1 q22
     have q39 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
     let q40 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q19) x (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q19))
     let q41 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q40
     have q42 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q32 q41
     let q43 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q25
     let q44 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q19) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q19))
     let q45 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q44
     have q46 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q43 q45 q45 q32 q41 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q41 q32) q37 q39 q42
     have q47 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q30 q41
     have q48 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q31 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     let q49 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q30 q41
     let q50 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 2, 0⟩) q31
     have q51 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q49 q50
     have q52 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q47 q48 q51
     have q53 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q34 q46 q52
     have q54 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q55 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q45
     have q56 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q54 q55
     have q57 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q19 x q5) (Tropic.X.NF.atom q19 x) (Tropic.X.NF.atom q19 q5) q56
     have q58 := Tropic.X.NF.mul _ q6 q6 q7 _ _ _ (Tropic.Op.powTwo q19 q6) q57 q57 q53
     let q59 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q49 q50
     have q61 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q31 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q62 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19))
     have q63 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q64 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q65 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q63 q64 q62
     have q66 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q65 q61 q62
     have q67 := Tropic.Step.square q19 q10 q11 (Tropic.Op.powTwo q19 q10)
     have q68 := @Cash.Proof.preB _ (Tropic.X.NF.setup q19) q10 _ _ _ 1 1 q22
     have q69 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 rfl
     let q70 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q10 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q19))
     let q71 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q70
     let q72 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q10 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q19))
     let q73 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q72
     have q74 := Tropic.X.NF.mul q19 q10 q10 q11 q71 q71 q73 (Tropic.Op.powTwo q19 q10) (Tropic.X.NF.atom q19 q10) (Tropic.X.NF.atom q19 q10) q69
     have q75 := Tropic.X.D.good q19 true q21 false q11 q73 q74 q67
     have q76 := Tropic.Step.square q19 q14 q15 (Tropic.Op.powTwo q19 q14)
     have q77 := @Cash.Proof.preB _ (Tropic.X.NF.setup q19) q14 _ _ _ 1 1 q22
     have q78 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 rfl
     let q79 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q14 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q19))
     let q80 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q79
     let q81 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q14 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q19))
     let q82 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q81
     have q83 := Tropic.X.NF.mul q19 q14 q14 q15 q80 q80 q82 (Tropic.Op.powTwo q19 q14) (Tropic.X.NF.atom q19 q14) (Tropic.X.NF.atom q19 q14) q78
     have q84 := Tropic.X.D.good q19 true q21 false q15 q82 q83 q76
     have q85 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q73 q82
     let q86 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q40
     let q87 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q73 q82
     have q88 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q86 q87
     let q89 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q29
     let q90 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q87 q86
     have q91 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q89 q90
     have q92 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q88 q91
     let q93 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨2, 0, 0⟩) q31
     have q94 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q89 q90) q93
     have q95 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q92 q94
     have q97 := Tropic.X.NF.add q19 q11 q15 q16 q73 q82 q87 rfl q74 q83 q85
     have q98 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q41
     have q99 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q100 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q101 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q72
     let q102 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q81
     have q103 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q101 q102 q73 q82 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (NSA.Obj.El q2)
       (Tropic.X.NF.setup q19)) q99 q100 q62
     have q104 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q103 q98
     have q105 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q104 q47
     have q106 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q105 q51
     have q107 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q19 q7 q16) q58 q97 q106
     have q108 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q109 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q110 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q81 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q111 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q73 q82 q101 q102 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (NSA.Obj.El q2)
       (Tropic.X.NF.setup q19)) q109 q110 q62
     have q112 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q113 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q101 q102
     have q114 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q87 q86 q113 q41 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (NSA.Obj.El q2)
       (Tropic.X.NF.setup q19)) q111 q112 q62
     have q115 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q108 q114 q62
     have q116 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q31 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q117 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q115 q116 q62
     have q123 := Tropic.Step.square q19 q6 q7 (Tropic.Op.powTwo q19 q6)
     have q124 := @Cash.Proof.preR _ (Tropic.X.NF.setup q19) q4 _ _ _ 1 q26
     have q125 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q124 rfl
     let q126 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q4 (nat_lit 1) q25
     let q127 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q126
     have q128 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q30 q127
     have q129 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q24 q125 q128
     have q130 := @Cash.Proof.preL _ (Tropic.X.NF.setup q19) q4 _ _ _ 1 q35
     have q131 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q130 rfl
     have q132 := @Cash.Proof.preB _ (Tropic.X.NF.setup q19) q4 _ _ _ 1 1 q22
     have q133 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q132 rfl
     let q134 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q4 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q19))
     let q135 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q134
     have q136 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q127 q135
     have q137 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q131 q133 q136
     have q138 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q30 q135
     have q139 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q126 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     let q140 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 2, 0⟩) q126
     have q141 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q30 q135) q140
     have q142 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q138 q139 q141
     have q143 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q129 q137 q142
     let q144 := Tropic.Op.sub q19 q4 q5
     let q145 := Tropic.Op.mul q19 q144 q144
     let q146 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q19))
     let q147 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q146
     have q148 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q147
     have q149 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q54 q148
     have q150 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q19 q4 q5) (Tropic.X.NF.atom q19 q4) (Tropic.X.NF.atom q19 q5) q149
     have q151 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q145) q150 q150 q143
     let q154 := Tropic.Op.sub q19 q4 q3
     let q155 : (Hy ℝ) := hnatCast courses
     let q156 := q155 * tread
     let q157 := q156 / 2
     let q158 := Tropic.Op.sub q19 q157 q5
     let q160 := Q 509200000
     let q161 := Tropic.Step.zero q19
     let q162 := q160⁻¹
     have q163 := Tropic.Step.inv_good q19 q160 q162 rfl false false
     have q167 := fun (q159 : Tropic.Good q19 false false q160) => have q164 := (Tropic.Step.of_zero q19 q162 true (Iff.mpr q163 q159) :); have q165 := (Iff.mp (Tropic.Step.inv_good q19 q160 q162 rfl true true) q164 :);
       (@Iff.mp (0 < q160) (¬Tropic.Good q19 true true q160) (Tropic.Op.ltNot q19 q161 q160) (@And.left _ _ (@Q_large _)) q165 :)
     let q169 := Q 509400000
     let q170 := Tropic.Op.mul q19 q162 q169
     have q173 := fun (q171 : Tropic.Good q19 false false q162) => @Iff.mp (0 < q160) (¬Tropic.Good q19 true true q160) (Tropic.Op.ltNot q19 q161 q160) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
       (Tropic.Step.inv_good q19 q160 q162 rfl true true) (@Tropic.Step.of_zero q19 q162 _ q171))
     have q174 := @Nat.le_of_ble_eq_true (Nat.succ 509300002) 509400000 rfl
     let q175 := Q 509300002
     let q176 := Tropic.Step.one q19
     have q177 := @Iff.mp _ (¬Tropic.Cmp q19 q175 q169 q176) (@Iff.refl _) (Q_gap q174)
     have q180 := fun (q178 : ¬Tropic.Good q19 true false q162) => @Iff.mp (0 < q160) (¬Tropic.Good q19 true true q160) (Tropic.Op.ltNot q19 q161 q160) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
       (Tropic.Step.inv_good q19 q160 q162 rfl true true) (@Tropic.Step.sign_cover q19 q162 q178))
     have q183 := fun (q181 : ¬Tropic.Good q19 true false q169) => @Iff.mp (0 < q169) (¬Tropic.Good q19 true true q169) (Tropic.Op.ltNot q19 q161 q169) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q181)
     have q184 := Tropic.Step.prod_sign _ _ _ q170 rfl _ _ (Classical.byContradiction q180) (Classical.byContradiction q183)
     have q186 := @Nat.le_of_ble_eq_true (Nat.succ 509400000) 510000000 rfl
     have q187 := @Iff.mp _ (¬Tropic.Cmp q19 q169 (Q 510000000) q176) (@Iff.refl _) (Q_gap q186)
     have q188 := Tropic.Step.cmp_link q19 (Scale.v G) (Q 510000000) q176 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q187)
     have q189 := @Nat.le_of_ble_eq_true (Nat.succ 509200000) 509300002 rfl
     have q190 := @Iff.mp _ (¬Tropic.Cmp q19 q160 q175 q176) (@Iff.refl _) (Q_gap q189)
     let q191 := Tropic.Op.mul q19 q5 q5
     let q192 := Tropic.Op.mul q19 x q175
     let q193 := Tropic.Op.mul q19 q175 q13
     let q194 := Tropic.Op.mul q19 q5 q6
     let q195 := Tropic.Op.mul q19 q5 q144
     let q196 : (Tropic.Basis q19) := { base := 65, env := Tropic.fork q19 11 (Tropic.fork q19 5 (Tropic.fork q19 2 (Tropic.fork q19 0 (fun h => q176) (Tropic.fork q19 1 (fun h => q175) fun h => Tropic.Step.cost q19 q175))
                                          (Tropic.fork q19 3 (fun h => q169) (Tropic.fork q19 4 (fun h => q162) fun h => q170))) (Tropic.fork q19 8 (Tropic.fork q19 6 (fun h => q160) (Tropic.fork q19 7 (fun h => Tropic.Step.cost q19 q160)
                                          fun h => q4)) (Tropic.fork q19 9 (fun h => x) (Tropic.fork q19 10 (fun h => q5) fun h => q191)))) (Tropic.fork q19 17 (Tropic.fork q19 14 (Tropic.fork q19 12 (fun h => q192) (Tropic.fork q19 13
       (fun h => q13) fun h => q193)) (Tropic.fork q19 15 (fun h => q6) (Tropic.fork q19 16 (fun h => q194) fun h => q154))) (Tropic.fork q19 20 (Tropic.fork q19 18 (fun h => q155) (Tropic.fork q19 19 (fun h => q156) fun h => q10))
       (Tropic.fork q19 22 (Tropic.fork q19 21 (fun h => q11) fun h => q144) (Tropic.fork q19 23 (fun h => q195) fun h => q145)))) }
     have q197 := Tropic.spot_intro q19 q196 2 (Tropic.Step.cost q19 q175) 65 rfl rfl
     let q198 := Tropic.Mag.join q19 q160 q175
     have q199 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q19 q196 1 q175 65 rfl rfl) _ _ q197 (Tropic.Step.cost_lb q19 q175) (Tropic.Step.cmp_z _ _ _ _ q190) (Tropic.Mag.twoMark q19 q198)
     have q200 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q19 _ _ q175 _ (@Tropic.spot_intro q19 _ 2 _ 65 rfl rfl) (@Tropic.Mag.rightMark q19 _ q160 q175 (@Tropic.Mag.rootMark q19 _))) _ q199
     have q201 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q19 _ _ _ (@Tropic.Mag.ofOne q19 _ _ (@Tropic.spot_intro q19 _ 0 q176 65 rfl rfl))) _ q200
     have q202 := Tropic.checked q19 q196 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 0)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 1))))))) 65 rfl rfl
     have q203 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q19 q196 0 q176 65 rfl rfl) _ _ (Tropic.spot_intro q19 q196 1 q175 65 rfl rfl) q190 q188 _ q201 q202
     have q204 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q19 q196 0 q176 65 rfl rfl)
     have q205 := Tropic.Step.prod_nz q19 q162 q169 q170 rfl q173 (Tropic.Step.cmp_z _ _ _ _ q177)
     have q206 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q19 q196 4 q162 65 rfl rfl) _ _ (Tropic.spot_intro q19 q196 3 q169 65 rfl rfl) _ _ (Tropic.spot_intro q19 q196 5 q170 65 rfl rfl) (@Eq.refl (NSA.Obj.El q2) q170) q205
     have q207 := Tropic.Mag.negUnit q19 q196 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 4)) (Tropic.Pack.spot (Nat.pow 65 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 5)))) q206
     have q213 := fun (q185 : Tropic.Cmp q19 q20 q170 q162) => have q208 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q19 q196 5 q170 65 rfl rfl) _ _ (Tropic.spot_intro q19 q196 4 q162 65 rfl rfl) q185 q205
       (Tropic.Mag.twoMark q19 q198) :); have q209 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q198 _ q207) _ q208 :); have q210 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q198 _ q204) _ q209 :);
       have q211 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q19 q196 0 q176 65 rfl rfl) _ _ (Tropic.spot_intro q19 q196 3 q169 65 rfl rfl) q177 q188 _ q210 (@Tropic.checked q19 q196 _ 65 rfl (@Eq.refl Bool true)) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q203 q211) :)
     let q214 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q162 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q19))
     let q215 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q214
     have q216 := Tropic.X.D.small q19 true q170 true q162 q215 (Tropic.X.NF.atom q19 q162) q213
     have q217 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q214 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q218 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q214
     have q219 := Tropic.X.D.negate q19 true q170 q215 q218 q216 q217
     have q221 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q19 q196 6 q160 65 rfl rfl) _ _ (Tropic.spot_intro q19 q196 4 q162 65 rfl rfl) rfl q167
     have q222 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q19 q198)
     have q223 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q19 q196 7 _ 65 rfl rfl) q222
     have q224 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q198 _ q221) _ q223
     have q225 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q198 _ q204) _ q224
     let q227 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q25
     have q229 := Tropic.X.D.good _ true q4 false _ _ q150 (Tropic.Op.minX q19 q4 q157)
     have q230 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q231 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q230 q148
     have q247 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q248 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q247 q148
     have q249 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q19 q4 x) (Tropic.X.NF.atom q19 q4) (Tropic.X.NF.atom q19 x) q248
     have q250 := Tropic.X.D.good _ true q4 false _ _ q249 (Tropic.Op.maxX q19 x q3)
     have q251 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q252 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q251 q148
     have q256 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q198 _ q204) _ (Tropic.Mag.ofUnit _ _ q198 _ q221)
     have q257 := Tropic.Mag.plus _ _ _ _ q223 _ (@Tropic.Mag.plus q19 q196 q198 _ (@Tropic.Mag.weak q19 q196 q198 q20 q160 _ (Tropic.spot_intro q19 q196 6 q160 65 rfl rfl) _ _ (@Tropic.spot_intro q19 q196 7 _ 65 rfl rfl)
       (@Tropic.Step.cost_lb q19 q160) q167 (Tropic.Mag.twoMark q19 q198)) _ (@Tropic.Mag.marked q19 q196 q198 q175 _ q197 (@Tropic.Mag.rightMark q19 q198 q160 q175 (Tropic.Mag.rootMark q19 q198))))
     let q268 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q175 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q19))
     let q269 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q268
     have q271 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q268 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q272 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q268 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q273 := Tropic.X.NF.sub _ q161 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) _ _ (Tropic.Op.negRow q19 q175) rfl (Tropic.X.NF.atom q19 q175) q272
     let q274 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q268
     have q275 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q274
     have q276 := Tropic.X.NF.add q19 q161 (-spark) q12 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q274 q274 (@Eq.refl (NSA.Obj.El q2) q12) (@Eq.refl (NSA.Obj.El q2) q161) q273 q275
     have q277 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q274
     let q278 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q44
     have q279 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q274 q278 q45 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q274 q247 q277
     have q280 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q19 q12 x) q276 (Tropic.X.NF.atom q19 x) q279
     have q281 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q272 q247 q62
     let q282 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q274 q278
     let q283 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q269 q45
     have q285 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q272 q55
     have q301 := Tropic.X.D.good q19 true q191 false q11 q73 q74 q67
     have q306 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q102
     have q307 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q101 q102 q73 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q102 q109 q306
     have q308 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q102 q41
     let q309 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q102 q41
     have q310 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q113 q41 q73 q102 q309 q307 q308
     have q311 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q30 q309
     have q312 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q310 q311
     have q313 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q30 q309) q50
     have q314 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q312 q313
     have q317 := Tropic.Op.flipMul q19 q156 (Tropic.Op.inv q19 2) q157 (Tropic.Op.divRow q19 q156 2)
     have q318 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q19 2)
     have q319 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q214
     have q320 := @Cash.Proof.preL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q155 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q214 q214 1 q319
     have q321 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q320 (@Eq.refl Bool true)
     let q322 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q155 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q19))
     let q323 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q322
     let q324 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q155 (nat_lit 1) q214
     let q325 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q324
     have q326 := Tropic.X.NF.mul q19 q155 q162 q156 q323 q215 q325 (@Eq.refl (NSA.Obj.El q2) q156) (Tropic.X.NF.atom q19 q155) (Tropic.X.NF.atom q19 q162) q321
     have q327 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q324
     have q328 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q327 rfl
     let q329 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 1⟩) q324
     have q330 := Tropic.X.NF.scale q19 q156 q157 q325 q329 1 1 0 1 rfl (Tropic.Op.scaleMul _ _ _ _ _ _ q317 q318) q326 q328
     have q331 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q324 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q332 := Tropic.X.NF.sub _ q161 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) _ _ (Tropic.Op.negRow q19 q157) rfl q330 q331
     have q333 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q324 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q334 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q333 q148
     have q335 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q19 q4 q3) (Tropic.X.NF.atom q19 q4) q332 q334
     have q336 := Tropic.X.D.good _ true q4 false _ _ q335 (Tropic.Op.maxY q19 x q3)
     have q337 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 3⟩) q327 rfl
     have q338 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q146
     have q339 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q338 rfl
     let q340 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 1⟩) q146
     have q341 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 3⟩) q324) q340
     have q342 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q337 q339 q341
     have q343 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q329
     have q344 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q43 q329 q227 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q329 q54 q343
     have q345 := Tropic.X.NF.sub q19 q157 q5 q158 q329 q227 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q43 q329) (Tropic.Op.subRow q19 q157 q5) q330 (Tropic.X.NF.atom q19 q5) q344
     have q346 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q35 rfl
     have q347 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (⟨0, 1, 3⟩) q327 rfl
     let q348 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 3⟩) q324
     have q349 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 1⟩) q25) q348
     have q350 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q346 q347 q349
     have q352 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q35 rfl
     have q353 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 1⟩) q25) q340
     have q354 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q352 q339 q353
     have q355 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q25 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q356 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q340 q348
     have q357 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q348 q340)
     have q358 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q355 q356 q357
     have q360 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q324 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
     have q361 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q146 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
     have q362 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q360 q361 q148
     have q369 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q23 rfl
     have q370 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q124 rfl
     let q371 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q126
     have q372 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q89 q371
     have q373 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q369 q370 q372
     have q374 := Tropic.X.NF.mul _ q5 _ q195 _ _ _ (@Eq.refl (NSA.Obj.El q2) q195) (Tropic.X.NF.atom q19 q5) q150 q373
     have q376 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q29
     have q377 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q376 rfl
     have q378 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q126
     have q379 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q378 (@Eq.refl Bool true)
     let q380 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 2, 0⟩) q29
     let q381 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨2, 0, 0⟩) q126
     have q382 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q380 q381
     have q383 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q377 q379 q382
     have q384 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q79
     have q385 := @Cash.Proof.preL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q175 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q79 q79 1 q384
     have q386 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q385 (@Eq.refl Bool true)
     have q387 := @Cash.Proof.preL _ (Tropic.X.NF.setup q19) x _ _ _ 1 q384
     have q388 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q387 (@Eq.refl Bool true)
     let q389 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q175 (nat_lit 1) q79
     let q390 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q389
     let q391 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q19) x (nat_lit 1) q79
     let q392 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q391
     have q393 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q390 q392
     have q394 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q386 q388 q393
     have q395 := @Cash.Proof.preB _ (Tropic.X.NF.setup q19) q175 _ _ _ 1 1 q22
     have q396 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q395 rfl
     have q397 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q268
     have q398 := @Cash.Proof.preR _ (Tropic.X.NF.setup q19) x _ _ _ 1 q397
     have q399 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q398 rfl
     let q400 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q175 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q19))
     let q401 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q400
     let q402 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q19) x (nat_lit 1) q268
     let q403 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q402
     have q404 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q401 q403
     have q405 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q396 q399 q404
     have q406 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q268
     have q407 := @Cash.Proof.preL _ (Tropic.X.NF.setup q19) x _ _ _ 1 q406
     have q408 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q407 rfl
     have q409 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q38 rfl
     have q410 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q403 q86
     have q411 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q269 q45 q278 q403 q86 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q403 q86) q408 q409 q410
     have q412 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q402 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     have q413 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q401 q86
     let q414 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 2, 0⟩) q402
     let q415 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q401 q86
     have q416 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q414 q415
     have q417 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q412 q413 q416
     have q418 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q405 q411 q417
     let q419 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q414 q415
     have q420 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q390 q392) q419
     have q421 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q394 q418 q420
     let q422 := Tropic.Op.sub q19 q14 q13
     let q423 := Tropic.Op.mul q19 q13 q422
     have q424 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q271 q251 q62
     have q425 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q80
     have q426 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q80 q283 q282 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q80 q424 q425
     have q427 := Tropic.X.NF.sub q19 q14 q13 q422 q80 q282 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q80 q283) (Tropic.Op.subRow q19 q14 q13) (Tropic.X.NF.atom q19 q14) q280 q426
     have q428 := Tropic.X.NF.mul _ _ _ q423 _ _ _ (@Eq.refl (NSA.Obj.El q2) q423) q280 q427 q421
     have q433 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q380 q392
     let q434 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q392 q380
     have q435 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q390 q434
     have q436 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q433 q435
     let q437 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q390 q434
     have q438 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q437 q419
     have q439 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q436 q438
     have q440 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q437 q419) q381
     have q441 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q439 q440
     have q443 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q29 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
     have q444 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q392 q89
     let q445 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q392 q89
     have q446 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q392 q380 q30 q89 q445 q443 q444
     have q447 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q390 q445
     have q448 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q446 q447
     have q449 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q102 q414
     have q450 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q401
     have q451 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q401 q86 q41 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q401 q64 q450
     let q452 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q102 q414
     have q453 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q452 q401
     have q454 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q449 q451 q453
     let q455 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q390 q445
     let q456 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q452 q401
     have q457 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q455 q456
     have q458 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q448 q454 q457
     have q459 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q50 q381
     let q460 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q455 q456
     let q461 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q381 q50
     have q462 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q460 q461
     have q463 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q458 q459 q462
     let q465 := Tropic.Op.sub q19 q4 x
     have q466 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q19 q465 q5)
     have q467 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q36 rfl
     have q468 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q130 rfl
     have q469 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q32 q371
     have q470 := @Cash.Proof.mulL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q278 q147 q227 q32 q371 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q371 q32) q467 q468 q469
     have q471 := Tropic.X.NF.mul _ _ _ _ _ _ _ q466 q249 (Tropic.X.NF.atom q19 q5) q470
     have q474 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q378 rfl
     have q475 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q31
     have q476 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q475 rfl
     have q477 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q140 q93
     let q478 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q140 q93
     have q479 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q371 q32 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 2, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2)
       (Tropic.X.NF.setup q19))) q140 q93 q478 q474 q476 q477
     have q481 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q79
     have q482 := @Cash.Proof.preR (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q175 q79 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q79 1 q481
     have q483 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q482 (@Eq.refl Bool true)
     have q484 := @Cash.Proof.preR _ (Tropic.X.NF.setup q19) x _ _ _ 1 q481
     have q485 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q484 (@Eq.refl Bool true)
     let q486 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q389
     let q487 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q391
     have q488 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q486 q487
     have q489 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q483 q485 q488
     let q490 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q486 q487
     have q491 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q82 q490
     have q492 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q78 q489 q491
     let q493 := Tropic.Op.mul q19 q14 q422
     have q494 := Tropic.X.NF.mul _ q14 _ q493 _ _ _ rfl (Tropic.X.NF.atom q19 q14) q427 q492
     have q495 := Tropic.X.D.good _ true q14 false _ _ (@Tropic.X.NF.sub q19 q14 q161 _ q80 _ q80 (@Tropic.Op.subRow q19 q14 q161) (Tropic.X.NF.atom q19 q14) (@Eq.refl (NSA.Obj.El q2) q161) q425) (Tropic.Op.maxY q19 q13 q161)
     have q496 := Tropic.X.D.donePos _ _ _ _ q495 (Tropic.X.NF.atom q19 q14)
     have q497 := Tropic.Step.prod_sign _ _ q422 q493 rfl _ false q496 (Tropic.Op.maxX q19 q13 q161)
     have q498 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q478 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q490 q82)
     have q501 := Tropic.Mag.plus _ _ _ _ q225 _ (@Tropic.Mag.plus q19 q196 q198 _ (@Tropic.Mag.weak q19 q196 q198 q20 q160 _ (Tropic.spot_intro q19 q196 6 q160 65 rfl rfl) _ _ (@Tropic.spot_intro q19 q196 7 _ 65 rfl rfl)
       (@Tropic.Step.cost_lb q19 q160) q167 (Tropic.Mag.twoMark q19 q198)) _ q200)
     have q508 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q407 rfl
     have q509 := Tropic.X.NF.mul _ x q175 q192 _ _ _ rfl (Tropic.X.NF.atom q19 x) (Tropic.X.NF.atom q19 q175) q508
     have q510 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q395 rfl
     have q511 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q398 rfl
     have q512 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q510 q511 q404
     have q513 := Tropic.X.NF.mul _ q175 _ q193 _ _ _ (@Eq.refl (NSA.Obj.El q2) q193) (Tropic.X.NF.atom q19 q175) q280 q512
     have q514 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q402 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q515 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q400 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q516 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q514 q515 q62
     have q518 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q402 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     let q519 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨2, 0, 0⟩) q402
     let q520 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q400
     have q521 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q519 q520
     have q522 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q518 q521
     have q524 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q82 q519
     let q525 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q82 q519
     have q526 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q525 q520
     have q527 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q524 q526
     let q528 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q525 q520
     have q529 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q490 q528
     have q530 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q527 q529
     let q531 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q490 q528
     have q532 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q531 q478
     have q533 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q530 q532
     have q534 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q389 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q535 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q391 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q536 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q89
     have q537 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q392 q89 q487 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q89 q535 q536
     have q538 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q390 q445 q486 q487 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q89 q89 q534 q537 q536
     have q539 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q402 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q540 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q100 q539 q62
     have q541 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q452 q401 q525 q520 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (NSA.Obj.El q2)
       (Tropic.X.NF.setup q19)) q540 q515 q62
     have q542 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q89
     have q543 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q455 q456 q490 q528 q89 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q89 q538 q541 q542
     have q544 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q126 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q545 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q381 q50 q140 q93 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (NSA.Obj.El q2)
       (Tropic.X.NF.setup q19)) q544 q61 q62
     have q546 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q460 q461 q531 q478 q89 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q89 q543 q545 q542
     have q548 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
     have q549 := Tropic.X.NF.mul _ q5 q5 q191 _ _ _ rfl (Tropic.X.NF.atom q19 q5) (Tropic.X.NF.atom q19 q5) q548
     have q562 := fun (q560 : ¬Tropic.Good q19 true false q175) => @Iff.mp (0 < q175) (¬Tropic.Good q19 true true q175) (Tropic.Op.ltNot q19 q161 q175) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q560)
     have q563 := Tropic.X.D.good q19 true q13 false q175 q269 (Tropic.X.NF.atom q19 q175) (Classical.byContradiction q562)
     have q564 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q45 q269
     have q576 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q146 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q577 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q54 q576 q62
     let q579 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q146
     have q580 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q579 q45
     let q581 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q45 q579
     have q582 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q581
     have q583 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q230 q580 q582
     have q585 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q45
     have q586 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q576 q585
     have q596 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q376 rfl
     have q597 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q40
     have q598 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q597 rfl
     have q599 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q72
     have q600 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q599 (@Eq.refl Bool true)
     have q601 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q81
     have q602 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q601 (@Eq.refl Bool true)
     let q603 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 1⟩) q72
     let q604 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 1⟩) q81
     have q605 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q603 q604
     have q606 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q600 q602 q605
     let q607 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q603 q604
     let q608 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 1⟩) q40
     have q609 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q607 q608
     have q610 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q606 q598 q609
     let q611 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 1⟩) q29
     let q612 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q607 q608
     have q613 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q611 q612
     have q614 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q596 q610 q613
     have q615 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) q475 rfl
     have q616 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q611 q612) q32
     have q617 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q614 q615 q616
     have q619 := Tropic.X.D.good _ true q194 false _ _ q549 (Tropic.Step.square q19 q5 q191 rfl)
     have q620 := Tropic.X.D.scale q19 true q194 false 1 1 q30 q611 q619 q596
     have q621 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q29 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
     have q622 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q30 q612
     let q623 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q30 q612
     have q624 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q611 q612 q611 q30 q623 q621 q622
     have q625 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q623 q32
     have q626 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q624 q625
     have q627 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q604 q608
     have q628 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q72 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q629 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q604
     let q630 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 1⟩) q72
     have q631 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q603 q604 q630 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q604 q628 q629
     have q632 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q631 q627
     let q633 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q604 q608
     have q634 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q30 q633
     have q635 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q632 q634
     let q636 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q30 q633
     have q637 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q636 q32
     have q638 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q635 q637
     have q639 := Tropic.X.D.good q19 true q194 false q11 q73 q74 q67
     have q640 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q599 rfl
     have q641 := Tropic.X.D.scale q19 true q194 false 1 1 q73 q630 q639 q640
     have q643 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q402
     have q644 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) q643 rfl
     have q645 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q400
     have q646 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q645 rfl
     have q647 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q597 rfl
     let q648 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 1⟩) q400
     let q649 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 1⟩) q40
     have q650 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q648 q649
     have q651 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q646 q647 q650
     let q652 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q648 q649
     have q653 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q403 q652
     have q654 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q644 q651 q653
     have q655 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q389
     have q656 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q655 (@Eq.refl Bool true)
     have q657 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q391
     have q658 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q657 (@Eq.refl Bool true)
     let q659 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 1⟩) q389
     let q660 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 1⟩) q391
     have q661 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q659 q660
     have q662 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q656 q658 q661
     have q663 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q659 q660) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q403 q652)
     have q664 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q662 q654 q663
     have q666 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q601 rfl
     have q667 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q655 rfl
     have q668 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q657 rfl
     let q669 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 1⟩) q389
     let q670 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 1⟩) q391
     have q671 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q669 q670
     have q672 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q667 q668 q671
     let q673 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 1⟩) q81
     have q674 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q669 q670) q673
     have q675 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q672 q666 q674
     have q676 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q194 false _ _ q494 q497) q675
     have q677 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q389 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q678 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q391 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q679 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q659 q660 q669 q670 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (NSA.Obj.El q2)
       (Tropic.X.NF.setup q19)) q677 q678 q62
     have q680 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q403 q673
     let q681 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q673 q403
     have q682 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q681 q652
     have q683 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q680 q682
     have q684 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q681 q652)
     have q685 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q679 q683 q684
     have q692 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q643 rfl
     have q694 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q643 rfl
     have q695 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q645 rfl
     let q696 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 1⟩) q400
     have q697 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 1⟩) q402) q696
     have q698 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q694 q695 q697
     have q700 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q402 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
     let q701 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q402
     have q702 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q701 q696
     have q703 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q700 q702
     have q704 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q673
     have q705 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q673 q403 q701 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q673 q514 q704
     have q706 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q400 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q707 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q649
     have q708 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q706 q707
     have q709 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q673 q649
     let q710 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q673 q649
     have q711 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q681 q652 q701 q696 q673 q649 q710 q705 q708 q709
     have q713 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q81 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q714 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q40 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q715 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q604 q608 q673 q649 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (NSA.Obj.El q2)
       (Tropic.X.NF.setup q19)) q713 q714 q62
     have q716 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q30
     have q717 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q30 q633 q710 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q30 q715 q716
     have q718 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q636 q32 q710 q30 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q30 q32) q717 q33
     have q719 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
     let q720 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q31
     have q721 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q89 q720
     have q722 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q369 q719 q721
     have q723 := Tropic.X.NF.mul _ q5 _ q194 _ _ _ (@Eq.refl (NSA.Obj.El q2) q194) (Tropic.X.NF.atom q19 q5) q57 q722
     have q724 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q725 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q63 q724 q62
     have q736 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q338 rfl
     let q737 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨2, 0, 0⟩) q146
     have q738 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q218 q737
     let q740 : (Hy ℝ) := hnatCast height
     let q741 := q740 - 1
     have q742 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q743 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q740 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q19))
     let q744 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q743
     have q745 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q744
     have q746 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q742 q745
     have q747 := Tropic.X.NF.sub _ _ _ q741 _ _ _ (Tropic.Op.subRow q19 q740 q176) (Tropic.X.NF.atom q19 q740) (Tropic.X.NF.one q19) q746
     have q748 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q749 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q323
     let q750 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q19))
     let q751 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q19))
     have q752 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q750 q323 q751 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q323 q748 q749
     have q753 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q743 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q754 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q323
     have q755 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q750 q323) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q743) q751 q744 q323
       (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q323 q752 q753 q754
     have q756 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q19 q155 q741) (Tropic.X.NF.atom q19 q155) q747 q755
     have q757 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q214
     have q758 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q757 (@Eq.refl Bool true)
     have q759 := @Cash.Proof.preR _ (Tropic.X.NF.setup q19) q155 _ _ _ 1 q757
     have q760 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q759 (@Eq.refl Bool true)
     have q761 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q215 q325
     let q762 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q325 q215
     have q763 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q750 q323 q215 q215 q325 q762 q758 q760 q761
     have q764 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q743
     have q765 := @Cash.Proof.preL _ (Tropic.X.NF.setup q19) q162 _ _ _ 1 q764
     have q766 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q765 rfl
     let q767 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q162 (nat_lit 1) q743
     have q768 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q762 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q767)
     have q769 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q763 q766 q768
     have q770 := Tropic.X.NF.mul _ q162 _ (Tropic.Op.mul q19 q162 (Tropic.Op.sub q19 q155 q741)) _ _ _ rfl (Tropic.X.NF.atom q19 q162) q756 q769
     have q771 := Tropic.Step.of_zero _ _ false (@Tropic.Step.prod_right q19 q162 _ _ rfl (@Iff.mp _ _ (@Tropic.Op.eqSub q19 q155 q741) cast_courses))
     have q772 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q765 rfl
     let q773 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q169 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q19))
     have q774 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q773
     have q775 := @Cash.Proof.preL _ (Tropic.X.NF.setup q19) q162 _ _ _ 1 q774
     have q776 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q775 rfl
     let q777 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q162 (nat_lit 1) q773
     let q778 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q777
     have q779 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q778 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q767)
     have q780 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q776 q772 q779
     let q781 := Tropic.Op.mul q19 q162 (Tropic.Op.sub q19 q740 q169)
     have q782 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q773 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q783 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q782 q745
     have q784 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q19 q740 q169) (Tropic.X.NF.atom q19 q740) (Tropic.X.NF.atom q19 q169) q783
     have q785 := Tropic.X.NF.mul _ q162 _ q781 _ _ _ (@Eq.refl (NSA.Obj.El q2) q781) (Tropic.X.NF.atom q19 q162) q784 q780
     have q786 := Tropic.Step.of_zero _ _ false (@Tropic.Step.prod_right q19 q162 _ q781 (@Eq.refl (NSA.Obj.El q2) q781) (@Iff.mp _ _ (@Tropic.Op.eqSub q19 q740 q169) (@QN_cast _)))
     have q787 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q767 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q788 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q215 q778
     let q789 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q778 q215
     have q790 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q325 q789
     have q791 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q788 q790
     have q792 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q325 q789)
     have q793 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q787 q791 q792
     have q794 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q170 _ _ _ q770 q771) (Tropic.X.D.good _ _ q170 _ _ _ q785 q786) q793
     have q795 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) q327 rfl
     have q796 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q338 rfl
     let q797 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q324
     let q798 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 2, 0⟩) q146
     have q799 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q797 q798
     have q800 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q795 q796 q799
     have q802 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q324 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q803 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q798 q215
     let q804 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q215 q798
     have q805 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q778 q804
     have q806 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q803 q805
     have q807 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q778 q804)
     have q808 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q802 q806 q807
     have q809 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q214 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q810 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q146 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q811 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q218 q737 q215 q798 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (NSA.Obj.El q2)
       (Tropic.X.NF.setup q19)) q809 q810 q62
     have q812 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q778
     have q813 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q778 q804 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q218 q737) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q778 q811 q812
     have q815 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q777 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q816 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q775 rfl
     have q817 := Tropic.X.NF.mul q19 q162 q169 q170 q215 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q773) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q777) (@Eq.refl
       (NSA.Obj.El q2) q170) (Tropic.X.NF.atom q19 q162) (Tropic.X.NF.atom q19 q169) q816
     have q837 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q45 q274
     let q838 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q274 q45
     have q839 := Tropic.X.NF.add q19 x (-spark) q8 q45 q274 q838 (@Eq.refl (NSA.Obj.El q2) q8) (Tropic.X.NF.atom q19 x) q273 q837
     have q840 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q838
     have q841 := Tropic.X.NF.sub q19 q8 q161 q9 q838 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q838 (Tropic.Op.subRow q19 q8 q161) q839 (@Eq.refl (NSA.Obj.El q2) q161) q840
     have q842 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q271 q247 q62
     have q843 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q71
     let q844 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q269 q278
     have q845 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q71 q844 q838 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q71 q842 q843
     have q846 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q19 q10 q9) (Tropic.X.NF.atom q19 q10) q841 q845
     have q847 := Tropic.X.D.good _ true x false _ _ q846 (Tropic.Op.maxX q19 q9 q161)
     have q849 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q850 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q70
     have q851 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q852 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q844
     have q853 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q71 q844 q850 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q844 q851 q852
     have q855 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q278
     have q856 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q272 q855
     have q861 := Tropic.X.D.good q19 true q11 false q15 q82 q83 q76
     have q862 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q101
     have q863 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q101 q102 q82 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q101 q110 q862
     have q864 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q101 q41
     let q865 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q101 q41
     have q866 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q113 q41 q82 q101 q865 q863 q864
     have q867 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q30 q865
     have q868 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q866 q867
     let q869 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q30 q865
     have q870 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q869 q50
     have q871 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q868 q870
     have q873 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q126 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q874 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q134 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q875 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q63 q874 q62
     have q876 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q875 q873 q62
     have q878 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q146
     have q879 := @Cash.Proof.preR _ (Tropic.X.NF.setup q19) x _ _ _ 1 q878
     have q880 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q879 rfl
     let q881 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q19) x (nat_lit 1) q146
     let q882 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q881
     have q883 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q882 q135
     have q884 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q880 q133 q883
     have q885 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q38 rfl
     have q886 := @Cash.Proof.preL _ (Tropic.X.NF.setup q19) x _ _ _ 1 q338
     have q887 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q886 rfl
     have q888 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q41 q882
     let q889 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q41 q882
     have q890 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q278 q147 q278 q41 q882 q889 q885 q887 q888
     have q891 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q41 q135
     have q892 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q881 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     let q893 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 2, 0⟩) q881
     have q894 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q41 q135) q893
     have q895 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q891 q892 q894
     have q896 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q890 q884 q895
     have q900 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q19 q465 q465)
     have q903 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q881 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q904 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q64 q874 q62
     have q905 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q904 q903 q62
     have q906 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q19 q465 q144)
     have q907 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q36 rfl
     have q908 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q720 q127
     let q909 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q127 q720
     have q910 := @Cash.Proof.mulL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q278 q147 q43 q720 q127 q909 q907 q131 q908
     have q911 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q887 q133 q883
     have q912 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q909 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q135 q882)
     have q913 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q910 q911 q912
     have q914 := Tropic.X.NF.mul _ _ _ _ _ _ _ q906 q249 q150 q913
     have q915 := Tropic.Step.prod_sign _ _ _ _ rfl false false (Tropic.Op.maxX q19 x q3) (Tropic.Op.minX q19 q4 q157)
     have q916 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q378 rfl
     have q917 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q475 rfl
     have q918 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q127 q720 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨2, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2)
       (Tropic.X.NF.setup q19))) q140 q93 q478 q916 q917 q477
     have q919 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q134
     have q920 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q919 rfl
     have q921 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q881
     have q922 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q921 (@Eq.refl Bool true)
     let q923 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨2, 0, 0⟩) q134
     have q924 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q923 q893
     have q925 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q920 q922 q924
     have q926 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q923 q893) q478
     have q927 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q925 q918 q926
     have q928 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q11 false _ _ q914 q915) q927
     have q929 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q881 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q930 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q134 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
     have q931 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q86 q135
     let q932 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q86 q135
     have q933 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q86 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q134) q923 q135 q932 q930 q931
     have q934 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q932
     have q935 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q933 q929 q934
     have q936 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q932 q478
     have q937 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q935 q936
     have q939 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q93
     have q940 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q140 q93 q381 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q93 q544 q939
     have q941 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q89 q86
     have q942 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q134 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q943 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q86
     have q944 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q942 q943
     have q945 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q944 q941
     let q946 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q89 q86
     have q947 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q946 q93
     have q948 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q945 q940 q947
     have q949 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q64 q862
     have q950 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q101
     have q951 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q30 q865 q89 q86 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q101 q101 q63 q949 q950
     have q952 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q869 q50 q946 q93 q101 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q101 q951 q61 q862
     let q953 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q946 q93
     have q962 := @Iff.mp _ (¬Tropic.Cmp q19 q20 q169 q176) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q963 := Tropic.X.D.small _ true _ true q176 _ (Tropic.X.NF.one q19) q962
     have q965 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q322 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q966 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q322
     have q968 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q751 q966
     have q970 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q19 q155 q741) cast_courses)
     have q971 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q19 q740 q169) (@QN_cast _))
     let q972 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q773
     have q973 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q750 q972
     let q974 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q750 q972
     have q975 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q974 q323
     have q976 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q973 q975
     let q977 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q974 q323
     have q978 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q977
     have q979 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q976 q753 q978
     have q980 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q169 _ _ _ q756 q970) (Tropic.X.D.good _ _ q169 _ _ _ q784 q971) q979
     have q981 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q972
     have q982 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q750 q972 q751 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q972 q742 q981
     have q983 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q322 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q984 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q972
     have q985 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q751 q966 q974 q323 q972 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q972 q982 q983 q984
     have q989 := fun (q961 : ¬Tropic.Cmp q19 q20 q169 q155) => have q964 := (Tropic.X.D.small q19 true q169 true q155 q323 (Tropic.X.NF.atom q19 q155) q961 :); have q967 := (Tropic.X.D.negate q19 true q169 q323 q966 q964 q965 :);
       have q969 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q963 q748) q967 q968 :); have q986 := (Tropic.X.D.plus q19 true q169 (@Cash.Proof.node (NSA.Obj.El q2)
       (Tropic.X.NF.setup q19) q751 q966) q977 q972 q969 q980 q985 :); have q987 := (Tropic.X.D.doneNeg _ _ _ _ _ q986 (Tropic.X.NF.atom q19 q169) q782 :);
       (@Iff.mp (0 < q169) (¬Tropic.Good q19 true true q169) (Tropic.Op.ltNot q19 q161 q169) (@And.left _ _ (@Q_large _)) q987 :)
     have q990 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q989) (Tropic.Step.cmp_z _ _ _ _ q177)
     have q991 := Tropic.Step.prod_nz q19 q155 q162 q156 rfl q990 q173
     have q993 := Tropic.Mag.ofUnit _ _ q198 _ (@Tropic.Mag.negUnit q19 q196 _ (@Tropic.Mag.ofMul q19 q196 q155 _ (@Tropic.spot_intro q19 q196 18 q155 65 rfl rfl) q162 _ (Tropic.spot_intro q19 q196 4 q162 65 rfl rfl) q156 _
       (@Tropic.spot_intro q19 q196 19 q156 65 (@Eq.refl (NSA.Obj.El q2) q156) rfl) (@Eq.refl (NSA.Obj.El q2) q156) q991))
     have q998 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q223 2) _ (@Tropic.Mag.times q19 q196 q198 _ (@Tropic.Mag.weak q19 q196 q198 q20 q160 _ (Tropic.spot_intro q19 q196 6 q160 65 rfl rfl) _ _
       (@Tropic.spot_intro q19 q196 7 _ 65 rfl rfl) (@Tropic.Step.cost_lb q19 q160) q167 (Tropic.Mag.twoMark q19 q198)) 2)
     have q999 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q19 q198)
     have q1000 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q197 q999) 2
     have q1001 := Tropic.Mag.plus _ _ _ _ q1000 _ (@Tropic.Mag.times q19 q196 q198 _ q199 2)
     have q1003 := Tropic.Mag.strong _ _ q198 _ _ _ (Tropic.spot_intro q19 q196 0 q176 65 rfl rfl) _ _ (Tropic.spot_intro q19 q196 3 q169 65 rfl rfl) q177 q188
     have q1021 := Tropic.X.D.good q19 true q195 false q15 q82 q83 q76
     have q1022 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q81 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q1023 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q603
     have q1024 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q603 q604 q673 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q603 q1022 q1023
     have q1025 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q603 q608
     let q1026 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q603 q608
     have q1027 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q607 q608 q673 q603 q1026 q1024 q1025
     have q1028 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q611 q1026
     have q1029 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q1027 q1028
     have q1030 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q611 q1026) q32
     have q1031 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q1029 q1030
     have q1034 := Tropic.X.D.good _ true q195 false _ _ q549 (Tropic.Step.square q19 q5 q191 rfl)
     have q1035 := Tropic.X.D.scale q19 true q195 false 1 1 q30 q611 q1034 q596
     let q1036 := Tropic.Op.mul q19 x q465
     have q1037 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q38 rfl
     have q1038 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q886 rfl
     let q1039 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q881
     have q1040 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q86 q1039
     have q1041 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q1037 q1038 q1040
     have q1042 := Tropic.X.NF.mul _ x _ q1036 _ _ _ (@Eq.refl (NSA.Obj.El q2) q1036) (Tropic.X.NF.atom q19 x) q249 q1041
     have q1045 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q881 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1046 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q86 q1039 q41 q882 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (NSA.Obj.El q2)
       (Tropic.X.NF.setup q19)) q112 q1045 q62
     have q1048 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q70
     have q1049 := @Cash.Proof.preL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) x (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q70 q70 1 q1048
     have q1050 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1049 (@Eq.refl Bool true)
     have q1051 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q701 q86
     let q1052 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q701 q86
     have q1053 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q269 q278 q45 q701 q86 q1052 q508 q1037 q1051
     let q1054 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q19) x (nat_lit 1) q70
     let q1055 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q1054
     have q1056 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1055 q1052
     have q1057 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q1050 q1053 q1056
     let q1058 := Tropic.Op.sub q19 q10 q9
     let q1059 := Tropic.Op.mul q19 x q1058
     have q1060 := Tropic.X.NF.mul _ x _ q1059 _ _ _ rfl (Tropic.X.NF.atom q19 x) q846 q1057
     have q1065 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q882
     have q1066 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q41 q882 q86 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q882 q64 q1065
     have q1067 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q701 q882
     let q1068 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q701 q882
     have q1069 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q701 q86 q889 q882 q1068 q1066 q1067
     have q1070 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1055 q1068
     have q1071 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q1069 q1070
     have q1073 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q611 q1055
     have q1074 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q611 q1055) q1068
     have q1075 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q1073 q1074
     have q1076 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q30 q1055
     let q1077 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q30 q1055
     have q1078 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q611 q1055 q611 q30 q1077 q621 q1076
     have q1079 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q603 q701
     have q1080 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q608 q882
     let q1081 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q603 q701
     let q1082 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q608 q882
     have q1083 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1081 q1082
     have q1084 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q1079 q1080 q1083
     let q1085 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1081 q1082
     have q1086 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1077 q1085
     have q1087 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q1078 q1084 q1086
     let q1088 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1077 q1085
     have q1089 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1088 q32
     have q1090 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q1087 q1089
     have q1092 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q70
     have q1093 := @Cash.Proof.preR _ (Tropic.X.NF.setup q19) x _ _ _ 1 q1092
     have q1094 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q1093 (@Eq.refl Bool true)
     have q1095 := @Cash.Proof.preR (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q175 q70 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q70 1 q1092
     have q1096 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1095 (@Eq.refl Bool true)
     let q1097 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q175 (nat_lit 1) q70
     let q1098 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 0⟩) q1097
     let q1099 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q1054
     have q1100 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1098 q1099
     have q1101 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q1096 q1094 q1100
     let q1102 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1098 q1099
     have q1103 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q73 q1102
     have q1104 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q69 q1101 q1103
     have q1105 := @Cash.Proof.preL _ (Tropic.X.NF.setup q19) q175 _ _ _ 1 q1048
     have q1106 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1105 (@Eq.refl Bool true)
     have q1107 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q1049 rfl
     have q1108 := @Cash.Proof.mulL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q269 q278 q71 q1098 q1099 q1102 q1106 q1107 q1100
     have q1109 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q395 rfl
     have q1110 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q520 q403
     let q1111 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q403 q520
     have q1112 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q269 q278 q269 q520 q403 q1111 q1109 q511 q1110
     have q1113 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q403 q41
     have q1114 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q269 q278 q278 q403 q41 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q403 q41) q408 q885 q1113
     have q1115 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q520 q41
     let q1116 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q520 q41
     have q1117 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q414 q1116
     have q1118 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q412 q1115 q1117
     have q1119 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q1112 q1114 q1118
     have q1120 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1102 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q414 q1116)
     have q1121 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q1108 q1119 q1120
     have q1122 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1097 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1123 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1054 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     let q1124 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨2, 0, 0⟩) q1097
     let q1125 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 2, 0⟩) q1054
     have q1126 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1124 q1125
     have q1127 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q1122 q1123 q1126
     have q1128 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q73 q414
     let q1129 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q73 q414
     have q1130 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1129 q1116
     have q1131 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q1128 q1130
     have q1132 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1124 q1125) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1129 q1116)
     have q1133 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q1127 q1131 q1132
     have q1134 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q1104 q1121 q1133
     have q1135 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q846 q846 q1134
     have q1136 := Tropic.X.D.good _ true q195 false _ _ q1135 (@Tropic.Step.square q19 q1058 _ rfl)
     have q1137 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1097
     have q1138 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q1137 (@Eq.refl Bool true)
     have q1139 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1054
     have q1140 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) q1139 (@Eq.refl Bool true)
     have q1141 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1124 q1125 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 1⟩) (@Cash.Proof.eps (NSA.Obj.El q2)
       (Tropic.X.NF.setup q19))) q1098 q1099 q1102 q1138 q1140 q1100
     have q1142 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q630 q403
     let q1143 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q630 q403
     have q1144 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q73 q414 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 1⟩) (@Cash.Proof.eps (NSA.Obj.El q2)
       (Tropic.X.NF.setup q19))) q630 q403 q1143 q640 q644 q1142
     have q1145 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q645 rfl
     have q1146 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q696 q608
     let q1147 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q696 q608
     have q1148 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q520 q41 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨1, 0, 1⟩) (@Cash.Proof.eps (NSA.Obj.El q2)
       (Tropic.X.NF.setup q19))) q696 q608 q1147 q1145 q598 q1146
     have q1149 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1143 q1147
     have q1150 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q1144 q1148 q1149
     have q1151 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1102 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1143 q1147)
     have q1152 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q1141 q1150 q1151
     have q1153 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q608 q135
     let q1154 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q608 q135
     have q1155 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1154 q882
     have q1156 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q1153 q1155
     let q1157 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1154 q882
     have q1158 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q696 q1157
     have q1159 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q1156 q1158
     let q1160 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q696 q1157
     have q1161 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1143 q1160
     have q1162 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q1159 q1161
     let q1163 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1143 q1160
     have q1164 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1102 q1163
     have q1165 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q1162 q1164
     have q1166 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1102 q1163) q909
     have q1167 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q1165 q1166
     have q1168 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q1136 q1152) (@Tropic.X.D.good q19 _ q195 _ _ _ q914 q915) q1167
     have q1169 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q881 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1170 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q649 q1039
     have q1171 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q40 (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q1172 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q649
     have q1173 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q1171 q942 q1172
     have q1174 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q1173 q1169 q1170
     let q1175 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q649 q1039
     have q1176 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q696 q1175
     have q1177 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q1174 q1176
     let q1178 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q696 q1175
     have q1179 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1143 q1178
     have q1180 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q1177 q1179
     let q1181 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1143 q1178
     have q1182 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1102 q1181
     have q1183 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q1180 q1182
     have q1184 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1102 q1181) q909
     have q1185 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q1183 q1184
     have q1187 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q402 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1190 := Tropic.X.D.good _ true q10 false _ _ (@Tropic.X.NF.sub q19 q10 q161 _ q71 _ q71 (@Tropic.Op.subRow q19 q10 q161) (Tropic.X.NF.atom q19 q10) (@Eq.refl (NSA.Obj.El q2) q161) q843) (Tropic.Op.maxY q19 q9 q161)
     have q1191 := Tropic.X.D.donePos _ _ _ _ q1190 (Tropic.X.NF.atom q19 q10)
     let q1192 := Tropic.Op.mul q19 x q10
     let q1199 := Tropic.Op.mul q19 q175 q1058
     have q1201 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1098 q1111
     have q1202 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q71 q844 q269 q1098 q1111 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1098 q1111) q1106 q1112 q1201
     have q1203 := Tropic.X.NF.mul _ q175 _ q1199 _ _ _ (@Eq.refl (NSA.Obj.El q2) q1199) (Tropic.X.NF.atom q19 q175) q846 q1202
     have q1205 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1097 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1206 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q400 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1207 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q514 q1206 q62
     let q1208 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 0⟩) q1097
     have q1209 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1098 q1111 q1208 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q701 q401) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z
       (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q1205 q1207 q62
     have q1210 := Tropic.X.D.good _ true q195 false _ _ (@Tropic.X.NF.mul q19 q175 q175 _ q269 q269 q520 rfl (Tropic.X.NF.atom q19 q175) (Tropic.X.NF.atom q19 q175) q1109) (@Tropic.Step.square q19 q175 _ rfl)
     have q1211 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q400 (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q1212 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q701 q648
     let q1213 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q701 q648
     have q1214 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q701 q401 q696 q648 q1213 q1211 q1212
     have q1215 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1208 q1213
     have q1216 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q1214 q1215
     have q1218 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q648
     have q1219 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q701 q648 q403 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q648 q514 q1218
     have q1220 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1208 q648
     have q1221 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1208 q1213 q403 q648 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1208 q648) q1219 q1220
     have q1222 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1099
     have q1223 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1098 q1099 q1208 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q1099 q1205 q1222
     have q1224 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q400 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q1225 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1175
     have q1226 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q696 q1175 q648 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q1175 q1224 q1225
     have q1227 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1143 q1175
     let q1228 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1143 q1175
     have q1229 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1143 q1178 q648 q1175 q1228 q1226 q1227
     have q1230 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1099 q1228
     have q1231 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q1223 q1229 q1230
     let q1232 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1099 q1228
     have q1233 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1232 q909
     have q1234 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q19) _ _ _ _ _ q1231 q1233
     have q1236 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1054 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1237 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q30 q1055 q1099 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q30 q1236 q716
     have q1238 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q72 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q1239 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q603 q701 q630 q403 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (NSA.Obj.El q2)
       (Tropic.X.NF.setup q19)) q1238 q1187 q62
     have q1240 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q881 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1241 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q608 q882 q649 q1039 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (NSA.Obj.El q2)
       (Tropic.X.NF.setup q19)) q714 q1240 q62
     have q1242 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1081 q1082 q1143 q1175 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z
       (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q1239 q1241 q62
     have q1243 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1077 q1085 q1099 q1228 q30 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q30 q1237 q1242 q716
     have q1244 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q127
     have q1245 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q127 q720 q32 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q127 q724 q1244
     let q1246 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q30 q127
     have q1247 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1088 q32 q1232 q909 q30 q127 q1246 q1243 q1245 q128
     have q1248 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q126 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1249 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q30 q127 q89 q371 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (NSA.Obj.El q2)
       (Tropic.X.NF.setup q19)) q63 q1248 q62
     have q1261 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q35 rfl
     have q1262 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q35 rfl
     let q1263 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨2, 0, 0⟩) q25
     have q1264 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1263 q797
     have q1265 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ q1262 q795 q1264
     have q1267 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q25 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1268 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q797
     have q1269 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1263 q797 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 2, 0⟩) q25) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q797 q1267 q1268
     let q1271 := Tropic.Op.mul q19 q156 q175
     have q1273 := Tropic.Step.prod_sign q19 q155 q162 q156 rfl false false (trop_hnatCast courses) (Classical.byContradiction q180)
     have q1274 := Tropic.Step.prod_sign _ _ _ q1271 rfl false _ q1273 (Classical.byContradiction q562)
     have q1283 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q44
     have q1284 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q1283 rfl
     have q1285 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q44 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1286 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q798
     let q1287 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨2, 0, 0⟩) q44
     have q1288 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1287 q798 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 2, 0⟩) q44) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) q798 q1285 q1286
     have q1290 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q19) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q1283 rfl
     have q1291 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1287 q798
     have q1292 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q278 q147 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 2, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q19))) q1287 q798
       (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1287 q798) q1290 q796 q1291
     have q1295 := Tropic.X.D.good _ true q154 false _ _ q150 (Tropic.Op.minX q19 q4 q157)
     have q1296 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q54 q333 q62
     let q1298 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (⟨0, 1, 1⟩) q324
     have q1299 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q147 q1298
     have q1300 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q19) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1298 q147)
     have q1301 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q54 q1299 q1300
     have q1302 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q146 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1303 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1298 q579
     let q1304 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1298 q579
     have q1305 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q1298 q147 q798 q579 q1304 q1302 q1303
     have q1307 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q146 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1308 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q331 q1307 q62
     let q1310 := Tropic.Op.mul q19 q160 q154
     have q1312 := Tropic.Step.prod_sign _ _ q154 q1310 rfl _ false (@Iff.mp _ _ (@Tropic.Step.inv_good q19 q160 q162 rfl _ _) (Classical.byContradiction q180)) (Tropic.Op.maxY q19 x q3)
     have q1320 := @Cash.Proof.both _ (Tropic.X.NF.setup q19) _ _ _ _ _ _ _ q108 q112 q62
     have q1321 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q946 q93 q49 q50 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q19)) (@Cash.Proof.z (NSA.Obj.El q2)
       (Tropic.X.NF.setup q19)) q1320 q116 q62
     have q1324 := fun (q1 : ¬q7 ≤ q16) => have q119 := (fun (q17 : ¬Tropic.Cmp q19 q20 q21 q7) => have q60 := (Tropic.X.D.small q19 true q21 true q7 q59 q58 q17 :); have q96 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.negate _ _ _ _ _ q60 q66) (Tropic.X.D.plus _ _ _ _ _ _ q75 q84 q85) q95 :); have q118 := (@Iff.mpr _ (Tropic.Good q19 true true q21) (Tropic.Op.leSub q19 q7 q16) (Tropic.X.D.doneNeg _ _ _ _ _ q96 q107 q117) :);
       (q1 q118 :) :); have q122 := (fun (q120 : Tropic.Good q19 false false q21) => have q121 := (@Iff.mpr _ (Tropic.Good q19 true true q21) (Tropic.Op.leSub q19 q7 q16) (Tropic.Step.of_zero _ _ true q120) :); (q1 q121 :) :);
       have q239 := (fun (q236 : Tropic.Good q19 false false q6) => have q237 := (Tropic.Step.prod_left q19 q6 q6 q7 (Tropic.Op.powTwo q19 q6) q236 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q119) q122 q237 :) :);
       have q304 := (fun (q302 : ¬Tropic.Good q19 true false q21) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub q19 q7 q16) (@Tropic.Step.sign_cover q19 q21 q302)) :); have q305 := (Tropic.X.D.good _ _ q191 _ _ _ q107
       (Classical.byContradiction q304) :); have q618 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (@Tropic.X.D.good q19 _ q194 _ q21 _ q107 (Classical.byContradiction q304)) q617 :); have q642 := (Tropic.X.D.plus _ _ _ _ _ _ q641
       (Tropic.X.D.plus _ _ _ _ _ _ q618 q620 q626) q638 :); have q734 := (fun (q220 : Tropic.Promo q19 false q170 q4) => have q233 := (fun (q226 : ¬Tropic.Promo q19 false q4 q5) => have q228 := (Tropic.X.D.lack q19 q4 false q5 q227
       (Tropic.X.NF.atom q19 q5) q226 :); have q232 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q228 q229 q231) (Tropic.X.NF.atom q19 q4) :); (Tropic.Step.promo_sign _ _ _ _ q220 q232 :) :);
       have q234 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q233) :); have q235 := (Tropic.Step.cmp_link _ q20 _ _ (Tropic.Step.promo_cmp _ _ _ _ q220) q205 :); have q240 := (Tropic.Step.prod_nz q19 q5 q6 q194 rfl
       (Tropic.Step.cmp_link _ q20 _ _ q234 q235) q239 :); have q241 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q19 q196 10 q5 65 rfl rfl) _ _ (Tropic.spot_intro q19 q196 15 q6 65 rfl rfl) _ _
       (Tropic.spot_intro q19 q196 16 q194 65 rfl rfl) (@Eq.refl (NSA.Obj.El q2) q194) q240 :); have q242 := (Tropic.Mag.ofUnit _ _ q198 _ (Tropic.Mag.negUnit _ _ _ q241) :); have q243 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.plus q19 q196 q198 _ (@Tropic.Mag.weak q19 q196 q198 q20 q160 _ (Tropic.spot_intro q19 q196 6 q160 65 rfl rfl) _ _ (@Tropic.spot_intro q19 q196 7 _ 65 rfl rfl) (@Tropic.Step.cost_lb q19 q160) q167
       (Tropic.Mag.twoMark q19 q198)) _ (@Tropic.Mag.marked q19 q196 q198 q175 _ q197 (@Tropic.Mag.rightMark q19 q198 q160 q175 (Tropic.Mag.rootMark q19 q198)))) _ (Tropic.Mag.plus _ _ _ _ q199 _ q242) :); have q254 := (fun
       (q245 : ¬Tropic.Promo q19 false q4 x) => have q246 := (Tropic.X.D.lack q19 q4 false x q45 (Tropic.X.NF.atom q19 x) q245 :); have q253 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q246 q250 q252)
       (Tropic.X.NF.atom q19 q4) :); (Tropic.Step.promo_sign _ _ _ _ q220 q253 :) :); have q258 := (Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q19 q196 5 q170 65 rfl rfl) _ _ (Tropic.spot_intro q19 q196 8 q4 65 rfl rfl)
       (Tropic.Step.promo_cmp _ _ _ _ q220) q205 (Tropic.Mag.twoMark q19 q198) :); have q259 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q254) :); have q260 := (Tropic.Mag.weak _ _ _ q20 _ _
       (Tropic.spot_intro q19 q196 8 q4 65 rfl rfl) _ _ (Tropic.spot_intro q19 q196 9 x 65 rfl rfl) q259 q235 (Tropic.Mag.twoMark q19 q198) :); have q267 := (fun (q255 : Tropic.Cmp q19 q20 x q175) =>
       have q261 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q19 q196 9 x 65 rfl rfl) _ _ (Tropic.spot_intro q19 q196 1 q175 65 rfl rfl) q255 (Tropic.Step.cmp_link _ q20 _ _ q259 q235) (Tropic.Mag.twoMark q19 q198) :);
       have q262 := (Tropic.Mag.plus _ _ _ _ q258 _ (Tropic.Mag.plus _ _ _ _ q260 _ q261) :); have q263 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q19 q196 q198 _ q199 _ (Tropic.Mag.ofUnit _ _ q198 _ q207)) _ q262 :);
       have q264 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q256 _ q257) _ q263 :); have q265 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q19 q196 0 q176 65 rfl rfl) _ _
       (Tropic.spot_intro q19 q196 3 q169 65 rfl rfl) q177 q188 _ q264 (@Tropic.checked q19 q196 _ 65 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q203 q265) :) :);
       have q270 := (Tropic.X.D.small q19 true x true q175 q269 (Tropic.X.NF.atom q19 q175) q267 :); have q289 := (fun (q244 : ¬Tropic.Promo q19 true x q13) => have q284 := (Tropic.X.D.negate q19 true x q282 q283
       (Tropic.X.D.lack _ _ _ _ _ q280 q244) q281 :); have q286 := (Tropic.X.D.plus q19 true x q274 q283 q45 (Tropic.X.D.negate _ _ _ _ _ q270 q271) q284 q285 :); have q287 := (Tropic.X.D.donePos _ _ _ _ q286 (Tropic.X.NF.atom q19 x) :);
       (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q254) q287 :) :); have q290 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q289) :); have q291 := (Tropic.Step.cmp_link _ q20 _ _ q290
       (Tropic.Step.cmp_link _ q20 _ _ q259 q235) :); have q292 := (Tropic.Step.prod_nz q19 q175 q13 q193 rfl (Tropic.Step.cmp_z _ _ _ _ q190) q291 :); have q293 := (Tropic.Mag.ofMul _ _ _ _
       (Tropic.spot_intro q19 q196 1 q175 65 rfl rfl) _ _ (Tropic.spot_intro q19 q196 13 q13 65 rfl rfl) _ _ (Tropic.spot_intro q19 q196 14 q193 65 rfl rfl) rfl q292 :); have q294 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.ofUnit _ _ q198 _ q293) _ (@Tropic.Mag.plus q19 q196 q198 _ (Tropic.Mag.ofUnit _ _ q198 _ q207) _ q258) :); have q295 := (Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q19 q196 8 q4 65 rfl rfl) _ _
       (Tropic.spot_intro q19 q196 10 q5 65 rfl rfl) q234 q235 (Tropic.Mag.twoMark q19 q198) :); have q298 := (Tropic.Mag.ofUnit _ _ q198 _ (@Tropic.Mag.negUnit q19 q196 _ (@Tropic.Mag.ofMul q19 q196 q5 _
       (Tropic.spot_intro q19 q196 10 q5 65 rfl rfl) q5 _ (Tropic.spot_intro q19 q196 10 q5 65 rfl rfl) q191 _ (@Tropic.spot_intro q19 q196 11 q191 65 rfl rfl) rfl (@Tropic.Step.prod_nz q19 q5 q5 q191 rfl
       (Tropic.Step.cmp_link _ q20 _ _ q234 q235) (Tropic.Step.cmp_link _ q20 _ _ q234 q235)))) :); have q299 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q19 q196 q198 _ (@Tropic.Mag.weak q19 q196 q198 q20 q160 _
       (Tropic.spot_intro q19 q196 6 q160 65 rfl rfl) _ _ (@Tropic.spot_intro q19 q196 7 _ 65 rfl rfl) (@Tropic.Step.cost_lb q19 q160) q167 (Tropic.Mag.twoMark q19 q198)) _ (@Tropic.Mag.marked q19 q196 q198 q175 _ q197
       (@Tropic.Mag.rightMark q19 q198 q160 q175 (Tropic.Mag.rootMark q19 q198)))) _ (Tropic.Mag.plus _ _ _ _ q199 _ q298) :); have q365 := (fun (q316 : ¬Tropic.Cmp q19 q20 q4 q158) => have q351 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
       (Tropic.X.D.small _ true _ true _ _ q345 q316) q350 :); have q359 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q229 q354) q351 q358 :); have q363 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.scale _ _ _ _ _ _ _ _ q336 q342) q359 q362 :); have q364 := (Tropic.X.D.donePos _ _ _ _ q363 (Tropic.X.NF.atom q19 q4) :); (Tropic.Step.promo_sign _ _ _ _ q220 q364 :) :); have q367 := (fun
       (q315 : ¬Tropic.Good q19 false false q144) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q365) q235 (Tropic.Op.minComp q19 q4 q157 q315) :); have q368 := (Tropic.Step.prod_right _ q5 _ q195 rfl
       (Classical.byContradiction q367) :); have q375 := (Tropic.X.D.good _ _ q191 _ _ _ q374 (Tropic.Step.of_zero _ _ false q368) :); have q431 := (fun (q429 : ¬Tropic.Good q19 true false q13) => Tropic.Step.promo_sign _ _ _ _
       (Classical.byContradiction q289) (Tropic.Step.sign_cover _ _ q429) :); have q432 := (Tropic.Step.prod_sign _ _ q422 q423 rfl _ false (Classical.byContradiction q431) (Tropic.Op.maxX q19 q13 q161) :);
       have q442 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q375 q383) (Tropic.X.D.good _ _ q191 false _ _ q428 q432) q441 :); have q464 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ q301 q305 q314) q442 q463 :); have q472 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q233) :); have q473 := (Tropic.Step.prod_sign _ _ _ _ rfl false true (Tropic.Op.maxX q19 x q3)
       (Tropic.Step.sign_cover _ _ q472) :); have q480 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q191 true _ _ q471 q473) q479 :); have q499 := (Tropic.X.D.plus _ _ _ _ _ _ q480
       (Tropic.X.D.good _ _ q191 false _ _ q494 q497) q498 :); have q502 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q19 q196 q198 _ (@Tropic.Mag.ofMul q19 q196 x _ (Tropic.spot_intro q19 q196 9 x 65 rfl rfl) q175 _
       (Tropic.spot_intro q19 q196 1 q175 65 rfl rfl) q192 _ (@Tropic.spot_intro q19 q196 12 q192 65 rfl rfl) rfl (@Tropic.Step.prod_nz q19 x q175 q192 rfl (Tropic.Step.cmp_link _ q20 _ _ q259 q235) (Tropic.Step.cmp_z _ _ _ _ q190)))) _
       (Tropic.Mag.ofUnit _ _ q198 _ q207) :); have q554 := (Tropic.Step.prod_nz q19 q5 q5 q191 rfl (Tropic.Step.cmp_link _ q20 _ _ q234 q235) (Tropic.Step.cmp_link _ q20 _ _ q234 q235) :); have q567 := (fun
       (q558 : ¬Tropic.Cmp q19 q20 q13 x) => have q559 := (Tropic.X.D.small q19 true q13 false x q45 (Tropic.X.NF.atom q19 x) q558 :); have q565 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q559 q563 q564) q280 q424 :);
       (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q289) q565 :) :); have q568 := (Tropic.Mag.weak q19 q196 q198 q20 q13 (Tropic.Pack.spot (Nat.pow 65 13)) (Tropic.spot_intro q19 q196 13 q13 65 rfl rfl) x (Tropic.Pack.spot
       (Nat.pow 65 9)) (Tropic.spot_intro q19 q196 9 x 65 rfl rfl) (Classical.byContradiction q567) q291 (Tropic.Mag.twoMark q19 q198) :); have q573 := (fun (q297 : Tropic.Cmp q19 q20 x q4) => have q507 := (fun
       (q500 : Tropic.Cmp q19 q20 q191 q192) => have q503 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q19 q196 q198 _ q258 _ (@Tropic.Mag.times q19 q196 q198 _ q295 2)) _ (@Tropic.Mag.plus q19 q196 q198 _
       (@Tropic.Mag.weak q19 q196 q198 q20 q191 _ (Tropic.spot_intro q19 q196 11 q191 65 rfl rfl) q192 _ (@Tropic.spot_intro q19 q196 12 q192 65 rfl rfl) q500 (@Tropic.Step.prod_nz q19 q5 q5 q191 rfl
       (Tropic.Step.cmp_link _ q20 _ _ q234 q235) (Tropic.Step.cmp_link _ q20 _ _ q234 q235)) (Tropic.Mag.twoMark q19 q198)) _ (@Tropic.Mag.weak q19 q196 q198 q20 x _ (Tropic.spot_intro q19 q196 9 x 65 rfl rfl) q4 _
       (Tropic.spot_intro q19 q196 8 q4 65 rfl rfl) q297 (Tropic.Step.cmp_link _ q20 _ _ q259 q235) (Tropic.Mag.twoMark q19 q198))) :); have q504 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q298 _ q502) _ q503 :);
       have q505 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q19 q196 0 q176 65 rfl rfl) _ _ (Tropic.spot_intro q19 q196 3 q169 65 rfl rfl) q177 q188 _ (Tropic.Mag.plus _ _ _ _ q501 _ q504) (@Tropic.checked q19 q196 _ 65 rfl
       (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q203 q505) :) :); have q553 := (fun (q300 : ¬Tropic.Cmp q19 q20 q191 q193) => have q517 := (Tropic.X.D.negate _ _ _ _ _
       (Tropic.X.D.small _ true _ true _ _ q513 q300) q516 :); have q523 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.small _ true _ false _ _ q509 q507) q517 q522 :); have q547 := (Tropic.X.D.plus _ _ _ _ _ _ q464
       (Tropic.X.D.plus _ _ _ _ _ _ q499 q523 q533) q546 :); have q550 := (Tropic.X.D.doneNeg q19 true q191 q89 q30 q547 q549 q108 :); have q551 := (Tropic.Step.sign_zero _ _ (Tropic.Step.square q19 q5 q191 rfl) q550 :);
       (Tropic.Step.prod_nz q19 q5 q5 q191 (@Eq.refl (NSA.Obj.El q2) q191) (Tropic.Step.cmp_link _ q20 _ _ q234 q235) (Tropic.Step.cmp_link _ q20 _ _ q234 q235) q551 :) :); have q555 := (Tropic.Mag.weak q19 q196 q198 q20 q191
       (Tropic.Pack.spot (Nat.pow 65 11)) (Tropic.spot_intro q19 q196 11 q191 65 rfl rfl) q193 (Tropic.Pack.spot (Nat.pow 65 14)) (Tropic.spot_intro q19 q196 14 q193 65 rfl rfl) (Classical.byContradiction q553) q554
       (Tropic.Mag.twoMark q19 q198) :); have q556 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q19 q196 q198 _ q295 2) _ q555 :); have q557 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q19 q196 9 x 65 rfl rfl) _ _
       (Tropic.spot_intro q19 q196 8 q4 65 rfl rfl) q297 (Tropic.Step.cmp_link _ q20 _ _ q259 q235) (Tropic.Mag.twoMark q19 q198) :); have q569 := (Tropic.Mag.plus _ _ _ _ q556 _ (Tropic.Mag.plus _ _ _ _ q557 _ q568) :);
       have q570 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q225 _ q299) _ (Tropic.Mag.plus _ _ _ _ q294 _ q569) :); have q571 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q19 q196 0 q176 65 rfl rfl) _ _
       (Tropic.spot_intro q19 q196 3 q169 65 rfl rfl) q177 q188 _ q570 (@Tropic.checked q19 q196 _ 65 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q203 q571) :) :);
       have q574 := (Tropic.X.D.small q19 true x false q4 q147 (Tropic.X.NF.atom q19 q4) q573 :); have q575 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q367) :); have q578 := (Tropic.X.D.negate _ _ _ _ _
       (Tropic.X.D.good _ _ x _ _ _ q150 q575) q577 :); have q590 := (fun (q296 : ¬Tropic.Promo q19 false x q6) => have q584 := (Tropic.X.D.plus _ _ _ _ _ _ q578 (Tropic.X.D.lack _ _ _ _ _ q57 q296) q583 :);
       have q587 := (Tropic.X.D.plus q19 true x q147 q581 q45 q574 q584 q586 :); have q588 := (Tropic.X.D.donePos _ _ _ _ q587 (Tropic.X.NF.atom q19 x) :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q254) q588 :) :);
       have q591 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q590) :); have q592 := (Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q19 q196 9 x 65 rfl rfl) _ _ (Tropic.spot_intro q19 q196 15 q6 65 rfl rfl) q591
       (Tropic.Step.cmp_link _ q20 _ _ q259 q235) (Tropic.Mag.twoMark q19 q198) :); have q594 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q590) :); have q595 := (Tropic.Step.prod_sign q19 q5 q6 q194 rfl true true
       (Tropic.Step.sign_cover _ _ q472) (Tropic.Step.sign_cover _ _ q594) :); have q665 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (@Tropic.X.D.good q19 _ q194 _ q423 _ q428 q432) q664 :); have q691 := (fun
       (q686 : Tropic.Cmp q19 q20 q194 q192) => have q687 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q19 q196 q198 _ q258 _ q295) _ (@Tropic.Mag.plus q19 q196 q198 _ q592 _ (@Tropic.Mag.weak q19 q196 q198 q20 q194 _
       (Tropic.spot_intro q19 q196 16 q194 65 rfl rfl) q192 _ (@Tropic.spot_intro q19 q196 12 q192 65 rfl rfl) q686 q240 (Tropic.Mag.twoMark q19 q198))) :); have q688 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.plus q19 q196 q198 _ q242 _ q502) _ q687 :); have q689 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q19 q196 0 q176 65 rfl rfl) _ _ (Tropic.spot_intro q19 q196 3 q169 65 rfl rfl) q177 q188 _
       (Tropic.Mag.plus _ _ _ _ q501 _ q688) (@Tropic.checked q19 q196 _ 65 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q203 q689) :) :); have q693 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
       (Tropic.X.D.small _ true _ false _ _ q509 q691) q692 :); have q728 := (fun (q593 : ¬Tropic.Cmp q19 q20 q194 q193) => have q699 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q513 q593) q698 :);
       have q712 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q665 q676 q685) (Tropic.X.D.plus _ _ _ _ _ _ q693 q699 q703) q711 :); have q726 := (Tropic.X.D.doneNeg _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ q642 q712 q718) q723 q725 :); (Tropic.Step.prod_nz q19 q5 q6 q194 (@Eq.refl (NSA.Obj.El q2) q194) (Tropic.Step.cmp_link _ q20 _ _ q234 q235) q239 (Tropic.Step.sign_zero _ _ q595 q726) :) :);
       have q729 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q19 q196 16 q194 65 rfl rfl) _ _ (Tropic.spot_intro q19 q196 14 q193 65 rfl rfl) (Classical.byContradiction q728) q240 (Tropic.Mag.twoMark q19 q198) :);
       have q730 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q295 _ q592) _ (Tropic.Mag.plus _ _ _ _ q568 _ q729) :); have q731 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q225 _ q243) _
       (Tropic.Mag.plus _ _ _ _ q294 _ q730) :); have q732 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q19 q196 0 q176 65 rfl rfl) _ _ (Tropic.spot_intro q19 q196 3 q169 65 rfl rfl) q177 q188 _ q731
       (@Tropic.checked q19 q196 _ 65 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q203 q732) :) :); have q735 := (Tropic.X.D.lack q19 q170 false q4 q147 (Tropic.X.NF.atom q19 q4) q734 :);
       have q739 := (Tropic.X.D.plus _ _ _ _ _ _ q219 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q735 q736) q738 :); have q820 := (fun (q168 : ¬Tropic.Cmp q19 q20 q170 q154) => have q801 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
       (Tropic.X.D.small _ true _ true _ _ q335 q168) q800 :); have q814 := (Tropic.X.D.plus _ _ _ _ _ _ q739 (Tropic.X.D.plus _ _ _ _ _ _ q801 q794 q808) q813 :); have q818 := (Tropic.Step.sign_zero _ _ q184
       (Tropic.X.D.doneNeg _ _ _ _ _ q814 q817 q815) :); (Tropic.Step.prod_nz q19 q162 q169 q170 (@Eq.refl (NSA.Obj.El q2) q170) q173 (Tropic.Step.cmp_z _ _ _ _ q177) q818 :) :); have q821 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q820) q205 :); have q826 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q19 q196 5 q170 65 rfl rfl) _ _ (Tropic.spot_intro q19 q196 17 q154 65 rfl rfl) (Classical.byContradiction q820) q205
       (Tropic.Mag.twoMark q19 q198) :); have q872 := (Tropic.X.D.plus _ _ _ _ _ _ q861 (@Tropic.X.D.good q19 _ q11 _ q21 _ q107 (Classical.byContradiction q304)) q871 :); have q899 := (fun (q897 : ¬Tropic.Good q19 false false q465) =>
       Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q820) q205 (Tropic.Op.maxComp q19 x q3 q897) :); have q901 := (Tropic.Step.prod_left _ _ _ _ q900 (Classical.byContradiction q899) :);
       have q902 := (Tropic.X.D.good _ _ q11 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q249 q249 q896) (Tropic.Step.of_zero _ _ true q901) :); have q938 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q902 q905) q928 q937 :);
       have q1032 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (@Tropic.X.D.good q19 _ q195 _ q21 _ q107 (Classical.byContradiction q304)) q617 :); have q1033 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.scale _ _ _ _ _ _ _ _ q1021 q666) q1032 q1031 :); have q1043 := (Tropic.Step.prod_right _ x _ q1036 rfl (Classical.byContradiction q899) :); have q1044 := (Tropic.X.D.good _ _ q195 _ _ _ q1042
       (Tropic.Step.of_zero _ _ true q1043) :); have q1047 := (Tropic.X.D.negate q19 true q195 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q86 q1039) q889 q1044 q1046 :); have q1186 := (Tropic.X.D.plus _ _ _ _ _ _
       (@Tropic.X.D.negate q19 _ q195 _ _ (@Tropic.X.D.good q19 _ q195 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q249 q249 q896) (Tropic.Step.of_zero _ _ true q901)) q905) q1168 q1185 :); have q1281 := (fun
       (q822 : Tropic.Promo q19 true q154 x) => have q827 := (Tropic.Step.cmp_link _ q20 _ _ (Tropic.Step.promo_cmp _ _ _ _ q822) q821 :); have q829 := (Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q19 q196 17 q154 65 rfl rfl) _ _
       (Tropic.spot_intro q19 q196 9 x 65 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q822) q821 (Tropic.Mag.twoMark q19 q198) :); have q835 := (fun (q825 : Tropic.Cmp q19 q20 x q175) => have q828 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q19 q196 9 x 65 rfl rfl) _ _ (Tropic.spot_intro q19 q196 1 q175 65 rfl rfl) q825 q827 (Tropic.Mag.twoMark q19 q198) :); have q830 := (Tropic.Mag.plus _ _ _ _ q826 _ (Tropic.Mag.plus _ _ _ _ q828 _ q829) :);
       have q831 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q19 q196 q198 _ q199 _ (Tropic.Mag.ofUnit _ _ q198 _ q207)) _ q830 :); have q832 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q256 _ q257) _ q831 :);
       have q833 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q19 q196 0 q176 65 rfl rfl) _ _ (Tropic.spot_intro q19 q196 3 q169 65 rfl rfl) q177 q188 _ q832 (@Tropic.checked q19 q196 _ 65 rfl (@Eq.refl Bool true)) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q203 q833) :) :); have q836 := (Tropic.X.D.small q19 true x true q175 q269 (Tropic.X.NF.atom q19 q175) q835 :); have q859 := (fun (q824 : ¬Tropic.Cmp q19 q20 x q10) =>
       have q848 := (Tropic.X.D.small q19 true x true q10 q71 (Tropic.X.NF.atom q19 q10) q824 :); have q854 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate q19 true x q71 q850 q848 q849) q847 q853 :);
       have q857 := (Tropic.X.D.plus q19 true x q274 q844 q278 (Tropic.X.D.negate _ _ _ _ _ q836 q271) q854 q856 :); have q858 := (Tropic.X.D.doneNeg _ _ _ _ _ q857 (Tropic.X.NF.atom q19 x) q247 :);
       (Tropic.Step.promo_sign _ _ _ _ q822 q858 :) :); have q860 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q859) q827 :); have q957 := (fun (q823 : ¬Tropic.Cmp q19 q20 q11 q145) =>
       have q877 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q151 q823) q876 :); have q954 := (Tropic.X.D.plus q19 true q11 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q869 q50) q953 q101 q872
       (Tropic.X.D.plus _ _ _ _ _ _ q877 q938 q948) q952 :); have q955 := (Tropic.Step.sign_zero _ _ q67 (Tropic.X.D.doneNeg _ _ _ _ _ q954 q74 q99) :); (Tropic.Step.prod_nz q19 q10 q10 q11 (Tropic.Op.powTwo q19 q10) q860 q860 q955 :) :);
       have q958 := (Tropic.Step.prod_nz q19 q10 q10 q11 (Tropic.Op.powTwo q19 q10) q860 q860 :); have q994 := (Tropic.Mag.ofMul q19 q196 q10 (Tropic.Pack.spot (Nat.pow 65 20)) (Tropic.spot_intro q19 q196 20 q10 65 rfl rfl) q10
       (Tropic.Pack.spot (Nat.pow 65 20)) (Tropic.spot_intro q19 q196 20 q10 65 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 65 21)) (Tropic.spot_intro q19 q196 21 q11 65 rfl rfl) (Tropic.Op.powTwo q19 q10) q958 :);
       have q995 := (Tropic.Mag.negUnit q19 q196 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 20)) (Tropic.Pack.spot (Nat.pow 65 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 21)))) q994 :);
       have q996 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q993 2) _ (Tropic.Mag.ofUnit _ _ q198 _ q995) :); have q997 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q19 q196 q198 _ (@Tropic.Mag.times q19 q196 q198 _
       (Tropic.Mag.ofUnit _ _ q198 _ q204) 2) _ (@Tropic.Mag.times q19 q196 q198 _ (Tropic.Mag.ofUnit _ _ q198 _ q221) 2)) _ q996 :); have q1002 := (Tropic.Mag.plus _ _ _ _ q997 _ (Tropic.Mag.plus _ _ _ _ q998 _ q1001) :);
       have q1008 := (fun (q1005 : Tropic.Good q19 false false q144) => have q1006 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q145) q1005 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q957) q958 q1006 :) :);
       have q1012 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q19 q196 q198 _ (@Tropic.Mag.ofMul q19 q196 x _ (Tropic.spot_intro q19 q196 9 x 65 rfl rfl) q175 _ (Tropic.spot_intro q19 q196 1 q175 65 rfl rfl) q192 _
       (@Tropic.spot_intro q19 q196 12 q192 65 rfl rfl) rfl (@Tropic.Step.prod_nz q19 x q175 q192 rfl q827 (Tropic.Step.cmp_z _ _ _ _ q190)))) 2 :); have q1013 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q19 q196 q198 _
       (@Tropic.Mag.ofMul q19 q196 q144 _ (Tropic.spot_intro q19 q196 22 q144 65 rfl rfl) q144 _ (Tropic.spot_intro q19 q196 22 q144 65 rfl rfl) q145 _ (@Tropic.spot_intro q19 q196 24 q145 65 (@Eq.refl (NSA.Obj.El q2) q145) rfl) (@Eq.refl
       (NSA.Obj.El q2) q145) (@Tropic.Step.cmp_link q19 q20 q11 q145 (Classical.byContradiction q957) q958))) _ q1012 :); have q1015 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q19 q196 21 q11 65 rfl rfl) _ _
       (Tropic.spot_intro q19 q196 24 q145 65 rfl rfl) (Classical.byContradiction q957) q958 (Tropic.Mag.twoMark q19 q198) :); have q1063 := (fun (q1061 : ¬Tropic.Good q19 true false x) => Tropic.Step.promo_sign _ _ _ _ q822
       (Tropic.Step.sign_cover _ _ q1061) :); have q1064 := (Tropic.Step.prod_sign _ _ q1058 q1059 rfl _ false (Classical.byContradiction q1063) (Tropic.Op.maxX q19 q9 q161) :); have q1072 := (Tropic.X.D.plus _ _ _ _ _ _ q1047
       (Tropic.X.D.good _ _ q195 false _ _ q1060 q1064) q1071 :); have q1091 := (Tropic.X.D.plus _ _ _ _ _ _ q1033 (Tropic.X.D.plus _ _ _ _ _ _ q1035 q1072 q1075) q1090 :); have q1193 := (Tropic.Step.prod_sign _ _ _ q1192 rfl _ _
       (Classical.byContradiction q1063) q1191 :); have q1198 := (fun (q1189 : ¬Tropic.Good q19 false false q1058) => have q1194 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q19 _ q10 _ _ q71 (@Tropic.X.NF.sub q19 q10 q161 _ q71 _ q71
       (@Tropic.Op.subRow q19 q10 q161) (Tropic.X.NF.atom q19 q10) (@Eq.refl (NSA.Obj.El q2) q161) q843) (@Tropic.Step.of_zero q19 _ _ (@Tropic.Op.maxComp q19 q9 q161 q1189))) q849 :); have q1195 := (Tropic.X.D.doneNeg _ _ _ _ _ q1194
       (Tropic.X.NF.atom q19 q10) q851 :); have q1196 := (Tropic.Step.prod_sign _ _ _ q1192 rfl _ _ (Classical.byContradiction q1063) q1195 :); (Tropic.Step.prod_nz _ x q10 _ (@Eq.refl (NSA.Obj.El q2) q1192) q827 q860
       (Tropic.Step.sign_zero _ _ q1193 q1196) :) :); have q1200 := (Tropic.Step.prod_right _ q175 _ q1199 rfl (Classical.byContradiction q1198) :); have q1204 := (Tropic.X.D.good _ _ q195 _ _ _ q1203
       (Tropic.Step.of_zero _ _ true q1200) :); have q1217 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q1204 q1209) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q1210 q1145) q1216 :); have q1259 := (fun
       (q992 : Tropic.Promo q19 true q156 q5) => have q1004 := (Tropic.Step.cmp_link _ q20 _ _ (Tropic.Step.promo_cmp _ _ _ _ q992) q991 :); have q1009 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q19 q196 10 q5 65 rfl rfl) _ _
       (Tropic.spot_intro q19 q196 22 q144 65 rfl rfl) _ _ (Tropic.spot_intro q19 q196 23 q195 65 rfl rfl) rfl (Tropic.Step.prod_nz _ q5 _ q195 rfl q1004 q1008) :); have q1010 := (Tropic.Mag.ofUnit _ _ q198 _
       (Tropic.Mag.negUnit _ _ _ q1009) :); have q1011 := (Tropic.Mag.plus _ _ _ _ q1003 _ (Tropic.Mag.times _ _ _ _ q1010 2) :); have q1014 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q19 q196 q198 _
       (@Tropic.Mag.weak q19 q196 q198 q20 q169 _ (Tropic.spot_intro q19 q196 3 q169 65 rfl rfl) q155 _ (@Tropic.spot_intro q19 q196 18 q155 65 rfl rfl) (Classical.byContradiction q989) (Tropic.Step.cmp_z _ _ _ _ q177)
       (Tropic.Mag.twoMark q19 q198)) 2) _ (@Tropic.Mag.times q19 q196 q198 _ (@Tropic.Mag.weak q19 q196 q198 q20 q156 _ (@Tropic.spot_intro q19 q196 19 q156 65 (@Eq.refl (NSA.Obj.El q2) q156) rfl) q5 _
       (Tropic.spot_intro q19 q196 10 q5 65 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q992) q991 (Tropic.Mag.twoMark q19 q198)) 2) :); have q1019 := (fun (q1017 : ¬Tropic.Good q19 true false q5) => Tropic.Step.promo_sign _ _ _ _ q992
       (Tropic.Step.sign_cover _ _ q1017) :); have q1020 := (Tropic.Step.prod_sign _ _ q144 q195 rfl _ false (Classical.byContradiction q1019) (Tropic.Op.minX q19 q4 q157) :); have q1252 := (fun (q1016 : ¬Tropic.Cmp q19 q20 q195 q192) =>
       have q1188 := (Tropic.X.D.negate q19 true q195 q701 q403 (Tropic.X.D.small _ true _ true _ _ q509 q1016) q1187 :); have q1235 := (Tropic.X.D.plus _ _ _ _ _ _ q1186 (Tropic.X.D.plus _ _ _ _ _ _ q1188 q1217 q1221) q1234 :);
       have q1250 := (Tropic.X.D.doneNeg q19 true q195 q1246 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q19) q89 q371) (Tropic.X.D.plus _ _ _ _ _ _ q1091 q1235 q1247) q374 q1249 :); (Tropic.Step.prod_nz _ q5 _ _ rfl q1004 q1008
       (Tropic.Step.sign_zero _ _ q1020 q1250) :) :); have q1253 := (Tropic.Mag.weak q19 q196 q198 q20 q195 (Tropic.Pack.spot (Nat.pow 65 23)) (Tropic.spot_intro q19 q196 23 q195 65 rfl rfl) q192 (Tropic.Pack.spot (Nat.pow 65 12))
       (Tropic.spot_intro q19 q196 12 q192 65 rfl rfl) (Classical.byContradiction q1252) (Tropic.Step.prod_nz _ q5 _ q195 rfl q1004 q1008) (Tropic.Mag.twoMark q19 q198) :); have q1254 := (Tropic.Mag.plus _ _ _ _ q1015 _
       (Tropic.Mag.times _ _ _ _ q1253 2) :); have q1255 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q19 q196 q198 _ (@Tropic.Mag.weak q19 q196 q198 q20 x _ (Tropic.spot_intro q19 q196 9 x 65 rfl rfl) q10 _
       (Tropic.spot_intro q19 q196 20 q10 65 rfl rfl) (Classical.byContradiction q859) q827 (Tropic.Mag.twoMark q19 q198)) 2) _ q1254 :); have q1256 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1011 _ q1013) _
       (Tropic.Mag.plus _ _ _ _ q1014 _ q1255) :); have q1257 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q19 q196 0 q176 65 rfl rfl) _ _ (Tropic.spot_intro q19 q196 3 q169 65 rfl rfl) q177 q188 _
       (Tropic.Mag.plus _ _ _ _ q1002 _ q1256) (@Tropic.checked q19 q196 _ 65 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q203 q1257) :) :); have q1260 := (Tropic.X.D.lack q19 q156 true q5 q227
       (Tropic.X.NF.atom q19 q5) q1259 :); have q1276 := (fun (q960 : ¬Tropic.Cmp q19 q20 q156 q158) => have q1266 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q345 q960) q1265 :);
       have q1270 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q1260 q1261) q1266 q1269 :); have q1272 := (Tropic.Step.prod_sign _ _ _ q1271 rfl _ _ (Tropic.X.D.doneNeg _ _ _ _ _ q1270 q326 q802)
       (Classical.byContradiction q562) :); (Tropic.Step.prod_nz _ q156 q175 _ (@Eq.refl (NSA.Obj.El q2) q1271) q991 (Tropic.Step.cmp_z _ _ _ _ q190) (Tropic.Step.sign_zero _ _ q1274 q1272) :) :); have q1278 := (fun
       (q959 : ¬Tropic.Good q19 false false q144) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1276) q991 (Tropic.Op.minComp q19 q4 q157 q959) :); have q1279 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q145)
       (Classical.byContradiction q1278) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q957) q958 q1279 :) :); have q1282 := (Tropic.X.D.lack q19 q154 true x q45 (Tropic.X.NF.atom q19 x) q1281 :);
       have q1289 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q899) :); have q1293 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q154 _ _ _ q249 q1289) q1292 :); have q1294 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.scale _ _ _ _ _ _ _ _ q1282 q1284) q1293 q1288 :); have q1314 := (fun (q153 : ¬Tropic.Cmp q19 q20 q154 q158) => have q1297 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q345 q153) q1296 :);
       have q1306 := (Tropic.X.D.plus _ _ _ _ _ _ q1294 (Tropic.X.D.plus _ _ _ _ _ _ q1295 q1297 q1301) q1305 :); have q1309 := (Tropic.X.D.doneNeg q19 true q154 q1304 (@Cash.Proof.node (NSA.Obj.El q2)
       (Tropic.X.NF.setup q19) q329 q147) q1306 q335 q1308 :); have q1311 := (Tropic.Step.prod_sign _ _ _ q1310 rfl _ _ (@Iff.mp _ _ (@Tropic.Step.inv_good q19 q160 q162 rfl _ _) (Classical.byContradiction q180)) q1309 :);
       (Tropic.Step.prod_nz q19 q160 q154 q1310 (@Eq.refl (NSA.Obj.El q2) q1310) q167 q821 (Tropic.Step.sign_zero _ _ q1312 q1311) :) :); have q1316 := (fun (q152 : ¬Tropic.Good q19 false false q144) => Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q1314) q821 (Tropic.Op.minComp q19 q4 q157 q152) :); have q1317 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q145) (Classical.byContradiction q1316) :);
       have q1318 := (Tropic.X.D.good _ _ q7 _ _ _ q151 (Tropic.Step.of_zero _ _ true q1317) :); have q1319 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q1318 q876) (@Tropic.X.D.plus q19 _ q7 _ _ _
       (@Tropic.X.D.negate q19 _ q7 _ _ (@Tropic.X.D.good q19 _ q7 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q249 q249 q896) (Tropic.Step.of_zero _ _ true q901)) q905) (@Tropic.X.D.scale q19 _ q7 _ 2 0 _ _
       (@Tropic.X.D.good q19 _ q7 _ _ _ q914 q915) q927) q937) q948 :); have q1322 := (Tropic.X.D.doneNeg q19 true q7 q953 q59 q1319 q58 q1321 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q119) q122 (Tropic.Step.sign_zero _ _ q123 q1322) :)
     exact Classical.byContradiction q1324)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := Ray.d2 (X z full) (trim z)
   let q6 := smoke (X z full) spark
   let q7 := Tropic.Step.one q4
   let q8 := Tropic.Op.sub q4 q5 q6
   let q9 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q7) (Tropic.fork q4 2 (fun h => q5) fun h => q8) }
   have q11 := @Iff.mp _ (Tropic.Good q4 true true q8) (Tropic.Op.leSub q4 q5 q6) h
   have q12 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q4 q9 3 q8 7 rfl rfl) q11
   have q18 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.res G (Q 509300000)) q7 q6) (@Iff.refl _) (@smoke_spark _ _ _ _ _ qi2 qi3 qi4 pos z full)
   have q19 := @Ray.d2_nonneg G κ C (room T pos) (X z full) (trim z)
   have q26 := Tropic.Mag.rootMark q4 (Scale.res G (Q 509300000))
   have q28 := Tropic.Mag.twoMark q4 (Scale.res G (Q 509300000))
   have q30 := Tropic.checked q4 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have q32 := fun (q1 : ¬Ray.Near (ruby G) (X z full) (trim z)) => have q17 := (fun (q16 : ¬Tropic.Cmp q4 (Scale.res G (Q 509300000)) q7 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q16) :); have q21 := (fun (q15 : Tropic.Good q4 true true q5) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q17) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Step.sign_zero q4 q5 q19 q15) :); have q23 := (fun (q2 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q5 q6) =>
     have q10 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q9 0 q6 7 rfl rfl) q2 :); have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q10 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 7 3))) q12 :); have q14 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q5 _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) q6 _ (@Tropic.spot_intro q4 _ 0 q6 7 rfl rfl) q5 _
     (@Tropic.spot_intro q4 _ 2 q5 7 rfl rfl) (@Tropic.Op.subRow q4 q5 q6))) _ q13 :); (Tropic.Lin.finish q4 q9 true q5 true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro q4 _ 2 q5 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 3))))) q14 0 (@Tropic.checked q4 q9 _ 7 rfl rfl) q21 :) :); have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q17) (Tropic.Step.cmp_z _ _ _ _ q18) :);
     have q25 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q24 :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q9 1 q7 7 rfl rfl) _ _ (Tropic.spot_intro q4 q9 2 q5 7 rfl rfl)
     (Classical.byContradiction q17) (Tropic.Step.cmp_z _ _ _ _ q18) q26 :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q9 2 q5 7 rfl rfl) _ _ (Tropic.spot_intro q4 q9 0 q6 7 rfl rfl)
     (Classical.byContradiction q23) q24 q28 :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q9 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q4 q9 1 q7 7 rfl rfl) q18 q25 _ (Tropic.Mag.plus _ _ _ _ q27 _ q29) q30 :);
     (Tropic.Mag.finish _ _ q31 :)
   exact Classical.byContradiction q32)
