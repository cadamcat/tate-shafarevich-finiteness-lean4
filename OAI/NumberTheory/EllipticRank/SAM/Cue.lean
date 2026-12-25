-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Tremolo
public import OAI.NumberTheory.EllipticRank.SAM.Phase

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open scoped Clock
open Keys Flag
variable {c : Clock G} {I D A : NSA.Obj.{0}} {X Z : C.Obj}
variable {m k : ℕˢ} [G.Small (HFin m)] [G.Small (HFin k)]

variable [Testable A] [Nonempty A]

/-- Interval payout for m rows. Expected rank covers expected
intersection with a random interval ending at i, through budget b
and negligible error. -/
def Cue (r : Rig I D c X Z) (k : ℕˢ) [G.Small (HFin k)]
    (T : A ⟶ᵢ Choir I D m) (p : ℝˢ) (b : G.R) :=
  ∀ U : (Stage X k).Sub, (r.u.pack k).Stable U → ∀ i,
    rexpect (cool p m i) (fun j => (band X j i ⊓ U).dim) -
      ravg (fun a => ((r.run k (T a)).image U).dim) ≤ₐ[c.d] b

/-- Uniform over compatible instances. -/
def Ticketed (V : C.Obj) (P : ℝˢ) (ε : G.R) (T : Draw c (Choir I D m)) :=
  ∀ (k : ℕˢ) [G.Small (HFin k)], k < c.M →
    ∀ {X Z : C.Obj}, Embeds (Stage X k) V →
    ∀ (r : Rig I D c X Z) {p h}, r.Laser P p h →
      Cue r k T.read p (G.res m * (h+ε))

namespace Rig
variable (r : Rig I D c X Z)

/-- Interval payout debt at a flag (concave). -/
def tip (p : ℝˢ) (i : Stop k) (M : Choir I D m) (F : (Stage X k).Flag) :=
  rexpect (cool p m i) (fun j => F.moment (band X j i)) - fill (r.run k M) F

theorem legal_tip : Legal (r.tip (k:=k) (m:=m)) := by unfold tip; exact fun I_1 => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun fun J_2 r_3 x_2 a => plot_fun fun J_3 r_4 x_3 a => Plot.app (Plot.app (Scale.legal_sub J_3)
                                                        (plot_reval (legal_auto (Stop k) J_3) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × FProb ρ.2) (fun ρ => FMeasure ρ.1.2) (fun ρ => ρ.2.toFMeasure) (Transfer.Prog.plot_push
                                                        ((_ : PUnit.{1}) × Type) (fun ρ => FProb ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Stop k)) J_3)
                                                        (Transfer.Prog.plot_read ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) × Fin (ρ.1.1.2 + 1)) (fun ρ => FProb (Fin (ρ.1.1.1.2 + 1))) (fun ρ => Cool.Std.flow ρ.1.1.2 ρ.1.2 ρ.2)
                                                        (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) (fun ρ => Fin (ρ.1.1.2 + 1)) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℕ)
                                                        (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) J_3) (Plot.app
                                                        (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (legal_auto m J_3))
                                                        (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))))) (plot_fun fun J r x a => Plot.app (Plot.app
                                                        (Plot.app (legal_moment J) (legal_auto (Stage X k) J)) (Plot.app (Plot.asLegal ‹Plot x_3› J) (Plot.app (legal_ieval_const r J) (plot_id J)))) (Plot.app (Plot.app
                                                        (legal_band X J) ‹Plot x›) (Plot.app (Plot.asLegal ‹Plot x_1› J) (Plot.app (legal_ieval_const r_3 J) (Plot.app (legal_ieval_const r_4 J) (Plot.app (legal_ieval_const r J)
                                                        (plot_id J))))))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_fill J_3) (legal_auto (Stage X k) J_3)) (legal_auto (Stage Z m) J_3)) (Plot.app (legal_run r k J_3) (Plot.app
  (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) ‹Plot x_3›)

variable (p : ℝˢ) (i : Stop k) (M : Choir I D m) (F H : (Stage X k).Flag)

theorem tip_mid :
    (r.tip p i M F + r.tip p i M H)/2 ≤ r.tip p i M (F.mid H) := by
  unfold tip
  (suffices q0 : ∀ (i_1 : NSA.Obj.El (Stop k)), (moment F (band X i_1 i) - fill (run r k M) F + (moment H (band X i_1 i) - fill (run r k M) H)) / 2 ≤ moment (mid F H) (band X i_1 i) - fill (run r k M) (mid F H) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      have q9 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Stop k)) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) (Stage X k) q1 :); have q5 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C
        (Stage X k)) F q1 :); have q6 := (Plot.app (Plot.app (@legal_moment G kx C q1) q4) q5 :); have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Stop k)) i q1 :); have q8 := (Plot.app (Plot.app (@legal_band _ kx C X _ qi2 q1) q3) q7 :);
        (Plot.app q6 q8 :)
      let q10 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q11 := @legal_fun (NSA.Obj.El (Stop k)) (fun x => Scale.R G) (internalSpace Dyn) q10 (instLawElInternalSpaceDyn (Stop k)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => moment F (band X i_1 i)) q9
      let q12 : ((NSA.Obj.El (Stop k) → Scale.R G) → Scale.R G) := rexpect (cool p m i)
      let q13 := HDist.measure (cool p m i)
      have q14 := @Scale.Small.testable _ _ (@instSmallStopOfHFin _ _ qi2)
      have q15 := @HMeasure.slim_of_testable _ q13 q14
      have q16 := @instModMassMeasure (Stop k) G (cool p m i)
      have q17 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Stop k)) q12 (instSummatorRElReval q13) (fun i_1 => moment F (band X i_1 i)) q11
      have q18 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q15) (fill (run r k M) F) rfl
      have q27 := fun (q19 : Probe) (q20 : NSA.Obj.El q19.obj → NSA.Obj.El (Stop k)) (q21 : Plot q20) => have q22 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) (Stage X k) q19 :); have q23 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C
        (Stage X k)) H q19 :); have q24 := (Plot.app (Plot.app (@legal_moment G kx C q19) q22) q23 :); have q25 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Stop k)) i q19 :); have q26 := (Plot.app (Plot.app
        (@legal_band _ kx C X _ qi2 q19) q21) q25 :); (Plot.app q24 q26 :)
      have q28 := @legal_fun (NSA.Obj.El (Stop k)) (fun x => Scale.R G) (internalSpace Dyn) q10 (instLawElInternalSpaceDyn (Stop k)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => moment H (band X i_1 i)) q27
      have q29 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Stop k)) q12 (instSummatorRElReval q13) (fun i_1 => moment H (band X i_1 i)) q28
      have q30 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q15) (fill (run r k M) H) rfl
      have q31 := Sums.add _ (Sums.sub _ q17 q18) (Sums.sub _ q29 q30)
      have q32 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q41 := fun (q33 : Probe) (q34 : NSA.Obj.El q33.obj → NSA.Obj.El (Stop k)) (q35 : Plot q34) => have q36 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) (Stage X k) q33 :); have q37 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C
        (Stage X k)) (mid F H) q33 :); have q38 := (Plot.app (Plot.app (@legal_moment G kx C q33) q36) q37 :); have q39 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Stop k)) i q33 :); have q40 := (Plot.app (Plot.app
        (@legal_band _ kx C X _ qi2 q33) q35) q39 :); (Plot.app q38 q40 :)
      have q42 := @legal_fun (NSA.Obj.El (Stop k)) (fun x => Scale.R G) (internalSpace Dyn) q10 (instLawElInternalSpaceDyn (Stop k)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => moment (mid F H) (band X i_1 i)) q41
      have q43 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Stop k)) q12 (instSummatorRElReval q13) (fun i_1 => moment (mid F H) (band X i_1 i)) q42
      have q44 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q15) (fill (run r k M) (mid F H)) rfl
      have q45 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q15 q16 _ (@instSupportSupp (Stop k) q13)
      have q46 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe q12 false) _ _ _ _ (Sums.div _ 2 q31) (Sums.sub _ q43 q44) True.intro q0)); intro j
  linarith only [moment_mid F H (band X j i),fill_mid (r.run k M) F H]

theorem tip_lip :
    r.tip p i M F - r.tip p i M H ≤ (3+3*(Stage X k).dim) * F.d H := by
  unfold tip
  (suffices q0 : ∀ (i_1 : NSA.Obj.El (Stop k)), moment F (band X i_1 i) - fill (run r k M) F - (moment H (band X i_1 i) - fill (run r k M) H) ≤ (3 + 3 * dim (Stage X k)) * d F H from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      have q9 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Stop k)) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) (Stage X k) q1 :); have q5 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C
        (Stage X k)) F q1 :); have q6 := (Plot.app (Plot.app (@legal_moment G kx C q1) q4) q5 :); have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Stop k)) i q1 :); have q8 := (Plot.app (Plot.app (@legal_band _ kx C X _ qi2 q1) q3) q7 :);
        (Plot.app q6 q8 :)
      have q10 := @legal_fun (NSA.Obj.El (Stop k)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Stop k)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => moment F
        (band X i_1 i)) q9
      let q11 := cool p m i
      let q12 := HDist.measure q11
      have q13 := @Scale.Small.testable _ _ (@instSmallStopOfHFin _ _ qi2)
      have q14 := @HMeasure.slim_of_testable _ q12 q13
      have q15 := @instModMassMeasure (Stop k) G q11
      have q16 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Stop k)) (rexpect q11) (instSummatorRElReval q12) (fun i_1 => moment F (band X i_1 i)) q10
      have q17 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q14) (fill (run r k M) F) rfl
      have q26 := fun (q18 : Probe) (q19 : NSA.Obj.El q18.obj → NSA.Obj.El (Stop k)) (q20 : Plot q19) => have q21 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) (Stage X k) q18 :); have q22 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C
        (Stage X k)) H q18 :); have q23 := (Plot.app (Plot.app (@legal_moment G kx C q18) q21) q22 :); have q24 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Stop k)) i q18 :); have q25 := (Plot.app (Plot.app
        (@legal_band _ kx C X _ qi2 q18) q20) q24 :); (Plot.app q23 q25 :)
      have q27 := @legal_fun (NSA.Obj.El (Stop k)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Stop k)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => moment H
        (band X i_1 i)) q26
      have q28 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Stop k)) (rexpect q11) (instSummatorRElReval q12) (fun i_1 => moment H (band X i_1 i)) q27
      have q29 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q14) (fill (run r k M) H) rfl
      have q30 := Sums.sub _ (Sums.sub _ q16 q17) (Sums.sub _ q28 q29)
      have q31 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q14 q15 _ (@instSupportSupp (Stop k) q12)
      have q32 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe (rexpect q11) false) _ _ _ _ q30 (@Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q14) _ rfl) True.intro q0)); intro j
  linarith only [abs_le.mp (moment_lip (band X j i) F H),
    abs_le.mp (fill_lip (r.run k M) F H)]

end Rig

variable {r : Rig I D c X Z} {p : ℝˢ} {b : G.R} {T : A ⟶ᵢ Choir I D m}

/-- Integrated payout bound. -/
theorem Cue.tip (pay : Cue r k T p b) (i : Stop k) {F}
    (oak : (r.u.pack k).Oak F) :
    ravg (fun a => r.tip p i (T a) F) ≤ₐ[c.d] b := by
  have e : (Piece.stair 1 G.mod_one b).integral = b := by simp [Piece.integral_stair]
  rw [←e]
  simp only [Rig.tip,ravg,fill_lift,moment]
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), ((reval (HDist.measure (HDist.unif A)) fun i_1 => (reval (HDist.measure (cool p m i)) fun i_2 => Sub.dim (band X i_2 i ⊓ F.cut t) - Sub.dim (band X i_2 i ⊓ cut 0 t)) - (Sub.dim (Hom.image
     (Rig.run r k (ieval T i_1)) (F.cut t)) - Sub.dim (Hom.image (Rig.run r k (ieval T i_1)) (cut 0 t)))) ≤ (if t ≤ 1 then b else 0) - if t ≤ 0 then b else 0) ∨ AlmostLE (Clock.d c) (reval (HDist.measure (HDist.unif A)) fun i_1 => (reval
     (HDist.measure (cool p m i)) fun i_2 => Sub.dim (band X i_2 i ⊓ F.cut t) - Sub.dim (band X i_2 i ⊓ cut 0 t)) - (Sub.dim (Hom.image (Rig.run r k (ieval T i_1)) (F.cut t)) - Sub.dim (Hom.image (Rig.run r k (ieval T i_1)) (cut 0 t))))
     ((if t ≤ 1 then b else 0) - if t ≤ 0 then b else 0) ∧ Grow (Scale.R.val (Clock.d c)) t 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      have q1 := @instHFiniteOfTestable _ qi3
      let q8 := Stage X k
      let q10 := C.zoneSpace
      let q16 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q19 := fun (q3 : NSA.Obj.El (Stop k)) => have q18 := (fun (q4 : Probe) => have q15 := (fun (q5 : Probe) (q6 : NSA.Obj.El (Arr q5.obj q4.obj)) (q7 : NSA.Obj.El q5.obj → Obj.Sub q8) (q9 : Plot q7) => have q11 := (@legal_auto _ _ _
        (@Obj.instAllLegal G kx C) q8 q5 :); have q12 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C q8) (band X q3 i) q5 :); have q13 := (Plot.app (Plot.app (@Sub.legal_inf G kx C q5) q11) q12 :); (Plot.app (Plot.app
        (@Sub.legal_dim G kx C q5) q11) (Plot.app q13 q9) :) :); (@plot_fun q4 (fun i => Obj.Sub q8) (fun i x => Scale.R G) q10 q16 (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 b => Sub.dim
        (band X q3 i ⊓ b)) q15 :) :); (lift_layer F _ q18 :)
      have q20 := @reval.congr_simp _ _ _ _ rfl (@instModMassMeasure (Stop k) G (cool p m i)) _ _ (funext q19)
      have q21 := @Scale.Small.testable _ _ (@instSmallStopOfHFin _ _ qi2)
      have q22 := @HMeasure.slim_of_testable _ (HDist.measure (cool p m i)) q21
      have q58 := @Sub.legal_dim G kx C
      have q59 := @legal_auto _ _ _ (@Obj.instAllLegal G kx C) q8
      have q60 := @Sub.legal_inf G kx C
      have q61 := @legal_auto _ _ _ (@Sub.instAllLegal G kx C q8)
      have q63 := fun (q23 : Probe) => have q57 := (fun (q24 : Probe) (q25 : NSA.Obj.El (Arr q24.obj q23.obj)) (q26 : NSA.Obj.El q24.obj → NSA.Obj.El (Stop k)) (q27 : Plot q26) => have q28 := (@legal_auto _ _ _
        (@Obj.instAllLegal G kx C) q8 q24 :); have q29 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C q8) F q24 :); have q30 := (Plot.app (Plot.app (@legal_density G kx C q24) q28) q29 :); have q41 := (fun (q31 : Probe) (q32 : NSA.Obj.El
        (Arr q31.obj q24.obj)) (q33 : NSA.Obj.El q31.obj → Obj.Sub q8) (q34 : Plot q33) => have q35 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) q8 q31 :); have q36 := (Plot.app (@legal_ieval_const q31.obj q24.obj q32 q31)
        (plot_id q31) :); have q37 := (Plot.app (@legal_band _ kx C X _ qi2 q31) (Plot.app (Plot.asLegal q27 q31) q36) :); have q38 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Stop k)) i q31 :); have q39 := (Plot.app (Plot.app
        (@Sub.legal_inf G kx C q31) q35) (Plot.app q37 q38) :); (Plot.app (Plot.app (@Sub.legal_dim G kx C q31) q35) (Plot.app q39 q34) :) :); have q42 := (@plot_fun q24 (fun i => Obj.Sub q8) (fun i x => Scale.R G) q10 q16 (fun i =>
        Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 b => Sub.dim (band X (q26 i_1) i ⊓ b)) q41 :); have q55 := (fun (q43 : NSA.Obj.El q24.obj) (q44 : Probe) => have q53 := (fun (q45 : Probe)
        (q46 : NSA.Obj.El (Arr q45.obj q44.obj)) (q47 : NSA.Obj.El q45.obj → Obj.Sub q8) (q48 : Plot q47) => have q49 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) q8 q45 :); have q50 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C q8)
        (band X (q26 q43) i) q45 :); have q51 := (Plot.app (Plot.app (@Sub.legal_inf G kx C q45) q49) q50 :); (Plot.app (Plot.app (@Sub.legal_dim G kx C q45) q49) (Plot.app q51 q48) :) :); (@plot_fun q44 (fun i => Obj.Sub q8) (fun i x =>
        Scale.R G) q10 q16 (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 b => Sub.dim (band X (q26 q43) i ⊓ b)) q53 :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q30 q42) q55
        (@plot_proof q24 _ q55) :) :); (@plot_fun q23 (fun i => NSA.Obj.El (Stop k)) (fun i x => Piece G) (internalSpace Dyn) Piece.space (fun i => instLawElInternalSpaceDyn (Stop k)) (fun i x => Piece.instLawSpace) (fun i_1 i_2 =>
                                          density F (fun b => Sub.dim (band X i_2 i ⊓ b)) fun I => plot_fun fun J r x a => Plot.app (Plot.app (q58 J) (q59 J)) (Plot.app (Plot.app (Plot.app (q60 J) (q59 J)) (q61 (band X i_2 i) J)) a)) q57 :)
      have q64 := @Piece.integral_mix _ _ _ (@instModMassMeasure (Stop k) G (cool p m i)) q22 _ q63
      have q65 := @congrArg _ (Scale.R G → Scale.R G) _ _ HSub.hSub (Eq.trans q20 (Eq.symm q64))
      let q71 := Stage Z m
      have q80 := @instModMassMeasure (Stop k) G (cool p m i)
      let q81 := Piece.mix (HDist.measure (cool p m i)) (fun i_1 => density F (fun b => Sub.dim (band X i_1 i ⊓ b)) fun I => plot_fun fun J r x a => Plot.app (Plot.app (q58 J) (q59 J)) (Plot.app (Plot.app (Plot.app (q60 J) (q59 J)) (q61
        (band X i_1 i) J)) a)) q63
      have q84 := fun (q2 : NSA.Obj.El A) => have q79 := (fun (q66 : Probe) => have q77 := (fun (q67 : Probe) (q68 : NSA.Obj.El (Arr q67.obj q66.obj)) (q69 : NSA.Obj.El q67.obj → Obj.Sub q8) (q70 : Plot q69) =>
        have q72 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) q71 q67 :); have q73 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) q8 q67 :); have q74 := (Plot.app (Plot.app (@Hom.legal_image G kx C q67) q73) q72 :);
        have q75 := (@legal_auto _ _ _ (@Hom.instAllLegal G kx C q8 q71) (Rig.run r k (ieval T q2)) q67 :); (Plot.app (Plot.app (@Sub.legal_dim G kx C q67) q72) (Plot.app (Plot.app q74 q75) q70) :) :); (@plot_fun q66 (fun i => Obj.Sub q8)
        (fun i x => Scale.R G) q10 q16 (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i U => Sub.dim (Hom.image (Rig.run r k (ieval T q2)) U)) q77 :) :); have q82 := (@Piece.integral_sub G q81
        (density F (fun U => Sub.dim (Hom.image (Rig.run r k (ieval T q2)) U)) q79) :); (Eq.trans (congr q65 (lift_layer F _ q79)) (Eq.symm q82) :)
      have q85 := @reval.congr_simp _ _ _ _ rfl (@instModMassMeasure A G (HDist.unif A)) _ _ (funext q84)
      have q86 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif A)) qi3
      have q127 := @legal_auto _ _ _ (@Obj.instAllLegal G kx C) q71
      have q128 := @Hom.legal_image G kx C
      have q129 := @legal_auto _ _ _ (@Hom.instAllLegal G kx C q8 q71)
      have q131 := fun (q87 : Probe) => have q126 := (fun (q88 : Probe) (q89 : NSA.Obj.El (Arr q88.obj q87.obj)) (q90 : NSA.Obj.El q88.obj → NSA.Obj.El A) (q91 : Plot q90) => have q92 := (@legal_auto _ _ _
        (@Piece.instAllLegal G) q81 q88 :); have q93 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) q8 q88 :); have q94 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C q8) F q88 :); have q95 := (Plot.app (Plot.app
        (@legal_density G kx C q88) q93) q94 :); have q108 := (fun (q96 : Probe) (q97 : NSA.Obj.El (Arr q96.obj q88.obj)) (q98 : NSA.Obj.El q96.obj → Obj.Sub q8) (q99 : Plot q98) => have q100 := (@legal_auto _ _ _
        (@Obj.instAllLegal G kx C) q71 q96 :); have q101 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) q8 q96 :); have q102 := (Plot.app (Plot.app (@Hom.legal_image G kx C q96) q101) q100 :);
        have q103 := (@Rig.legal_run _ kx C c X Z I D r _ qi1 _ qi2 q96 :); have q104 := (Plot.app (@legal_ieval_const q96.obj q88.obj q97 q96) (plot_id q96) :); have q105 := (Plot.app (@legal_ieval_const A (Choir I D m) T q96) (Plot.app
        (Plot.asLegal q91 q96) q104) :); have q106 := (Plot.app (Plot.app q102 (Plot.app q103 q105)) q99 :); (Plot.app (Plot.app (@Sub.legal_dim G kx C q96) q100) q106 :) :); have q109 := (@plot_fun q88 (fun i => Obj.Sub q8) (fun i x =>
        Scale.R G) q10 q16 (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i U => Sub.dim (Hom.image (Rig.run r k (ieval T (q90 i))) U)) q108 :); have q123 := (fun (q110 : NSA.Obj.El q88.obj)
        (q111 : Probe) => have q121 := (fun (q112 : Probe) (q113 : NSA.Obj.El (Arr q112.obj q111.obj)) (q114 : NSA.Obj.El q112.obj → Obj.Sub q8) (q115 : Plot q114) => have q116 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) q71 q112 :);
        have q117 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) q8 q112 :); have q118 := (Plot.app (Plot.app (@Hom.legal_image G kx C q112) q117) q116 :); have q119 := (@legal_auto _ _ _ (@Hom.instAllLegal G kx C q8 q71) (Rig.run r k
        (ieval T (q90 q110))) q112 :); (Plot.app (Plot.app (@Sub.legal_dim G kx C q112) q116) (Plot.app (Plot.app q118 q119) q115) :) :); (@plot_fun q111 (fun i => Obj.Sub q8) (fun i x => Scale.R G) q10 q16 (fun i => Sub.instLawZoneSpace)
        (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i U => Sub.dim (Hom.image (Rig.run r k (ieval T (q90 q110))) U)) q121 :) :); have q124 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q95 q109) q123 (@plot_proof q88 _ q123) :);
        (Plot.app (Plot.app (@Piece.legal_sub G q88) q92) q124 :) :); (@plot_fun q87 (fun i => NSA.Obj.El A) (fun i x => Piece G) (internalSpace Dyn) Piece.space (fun i => instLawElInternalSpaceDyn A) (fun i x => Piece.instLawSpace)
                                                                         (fun i i_1 => q81 - density F (fun U => Sub.dim (Hom.image (Rig.run r k (ieval T i_1)) U)) fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (q58 J) (q127 J))
                                                                         (Plot.app (Plot.app (Plot.app (Plot.app (q128 J) (q59 J)) (q127 J)) (q129 (Rig.run r k (ieval T i_1)) J)) a)) q126 :)
      have q132 := @Piece.integral_mix _ _ _ (@instModMassMeasure A G (HDist.unif A)) q86 _ q131
      have q133 := @congrArg _ (Scale.R G → Prop) _ _ (AlmostLE (Clock.d c)) (Eq.trans q85 (Eq.symm q132))
      have q134 := Scale.mod_one G
      have q135 := congrFun' q133 (Piece.integral (Piece.stair 1 q134 b))
      have q154 := @instModMassMeasure A G (HDist.unif A)
      let q155 := Piece.mix (HDist.measure (HDist.unif A)) (fun i => q81 - density F (fun U => Sub.dim (Hom.image (Rig.run r k (ieval T i)) U)) fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (q58 J) (q127 J)) (Plot.app (Plot.app
        (Plot.app (Plot.app (q128 J) (q59 J)) (q127 J)) (q129 (Rig.run r k (ieval T i)) J)) a)) q131
      have q162 : (∀ (q136 : NSA.Obj.El (fixed ℝ)), q155.val q136 ≤ (Piece.stair 1 q134 b).val q136 ∨ AlmostLE (Clock.d c) (q155.val q136) ((Piece.stair 1 q134 b).val q136) ∧ Grow (Scale.R.val (Clock.d c)) q136 1) := fun (q136 : NSA.Obj.El
        (fixed ℝ)) => have q152 := (fun (q137 : NSA.Obj.El A) => have q150 := (fun (q138 : Probe) => have q148 := (fun (q139 : Probe) (q140 : NSA.Obj.El (Arr q139.obj q138.obj)) (q141 : NSA.Obj.El q139.obj → Obj.Sub q8)
        (q142 : Plot q141) => have q143 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) q71 q139 :); have q144 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) q8 q139 :); have q145 := (Plot.app (Plot.app
        (@Hom.legal_image G kx C q139) q144) q143 :); have q146 := (@legal_auto _ _ _ (@Hom.instAllLegal G kx C q8 q71) (Rig.run r k (ieval T q137)) q139 :); (Plot.app (Plot.app (@Sub.legal_dim G kx C q139) q143) (Plot.app
        (Plot.app q145 q146) q142) :) :); (@plot_fun q138 (fun i => Obj.Sub q8) (fun i x => Scale.R G) q10 q16 (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i U => Sub.dim (Hom.image (Rig.run r k
        (ieval T q137)) U)) q148 :) :); (@Piece.sub_val G q81 (density F (fun U => Sub.dim (Hom.image (Rig.run r k (ieval T q137)) U)) q150) q136 :) :); have q153 := (@reval.congr_simp _ _ _ _ rfl (@instModMassMeasure A G (HDist.unif A)) _
        (fun i_1 => (reval (HDist.measure (cool p m i)) fun i_2 => Sub.dim (band X i_2 i ⊓ F.cut q136) - Sub.dim (band X i_2 i ⊓ cut 0 q136)) - (Sub.dim (Hom.image (Rig.run r k (ieval T i_1)) (F.cut q136)) - Sub.dim (Hom.image (Rig.run r k
        (ieval T i_1)) (cut 0 q136)))) (funext q152) :); let q156 := (q155.val q136 :); have q157 := (congr (@congrArg _ (Scale.R G → Prop) q156 _ LE.le q153) (Piece.stair_val _ q134 b q136) :); have q158 := (@congrArg _
        (Scale.R G → Prop) q156 _ (AlmostLE (Clock.d c)) q153 :); have q159 := (@congrArg _ (Prop → Prop) _ _ And (congr q158 (Piece.stair_val _ q134 b q136)) :); have q160 := (congrFun' q159 (Grow (Scale.R.val (Clock.d c)) q136 1) :);
        have q161 := (congr (@congrArg _ (Prop → Prop) _ _ Or q157) q160 :); (Eq.mpr (id q161) (q0 q136) :)
      have q163 := @Piece.Layer.both G q155 (Piece.stair 1 q134 b) (AlmostLE (Clock.d c)) (Piece.Layer.instRuleAlmostLER (Clock.d c)) q162
      exact Eq.mpr (id q135) q163); intro t)
  simp only [cut_zero]

  by_cases h : t ≤ 0
  · left; simp [h, h.trans zero_le_one, oak.within.low h]
  by_cases g : t ≤ 1
  · right; refine ⟨?_,by (set_option backward.isDefEq.respectTransparency false in
                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                          let q5 := Tropic.Step.one q4
                          have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                          have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => t) fun h => Tropic.Op.sub q4 t q5) }) 0 q5 7 rfl rfl
                          have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => t) fun h => Tropic.Op.sub q4 t q5) }) 2 (Tropic.Op.sub q4 t q5) 7 rfl rfl
                          have q11 := @Iff.mp (t ≤ 1) (Tropic.Good q4 true true (Tropic.Op.sub q4 t q5)) (Tropic.Op.leSub q4 t q5) g
                          have q15 := fun (q8 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) t q5) => have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q9 q8)
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ t _ _ _ q10 q11) :); have q13 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ t _ (@Tropic.Lin.radd q4 _ _ _
                            (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) q5 _ (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) t _ (@Tropic.spot_intro q4 _ 1 t 7 rfl rfl) (@Tropic.Op.subRow q4 t q5))) _ q12 :);
                            (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => t) fun h => Tropic.Op.sub q4 t q5) }) true t true (Tropic.Pack.spot (Nat.pow 7 1))
                               (@Tropic.spot_intro q4 _ 1 t 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q13 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (@Iff.mp _ _
                            (@Iff.refl _) h) :)
                          have q18 := fun (q16 : Tropic.Good q4 false false t) => @Iff.mp _ (¬Tropic.Good q4 true true t) (Iff.refl (¬t ≤ 0)) h (Tropic.Step.of_zero q4 t true q16)
                          have q19 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => t) fun h => Tropic.Op.sub q4 t q5) }) 1 t 7 rfl rfl
                          have q20 := Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ q9 (Classical.byContradiction q15) q18 (Tropic.Mag.twoMark q4 (Scale.R.val (Clock.d c)))
                          have q21 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => t) fun h => Tropic.Op.sub q4 t q5) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                          have q23 := fun (q1 : ¬Grow (Scale.R.val (Clock.d c)) t 1) => have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q19 q1 q7 _ q20 q21 :); (Tropic.Mag.finish _ _ q22 :)
                          exact Classical.byContradiction q23)⟩
    simp [h,g]
    rw [reval_sub _ (by exact fun I => plot_fun fun J r x a => legal_auto (reval (HDist.measure (cool p m i)) fun i_1 => Sub.dim (band X i_1 i ⊓ F.cut t)) J)
      (by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Sub.legal_dim J) (legal_auto (Stage Z m) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto (Stage X k) J)) (legal_auto (Stage Z m) J))
      (Plot.app (Rig.legal_run r k J) (Plot.app (legal_ieval_const T J) ‹Plot x›))) (legal_auto (F.cut t) J))),reval_const, HDist.mass_eq, Scale.res_one,one_mul]
    exact pay _ (oak.stable _) i
  · left; simp [h,g,oak.within.high (not_le.mp g)]

theorem Cue.base {B : NSA.Obj.{0}} [Testable B] [Nonempty B]
    (pay : Cue r k T p b) {g : B ⟶ᵢ A} (bal : Balanced g) :
    Cue r k (icomp T g) p b := by
  intro U s i
  simp only [icomp_apply]
  have h := pay U s i
  rw [←bal.reindex (hf := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Sub.legal_dim J) (legal_auto (Stage Z m) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto (Stage X k) J)) (legal_auto
    (Stage Z m) J)) (Plot.app (Rig.legal_run r k J) (Plot.app (legal_ieval_const T J) ‹Plot x›))) (legal_auto U J))) _] at h
  exact h

/-- One-sided heat inequality for stock at i, through the tip
at a strum return and negligible. -/
theorem Rig.tip_covers (r : Rig I D c X Z) (p : ℝˢ) (i : Stop k)
    (len : k < c.M) (vol : (Stage X k).dim ≼ₐ[c.d] 1)
    (U : (Stage X k).Sub) (s : (r.u.pack k).Stable U) (M : Choir I D m) :
    ravg (fun z : c.Time => stock (U ⊓ (r.run k (tremolo M z)).ker) i) -
      rexpect (cool p m i) (stock U) ≤ₐ[c.d]
        r.tip p i M (strum c (left X i ⊓ U).flag) := by
  let P := left X i ⊓ U
  have oak : (r.u.pack k).Oak P.flag := ((r.u.stable_left i).inf s).oak

  have refund :
      ravg (fun z : c.Time => stock (U ⊓ (r.run k (tremolo M z)).ker) i) +
        ravg (fun z : c.Time => fill (r.run k (tremolo M z)) P.flag) = P.dim := by
    (suffices q0 : ∀ (i_1 : NSA.Obj.El (Clock.Time c)), stock (U ⊓ Hom.ker (run r k (tremolo M i_1))) i + fill (run r k (tremolo M i_1)) (Sub.flag P) = Sub.dim P from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        let q3 := Clock.Time c
        have q12 := NSA.instAllLegalEl (fixed (Option ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ))) × ℕ)))
        let q13 := Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ))) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun ρ =>
          Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) (Choir I D m) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type)
          (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m) D) I) M) (Clock.N c)
        have q20 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) (Stage X k) q1 :); have q6 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C
          (Stage X k)) U q1 :); have q7 := (Plot.app (Plot.app (@Sub.legal_inf G kx C q1) q5) q6 :); have q8 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) (Stage Z m) q1 :); have q9 := (Plot.app (Plot.app
          (@Hom.legal_ker G kx C q1) q5) q8 :); have q11 := (fun (q10 : NSA.Obj.El q1.obj) => @tremolo._proof_1 G I D c m M (q2 q10) :); have q14 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) (@legal_auto _ _ _ q12 q13 q1) q4 :);
          have q15 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (Clock.M c) q1 :); have q16 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q11 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q14 q15) :); have q17 := (@Plot.app _ _ _ _ _ _ _ _
          (@legal_run _ kx C c X Z I D r _ qi1 _ qi2 q1) (fun i => tremolo M (q2 i)) q16 :); have q18 := (Plot.app (@legal_stock _ kx C X _ qi2 q1) (Plot.app q7 (Plot.app q9 q17)) :); have q19 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (Stop k)) i q1 :); (Plot.app q18 q19 :)
        have q21 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => stock (U ⊓ Hom.ker
          (run r k (tremolo M i_1))) i) q20
        have q22 := instHFiniteHFin (Clock.N c)
        have q23 := @Clock.instNonemptyElTime G c
        let q24 := HDist.measure (HDist.unif q3)
        have q25 := @Scale.Small.testable _ _ (@Clock.small_Time G c)
        have q26 := @HMeasure.slim_of_testable _ q24 q25
        have q27 := @instModMassMeasure q3 G (HDist.unif q3)
        have q28 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q24) (fun i_1 => stock (U ⊓ Hom.ker (run r k (tremolo M i_1))) i) q21
        have q42 := fun (q29 : Probe) (q30 : NSA.Obj.El q29.obj → NSA.Obj.El q3) (q31 : Plot q30) => have q32 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) (Stage X k) q29 :); have q33 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C)
          (Stage Z m) q29 :); have q34 := (Plot.app (Plot.app (@legal_fill G kx C q29) q32) q33 :); have q36 := (fun (q35 : NSA.Obj.El q29.obj) => @tremolo._proof_1 G I D c m M (q30 q35) :); have q37 := (Transfer.Prog.plot_push _ (fun ρ =>
          Fin ρ.2) (@legal_auto _ _ _ q12 q13 q29) q31 :); have q38 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (Clock.M c) q29 :); have q39 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q36 (Transfer.Prog.plot_push _ (fun ρ =>
          ℕ) q37 q38) :); have q40 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_run _ kx C c X Z I D r _ qi1 _ qi2 q29) (fun i => tremolo M (q30 i)) q39 :); have q41 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C (Stage X k))
          (Sub.flag P) q29 :); (Plot.app (Plot.app q34 q40) q41 :)
        have q43 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => fill (run r k
          (tremolo M i)) (Sub.flag P)) q42
        have q44 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q24) (fun i => fill (run r k (tremolo M i)) (Sub.flag P)) q43
        have q45 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q26) (Sub.dim P) rfl
        have q46 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q26 q27 _ (@instSupportSupp q3 q24)
        have q47 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ (Sums.add _ q28 q44) q45 True.intro q0)); intro z; rw [stock,←inf_assoc,fill_marker]
    exact Hom.dim_inf_ker_add_image _ P
  have cost :
      P.dim - rexpect (cool p m i) (stock U) ≤ₐ[c.d]
        rexpect (cool p m i) fun j => (strum c P.flag).moment (band X j i) := by
    (suffices q0 : ∀ (i_1 : NSA.Obj.El (Stop k)), AlmostLE (Clock.d c) (Sub.dim P - stock U i_1) (moment (strum c (Sub.flag P)) (band X i_1 i)) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @Scale.Small.testable _ _ (@instSmallStopOfHFin _ _ qi1)
        let q2 := cool p m i
        let q3 := HDist.measure q2
        have q4 := @instDisplayRElRexpectOfNat _ G _ (@HMeasure.slim_of_testable _ q3 q1)
        have q5 := @Display.probability _ _ _ _ _ _ q4 (Sub.dim P) rfl
        have q11 := fun (q6 : Probe) (q7 : NSA.Obj.El q6.obj → NSA.Obj.El (Stop k)) (q8 : Plot q7) => have q9 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C (Stage X k)) U q6 :);
          (Plot.app (Plot.app (@legal_stock _ kx C X _ qi1 q6) q9) q8 :)
        have q12 := @legal_fun (NSA.Obj.El (Stop k)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Stop k)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
          stock U i) q11
        have q13 := @HMeasure.slim_of_testable _ q3 q1
        have q14 := @instModMassMeasure (Stop k) G q2
        have q15 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Stop k)) (rexpect q2) (instSummatorRElReval q3) (fun i => stock U i) q12
        have q24 := fun (q16 : Probe) (q17 : NSA.Obj.El q16.obj → NSA.Obj.El (Stop k)) (q18 : Plot q17) => have q19 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) (Stage X k) q16 :); have q20 := (@legal_auto _ _ _
          (@Flag.instAllLegal G kx C (Stage X k)) (strum c (Sub.flag P)) q16 :); have q21 := (Plot.app (Plot.app (@legal_moment G kx C q16) q19) q20 :); have q22 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Stop k)) i q16 :);
          have q23 := (Plot.app (Plot.app (@legal_band _ kx C X _ qi1 q16) q18) q22 :); (Plot.app q21 q23 :)
        have q25 := @legal_fun (NSA.Obj.El (Stop k)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Stop k)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => moment
          (strum c (Sub.flag P)) (band X i_1 i)) q24
        have q26 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Stop k)) (rexpect q2) (instSummatorRElReval q3) (fun i_1 => moment (strum c (Sub.flag P)) (band X i_1 i)) q25
        have q27 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (Clock.d c) 1
        have q28 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q13 q14 _ (@instSupportSupp (Stop k) q3)
        have q29 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay (rexpect q2) false (Clock.d c)) _ _ _ _ (Sums.sub _ q5 q15) q26 q27 q0)); intro j
    apply AlmostLE.trans _ (finds c P.flag oak.within vol len i j)
    rw [Sub.moment_flag,Sub.moment_flag, inf_eq_right.mpr (show P ≤ left X i from inf_le_left)]
    exact AlmostLE.of_le (sub_le_sub le_rfl (Sub.dim_mono (inf_le_inf le_rfl inf_le_right)))
  unfold tip
  change _ ≤ₐ[c.d] _ - fill _ (strum c P.flag)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := instHFiniteHFin (Clock.N c)
   have q3 := @Clock.instNonemptyElTime G c
   let q4 := ravg fun (z : NSA.Obj.El (Clock.Time c)) => stock (U ⊓ Hom.ker (run r k (tremolo M z))) i
   let q5 := q4 - rexpect (cool p m i) (stock U)
   let q6 := rexpect (cool p m i) fun j => moment (strum c (Sub.flag (left X i ⊓ U))) (band X j i)
   let q7 := fill (run r k M) (strum c (Sub.flag P))
   let q8 := q6 - q7
   have q10 := @Scale.instIsStrictOrderedRingR G
   let q11 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q10 }
   let q12 := q5 - q8
   let q13 := max q12 0
   let q14 := Tropic.Step.zero q11
   let q15 := Tropic.Op.sub q11 q13 q14
   let q16 := ravg fun (z : NSA.Obj.El (Clock.Time c)) => fill (run r k (tremolo M z)) (Sub.flag P)
   let q17 := max (q7 - q16) (OfNat.ofNat (nat_lit 0))
   let q18 := Tropic.Step.one q11
   let q19 := max (Sub.dim P - rexpect (cool p m i) (stock U) - rexpect (cool p m i) fun j => moment (strum c (Sub.flag P)) (band X j i)) 0
   let q20 : (Tropic.Basis q11) := { base := nat_lit 45, env := Tropic.fork q11 (nat_lit 10) (Tropic.fork q11 (nat_lit 4) (Tropic.fork q11 (nat_lit 1) (Tropic.fork q11 (nat_lit 0) (fun (h : ℕ) => q17) fun (h : ℕ) => q18) (Tropic.fork q11
                                       (nat_lit 2) (fun (h : ℕ) => q13) (Tropic.fork q11 (nat_lit 3) (fun (h : ℕ) => q15) fun (h : ℕ) => q5))) (Tropic.fork q11 (nat_lit 7) (Tropic.fork q11 (nat_lit 5) (fun (h : ℕ) => rexpect (cool p m i)
                                       (stock U)) (Tropic.fork q11 (nat_lit 6) (fun (h : ℕ) => q4) fun (h : ℕ) => q8)) (Tropic.fork q11 (nat_lit 8) (fun (h : ℕ) => q7) (Tropic.fork q11 (nat_lit 9) (fun (h : ℕ) => q6) fun (h : ℕ) => q12))))
                                       (Tropic.fork q11 (nat_lit 16) (Tropic.fork q11 (nat_lit 13) (Tropic.fork q11 (nat_lit 11) (fun (h : ℕ) => Tropic.Op.sub q11 q13 q12) (Tropic.fork q11 (nat_lit 12) (fun (h : ℕ) => q14) fun (h : ℕ) =>
     q16)) (Tropic.fork q11 (nat_lit 14) (fun (h : ℕ) => q4 + q16) (Tropic.fork q11 (nat_lit 15) (fun (h : ℕ) => Tropic.Op.sub q11 (q4 + q16) (Sub.dim P)) fun (h : ℕ) => Sub.dim P))) (Tropic.fork q11 (nat_lit 19) (Tropic.fork q11
     (nat_lit 17) (fun (h : ℕ) => Sub.dim P - rexpect (cool p m i) (stock U)) (Tropic.fork q11 (nat_lit 18) (fun (h : ℕ) => Sub.dim P - rexpect (cool p m i) (stock U) - rexpect (cool p m i) fun (j : NSA.Obj.El (Stop k)) => moment (strum c
     (Sub.flag P)) (band X j i)) fun (h : ℕ) => Tropic.Op.sub q11 q19 (Sub.dim P - rexpect (cool p m i) (stock U) - rexpect (cool p m i) fun (j : NSA.Obj.El (Stop k)) => moment (strum c (Sub.flag P)) (band X j i)))) (Tropic.fork q11
     (nat_lit 20) (fun (h : ℕ) => q19) (Tropic.fork q11 (nat_lit 21) (fun (h : ℕ) => q7 - q16) fun (h : ℕ) => Tropic.Op.sub q11 q17 (q7 - q16))))) }
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q20 7 q8 45 rfl rfl) _ _ (Tropic.spot_intro q11 q20 8 q7 45 rfl rfl) _ _ (Tropic.spot_intro q11 q20 9 q6 45 rfl rfl) (Tropic.Op.subRow q11 q6 q7)
   have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q20 10 q12 45 rfl rfl) _ _ (Tropic.spot_intro q11 q20 7 q8 45 rfl rfl) _ _ (Tropic.spot_intro q11 q20 4 q5 45 rfl rfl) (Tropic.Op.subRow q11 q5 q8)
   have q23 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzNeg _ _ _ q22)
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 _ _ (@Tropic.Lin.radd q11 _ q5 _ (@Tropic.spot_intro q11 _ 4 q5 45 rfl rfl) _ _ (@Tropic.spot_intro q11 _ 5 _ 45 rfl rfl) q4 _ (@Tropic.spot_intro q11 _ 6 q4 45 rfl rfl)
     (@Tropic.Op.subRow q11 q4 _))) _ q23
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q20 _ (@Tropic.Lin.radd q11 q20 q15 _ (@Tropic.spot_intro q11 q20 3 q15 45 rfl rfl) q14 _ (@Tropic.spot_intro q11 q20 12 q14 45 rfl rfl) q13 _
     (@Tropic.spot_intro q11 q20 2 q13 45 rfl rfl) (@Tropic.Op.subRow q11 q13 q14))) _ (@Tropic.Lin.rzNeg q11 q20 _ (@Tropic.Lin.radd q11 q20 q4 _ (@Tropic.spot_intro q11 q20 6 q4 45 rfl rfl) q16 _
     (@Tropic.spot_intro q11 q20 13 q16 45 rfl rfl) _ _ (@Tropic.spot_intro q11 q20 14 _ 45 rfl rfl) rfl))
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q20 _ _ (@Tropic.spot_intro q11 q20 11 _ 45 rfl rfl) q12 _ (Tropic.spot_intro q11 q20 10 q12 45 rfl rfl) q13 _ (@Tropic.spot_intro q11 q20 2 q13 45 rfl rfl)
     (@Tropic.Op.subRow q11 q13 q12)) _ q25
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q20 _ _ (@Tropic.spot_intro q11 q20 15 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q11 q20 16 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q11 q20 14 _ 45 rfl rfl)
     (@Tropic.Op.subRow q11 _ _)) _ (@Tropic.Lin.rzPlus q11 q20 _ (@Tropic.Lin.radd q11 q20 _ _ (@Tropic.spot_intro q11 q20 17 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q11 q20 5 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q11 q20 16 _ 45 rfl rfl)
     (@Tropic.Op.subRow q11 _ _)) _ (@Tropic.Lin.radd q11 q20 _ _ (@Tropic.spot_intro q11 q20 18 _ 45 rfl rfl) q6 _ (Tropic.spot_intro q11 q20 9 q6 45 rfl rfl) _ _ (@Tropic.spot_intro q11 q20 17 _ 45 rfl rfl) (@Tropic.Op.subRow q11 _ q6)))
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q20 _ _ (@Tropic.spot_intro q11 q20 21 _ 45 rfl rfl) q16 _ (@Tropic.spot_intro q11 q20 13 q16 45 rfl rfl) q7 _ (Tropic.spot_intro q11 q20 8 q7 45 rfl rfl)
     (@Tropic.Op.subRow q11 q7 q16)) _ (@Tropic.Lin.rzNeg q11 q20 _ (@Tropic.Lin.radd q11 q20 _ _ (@Tropic.spot_intro q11 q20 22 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q11 q20 21 _ 45 rfl rfl) q17 _
     (@Tropic.spot_intro q11 q20 0 q17 45 rfl rfl) (@Tropic.Op.subRow q11 q17 _)))
   have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q20 _ (@Tropic.Lin.radd q11 q20 _ _ (@Tropic.spot_intro q11 q20 19 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q11 q20 18 _ 45 rfl rfl) q19 _
     (@Tropic.spot_intro q11 q20 20 q19 45 rfl rfl) (@Tropic.Op.subRow q11 q19 _))) _ q28
   have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q24 _ q26) _ (Tropic.Lin.rzPlus _ _ _ q27 _ q29)
   have q31 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q14)
   have q32 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q11 q20 12 q14 45 rfl rfl) q31
   have q33 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q30) (Tropic.Pack.spot (Nat.pow 45 12)) q32
   let q36 := Tropic.Step.two q11
   have q37 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q11 q20 _ (@Tropic.Lin.radd q11 q20 q15 _ (@Tropic.spot_intro q11 q20 3 q15 45 rfl rfl) q14 _ (Tropic.spot_intro q11 q20 12 q14 45 rfl rfl) q13 _
     (Tropic.spot_intro q11 q20 2 q13 45 rfl rfl) (@Tropic.Op.subRow q11 q13 q14)))
   have q38 := Tropic.Lin.ofGood _ _ false q13 false _ _ (Tropic.spot_intro q11 q20 12 q14 45 rfl rfl) rfl
   let q42 := Scale.res G (hnatCast (Clock.q c))
   have q44 := @tremolo_fill _ _ _ _ _ _ _ _ _ _ M _ qi1 qi2 vol _ oak
   have q45 := @Iff.mp _ (¬Tropic.Cmp q11 q42 q18 q17) (@Iff.refl _) q44
   have q53 := Tropic.spot_intro q11 q20 15 (Tropic.Op.sub q11 (q4 + q16) (Sub.dim P)) 45 rfl rfl
   have q54 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q11 _ _) refund)
   have q61 := @Iff.mp _ (¬Tropic.Cmp q11 q42 q18 q19) (@Iff.refl _) cost
   have q62 := Tropic.checked q11 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 20))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))))))) 45 rfl rfl
   have q66 := Tropic.Lin.ofGood _ _ true q15 false _ _ (@Tropic.spot_intro q11 q20 19 _ 45 rfl rfl) (@Tropic.Op.maxX q11 _ q14)
   have q69 := Tropic.Lin.ofGood _ _ true q15 false _ _ (@Tropic.spot_intro q11 q20 22 _ 45 rfl rfl) (@Tropic.Op.maxX q11 _ q14)
   have q80 := Tropic.checked q11 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))))))) 45 rfl rfl
   have q82 := fun (q1 : ¬AlmostLE (Clock.d c) q5 q8) => have q43 := (fun (q41 : ¬Tropic.Cmp q11 q42 q18 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q41) :); have q46 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43)
     (Tropic.Step.cmp_z _ _ _ _ q45) :); have q48 := (fun (q35 : ¬Tropic.Cmp q11 q36 q13 q15) => have q39 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q20 3 q15 45 rfl rfl) q35 :); have q40 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 45 12)) q38 (Tropic.Pack.spot (Nat.pow 45 3)) q39 :); (Tropic.Lin.finish q11 q20 false q13 false (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.spot_intro q11 q20 2 q13 45 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 3)) (Tropic.Pack.spot (Nat.pow 45 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 12))
     (Tropic.Pack.spot (Nat.pow 45 3)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q40) 0 (@Tropic.checked q11 q20 _ 45 rfl rfl) q46 :) :); have q50 := (fun (q34 : ¬Tropic.Good q11 false false (Tropic.Op.sub q11 q13 q12)) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q46 (Tropic.Op.maxComp q11 q12 q14 q34) :); have q51 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q50) :); have q52 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _
     (@Tropic.spot_intro q11 q20 11 _ 45 rfl rfl) q51 :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11))) q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))
     (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q53 q54) :); have q57 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q46 :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q20 1 q18 45 rfl rfl) _ _
     (Tropic.spot_intro q11 q20 2 q13 45 rfl rfl) (Classical.byContradiction q43) (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Mag.rootMark q11 q42) :); have q64 := (fun (q56 : Tropic.Promo q11 true q15 q19) =>
     have q58 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q56) q57 :); have q60 := (Tropic.Mag.plus _ _ _ _ q59 _ (@Tropic.Mag.plus q11 q20 q42 _ (@Tropic.Mag.weak q11 q20 q42 q36 q13 _
     (Tropic.spot_intro q11 q20 2 q13 45 rfl rfl) q15 _ (Tropic.spot_intro q11 q20 3 q15 45 rfl rfl) (Classical.byContradiction q48) q46 (@Tropic.Mag.twoMark q11 q42)) _ (@Tropic.Mag.weak q11 q20 q42 q36 q15 _
     (Tropic.spot_intro q11 q20 3 q15 45 rfl rfl) q19 _ (Tropic.spot_intro q11 q20 20 q19 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q56) q57 (@Tropic.Mag.twoMark q11 q42))) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q11 q20 20 q19 45 rfl rfl) _ _ (Tropic.spot_intro q11 q20 1 q18 45 rfl rfl) q61 q58 _ q60 q62 :); (Tropic.Mag.finish _ _ q63 :) :); have q65 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q11 q20 20 q19 45 rfl rfl) q64 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20))) q65 (Tropic.Pack.spot (Nat.pow 45 19)) q66 :); have q75 := (fun
     (q72 : Tropic.Good q11 true true q15) => have q73 := (Tropic.Step.sign_zero _ q15 (Tropic.Op.maxY q11 q12 q14) q72 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q46 q73 :) :); have q77 := (fun
     (q9 : ¬Tropic.Promo q11 true q15 q17) => have q68 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q20 0 q17 45 rfl rfl) q9 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))) q68
     (Tropic.Pack.spot (Nat.pow 45 22)) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q33 _ q55) _ (Tropic.Lin.plus _ _ _ _ _ q67 _ q70) :); (Tropic.Lin.finish q11 q20 true q15 true (Tropic.Pack.spot
     (Nat.pow 45 3)) (@Tropic.spot_intro q11 _ 3 q15 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.Pack.spot (Nat.pow 45 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 7)) (Tropic.Pack.spot
     (Nat.pow 45 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 11)) (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 3)) (Tropic.Pack.spot (Nat.pow 45 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 6)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 14)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot
     (Nat.pow 45 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 17)) (Tropic.Pack.spot (Nat.pow 45 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 19)) (Tropic.Pack.spot (Nat.pow 45 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21))
     (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 21))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 0))))))))) (Tropic.Pack.spot (Nat.pow 45 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20))) (Tropic.Pack.spot (Nat.pow 45 19))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.spot (Nat.pow 45 22))))) q71 0
     (@Tropic.checked q11 q20 _ 45 rfl rfl) q75 :) :); have q78 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q77) :); have q79 := (Tropic.Mag.plus _ _ _ _ q59 _ (@Tropic.Mag.plus q11 q20 q42 _
     (@Tropic.Mag.weak q11 q20 q42 q36 q13 _ (Tropic.spot_intro q11 q20 2 q13 45 rfl rfl) q15 _ (Tropic.spot_intro q11 q20 3 q15 45 rfl rfl) (Classical.byContradiction q48) q46 (@Tropic.Mag.twoMark q11 q42)) _
     (@Tropic.Mag.weak q11 q20 q42 q36 q15 _ (Tropic.spot_intro q11 q20 3 q15 45 rfl rfl) q17 _ (Tropic.spot_intro q11 q20 0 q17 45 rfl rfl) q78 q57 (@Tropic.Mag.twoMark q11 q42))) :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q11 q20 0 q17 45 rfl rfl) _ _ (Tropic.spot_intro q11 q20 1 q18 45 rfl rfl) q45 (Tropic.Step.cmp_link _ q36 _ _ q78 q57) _ q79 q80 :); (Tropic.Mag.finish _ _ q81 :)
   exact Classical.byContradiction q82)

end OAI.NumberTheory.EllipticRank.SAM
