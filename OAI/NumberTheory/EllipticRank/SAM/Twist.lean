-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Augment
public import OAI.NumberTheory.EllipticRank.SAM.Axle

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open Flag
open scoped Clock
variable {I : NSA.Obj.{0}} [G.Small I]
variable {c : Clock G} {X Z : C.Obj} {u : Beat c X} {v : Beat c Z}

/-- Stable unit test flag. -/
structure Beat.Oak (u : Beat c X) (F : X.Flag) : Prop where
  within : F.Within 0 1
  via (a) : F.Via (u.w a) F

theorem Beat.Oak.stable {F : X.Flag} (h : u.Oak F) (t) : u.Stable (F.cut t) :=
  fun a => h.via a t

namespace Convolution

variable {d : I → ℕˢ} {f : I → (X ⟶ₕ Z)}

theorem Good.lift_low (g : Good c d f u v) {F} (h : F.Within 0 1) :
    G.res c.T * fill (∑ₕ i, f i) F ≤ fill (conv c d f) (Flag.pi (l := by exact fun I => plot_fun fun J r x a => legal_auto X J) (lx := by exact fun I => plot_fun fun J r x a => legal_auto F J) fun _ => F) := by
  rw [fill_lift,fill_lift]
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), Scale.res G (hnatCast (Clock.T c)) * (Sub.dim (Hom.image (Hom.sum fun i => f i) (F.cut t)) - Sub.dim (Hom.image (Hom.sum fun i => f i) (cut 0 t))) ≤ Sub.dim (Hom.image (conv c d f) ((Flag.pi
     (fun x => F) lift_low._proof_1 lift_low._proof_2).cut t)) - Sub.dim (Hom.image (conv c d f) (cut 0 t)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q13 := fun (q1 : Probe) => have q11 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Obj.Sub X) (q5 : Plot q4) => have q6 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) Z q2 :);
        have q7 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) X q2 :); have q8 := (Plot.app (Plot.app (@Hom.legal_image G kx C q2) q7) q6 :); have q9 := (@legal_auto _ _ _ (@Hom.instAllLegal G kx C X Z) (Hom.sum fun i => f i) q2 :);
        (Plot.app (Plot.app (@Sub.legal_dim G kx C q2) q6) (Plot.app (Plot.app q8 q9) q5) :) :); (@plot_fun q1 (fun i => Obj.Sub X) (fun i x => Scale.R G) C.zoneSpace (Space.witness (internalSpace Dyn)) (fun i => Sub.instLawZoneSpace)
                                                                                                    (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i U => Sub.dim (Hom.image (Hom.sum fun i => f i) U)) q11 :)
      have q14 := @congrArg _ (Scale.R G) _ _ (HMul.hMul (Scale.res G (hnatCast (Clock.T c)))) (lift_layer F _ q13)
      have q15 := @Piece.integral_smul G (density F (fun U => Sub.dim (Hom.image (Hom.sum fun i => f i) U)) q13) (Scale.res G (hnatCast (Clock.T c)))
      have q16 := @congrArg _ (Scale.R G → Prop) _ _ LE.le (Eq.trans q14 (Eq.symm q15))
      have q21 := @Clock.instSmallHFinT G c
      have q23 := @Clock.small_Time G c
      have q27 := @Hom.instAllLegal G kx C (Stage X (Clock.T c)) (Stage Z (Clock.N c))
      have q32 := fun (q17 : Probe) => have q30 := (fun (q18 : Probe) (q19 : NSA.Obj.El (Arr q18.obj q17.obj)) (q20 : NSA.Obj.El q18.obj → Obj.Sub (Stage X (Clock.T c))) (q22 : Plot q20) => have q24 := (@legal_auto _ _ _
        (@Obj.instAllLegal G kx C) (Stage Z (Clock.N c)) q18 :); have q25 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) (Stage X (Clock.T c)) q18 :); have q26 := (Plot.app (Plot.app (@Hom.legal_image G kx C q18) q25) q24 :);
        have q28 := (Plot.app q26 (@legal_auto _ _ _ q27 (conv c d f) q18) :); (Plot.app (Plot.app (@Sub.legal_dim G kx C q18) q24) (Plot.app q28 q22) :) :);
        (@plot_fun q17 (fun i => Obj.Sub (Stage X (Clock.T c))) (fun i x => Scale.R G) C.zoneSpace (Space.witness (internalSpace Dyn)) (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i U => Sub.dim
           (Hom.image (conv c d f) U)) q30 :)
      have q41 := fun (q33 : Probe) => have q39 := (fun (q34 : Probe) (q35 : NSA.Obj.El (Arr q34.obj q33.obj)) (q36 : NSA.Obj.El q34.obj → NSA.Obj.El (HFin (Clock.T c))) (q37 : Plot q36) => @legal_auto _ _ _
        (@Obj.instAllLegal G kx C) X q34 :); (@plot_fun q33 (fun i => NSA.Obj.El (HFin (Clock.T c))) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G kx C)
                                                (@zoneSpace G kx C))) (fun i => instLawElInternalSpaceDyn (HFin (Clock.T c))) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i x => X) q39 :)
      have q50 := fun (q42 : Probe) => have q48 := (fun (q43 : Probe) (q44 : NSA.Obj.El (Arr q43.obj q42.obj)) (q45 : NSA.Obj.El q43.obj → NSA.Obj.El (HFin (Clock.T c))) (q46 : Plot q45) => @legal_auto _ _ _
        (@Flag.instAllLegal G kx C X) F q43 :); (@plot_fun q42 (fun i => NSA.Obj.El (HFin (Clock.T c))) (fun i x => Obj.Flag X) (internalSpace Dyn) (space C) (fun i => instLawElInternalSpaceDyn (HFin (Clock.T c))) (fun i x => instLawSpace)
                                                   (fun i x => F) q48 :)
      let q51 := Flag.pi (fun x => F) q41 q50
      have q54 := fun (q52 : NSA.Obj.El (fixed ℝ)) => @id (Piece.Layer.Rule.Goal LE.le q52 ((Scale.res G (hnatCast (Clock.T c)) • density F (fun U => Sub.dim (Hom.image (Hom.sum fun i => f i) U)) q13).val q52) ((density q51 (fun U =>
        Sub.dim (Hom.image (conv c d f) U)) q32).val q52)) (q0 q52)
      exact Eq.mpr (id (congr q16 (lift_layer q51 _ q32))) (Piece.Layer.both q54)); intro t)
  simp only [cut_pi,cut_zero]
  split
  · rw [h.low ‹_›,Sub.pi_top (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J)]; simp
  · simpa using g.augment (F.cut t)

theorem Good.lift_high (g : Good c d f u v) {F} (h : u.Oak F) :
    fill (conv c d f) (Flag.pi (l := by exact fun I => plot_fun fun J r x a => legal_auto X J) (lx := by exact fun I => plot_fun fun J r x a => legal_auto F J) fun _ => F) ≤ Scale.sum fun z => fill (tuned c v d f z) F := by
  have ld := g.ld
  have lf := g.lf
  simp only [fill_lift]
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), @LE.le (Scale.R G) _ (Sub.dim (Hom.image (conv c d f) ((Flag.pi (fun x => F) lift_low._proof_1 lift_low._proof_2).cut t)) - Sub.dim (Hom.image (conv c d f) (cut 0 t))) (@reval (Clock.Time c) G
     (@HMeasure.count (Clock.Time c) (@HFinset.univ (Clock.Time c) (Scale.small_hFinite G (Clock.Time c)))) (@Scale.instModMassCountOfLight (Clock.Time c) G (@HFinset.univ (Clock.Time c) (Scale.small_hFinite G
     (Clock.Time c))) Scale.sum._proof_1) (fun i => Sub.dim (Hom.image (tuned c v d f i) (F.cut t)) - Sub.dim (Hom.image (tuned c v d f i) (cut 0 t)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q5 := @Clock.instSmallHFinT G c
      have q7 := @Clock.small_Time G c
      have q11 := @Hom.instAllLegal G kx C (Stage X (Clock.T c)) (Stage Z (Clock.N c))
      let q15 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q17 := fun (q1 : Probe) => have q14 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Obj.Sub (Stage X (Clock.T c))) (q6 : Plot q4) => have q8 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C)
        (Stage Z (Clock.N c)) q2 :); have q9 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) (Stage X (Clock.T c)) q2 :); have q10 := (Plot.app (Plot.app (@Hom.legal_image G kx C q2) q9) q8 :); have q12 := (Plot.app q10
        (@legal_auto _ _ _ q11 (conv c d f) q2) :); (Plot.app (Plot.app (@Sub.legal_dim G kx C q2) q8) (Plot.app q12 q6) :) :);
        (@plot_fun q1 (fun i => Obj.Sub (Stage X (Clock.T c))) (fun i x => Scale.R G) C.zoneSpace q15 (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i U => Sub.dim (Hom.image
           (conv c d f) U)) q14 :)
      have q26 := fun (q18 : Probe) => have q24 := (fun (q19 : Probe) (q20 : NSA.Obj.El (Arr q19.obj q18.obj)) (q21 : NSA.Obj.El q19.obj → NSA.Obj.El (HFin (Clock.T c))) (q22 : Plot q21) => @legal_auto _ _ _
        (@Obj.instAllLegal G kx C) X q19 :); (@plot_fun q18 (fun i => NSA.Obj.El (HFin (Clock.T c))) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G kx C)
                                                (@zoneSpace G kx C))) (fun i => instLawElInternalSpaceDyn (HFin (Clock.T c))) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i x => X) q24 :)
      have q35 := fun (q27 : Probe) => have q33 := (fun (q28 : Probe) (q29 : NSA.Obj.El (Arr q28.obj q27.obj)) (q30 : NSA.Obj.El q28.obj → NSA.Obj.El (HFin (Clock.T c))) (q31 : Plot q30) => @legal_auto _ _ _
        (@Flag.instAllLegal G kx C X) F q28 :); (@plot_fun q27 (fun i => NSA.Obj.El (HFin (Clock.T c))) (fun i x => Obj.Flag X) (internalSpace Dyn) (space C) (fun i => instLawElInternalSpaceDyn (HFin (Clock.T c))) (fun i x => instLawSpace)
                                                   (fun i x => F) q33 :)
      let q36 := Flag.pi (fun x => F) q26 q35
      have q37 := @congrArg _ (Scale.R G → Prop) _ _ LE.le (lift_layer q36 _ q17)
      have q38 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q7)
      have q53 := fun (q39 : NSA.Obj.El (Clock.Time c)) => have q52 := (fun (q40 : Probe) => have q50 := (fun (q41 : Probe) (q42 : NSA.Obj.El (Arr q41.obj q40.obj)) (q43 : NSA.Obj.El q41.obj → Obj.Sub X) (q44 : Plot q43) =>
        have q45 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) Z q41 :); have q46 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) X q41 :); have q47 := (Plot.app (Plot.app (@Hom.legal_image G kx C q41) q46) q45 :);
        have q48 := (@legal_auto _ _ _ (@Hom.instAllLegal G kx C X Z) (tuned c v d f q39) q41 :); (Plot.app (Plot.app (@Sub.legal_dim G kx C q41) q45) (Plot.app (Plot.app q47 q48) q44) :) :); (@plot_fun q40 (fun i => Obj.Sub X) (fun i x =>
        Scale.R G) C.zoneSpace q15 (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i U => Sub.dim (Hom.image (tuned c v d f q39) U)) q50 :) :); (lift_layer F _ q52 :)
      have q54 := @reval.congr_simp _ _ _ _ rfl q38 _ _ (funext q53)
      have q55 := @Scale.small_hFinite _ _ q7
      have q56 := @testable_sub _ (HFinset.pred (HFinset.univ (Clock.Time c))) (@Scale.Small.testable _ _ q7)
      have q57 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q56
      have q95 := @Sub.legal_dim G kx C
      have q96 := @legal_auto _ _ _ (@Obj.instAllLegal G kx C) Z
      have q97 := @Hom.legal_image G kx C
      have q98 := @legal_auto _ _ _ (@Obj.instAllLegal G kx C) X
      have q99 := @legal_auto _ _ _ (@Hom.instAllLegal G kx C X Z)
      have q101 := fun (q58 : Probe) => have q94 := (fun (q59 : Probe) (q60 : NSA.Obj.El (Arr q59.obj q58.obj)) (q61 : NSA.Obj.El q59.obj → NSA.Obj.El (Clock.Time c)) (q62 : Plot q61) => have q63 := (@legal_auto _ _ _
        (@Obj.instAllLegal G kx C) X q59 :); have q64 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C X) F q59 :); have q65 := (Plot.app (Plot.app (@legal_density G kx C q59) q63) q64 :); have q77 := (fun (q66 : Probe) (q67 : NSA.Obj.El
        (Arr q66.obj q59.obj)) (q68 : NSA.Obj.El q66.obj → Obj.Sub X) (q69 : Plot q68) => have q70 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) Z q66 :); have q71 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) X q66 :);
        have q72 := (Plot.app (Plot.app (@Hom.legal_image G kx C q66) q71) q70 :); have q73 := (Plot.app (@legal_tuned _ kx C X Z _ qi1 c v q66) (ld q66) :); have q74 := (Plot.app (@legal_ieval_const q66.obj q59.obj q67 q66)
        (plot_id q66) :); have q75 := (Plot.app (Plot.app q73 (lf q66)) (Plot.app (Plot.asLegal q62 q66) q74) :); (Plot.app (Plot.app (@Sub.legal_dim G kx C q66) q70) (Plot.app (Plot.app q72 q75) q69) :) :); have q78 := (@plot_fun q59
        (fun i => Obj.Sub X) (fun i x => Scale.R G) C.zoneSpace q15 (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i U => Sub.dim (Hom.image (tuned c v d f (q61 i)) U)) q77 :); have q92 := (fun
        (q79 : NSA.Obj.El q59.obj) (q80 : Probe) => have q90 := (fun (q81 : Probe) (q82 : NSA.Obj.El (Arr q81.obj q80.obj)) (q83 : NSA.Obj.El q81.obj → Obj.Sub X) (q84 : Plot q83) => have q85 := (@legal_auto _ _ _
        (@Obj.instAllLegal G kx C) Z q81 :); have q86 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) X q81 :); have q87 := (Plot.app (Plot.app (@Hom.legal_image G kx C q81) q86) q85 :); have q88 := (@legal_auto _ _ _
        (@Hom.instAllLegal G kx C X Z) (tuned c v d f (q61 q79)) q81 :); (Plot.app (Plot.app (@Sub.legal_dim G kx C q81) q85) (Plot.app (Plot.app q87 q88) q84) :) :); (@plot_fun q80 (fun i => Obj.Sub X) (fun i x =>
        Scale.R G) C.zoneSpace q15 (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i U => Sub.dim (Hom.image (tuned c v d f (q61 q79)) U)) q90 :) :); (@Plot.app _ _ _ _ _ _ _ _
        (Plot.app q65 q78) q92 (@plot_proof q59 _ q92) :) :); (@plot_fun q58 (fun i => NSA.Obj.El (Clock.Time c)) (fun i x => Piece G) (internalSpace Dyn) Piece.space (fun i => instLawElInternalSpaceDyn (Clock.Time c)) (fun i x =>
                                                                 Piece.instLawSpace) (fun i i_1 => density F (fun U => Sub.dim (Hom.image (tuned c v d f i_1) U)) fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (q95 J) (q96 J))
                                                                 (Plot.app (Plot.app (Plot.app (Plot.app (q97 J) (q98 J)) (q96 J)) (q99 (tuned c v d f i_1) J)) a)) q94 :)
      have q102 := Eq.symm (@Piece.integral_mix _ _ _ q38 q57 _ q101)
      have q105 := fun (q103 : NSA.Obj.El (fixed ℝ)) => @id (Piece.Layer.Rule.Goal LE.le q103 ((density q36 (fun U => Sub.dim (Hom.image (conv c d f) U)) q17).val q103) ((Piece.mix (HMeasure.count (HFinset.univ (Clock.Time c))) (fun i =>
        density F (fun U => Sub.dim (Hom.image (tuned c v d f i) U)) fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (q95 J) (q96 J)) (Plot.app (Plot.app (Plot.app (Plot.app (q97 J) (q98 J)) (q96 J)) (q99
        (tuned c v d f i) J)) a)) q101).val q103)) (q0 q103)
      exact Eq.mpr (id (congr q37 (Eq.trans q54 q102))) (Piece.Layer.both q105)); intro t)
  simp only [cut_pi,cut_zero]
  split
  · rw [h.within.low ‹_›,Sub.pi_top (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J)]; simp
  · simpa using g.bound_dim _ (h.stable t)

variable {n : ℕˢ} [G.Small (HFin n)] {k : ℝˢ} (mk' : G.Mod k) {p m : X.Flag}

private theorem paceMod (mk : G.Mod k) (t : HFin n) : G.Mod (k * hval t) := by
  have l : (hval t : ℝˢ) < n := by (suffices q0 : ∀ {n : ℕ} (t : Fin n), LT.lt (α := ℝ) (Nat.cast t.val) (Nat.cast n) from (by
                                       set_option backward.isDefEq.respectTransparency false in
                                       have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : NSA.Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q21 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i)))
                                         (q8 : NSA.Rep q6.stage t q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :);
                                         have q10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ t _ q7 q9 q8 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n t) _ q10 :);
                                         have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval t) _ (fun i => (q7 i).val) (@Transfer.Prog.models_empty q6.stage) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
                                         (@hnatCast._proof_1 ℝ Real.instNatCast (hval t)) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hval t)) _ (fun i => Nat.cast (q7 i).val)
                                         (@Transfer.Prog.models_empty q6.stage) q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q9 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                         (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 (q6.run i))) q14 q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q16 :); have q19 := (fun (q18 : ShelfModel.Sample) =>
                                         @q0 (q2 (q6.run q18)) (q7 q18) :); (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q17 q19) :) :); (Transfer.discharge _ _ (HFin n) _ _ q5 q21 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                                       exact Transfer.doneClose _ _ q24); rename_i qc0; clear n qc0 paceMod t; intro n t); exact_mod_cast t.isLt
  have e := G.small_mod (HFin n)
  rw [hcard_hFin] at e; (set_option backward.isDefEq.respectTransparency false in
                         let q2 : (Hy ℝ) := hnatCast (hval t)
                         let q3 := k * q2
                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                         let q7 := Tropic.Step.one q6
                         let q10 := Tropic.Op.sub q6 (hnatCast n) q2
                         let q11 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => k)) (Tropic.fork q6 3 (fun h => q2) (Tropic.fork q6 4 (fun h =>
                           hnatCast n) fun h => q10)) }
                         have q12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q11 0 q7 13 rfl rfl)
                         have q13 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q12)
                         have q16 := Tropic.spot_intro q6 q11 4 (hnatCast n) 13 rfl rfl
                         have q18 := Tropic.Lin.radd q6 q11 q10 (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.spot_intro q6 q11 5 q10 13 rfl rfl) q2 (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q6 q11 3 q2 13 rfl rfl) (hnatCast n)
                           (Tropic.Pack.spot (Nat.pow 13 4)) q16 (Tropic.Op.subRow q6 (hnatCast n) q2)
                         have q19 := Tropic.Lin.rzNeg q6 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) q18
                         have q22 := fun (q20 : ¬Tropic.Good q6 true false q10) => Iff.mp (Tropic.Op.ltNot q6 q2 (hnatCast n)) l (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ q2) (@Tropic.Step.sign_cover q6 q10 q20))
                         have q23 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q6 q11 5 q10 13 rfl rfl) (Classical.byContradiction q22)
                         have q39 := Tropic.checked q6 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                         have q41 := fun (q1 : ¬Scale.Mod G q3) => have q9 := (fun (q4 : Tropic.Good q6 false false k) => Tropic.Step.cmp_z q6 (Scale.v G) q3 q7 q1 (Tropic.Step.prod_left q6 k q2 q3 rfl q4) :);
                           have q14 := (Tropic.Mag.plus _ _ _ _ q13 _ (@Tropic.Mag.ofUnit q6 q11 _ _ (@Tropic.Mag.ofMul q6 q11 k _ (@Tropic.spot_intro q6 q11 2 k 13 rfl rfl) q2 _ (@Tropic.spot_intro q6 q11 3 q2 13 rfl rfl) q3 _
                           (@Tropic.spot_intro q6 q11 1 q3 13 rfl rfl) rfl (@Tropic.Step.cmp_z q6 _ q3 q7 q1))) :); have q15 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q11 2 k 13 rfl rfl) _ _
                           (Tropic.spot_intro q6 q11 0 q7 13 rfl rfl) mk q9 (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q29 := (fun (q26 : Tropic.Good q6 true true q2) => have q27 := (Tropic.Step.sign_zero q6 q2 (trop_hnatCast
                           (hval t)) q26 :); (Tropic.Step.cmp_z q6 (Scale.v G) q3 q7 q1 (Tropic.Step.prod_right q6 k q2 q3 rfl q27) :) :); have q31 := (fun (q17 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q2 (hnatCast n)) =>
                           have q24 := (Tropic.Lin.plus q6 q11 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q16 q17) (Tropic.Pack.spot (Nat.pow 13 5)) q23 :);
                           have q25 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q19) _ q24 :); (Tropic.Lin.finish q6 q11 true q2 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q6 q11 3 q2 13 rfl rfl)
                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.spot (Nat.pow 13 5)))) q25 0 (@Tropic.checked q6 q11 _ 13 rfl rfl) q29 :) :); have q34 := (fun (q32 : Tropic.Good q6 false false q2) =>
                           Tropic.Step.cmp_z q6 (Scale.v G) q3 q7 q1 (Tropic.Step.prod_right q6 k q2 q3 rfl q32) :); have q35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q34 :);
                           have q36 := (Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ (Tropic.spot_intro q6 q11 0 q7 13 rfl rfl) e q35 (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _
                           (Tropic.spot_intro q6 q11 3 q2 13 rfl rfl) _ _ q16 (Classical.byContradiction q31) q34 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q38 := (Tropic.Mag.plus _ _ _ _ q15 _ (Tropic.Mag.plus _ _ _ _ q36 _ q37) :);
                           have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q11 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 q3 13 rfl rfl) q1 (Tropic.Step.cmp_link q6 (Scale.v G) k q7 mk q9) _
                           (Tropic.Mag.plus _ _ _ _ q14 _ q38) q39 :); (Tropic.Mag.finish _ _ q40 :)
                         exact Classical.byContradiction q41)

/-- Shift weights linearly in time. -/
private def wave (n : ℕˢ) [G.Small (HFin n)] (mk : G.Mod k) (p : X.Flag) :
    (Stage X n).Flag :=
  Flag.pi (l := by exact fun I => plot_fun fun J r x a => legal_auto X J) (lx := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_shift J) (legal_auto X J)) (legal_auto p J)) (Transfer.Prog.plot_read
                                                                                      ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto
                                                                                      (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty k) J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2)
                                                                                      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2)
                                                                                      (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                                                      (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›))))))) (plot_proof fun i => paceMod mk (x i))) fun t => p.shift _ (paceMod mk t)

private theorem wave_axis (a : Axis p m) : Axis (wave n mk' p) (wave n mk'.neg m) := by
  apply Axis.pi; intro
  simp only [Axis,neg_mul,cancel_shift,a.add]

private theorem wave_return (F : X.Flag) :
    ringBack (wave n mk' p) (wave n mk'.neg m) (Flag.pi (l := by exact fun I => plot_fun fun J r x a => legal_auto X J) (lx := by exact fun I => plot_fun fun J r x a => legal_auto F J) fun _ => F) =
      Flag.pi (l := by exact fun I => plot_fun fun J r x a => legal_auto X J) (lx := by exact fun I => plot_fun fun J r x a => legal_auto (ringBack p m F) J) fun _ => ringBack p m F := by
  rw [ringBack,wave,wave,plus_pi,plus_pi]
  simp only [neg_mul, ←ringBack.eq_1, cancel_ring]

/-- Cut transport criterion for wave axes. -/
def Sees (d : I → ℕˢ) (f : I → (X ⟶ₕ Z))
    (p : X.Flag) (q : Z.Flag) (k e : ℝˢ) :=
  ∀ i t, (f i).image (p.cut t) ≤ q.cut (t - k * d i - e)

variable {e : ℝˢ} {q s : Z.Flag}

private theorem Good.wave_fee (g : Good c d f u v)
    (see : Sees d f p q k e) (en : 0 ≤ e) (em : G.Mod e) :
    (wave c.T mk' p).leak (conv c d f) (wave c.N mk' q) ≤
      G.res e * (G.res c.T * X.dim) := by
  have ld := g.ld
  have lf := g.lf
  have dim : (Stage X c.T).dim = G.res c.T * X.dim := by
    rw [Obj.dim_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J) _,Scale.sum_const,hcard_hFin]
  rw [←dim]
  apply leak_fee (m:=em) _ en
  rw [wave,shift_pi]
  refine via_copi (lf := by exact fun I_1 => Plot.app (Plot.app (legal_ray c I_1) (ld I_1)) (lf I_1)) ?_; intro t
  refine via_sum (lf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto X J)) (legal_auto Z J)) (legal_auto (Πₕ (j : NSA.Obj.El (Clock.Time c)), Z) J)) (Plot.app
                             (Plot.app (Plot.app (Plot.app (Hom.legal_single J) (legal_auto (Clock.Time c) J)) (plot_proof fun i => Clock.small_Time c)) (plot_fun fun J_1 r x a => legal_auto Z J_1)) (Plot.app (Clock.legal_encode c J)
                             (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                             (fixed ℕ) Transfer.Prog.empty (hval t)) J) (Plot.app (ld J) ‹Plot x›)))))) (Plot.app (lf J) ‹Plot x›)) ?_; intro i
  refine Via.comp ?_ (via_single _)
  intro b
  rw [cut_shift,cut_shift,cut_shift]
  apply (see i _).trans
  rw [c.val_encode (c.lane_bound _ (g.bound i)),hnatCast_add]
  exact le_of_eq (congrArg q.cut (by ring))

set_option maxHeartbeats 4000000 in
/-- Twist inequality. Pay static fill at the axial return flag using
mean fill of phase twists. Short convolution interpolates through
Fourier and augmentation; wave axes respect delays, allowing return
through controlled leakage. -/
theorem Good.twist (g : Good c d f u v) (ap : Axis p m) (aq : Axis q s)
    (mk : G.Mod k) (en : 0 ≤ e) (tiny : e ≺ₐ[(c.q:ℝˢ)] 1)
    (plus : Sees d f p q k e) (minus : Sees d f m s (-k) e)
    (vol : X.dim ≼ₐ[c.d] 1) {F} (oak : u.Oak F) :
    fill (∑ₕ i, f i) (ringBack p m F) ≤ₐ[c.d]
      ravg fun z => fill (tuned c v d f z) F := by
  have em : G.Mod e := by (set_option backward.isDefEq.respectTransparency false in
                           have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           have qq3 := @Iff.mp _ (¬Tropic.Cmp { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq2 } (hnatCast (Clock.q c))
                             (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq2 }) e) (Iff.refl (¬Grow (hnatCast (Clock.q c)) 1 e)) tiny
                           have qq4 := Tropic.spot_intro ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq2 })
                             ({ base := 5, env := Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq2 } 0 (fun h =>
                                  Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq2 }) fun h => e }) 0
                             (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq2 }) 5 rfl rfl
                           have qq5 := Tropic.spot_intro ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq2 })
                             ({ base := 5, env := Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq2 } 0 (fun h =>
                                  Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq2 }) fun h => e }) 1 e 5 rfl rfl
                           have qq8 := Tropic.checked ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq2 })
                             ({ base := 5, env := Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq2 } 0 (fun h =>
                                  Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq2 }) fun h => e }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                           have qq10 := fun (qq1 : ¬Scale.Mod G e) => have qq6 := (Tropic.Step.cmp_z ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq2 }) (Scale.v G) e
                             (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq2 }) qq1 :); have qq7 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ qq5 _ _ qq4 qq3 qq6 :);
                             have qq9 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq4 _ _ qq5 qq1 (Tropic.Step.cmp_z _ _ _ _ qq3) _ qq7 qq8 :); (Tropic.Mag.finish _ _ qq9 :)
                           exact Classical.byContradiction qq10)
  have w := ap.within oak.within
  have lo := g.lift_low w
  have hi := g.lift_high oak
  have ld := g.ld
  have lf := g.lf
  rw [fill_leak _ (within_pi fun _ => w),←wave_return mk,
    ←(wave_axis mk aq).return_zero] at lo
  rw [fill_leak _ (within_pi fun _ => oak.within),
    sum_eq_mul_ravg (h := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_fill J) (legal_auto X J)) (legal_auto Z J)) (Plot.app (Plot.app (Plot.app (legal_tuned c v J) (ld J)) (lf J)) ‹Plot x›))
                               (legal_auto F J)) _,hcard_hFin] at hi
  have main := lo.trans <| (leak_add_add ..).trans <|
    add_le_add ((leak_add_add ..).trans (add_le_add hi (g.wave_fee mk plus en em)))
      (g.wave_fee mk.neg minus en em)
  let debt := fill (∑ₕ i, f i) (ringBack p m F)
  let fee := 2 * (G.res e * X.dim)
  have fee' : fee ≺ₐ[c.d] 1 := by unfold fee; (set_option backward.isDefEq.respectTransparency false in
                                               have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                               let qq3 := Scale.res G e * dim X
                                               let qq4 : (Hy ℝ) := hnatCast (Clock.q c)
                                               have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let qq7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
                                               let qq8 := Tropic.Step.one qq7
                                               have qq9 := @Iff.mp _ (¬Tropic.Cmp qq7 qq4 qq8 e) (Iff.refl (¬Grow qq4 1 e)) tiny
                                               have qq10 := @Iff.mp _ (¬Tropic.Cmp qq7 qq4 (Scale.v G) qq8) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                                               let qq11 := Tropic.Step.two qq7
                                               let qq12 := Scale.R.val (Scale.res G qq4)
                                               let qq13 := qq4 - qq12
                                               let qq14 := Tropic.Step.cost qq7 qq12
                                               let qq15 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val qq3)
                                               let qq16 := Scale.R.val (Scale.res G e)
                                               let qq17 := qq16 * Scale.R.val (dim X)
                                               let qq18 : (Tropic.Basis qq7) := { base := 15, env := Tropic.fork qq7 6 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq13) (Tropic.fork qq7 1 (fun h => qq8) fun h => qq4)) (Tropic.fork qq7 4
                                                                                    (Tropic.fork qq7 3 (fun h => Scale.v G) fun h => Tropic.Step.cost qq7 (Scale.v G)) (Tropic.fork qq7 5 (fun h => Tropic.Step.cost qq7 qq4) fun h => qq12)))
                                                                                    (Tropic.fork qq7 9 (Tropic.fork qq7 7 (fun h => qq14) (Tropic.fork qq7 8 (fun h => qq15) fun h => qq17)) (Tropic.fork qq7 11 (Tropic.fork qq7 10 (fun h =>
                                                 e - qq16) fun h => qq16) (Tropic.fork qq7 12 (fun h => Scale.R.val (dim X)) fun h => e))) }
                                               have qq19 := Tropic.spot_intro qq7 qq18 3 (Scale.v G) 15 rfl rfl
                                               have qq20 := Tropic.spot_intro qq7 qq18 4 (Tropic.Step.cost qq7 (Scale.v G)) 15 rfl rfl
                                               have qq21 := Tropic.Mag.twoMark qq7 (Tropic.Mag.join qq7 qq4 (Scale.v G))
                                               have qq22 := Tropic.Mag.weak _ _ _ qq11 _ _ qq19 _ _ qq20 (Tropic.Step.cost_lb qq7 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ qq10) qq21
                                               have qq23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq7 _ _ _ _ (@Tropic.spot_intro qq7 _ 4 _ 15 rfl rfl) (@Tropic.Mag.rightMark qq7 _ qq4 _ (@Tropic.Mag.rootMark qq7 _))) _ qq22
                                               have qq24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ _ _ (@Tropic.Mag.ofOne qq7 _ _ (@Tropic.spot_intro qq7 _ 1 qq8 15 rfl rfl))) _ qq23
                                               have qq25 := Tropic.checked qq7 qq18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 15 3))))))) 15 rfl rfl
                                               have qq26 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq18 1 qq8 15 rfl rfl) _ _ qq19 qq10 (Tropic.Step.cmp_z _ _ _ _ qq9) _ qq24 qq25
                                               have qq27 := Tropic.spot_intro qq7 qq18 5 (Tropic.Step.cost qq7 qq4) 15 rfl rfl
                                               have qq28 := @Iff.mp _ (¬Tropic.Cmp qq7 qq11 qq4 qq8) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
                                               have qq29 := Tropic.Mag.weak _ _ _ qq11 _ _ (Tropic.spot_intro qq7 qq18 2 qq4 15 rfl rfl) _ _ qq27 (Tropic.Step.cost_lb qq7 qq4) (Tropic.Step.cmp_z _ _ _ _ qq28) qq21
                                               have qq30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq7 qq18 _ qq4 _ (@Tropic.spot_intro qq7 qq18 5 _ 15 rfl rfl) (@Tropic.Mag.leftMark qq7 _ qq4 _ (@Tropic.Mag.rootMark qq7 _))) _ qq29
                                               have qq31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 qq18 _ _ (@Tropic.Mag.ofOne qq7 qq18 _ (Tropic.spot_intro qq7 qq18 1 qq8 15 rfl rfl))) _ qq30
                                               have qq34 := fun (qq5 : ¬Tropic.Cmp qq7 (Scale.v G) qq4 qq8) => have qq32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq18 1 qq8 15 rfl rfl) _ _
                                                 (Tropic.spot_intro qq7 qq18 2 qq4 15 rfl rfl) qq5 (Tropic.Step.cmp_z _ _ _ _ qq9) _ qq31 (@Tropic.checked qq7 qq18 _ 15 rfl rfl) :);
                                                 (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq26 qq32) :)
                                               have qq35 := Tropic.Op.impApp _ _ (@Scale.res_approx G qq4) (Classical.byContradiction qq34)
                                               have qq36 := @Iff.mp _ (¬Tropic.Cmp qq7 (Scale.v G) qq8 qq13) (@Iff.refl _) qq35
                                               have qq40 := Tropic.Lin.ofZero _ _ true qq12 _ (@Tropic.Lin.rzNeg qq7 qq18 _ (@Tropic.Lin.radd qq7 qq18 qq13 _ (Tropic.spot_intro qq7 qq18 0 qq13 15 rfl rfl) qq12 _
                                                 (Tropic.spot_intro qq7 qq18 6 qq12 15 rfl rfl) qq4 _ (Tropic.spot_intro qq7 qq18 2 qq4 15 rfl rfl) (@Tropic.Op.subRow qq7 qq4 qq12)))
                                               have qq43 := Tropic.Lin.ofZero _ _ false qq16 _ (@Tropic.Lin.rzNeg qq7 qq18 _ (@Tropic.Lin.radd qq7 qq18 _ _ (@Tropic.spot_intro qq7 qq18 10 _ 15 rfl rfl) qq16 _
                                                 (Tropic.spot_intro qq7 qq18 11 qq16 15 rfl rfl) e _ (Tropic.spot_intro qq7 qq18 13 e 15 rfl rfl) (@Tropic.Op.subRow qq7 e qq16)))
                                               have qq45 := Tropic.spot_intro qq7 qq18 10 (e - qq16) 15 rfl rfl
                                               have qq49 := fun (qq47 : ¬Tropic.Cmp qq7 (Scale.v G) e qq8) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut qq7 qq18 qq4 qq4 e _ (Tropic.spot_intro qq7 qq18 13 e 15 rfl rfl) qq8 _
                                                 (Tropic.spot_intro qq7 qq18 1 qq8 15 rfl rfl) qq9 (@Tropic.Step.cmp_z qq7 _ e qq8 qq47) _ (@Tropic.Mag.strong qq7 qq18 qq4 _ qq8 _ (Tropic.spot_intro qq7 qq18 1 qq8 15 rfl rfl) e _
                                                 (Tropic.spot_intro qq7 qq18 13 e 15 rfl rfl) qq47 (Tropic.Step.cmp_z _ _ _ _ qq9)) (@Tropic.checked qq7 qq18 _ 15 rfl rfl))
                                               have qq50 := Tropic.Op.impApp _ _ (@Scale.res_approx G e) (Classical.byContradiction qq49)
                                               have qq51 := @Iff.mp _ (¬Tropic.Cmp qq7 (Scale.v G) qq8 (e - qq16)) (@Iff.refl _) qq50
                                               have qq54 := Tropic.Op.scaleMul qq7 2 qq17 qq15 1 2 rfl (Tropic.Op.castRow qq7 2)
                                               have qq55 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq7 qq18 8 qq15 15 rfl rfl) _ _ (Tropic.spot_intro qq7 qq18 9 qq17 15 rfl rfl) _ _ qq54
                                               have qq56 := Tropic.Lin.ofZero _ _ false qq15 _ (Tropic.Lin.rzNeg _ _ _ qq55)
                                               have qq68 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq7 qq18 1 qq8 15 rfl rfl)
                                               have qq69 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq68)
                                               have qq71 := Tropic.Mag.ofUnit _ _ qq11 _ (Tropic.Mag.negUnit _ _ _ qq68)
                                               have qq74 := fun (qq72 : Tropic.Good qq7 false false qq14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq72)
                                               have qq91 := Tropic.spot_intro qq7 qq18 12 (Scale.R.val (dim X)) 15 rfl rfl
                                               have qq96 := @Iff.mp _ (Tropic.Cmp qq7 qq12 (Scale.R.val (dim X)) qq8) (@RTrop.grow G (Clock.d c) (dim X) 1) vol
                                               have qq107 := Tropic.Mag.ofUnit _ _ qq4 _ (Tropic.Mag.negUnit _ _ _ qq68)
                                               have qq131 := fun (qq129 : Tropic.Good qq7 true true qq4) => have qq130 := (Tropic.Step.sign_zero qq7 qq4 (trop_hnatCast (Clock.q c)) qq129 :); (Tropic.Step.cmp_z _ _ _ _ qq28 qq130 :)
                                               have qq137 := fun (qq1 : ¬Much (Clock.d c) (2 * qq3) 1) => have qq60 := (fun (qq59 : ¬Grow (Clock.d c) 1 (2 * qq3)) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq59) :); have qq61 := (@Iff.mp _
                                                 (Tropic.Cmp qq7 qq12 qq8 qq15) (@RTrop.grow G _ _ _) (Classical.byContradiction qq60) :); have qq62 := (Tropic.Step.cmp_link _ _ _ _ qq61 (Tropic.Step.cmp_z _ _ _ _ qq9) :); have qq64 := (fun
                                                 (qq53 : ¬Tropic.Cmp qq7 qq11 qq15 qq17) => have qq57 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq7 qq18 9 qq17 15 rfl rfl) qq53 :); have qq58 := (Tropic.Lin.times _ _ _ _
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) qq57 2 :); (Tropic.Lin.finish qq7 qq18 false qq15 true (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.spot_intro qq7 qq18 8 qq15 15 rfl rfl)
                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 9)) 2))))
                                                 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) 2)) (Tropic.Lin.plus _ _ _ _ _ qq56 _ qq58) 0 (@Tropic.checked qq7 qq18 _ 15 rfl rfl) qq62 :) :); have qq67 := (fun
                                                 (qq52 : Tropic.Good qq7 false false qq16) => have qq65 := (Tropic.Step.prod_left qq7 qq16 (Scale.R.val (dim X)) qq17 rfl qq52 :); (Tropic.Step.cmp_link _ _ _ _
                                                 (Classical.byContradiction qq64) qq62 qq65 :) :); have qq95 := (fun (qq92 : Tropic.Good qq7 false false (Scale.R.val (dim X))) => have qq93 := (Tropic.Step.prod_right qq7 qq16 (Scale.R.val
                                                 (dim X)) qq17 rfl qq92 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq64) qq62 qq93 :) :); have qq124 := (fun (qq38 : Tropic.Promo qq7 true qq4 qq12) =>
                                                 have qq79 := (Tropic.Step.cmp_link _ qq11 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq38) (Tropic.Step.cmp_z _ _ _ _ qq28) :); have qq80 := (Tropic.Mag.weak _ _ _ qq11 _ _
                                                 (Tropic.spot_intro qq7 qq18 6 qq12 15 rfl rfl) _ _ (Tropic.spot_intro qq7 qq18 7 qq14 15 rfl rfl) (Tropic.Step.cost_lb qq7 qq12) qq79 (Tropic.Mag.rootMark qq7 qq11) :);
                                                 have qq81 := (Tropic.Mag.weak _ _ _ qq11 _ _ (Tropic.spot_intro qq7 qq18 2 qq4 15 rfl rfl) _ _ (Tropic.spot_intro qq7 qq18 6 qq12 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq38)
                                                 (Tropic.Step.cmp_z _ _ _ _ qq28) (Tropic.Mag.rootMark qq7 qq11) :); have qq84 := (fun (qq70 : Tropic.Cmp qq7 qq11 qq14 qq8) => have qq75 := (Tropic.Mag.weak _ _ _ _ _ _
                                                 (Tropic.spot_intro qq7 qq18 7 qq14 15 rfl rfl) _ _ (Tropic.spot_intro qq7 qq18 1 qq8 15 rfl rfl) qq70 qq74 (Tropic.Mag.rootMark qq7 qq11) :); have qq76 := (Tropic.Mag.forceMark _ _ _ _ _
                                                 (Tropic.spot_intro qq7 qq18 7 qq14 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq71 _ qq75) (@Tropic.checked qq7 qq18 _ 15 rfl rfl) :); have qq77 := (Tropic.Mag.marked _ _ _ _ _
                                                 (Tropic.spot_intro qq7 qq18 7 qq14 15 rfl rfl) qq76 :); have qq78 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq11 _ qq68) _ qq77 :); have qq82 := (Tropic.Mag.plus _ _ _ _ qq78 _
                                                 (Tropic.Mag.plus _ _ _ _ qq80 _ qq81) :); have qq83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq18 1 qq8 15 rfl rfl) _ _ (Tropic.spot_intro qq7 qq18 2 qq4 15 rfl rfl) qq28
                                                 (Tropic.Step.cmp_z _ _ _ _ qq9) _ qq82 (@Tropic.checked qq7 qq18 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ qq83 :) :); have qq85 := (Tropic.Mag.weak _ _ _ qq11 _ _
                                                 (Tropic.spot_intro qq7 qq18 7 qq14 15 rfl rfl) _ _ (Tropic.spot_intro qq7 qq18 6 qq12 15 rfl rfl) (Tropic.Step.cost_ub _ _ qq84) qq74 (Tropic.Mag.twoMark qq7 (Scale.v G)) :);
                                                 have qq86 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq18 6 qq12 15 rfl rfl) _ _ (Tropic.spot_intro qq7 qq18 1 qq8 15 rfl rfl) (@Scale.R.mod G (Scale.res G qq4)) qq79
                                                 (Tropic.Mag.rootMark qq7 (Scale.v G)) :); have qq87 := (Tropic.Mag.plus _ _ _ _ qq69 _ (Tropic.Mag.plus _ _ _ _ qq85 _ qq86) :); have qq88 := (Tropic.Mag.forceMark _ _ _ _ _
                                                 (Tropic.spot_intro qq7 qq18 7 qq14 15 rfl rfl) _ qq87 (@Tropic.checked qq7 qq18 _ 15 rfl rfl) :); have qq89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq18 1 qq8 15 rfl rfl) _ _
                                                 (Tropic.spot_intro qq7 qq18 8 qq15 15 rfl rfl) qq61 (Tropic.Step.cmp_z _ _ _ _ qq9) qq88 :); have qq90 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 qq18 _ _
                                                 (@Tropic.Mag.ofMul qq7 qq18 qq16 _ (Tropic.spot_intro qq7 qq18 11 qq16 15 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq18 12 _ 15 rfl rfl) qq17 _ (Tropic.spot_intro qq7 qq18 9 qq17 15 rfl rfl) rfl
                                                 (@Tropic.Step.cmp_link qq7 qq11 qq15 qq17 (Classical.byContradiction qq64) qq62))) _ qq89 :); have qq97 := (Tropic.Mag.weak _ _ _ _ _ _ qq91 _ _
                                                 (Tropic.spot_intro qq7 qq18 1 qq8 15 rfl rfl) qq96 qq95 qq88 :); have qq101 := (fun (qq46 : Tropic.Cmp qq7 qq11 qq16 (e - qq16)) => have qq98 := (Tropic.Mag.plus _ _ _ _ qq97 _
                                                 (@Tropic.Mag.plus qq7 qq18 _ _ (@Tropic.Mag.weak qq7 qq18 _ qq11 qq15 _ (Tropic.spot_intro qq7 qq18 8 qq15 15 rfl rfl) qq17 _ (Tropic.spot_intro qq7 qq18 9 qq17 15 rfl rfl)
                                                 (Classical.byContradiction qq64) qq62 (Tropic.Mag.twoMark qq7 (Scale.v G))) _ (@Tropic.Mag.weak qq7 qq18 _ qq11 qq16 _ (Tropic.spot_intro qq7 qq18 11 qq16 15 rfl rfl) _ _ qq45 qq46 qq67
                                                 (Tropic.Mag.twoMark qq7 (Scale.v G)))) :); have qq99 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq69 _ qq90) _ qq98 :); have qq100 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq45 _ _
                                                 (Tropic.spot_intro qq7 qq18 1 qq8 15 rfl rfl) qq51 (Tropic.Step.cmp_link _ _ _ _ qq46 qq67) _ qq99 (@Tropic.checked qq7 qq18 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ qq100 :) :);
                                                 have qq102 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq45 qq101 :); have qq105 := (fun (qq42 : ¬Tropic.Cmp qq7 qq11 qq16 e) => have qq44 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                 (Tropic.spot_intro qq7 qq18 13 e 15 rfl rfl) qq42 :); have qq103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) qq44 (Tropic.Pack.spot
                                                 (Nat.pow 15 10)) qq102 :); (Tropic.Lin.finish qq7 qq18 false qq16 true (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.spot_intro qq7 qq18 11 qq16 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Pack.spot (Nat.pow 15 10)))) (Tropic.Lin.plus _ _ _ _ _ qq43 _ qq103) 0 (@Tropic.checked qq7 qq18 _ 15 rfl rfl) qq67 :) :);
                                                 have qq106 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq105) qq67 :); have qq116 := (fun (qq41 : Tropic.Cmp qq7 qq11 qq12 qq4) => have qq108 := (Tropic.Mag.plus _ _ _ _
                                                 (@Tropic.Mag.plus qq7 qq18 qq4 _ (@Tropic.Mag.weak qq7 qq18 qq4 qq11 qq14 _ (Tropic.spot_intro qq7 qq18 7 qq14 15 rfl rfl) qq12 _ (Tropic.spot_intro qq7 qq18 6 qq12 15 rfl rfl)
                                                 (Tropic.Step.cost_ub _ _ qq84) qq74 (@Tropic.Mag.twoMark qq7 qq4)) _ (@Tropic.Mag.marked qq7 qq18 qq4 qq4 _ qq27 (@Tropic.Mag.rootMark qq7 qq4))) _ (@Tropic.Mag.plus qq7 qq18 qq4 _
                                                 (@Tropic.Mag.weak qq7 qq18 qq4 qq11 qq4 _ (Tropic.spot_intro qq7 qq18 2 qq4 15 rfl rfl) _ _ qq27 (Tropic.Step.cost_lb qq7 qq4) (Tropic.Step.cmp_z _ _ _ _ qq28)
                                                 (@Tropic.Mag.twoMark qq7 qq4)) _ (@Tropic.Mag.weak qq7 qq18 qq4 qq11 qq12 _ (Tropic.spot_intro qq7 qq18 6 qq12 15 rfl rfl) qq4 _ (Tropic.spot_intro qq7 qq18 2 qq4 15 rfl rfl) qq41 qq79
                                                 (@Tropic.Mag.twoMark qq7 qq4))) :); have qq109 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq7 qq18 7 qq14 15 rfl rfl) _ qq108 (@Tropic.checked qq7 qq18 _ 15 rfl rfl) :);
                                                 have qq110 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq18 1 qq8 15 rfl rfl) _ _ (Tropic.spot_intro qq7 qq18 8 qq15 15 rfl rfl) qq61 (Tropic.Step.cmp_z _ _ _ _ qq9) qq109 :);
                                                 have qq111 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 qq18 qq4 _ (@Tropic.Mag.ofMul qq7 qq18 qq16 _ (Tropic.spot_intro qq7 qq18 11 qq16 15 rfl rfl) _ _ qq91 qq17 _
                                                 (Tropic.spot_intro qq7 qq18 9 qq17 15 rfl rfl) rfl (@Tropic.Step.cmp_link qq7 qq11 qq15 qq17 (Classical.byContradiction qq64) qq62))) _ qq110 :);
                                                 have qq112 := (Tropic.Mag.weak _ _ _ _ _ _ qq91 _ _ (Tropic.spot_intro qq7 qq18 1 qq8 15 rfl rfl) qq96 qq95 qq109 :); have qq113 := (Tropic.Mag.plus _ _ _ _ qq112 _
                                                 (@Tropic.Mag.plus qq7 qq18 qq4 _ (@Tropic.Mag.weak qq7 qq18 qq4 qq11 qq15 _ (Tropic.spot_intro qq7 qq18 8 qq15 15 rfl rfl) qq17 _ (Tropic.spot_intro qq7 qq18 9 qq17 15 rfl rfl)
                                                 (Classical.byContradiction qq64) qq62 (@Tropic.Mag.twoMark qq7 qq4)) _ (@Tropic.Mag.weak qq7 qq18 qq4 qq11 qq16 _ (Tropic.spot_intro qq7 qq18 11 qq16 15 rfl rfl) e _
                                                 (Tropic.spot_intro qq7 qq18 13 e 15 rfl rfl) (Classical.byContradiction qq105) qq67 (@Tropic.Mag.twoMark qq7 qq4))) :); have qq114 := (Tropic.Mag.plus _ _ _ _
                                                 (Tropic.Mag.plus _ _ _ _ qq107 _ qq111) _ qq113 :); have qq115 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq18 13 e 15 rfl rfl) _ _
                                                 (Tropic.spot_intro qq7 qq18 1 qq8 15 rfl rfl) qq9 qq106 _ qq114 (@Tropic.checked qq7 qq18 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ qq115 :) :);
                                                 have qq117 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq7 qq18 2 qq4 15 rfl rfl) qq116 :); have qq121 := (fun (qq39 : ¬Tropic.Promo qq7 false qq12 qq13) =>
                                                 have qq118 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq18 0 qq13 15 rfl rfl) qq39 :); have qq119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 15 2))) qq117 (Tropic.Pack.spot (Nat.pow 15 0)) qq118 :); (Tropic.Lin.finish qq7 qq18 true qq12 true (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro qq7 qq18 6 qq12 15 rfl rfl)
                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Lin.plus _ _ _ _ _ qq40 _ qq119) 0
                                                 (@Tropic.checked qq7 qq18 _ 15 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ qq38) :) :); have qq122 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq121) :);
                                                 have qq123 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq18 0 qq13 15 rfl rfl) _ _ (Tropic.spot_intro qq7 qq18 1 qq8 15 rfl rfl) qq36
                                                 (Tropic.Step.cmp_link _ qq11 _ _ qq122 qq79) _ (@Tropic.Mag.plus qq7 qq18 _ _ (@Tropic.Mag.plus qq7 qq18 _ _ qq69 _ (@Tropic.Mag.scaleLB qq7 qq18 _ qq12 _
                                                 (Tropic.spot_intro qq7 qq18 7 qq14 15 rfl rfl))) _ (@Tropic.Mag.plus qq7 qq18 _ _ qq85 _ (@Tropic.Mag.weak qq7 qq18 _ qq11 qq12 _ (Tropic.spot_intro qq7 qq18 6 qq12 15 rfl rfl) qq13 _
                                                 (Tropic.spot_intro qq7 qq18 0 qq13 15 rfl rfl) qq122 qq79 (Tropic.Mag.twoMark qq7 (Scale.v G))))) (@Tropic.checked qq7 qq18 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ qq123 :) :);
                                                 have qq125 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq18 6 qq12 15 rfl rfl) qq124 :); have qq133 := (fun (qq37 : ¬Tropic.Promo qq7 true qq4 qq13) =>
                                                 have qq126 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq18 0 qq13 15 rfl rfl) qq37 :); have qq127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 15 6))) qq125 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) qq126 :); have qq128 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq7 qq18 _ qq4 _
                                                 (@Tropic.Lin.radd qq7 qq18 qq13 _ (@Tropic.spot_intro qq7 qq18 0 qq13 15 rfl rfl) qq12 _ (@Tropic.spot_intro qq7 qq18 6 qq12 15 rfl rfl) qq4 _ (Tropic.spot_intro qq7 qq18 2 qq4 15 rfl rfl)
                                                 (@Tropic.Op.subRow qq7 qq4 qq12))) _ qq127 :); (Tropic.Lin.finish qq7 qq18 true qq4 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro qq7 qq18 2 qq4 15 rfl rfl) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) qq128 0 (@Tropic.checked qq7 qq18 _ 15 rfl rfl) qq131 :) :);
                                                 have qq134 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq133) :); have qq135 := (Tropic.Step.cmp_link _ qq11 _ _ qq134 (Tropic.Step.cmp_z _ _ _ _ qq28) :);
                                                 have qq136 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) qq36 qq135 _ (@Tropic.Mag.plus qq7 qq18 _ _
                                                 (@Tropic.Mag.strong qq7 qq18 _ qq11 qq8 _ (Tropic.spot_intro qq7 qq18 1 qq8 15 rfl rfl) qq4 _ (Tropic.spot_intro qq7 qq18 2 qq4 15 rfl rfl) qq28 (Tropic.Step.cmp_z _ _ _ _ qq9)) _
                                                 (@Tropic.Mag.weak qq7 qq18 _ qq11 qq4 _ (Tropic.spot_intro qq7 qq18 2 qq4 15 rfl rfl) qq13 _ (Tropic.spot_intro qq7 qq18 0 qq13 15 rfl rfl) qq134 (Tropic.Step.cmp_z _ _ _ _ qq28)
                                                 (Tropic.Mag.twoMark qq7 (Scale.v G)))) (@Tropic.checked qq7 qq18 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ qq136 :)
                                               exact Classical.byContradiction qq137)

  have debt' : debt ≼ₐ[c.d] 1 := by
    have l : 0 ≤ debt := fill_nonneg _ w
    have r : debt ≤ X.dim := fill_le _ w
    (set_option backward.isDefEq.respectTransparency false in
     have qq3 := @Scale.instIsStrictOrderedRingR G
     let qq4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := qq3 }
     let qq5 := Tropic.Step.one qq4
     have qq7 := fun (qq2 : Tropic.Good qq4 false false qq5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true qq2)
     let qq9 := Tropic.Op.sub qq4 debt (dim X)
     let qq10 : (Tropic.Basis qq4) := { base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq5) fun h => debt) (Tropic.fork qq4 2 (fun h => dim X) fun h => qq9) }
     have qq12 := @Iff.mp _ (Tropic.Good qq4 true true qq9) (Tropic.Op.leSub qq4 debt (dim X)) r
     have qq13 := Tropic.Lin.ofGood _ _ _ debt _ _ _ (Tropic.spot_intro qq4 qq10 3 qq9 7 rfl rfl) qq12
     let qq17 := Scale.res G (hnatCast (Clock.q c))
     have qq26 := Tropic.checked qq4 qq10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
     have qq28 := fun (qq1 : ¬Grow (Clock.d c) debt 1) => have qq19 := (fun (qq16 : Tropic.Good qq4 true true debt) => Tropic.Step.cmp_z qq4 qq17 debt qq5 qq1 (Tropic.Step.sign_zero qq4 debt l qq16) :); have qq21 := (fun
       (qq8 : ¬Tropic.Promo qq4 true debt (dim X)) => have qq11 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq4 qq10 2 (dim X) 7 rfl rfl) qq8 :); have qq14 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 7 2))) qq11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) qq13 :); have qq15 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq4 _ _ debt _ (@Tropic.Lin.radd qq4 _ _ _ (@Tropic.spot_intro qq4 _ 3 _ 7 rfl rfl) _ _
       (@Tropic.spot_intro qq4 _ 2 _ 7 rfl rfl) debt _ (@Tropic.spot_intro qq4 _ 1 debt 7 rfl rfl) (@Tropic.Op.subRow qq4 debt _))) _ qq14 :); (Tropic.Lin.finish qq4 qq10 true debt true (Tropic.Pack.spot (Nat.pow 7 1))
       (@Tropic.spot_intro qq4 _ 1 debt 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) qq15 0 (@Tropic.checked qq4 qq10 _ 7 rfl rfl) qq19 :) :); have qq22 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction qq21) :); have qq23 := (Tropic.Step.cmp_link _ (Tropic.Step.two qq4) _ _ qq22 (Tropic.Step.cmp_z qq4 qq17 debt qq5 qq1) :); have qq24 := (Tropic.Mag.weak qq4 qq10 qq17 qq17 (dim X) (Tropic.Pack.spot
       (Nat.pow 7 2)) (Tropic.spot_intro qq4 qq10 2 (dim X) 7 rfl rfl) qq5 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.spot_intro qq4 qq10 0 qq5 7 rfl rfl) vol qq23 (Tropic.Mag.rootMark qq4 qq17) :); have qq25 := (Tropic.Mag.weak _ _ _
       (Tropic.Step.two qq4) _ _ (Tropic.spot_intro qq4 qq10 1 debt 7 rfl rfl) _ _ (Tropic.spot_intro qq4 qq10 2 (dim X) 7 rfl rfl) qq22 (Tropic.Step.cmp_z qq4 qq17 debt qq5 qq1) (Tropic.Mag.twoMark qq4 qq17) :);
       have qq27 := (Tropic.Mag.forceOut qq4 qq10 qq17 qq17 qq5 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.spot_intro qq4 qq10 0 qq5 7 rfl rfl) debt (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.spot_intro qq4 qq10 1 debt 7 rfl rfl) qq1 qq7
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))
       (Tropic.Mag.plus _ _ _ _ qq24 _ qq25) qq26 :); (Tropic.Mag.finish _ _ qq27 :)
     exact Classical.byContradiction qq28)
  have toss : debt ≤ₐ[c.d] debt - fee := by (set_option backward.isDefEq.respectTransparency false in
                                             have qq3 := @Scale.instIsStrictOrderedRingR G
                                             let qq4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := qq3 }
                                             let qq5 := debt - (debt - fee)
                                             let qq6 := max qq5 0
                                             let qq7 := Tropic.Step.zero qq4
                                             let qq8 := Tropic.Op.sub qq4 qq6 qq7
                                             let qq9 := Tropic.Step.one qq4
                                             let qq10 : (Tropic.Basis qq4) := { base := 17, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => fee) fun h => qq9) (Tropic.fork qq4 2 (fun h => qq6) fun h => qq8))
                                                                                  (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h => debt - fee) fun h => debt) (Tropic.fork qq4 6 (fun h => qq5) (Tropic.fork qq4 7 (fun h =>
                                               Tropic.Op.sub qq4 qq6 qq5) fun h => qq7))) }
                                             have qq11 := Tropic.spot_intro qq4 qq10 4 (debt - fee) 17 rfl rfl
                                             have qq12 := Tropic.Lin.radd _ _ _ _ qq11 _ _ (Tropic.spot_intro qq4 qq10 0 fee 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq10 5 debt 17 rfl rfl) (Tropic.Op.subRow qq4 debt fee)
                                             have qq13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq4 qq10 6 qq5 17 rfl rfl) _ _ qq11 _ _ (Tropic.spot_intro qq4 qq10 5 debt 17 rfl rfl) (Tropic.Op.subRow qq4 debt (debt - fee))
                                             have qq14 := Tropic.Lin.rzPlus _ _ _ qq12 _ (Tropic.Lin.rzNeg _ _ _ qq13)
                                             have qq15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq4 qq10 _ _ (@Tropic.spot_intro qq4 qq10 7 _ 17 rfl rfl) qq5 _ (Tropic.spot_intro qq4 qq10 6 qq5 17 rfl rfl) qq6 _
                                               (@Tropic.spot_intro qq4 qq10 2 qq6 17 rfl rfl) (@Tropic.Op.subRow qq4 qq6 qq5)) _ (@Tropic.Lin.rzNeg qq4 qq10 _ (@Tropic.Lin.radd qq4 qq10 qq8 _
                                               (@Tropic.spot_intro qq4 qq10 3 qq8 17 rfl rfl) qq7 _ (@Tropic.spot_intro qq4 qq10 8 qq7 17 rfl rfl) qq6 _ (@Tropic.spot_intro qq4 qq10 2 qq6 17 rfl rfl) (@Tropic.Op.subRow qq4 qq6 qq7)))
                                             have qq16 := Tropic.Lin.ofZero _ _ true qq8 _ (Tropic.Lin.rzPlus _ _ _ qq14 _ qq15)
                                             have qq17 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) qq7)
                                             have qq18 := Tropic.Lin.ofGood _ _ _ qq8 _ _ _ (Tropic.spot_intro qq4 qq10 8 qq7 17 rfl rfl) qq17
                                             have qq19 := Tropic.Lin.plus _ _ _ _ _ qq16 (Tropic.Pack.spot (Nat.pow 17 8)) qq18
                                             let qq23 := Tropic.Step.two qq4
                                             have qq24 := Tropic.Lin.ofZero _ _ false qq6 _ (@Tropic.Lin.rzNeg qq4 qq10 _ (@Tropic.Lin.radd qq4 qq10 qq8 _ (@Tropic.spot_intro qq4 qq10 3 qq8 17 rfl rfl) qq7 _
                                               (Tropic.spot_intro qq4 qq10 8 qq7 17 rfl rfl) qq6 _ (Tropic.spot_intro qq4 qq10 2 qq6 17 rfl rfl) (@Tropic.Op.subRow qq4 qq6 qq7)))
                                             have qq25 := Tropic.Lin.ofGood _ _ false qq6 false _ _ (Tropic.spot_intro qq4 qq10 8 qq7 17 rfl rfl) rfl
                                             let qq29 := Scale.res G (hnatCast (Clock.q c))
                                             have qq31 := @Iff.mp _ (¬Tropic.Cmp qq4 qq29 qq9 fee) (Iff.refl (¬Grow (Clock.d c) 1 fee)) fee'
                                             have qq50 := Tropic.checked qq4 qq10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))))) 17 rfl rfl
                                             have qq52 := fun (qq1 : ¬AlmostLE (Clock.d c) debt (debt - fee)) => have qq30 := (fun (qq28 : ¬Tropic.Cmp qq4 qq29 qq9 qq6) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq28) :);
                                               have qq32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq30) (Tropic.Step.cmp_z _ _ _ _ qq31) :); have qq34 := (fun (qq22 : ¬Tropic.Cmp qq4 qq23 qq6 qq8) =>
                                               have qq26 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq4 qq10 3 qq8 17 rfl rfl) qq22 :); have qq27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 8)) qq25
                                               (Tropic.Pack.spot (Nat.pow 17 3)) qq26 :); (Tropic.Lin.finish qq4 qq10 false qq6 false (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.spot_intro qq4 qq10 2 qq6 17 rfl rfl) (Tropic.Pack.plus
                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Lin.plus _ _ _ _ _ qq24 _ qq27) 0 (@Tropic.checked qq4 qq10 _ 17 rfl rfl) qq32 :) :);
                                               have qq36 := (fun (qq21 : ¬Tropic.Good qq4 false false (Tropic.Op.sub qq4 qq6 qq5)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq34) qq32
                                               (Tropic.Op.maxComp qq4 qq5 qq7 qq21) :); have qq37 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq36) :); have qq38 := (Tropic.Lin.ofGood _ _ _ qq8 _ _ _
                                               (@Tropic.spot_intro qq4 qq10 7 _ 17 rfl rfl) qq37 :); have qq43 := (fun (qq40 : Tropic.Good qq4 true true qq8) => have qq41 := (Tropic.Step.sign_zero _ qq8 (Tropic.Op.maxY qq4 qq5 qq7) qq40 :);
                                               (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq34) qq32 qq41 :) :); have qq45 := (fun (qq2 : ¬Tropic.Promo qq4 true qq8 fee) => have qq20 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                               (Tropic.spot_intro qq4 qq10 0 fee 17 rfl rfl) qq2 :); have qq39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) qq20 (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 17 7))) qq38 :); (Tropic.Lin.finish qq4 qq10 true qq8 true (Tropic.Pack.spot (Nat.pow 17 3)) (@Tropic.spot_intro qq4 _ 3 qq8 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 17 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 17 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 17 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 17 2))))))) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))
                                               (Tropic.Lin.plus _ _ _ _ _ qq19 _ qq39) 0 (@Tropic.checked qq4 qq10 _ 17 rfl rfl) qq43 :) :); have qq46 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq45) :);
                                               have qq47 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq34) qq32 :); have qq48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq10 1 qq9 17 rfl rfl) _ _
                                               (Tropic.spot_intro qq4 qq10 2 qq6 17 rfl rfl) (Classical.byContradiction qq30) (Tropic.Step.cmp_z _ _ _ _ qq31) (Tropic.Mag.rootMark qq4 qq29) :); have qq49 := (Tropic.Mag.plus _ _ _ _ qq48 _
                                               (@Tropic.Mag.plus qq4 qq10 qq29 _ (@Tropic.Mag.weak qq4 qq10 qq29 qq23 qq6 _ (Tropic.spot_intro qq4 qq10 2 qq6 17 rfl rfl) qq8 _ (Tropic.spot_intro qq4 qq10 3 qq8 17 rfl rfl)
                                               (Classical.byContradiction qq34) qq32 (@Tropic.Mag.twoMark qq4 qq29)) _ (@Tropic.Mag.weak qq4 qq10 qq29 qq23 qq8 _ (Tropic.spot_intro qq4 qq10 3 qq8 17 rfl rfl) fee _
                                               (Tropic.spot_intro qq4 qq10 0 fee 17 rfl rfl) qq46 qq47 (@Tropic.Mag.twoMark qq4 qq29))) :); have qq51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq10 0 fee 17 rfl rfl) _ _
                                               (Tropic.spot_intro qq4 qq10 1 qq9 17 rfl rfl) qq31 (Tropic.Step.cmp_link _ qq23 _ _ qq46 qq47) _ qq49 qq50 :); (Tropic.Mag.finish _ _ qq51 :)
                                             exact Classical.byContradiction qq52)
  apply toss.trans
  apply Clock.lost _ (by (set_option backward.isDefEq.respectTransparency false in
                          let qq2 := debt - fee
                          have qq3 := @Scale.instIsStrictOrderedRingR G
                          let qq4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := qq3 }
                          let qq5 := Scale.res G (hnatCast (Clock.q c))
                          let qq6 := Tropic.Step.one qq4
                          have qq7 := @Iff.mp _ (¬Tropic.Cmp qq4 qq5 qq6 fee) (Iff.refl (¬Grow (Clock.d c) 1 fee)) fee'
                          let qq9 := Tropic.Step.two qq4
                          let qq10 : (Tropic.Basis qq4) := { base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq6) fun h => qq2) (Tropic.fork qq4 2 (fun h => fee) fun h => debt) }
                          have qq11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq4 qq10 1 qq2 7 rfl rfl) _ _ (Tropic.spot_intro qq4 qq10 2 fee 7 rfl rfl) _ _ (Tropic.spot_intro qq4 qq10 3 debt 7 rfl rfl) (Tropic.Op.subRow qq4 debt fee)
                          have qq12 := Tropic.Lin.ofZero _ _ false qq2 _ (Tropic.Lin.rzNeg _ _ _ qq11)
                          have qq17 := Tropic.checked qq4 qq10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                          have qq28 := Tropic.checked qq4 qq10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                          have qq30 := fun (qq1 : ¬Grow (Clock.d c) qq2 1) => have qq19 := (fun (qq13 : Tropic.Cmp qq4 qq9 qq2 debt) => have qq14 := (Tropic.Step.cmp_link _ _ _ _ qq13 (Tropic.Step.cmp_z qq4 qq5 qq2 qq6 qq1) :);
                            have qq15 := (Tropic.Mag.weak qq4 qq10 qq5 qq5 debt (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.spot_intro qq4 qq10 3 debt 7 rfl rfl) qq6 (Tropic.Pack.spot (Nat.pow 7 0))
                            (Tropic.spot_intro qq4 qq10 0 qq6 7 rfl rfl) debt' qq14 (Tropic.Mag.rootMark qq4 qq5) :); have qq16 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq10 1 qq2 7 rfl rfl) _ _
                            (Tropic.spot_intro qq4 qq10 3 debt 7 rfl rfl) qq13 (Tropic.Step.cmp_z qq4 qq5 qq2 qq6 qq1) (Tropic.Mag.twoMark qq4 qq5) :); have qq18 := (Tropic.Mag.forceOut qq4 qq10 qq5 qq5 qq6 (Tropic.Pack.spot (Nat.pow 7 0))
                            (Tropic.spot_intro qq4 qq10 0 qq6 7 rfl rfl) qq2 (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.spot_intro qq4 qq10 1 qq2 7 rfl rfl) qq1 (Tropic.Step.cmp_z _ _ _ _ qq7) (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))
                            (Tropic.Mag.plus _ _ _ _ qq15 _ qq16) qq17 :); (Tropic.Mag.finish _ _ qq18 :) :); have qq20 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq4 qq10 3 debt 7 rfl rfl) qq19 :); have qq24 := (fun
                            (qq8 : ¬Tropic.Cmp qq4 qq9 qq2 fee) => have qq21 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq4 qq10 2 fee 7 rfl rfl) qq8 :); have qq22 := (Tropic.Lin.plus qq4 qq10 false qq2
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) qq20 (Tropic.Pack.spot (Nat.pow 7 2)) qq21 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro qq4 _ 1 qq2 7 rfl rfl) _
                            (Tropic.Lin.plus _ _ _ _ _ qq12 _ qq22) 0 (@Tropic.checked qq4 qq10 _ 7 rfl rfl) (Tropic.Step.cmp_z qq4 qq5 qq2 qq6 qq1) :) :); have qq25 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq24)
                            (Tropic.Step.cmp_z qq4 qq5 qq2 qq6 qq1) :); have qq26 := (Tropic.Mag.strong _ _ qq5 _ _ _ (Tropic.spot_intro qq4 qq10 2 fee 7 rfl rfl) _ _ (Tropic.spot_intro qq4 qq10 0 qq6 7 rfl rfl) qq7 qq25 :);
                            have qq27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq10 1 qq2 7 rfl rfl) _ _ (Tropic.spot_intro qq4 qq10 2 fee 7 rfl rfl) (Classical.byContradiction qq24) (Tropic.Step.cmp_z qq4 qq5 qq2 qq6 qq1)
                            (Tropic.Mag.twoMark qq4 qq5) :); have qq29 := (Tropic.Mag.forceOut qq4 qq10 qq5 qq5 qq6 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.spot_intro qq4 qq10 0 qq6 7 rfl rfl) qq2 (Tropic.Pack.spot (Nat.pow 7 1))
                            (Tropic.spot_intro qq4 qq10 1 qq2 7 rfl rfl) qq1 (Tropic.Step.cmp_z _ _ _ _ qq7) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) (Tropic.Mag.plus _ _ _ _ qq26 _ qq27) qq28 :); (Tropic.Mag.finish _ _ qq29 :)
                          exact Classical.byContradiction qq30))
  unfold debt fee
  linarith only [main]

end Convolution
end OAI.NumberTheory.EllipticRank.SAM
