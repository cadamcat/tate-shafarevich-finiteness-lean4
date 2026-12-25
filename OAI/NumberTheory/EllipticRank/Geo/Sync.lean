-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Geo.Rainbow
public import OAI.NumberTheory.EllipticRank.SAM.Sync

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

namespace Console

variable {p : (fixed Stage)} {V : C.Obj} (a : Console p V)

open scoped SAM

/-- A legalized union bound via averaging rather than external bad sets. -/
private theorem shared {I J : NSA.Obj.{0}} [G.Small I] [Testable J] [Nonempty J]
    (f : J → I → G.R) (c : G.R) (h : ∀ i, (ravg fun j => f j i) ≤ c)
    (nn : ∀ j i, 0 ≤ f j i) (lf : Legal f) :
    ∃ j, ∀ i, f j i ≤ G.res (hcard I) * c := by
  cases isEmpty_or_nonempty I
  · exact ⟨Classical.arbitrary _,isEmptyElim⟩
  have : Testable I := Scale.Small.testable G _
  obtain ⟨j,m⟩ := (show Legal (fun j => ravg (f j)) from by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto I J_1)) (plot_proof fun i => this)) (plot_proof fun i =>
                                                              SAM.instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (Plot.app (lf J_1) ‹Plot x›)).exists_min
  have e : ravg (f j) ≤ c :=
    calc
      _ = ravg (fun _ : J => ravg (f j)) := (ravg_const _).symm
      _ ≤ ravg (fun j => ravg (f j)) := ravg_mono (by exact fun I_1 => plot_fun fun J_1 r x a => legal_auto (ravg (f j)) J_1) (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto I J_1)) (plot_proof fun i => this)) (plot_proof fun i => SAM.instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (Plot.app (lf J_1) ‹Plot x›)) m
      _ ≤ c := by
        rw [SAM.ravg_swap (hf := by exact fun I => lf I) _]
        exact (ravg_mono (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto J J_1)) (plot_proof fun i => ‹Testable J›)) (plot_proof fun i =>
                               SAM.instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El J)›)) (plot_fun fun J_2 r x_1 a => Plot.app (Plot.app (lf J_2) ‹Plot x_1›) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
          (legal_ieval_const r J_2) (plot_id J_2))))) (by exact fun I_1 => plot_fun fun J r x a => legal_auto c J) h).trans_eq (ravg_const _)
  refine ⟨j, fun i => (Scale.single_le_sum (by exact fun I_1 => Plot.app (lf I_1) (legal_auto j I_1)) (nn j) i).trans ?_⟩
  rw [SAM.sum_eq_mul_ravg (h := by exact fun I_1 => Plot.app (lf I_1) (legal_auto j I_1)) _]
  exact mul_le_mul_of_nonneg_left e (by (set_option backward.isDefEq.respectTransparency false in
                                         rename_i qi1 _ _ _
                                         let q2 := Scale.res G (hnatCast (hcard I))
                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                         let q6 := Scale.R.val q2
                                         let q7 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6
                                         let q8 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => hnatCast (hcard I) - q6) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q7)) (Tropic.fork q5 3
                                           (fun h => q6) (Tropic.fork q5 4 (fun h => hnatCast (hcard I)) fun h => Tropic.Step.zero q5)) }
                                         have q9 := Tropic.spot_intro q5 q8 0 (hnatCast (hcard I) - q6) 9 rfl rfl
                                         have q10 := Tropic.spot_intro q5 q8 4 (hnatCast (hcard I)) 9 rfl rfl
                                         have q11 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q5 q8 3 q6 9 rfl rfl) _ _ q10 (Tropic.Op.subRow q5 (hnatCast (hcard I)) q6)
                                         have q12 := Tropic.Lin.ofGood _ _ true q6 false _ _ q10 (trop_hnatCast (hcard I))
                                         let q23 := Tropic.Step.two q5
                                         have q24 := Tropic.spot_intro q5 q8 1 (Tropic.Step.one q5) 9 rfl rfl
                                         have q33 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) (Tropic.Step.one q5) (hnatCast (hcard I) - q6)) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@Scale.small_mod G I qi1))
                                         have q36 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzNeg q5 q8 _ (@Tropic.Lin.radd q5 q8 q7 _ (Tropic.spot_intro q5 q8 2 q7 9 rfl rfl) q6 _ (Tropic.spot_intro q5 q8 3 q6 9 rfl rfl) _ _
                                           (@Tropic.spot_intro q5 q8 5 _ 9 rfl rfl) (@Tropic.Op.subRow q5 _ q6)))
                                         have q37 := Tropic.spot_intro q5 q8 5 (Tropic.Step.zero q5) 9 rfl rfl
                                         have q45 := Tropic.checked q5 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                                         have q47 := fun (q1 : ¬0 ≤ q2) => have q16 := (fun (q15 : Tropic.Good q5 true false q6) => q1 (@Iff.mpr _ _ (@RTrop.le G _ q2) q15) :); have q18 := (fun (q3 : ¬Tropic.Promo q5 true q6 (hnatCast
                                           (hcard I) - q6)) => have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 4)) q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) (@Tropic.Lin.ofNotPromo q5 q8 q6 _ _ _ q9 q3) :);
                                           have q14 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q11) _ q13 :); (Tropic.Lin.finish q5 q8 true q6 false (Tropic.Pack.spot (Nat.pow 9 3))
                                           (@Tropic.spot_intro q5 _ 3 q6 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) q14 0 (@Tropic.checked q5 q8 _ 9 rfl rfl) q16 :) :);
                                           have q19 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q18) :); have q22 := (fun (q20 : Tropic.Good q5 false false q6) => have q21 := (@Iff.mpr _ (Tropic.Good q5 true false q6)
                                           (@RTrop.le G 0 q2) (Tropic.Step.of_zero q5 q6 false q20) :); (q1 q21 :) :); have q29 := (fun (q26 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q6) => have q27 := (Tropic.Step.of_zero q5 q6 false
                                           (@Iff.mp _ _ (@Tropic.Op.eqZero q5 q6) q26) :); have q28 := (@Iff.mpr _ (Tropic.Good q5 true false q6) (@RTrop.le G 0 q2) q27 :); (q1 q28 :) :); have q30 := (Tropic.Op.impApp _ _
                                           (@Scale.R.gap G 0 q2) (Iff.mpr (@Iff.refl _) q29) :); have q32 := (fun (q25 : ¬Tropic.Cmp q5 (Scale.v G) (Tropic.Step.one q5) q7) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q7) (@Iff.refl _) q30
                                           (@Iff.mpr _ _ (@Iff.refl _) q25) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q5 q8 2 q7 9 rfl rfl) (Classical.byContradiction q32) (Tropic.Step.cmp_z _ _ _ _ q33)
                                           (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q40 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) (Tropic.Step.cmp_z _ _ _ _ q33) :); have q42 := (fun
                                           (q35 : ¬Tropic.Cmp q5 q23 q7 q6) => have q38 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q8 3 q6 9 rfl rfl) q35 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ false q7 true _ _ q37 rfl) (Tropic.Pack.spot (Nat.pow 9 3)) q38 :); (Tropic.Lin.finish q5 q8 false q7 true (Tropic.Pack.spot (Nat.pow 9 2))
                                           (Tropic.spot_intro q5 q8 2 q7 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 9 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q39) 0
                                           (@Tropic.checked q5 q8 _ 9 rfl rfl) q40 :) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q8 2 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q8 3 q6 9 rfl rfl)
                                           (Classical.byContradiction q42) q40 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q44 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q8 _ q23 q6 _
                                           (Tropic.spot_intro q5 q8 3 q6 9 rfl rfl) _ _ q9 q19 q22 (@Tropic.Mag.twoMark q5 _)) _ q43 :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q24 q33 (Tropic.Step.cmp_link _ q23 _ _ q19 q22) _
                                           (Tropic.Mag.plus _ _ _ _ q34 _ q44) q45 :); (Tropic.Mag.finish _ _ q46 :)
                                         exact Classical.byContradiction q47))

/-- Kernel length on head. -/
def loss (r : Stories p) (f : Steps p) := (a.head f ⊓ (a.run r f).ker).dim

theorem legal_loss : Legal a.loss := by unfold loss head; exact fun I => plot_fun fun J r x a_1 => plot_fun fun J_1 r x_1 a_2 => Plot.app (Plot.app (Sub.legal_dim J_1) (legal_auto V J_1)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J_1)
  (legal_auto V J_1)) (Plot.app (legal_view a J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Slot ρ.1.2 → Prop) (fun ρ => Seat (Step.head ρ.2)) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Stage) (fun ρ =>
  Step ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) J_1) ‹Plot x_1›)))) (Plot.app (Plot.app (Plot.app (Hom.legal_ker J_1) (legal_auto V J_1)) (legal_auto V J_1)) (Plot.app (Plot.app
  (legal_run a J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)))

variable [track : Track p G]
open scoped Track SAM.Clock

set_option maxHeartbeats 4000000 in
/-- Own-slice loss controls expected loss after synchronization. -/
private theorem mean_loss (r : Stories p) (f : Steps p)
    (h : a.loss (oneSlice r f) f ≤ gap p G 25) :
    (ravg fun z : ((meter p G).Time ×ᵢ (meter p G).Time) => a.loss (rainbow r (ifst z) (isnd z)) f) ≤ gap p G 24 := by
  have : Testable (meter p G).Time := Scale.Small.testable G _
  have b := SAM.synchrony (meter p G) C a.beat a.beat (num p)
    (fun j => a.run (oneSlice r j) f) (a.head f)
    num_inj num_rate (by (set_option backward.isDefEq.respectTransparency false in
                          let q8 := fun (ρ : PUnit.{1}) => Stage
                          have q9 := NSA.instAllLegalEl (fixed (Option ((ρ : Sigma q8) × Recipe ρ.2)))
                          exact fun (q1 : Probe) => have q14 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (Steps p)) (q5 : Plot q4) => have q7 := (fun (q6 : NSA.Obj.El q2.obj) =>
                            @oneSlice._proof_1 p r (q4 q6) :); have q10 := (@legal_auto _ _ _ q9 (Transfer.Prog.push (Sigma q8) (fun ρ => Recipe ρ.2) (Transfer.Prog.readType (Sigma q8) (fun ρ => Recipe ρ.2) (Transfer.Prog.push PUnit.{1} q8
                            (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} q8 (fixed Stage) Transfer.Prog.empty p) r) q2 :); have q11 := (Transfer.Prog.plot_push _ (fun ρ => Step ρ.1.2) q10 q5 :);
                            have q12 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_run G kx C p V a q2) (fun i => oneSlice r (q4 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q7 q11) :); have q13 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                            (Steps p)) f q2 :); (Plot.app q12 q13 :) :); (@plot_fun q1 (fun i => NSA.Obj.El (Steps p)) (fun i x => Hom V V) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn (Steps p)) (fun i x =>
                                                                            Hom.instLawZoneSpace) (fun i j => run a (oneSlice r j) f) q14 :)))
    (fun _ => a.run_lock _ _)
    (a.wave_stable (P:=front f) (by (suffices q0 : ∀ {p : Stage} (f : Step p), Rotates (Seat (Step.head f)) from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q15 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2
                                          (q4.run i))) (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                          (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@front._proof_1 p f) _ q8 :);
                                          have q10 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2)
                                          (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (front f) (fun i =>
                                          ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Seat (Step.head (q5 i))) q7 q9 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => Rotates ρ.2) _ _ q10 :); have q13 := (fun (q12 : ShelfModel.Sample) =>
                                          @q0 (q2 (q4.run q12)) (q5 q12) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q11 q13) :) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                          (@Transfer.Prog.models_empty q1) q3 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q16 :); (Transfer.discharge _ _ _ _ _ q17 q15 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q18 :)
                                        exact Transfer.doneClose _ _ q20); clear p a track mean_loss r f h this; intro p f); exact f.rotates_head))
    (by (set_option backward.isDefEq.respectTransparency false in
         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
         let q5 := Scale.R.val (Sub.dim (head a f))
         let q6 := Tropic.Step.one q4
         have q10 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 (Scale.R.val (dim V)) q6) (Tropic.fork q4 3 (fun h => Scale.R.val
           (dim V)) fun h => Tropic.Op.sub q4 q5 (Scale.R.val (dim V)))) }) 2 (Tropic.Op.sub q4 (Scale.R.val (dim V)) q6) 11 rfl rfl
         have q11 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 (Scale.R.val (dim V)) q6) (Tropic.fork q4 3 (fun h => Scale.R.val
           (dim V)) fun h => Tropic.Op.sub q4 q5 (Scale.R.val (dim V)))) }) 0 q6 11 rfl rfl
         have q12 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 (Scale.R.val (dim V)) q6) (Tropic.fork q4 3 (fun h => Scale.R.val
           (dim V)) fun h => Tropic.Op.sub q4 q5 (Scale.R.val (dim V)))) }) 3 (Scale.R.val (dim V)) 11 rfl rfl
         have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (Tropic.Op.subRow q4 (Scale.R.val (dim V)) q6)
         have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) _ _ q12 _ _ (@Tropic.spot_intro q4 _ 1 q5 11 rfl rfl) (Tropic.Op.subRow q4 q5 (Scale.R.val (dim V)))
         have q15 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
         have q17 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q6) (@Iff.mp _ _ (@RTrop.eq G _ _) (@length G kx C p V a)))
         have q18 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 (Scale.R.val (dim V)) q6) (Tropic.fork q4 3 (fun h => Scale.R.val
           (dim V)) fun h => Tropic.Op.sub q4 q5 (Scale.R.val (dim V)))) }) 4 (Tropic.Op.sub q4 q5 (Scale.R.val (dim V))) 11 rfl rfl
         have q19 := Iff.mp (@RTrop.le G (Sub.dim (head a f)) (dim V)) (@Sub.dim_le G kx C V (head a f))
         have q20 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q5 (Scale.R.val (dim V)))) (Tropic.Op.leSub q4 q5 (Scale.R.val (dim V))) q19
         have q21 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q10 q17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q18 q20)
         have q23 := @Iff.mp _ (Tropic.Good q4 true false q5) (@RTrop.le G 0 (Sub.dim (head a f))) (@Sub.dim_nonneg G kx C V (head a f))
         have q28 := Tropic.Mag.twoMark q4 (Scale.R.val (Scale.res G (hnatCast (SAM.Clock.q (meter p G)))))
         have q29 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 (Scale.R.val (dim V)) q6) (Tropic.fork q4 3 (fun h => Scale.R.val
           (dim V)) fun h => Tropic.Op.sub q4 q5 (Scale.R.val (dim V)))) }) 1 q5 11 rfl rfl
         have q32 := fun (q1 : ¬Grow (SAM.Clock.d (meter p G)) (Sub.dim (head a f)) 1) => have q7 := (fun (q2 : Tropic.Cmp q4 (Scale.R.val (Scale.res G (hnatCast (SAM.Clock.q (meter p G))))) q5 q6) => q1 (@Iff.mpr _ _
           (@RTrop.grow G _ _ _) q2) :); have q8 := (Tropic.Step.cmp_link q4 (Scale.v G) q5 q6 (@Scale.R.mod G (Sub.dim (head a f))) (Tropic.Step.cmp_z _ _ _ _ q7) :); have q25 := (fun (q22 : Tropic.Good q4 true true q5) =>
           Tropic.Step.cmp_z _ _ _ _ q7 (Tropic.Step.sign_zero _ _ q23 q22) :); have q27 := (fun (q9 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q5 q6) => have q16 := (Tropic.Lin.plus _ _ _ _ _ q15 (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q9) :); (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4
           (Scale.R.val (dim V)) q6) (Tropic.fork q4 3 (fun h => Scale.R.val (dim V)) fun h => Tropic.Op.sub q4 q5 (Scale.R.val (dim V)))) }) true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q4 _ 1 q5 11 rfl rfl)
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q21) 0 (@Tropic.checked q4 _ _ 11 rfl rfl) q25 :) :);
           have q30 := (Tropic.Mag.weak _ _ _ _ _ _ q29 _ _ q11 (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q7) q28 :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _
           (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q7 q8 _ q30 (@Tropic.checked q4 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q31 :)
         exact Classical.byContradiction q32)) f
  have img (r) : ((a.run r f).image (a.head f)).dim = (a.head f).dim - a.loss r f :=
    eq_sub_of_add_eq' ((a.run r f).dim_inf_ker_add_image _)
  rw [SAM.ravg_pair' (hf := by (set_option backward.isDefEq.respectTransparency false in
                                let q5 := HFin (SAM.Clock.N (meter p G))
                                let q7 := internalSpace Dyn
                                let q22 := fun (ρ : PUnit.{1}) => Stage
                                have q23 := NSA.instAllLegalEl (fixed (Option ((ρ : Sigma q22) × Recipe ρ.2)))
                                let q29 := fun j => run a (oneSlice r j) f
                                have q36 := @Track.instSmallSteps p G track
                                exact fun (q1 : Probe) => have q38 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q5) (q6 : Plot q4) => have q35 := (fun (q8 : Probe) (q9 : NSA.Obj.El
                                  (Arr q8.obj q2.obj)) (q10 : NSA.Obj.El q8.obj → NSA.Obj.El q5) (q11 : Plot q10) => have q12 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q8 :); have q13 := (Plot.app (Plot.app
                                  (@Hom.legal_image G kx C q8) q12) q12 :); have q14 := (@SAM.legal_echo _ kx C (meter p G) V V _ (@Track.instSmallSteps p G track) (beat a) q8 :); have q15 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Arr
                                  (Steps p) (fixed ℕ))) (num p) q8 :); have q28 := (fun (q16 : Probe) (q17 : NSA.Obj.El (Arr q16.obj q8.obj)) (q18 : NSA.Obj.El q16.obj → NSA.Obj.El (Steps p)) (q19 : Plot q18) => have q21 := (fun
                                  (q20 : NSA.Obj.El q16.obj) => @oneSlice._proof_1 p r (q18 q20) :); have q24 := (@legal_auto _ _ _ q23 (Transfer.Prog.push (Sigma q22) (fun ρ => Recipe ρ.2) (Transfer.Prog.readType (Sigma q22) (fun ρ =>
                                  Recipe ρ.2) (Transfer.Prog.push PUnit.{1} q22 (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} q22 (fixed Stage) Transfer.Prog.empty p) r) q16 :); have q25 := (Transfer.Prog.plot_push _
                                  (fun ρ => Step ρ.1.2) q24 q19 :); have q26 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_run G kx C p V a q16) (fun i => oneSlice r (q18 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 q25) :);
                                  have q27 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Steps p)) f q16 :); (Plot.app q26 q27 :) :); have q30 := (@plot_fun q8 (fun i => NSA.Obj.El (Steps p)) (fun i x => Hom V V) q7 C.zoneSpace (fun i =>
                                  instLawElInternalSpaceDyn (Steps p)) (fun i x => Hom.instLawZoneSpace) (fun i => q29) q28 :); have q31 := (Plot.app (@legal_ieval_const q8.obj q2.obj q9 q8) (plot_id q8) :); have q32 := (Plot.app (Plot.app
                                  (Plot.app q14 q15) q30) (Plot.app (Plot.asLegal q6 q8) q31) :); have q33 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C V) (head a f) q8 :); (Plot.app (Plot.app (@Sub.legal_dim G kx C q8) q12) (Plot.app
                                  (Plot.app q13 (Plot.app q32 q11)) q33) :) :); (@plot_fun q2 (fun i => NSA.Obj.El q5) (fun i x => Scale.R G) q7 (Space.witness q7) (fun i => instLawElInternalSpaceDyn q5) (fun i x =>
                                  Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => Sub.dim (Hom.image (SAM.echo (beat a) (num p) q29 (q4 i) b) (head a f))) q35 :) :);
                                  (@plot_fun q1 (fun i => NSA.Obj.El q5) (fun i x => NSA.Obj.El q5 → Scale.R G) q7 (Space.hom q7 (Space.witness q7)) (fun i => instLawElInternalSpaceDyn q5) (fun i x => instLawForallHom) (fun i a_1 b =>
                                     Sub.dim (Hom.image (SAM.echo (beat a) (num p) q29 a_1 b) (head a f))) q38 :))) _] at b
  simp_rw [← a.rainbow_run,img] at b
  rw [ravg_sub (by exact fun I => plot_fun fun J r x a_1 => legal_auto (Sub.dim (head a f)) J) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                    let q5 := HFin (SAM.Clock.N (meter p G))
                                                                                                    let q6 := ProdObj q5 q5
                                                                                                    let q11 := fun (ρ : (_ : PUnit.{1}) × Stage) => Recipe ρ.2
                                                                                                    have q12 := NSA.instAllLegalEl (fixed (Option ((_ : Sigma q11) × ℕ)))
                                                                                                    have q16 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                                                                                                    exact fun (q1 : Probe) => have q25 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q6)
                                                                                                      (q7 : Plot q4) => have q10 := (fun (q8 : NSA.Obj.El q2.obj) => @rainbow._proof_1 p (SAM.Clock.N (meter p G)) r (ifst (q4 q8)) (isnd
                                                                                                      (q4 q8)) :); have q13 := (@legal_auto _ _ _ q12 (Transfer.Prog.push (Sigma q11) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                                                                                      ((_ : PUnit.{1}) × Stage) q11 (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                                                                                                      (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) r) (SAM.Clock.N
                                                                                                      (meter p G))) q2 :); have q15 := (fun (q14 : NSA.Obj.El q2.obj) => @ifst._proof_1 q5 q5 (q4 q14) :); have q17 := (@legal_auto _ _ _ q16
                                                                                                      (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                                                      (GermKit.U.standard Type) Transfer.Prog.empty q5) q5) q2 :); have q18 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) q17 q7 :);
                                                                                                      have q19 := (@Transfer.Prog.plot_push _ _ (fun ρ => Fin ρ.2) _ _ (fun i => ifst (q4 i)) q13
                                                                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q15 q18) :); have q21 := (fun (q20 : NSA.Obj.El q2.obj) => @isnd._proof_1 q5 q5 (q4 q20) :);
                                                                                                      have q22 := (@Transfer.Prog.plot_push _ _ (fun ρ => Fin ρ.1.2) _ _ (fun i => isnd (q4 i)) q19
                                                                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 q18) :); have q23 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_loss G kx C p V a q2) (fun i =>
                                                                                                      rainbow r (ifst (q4 i)) (isnd (q4 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q10 q22) :); have q24 := (@legal_auto _ _ _
                                                                                                      (NSA.instAllLegalEl (Steps p)) f q2 :); (Plot.app q23 q24 :) :);
                                                                                                      (@plot_fun q1 (fun i => NSA.Obj.El q6) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i =>
                                                                                                         instLawElInternalSpaceDyn q6) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i z => loss a (rainbow r (ifst z)
                                                                                                         (isnd z)) f) q25 :))),ravg_const] at b
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin (SAM.Clock.N (meter p G))) (instHFiniteHFin (SAM.Clock.N (meter p G)))
   have q3 := @SAM.instNonemptyElProdObj _ _ (@SAM.Clock.instNonemptyElTime G (meter p G)) (@SAM.Clock.instNonemptyElTime G (meter p G))
   let q4 := ravg fun (z : NSA.Obj.El (ProdObj (SAM.Clock.Time (meter p G)) (SAM.Clock.Time (meter p G)))) => loss a (rainbow r (ifst z) (isnd z)) f
   let q5 : (Hy ℝ) := hnatCast (SAM.Clock.q (meter p G))
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Tropic.Step.one q8
   let q11 := Scale.R.val (Scale.res G q5)
   have q12 := @instHFiniteProdObj _ _ (@SAM.instHFiniteOfTestable _ this) (@SAM.instHFiniteOfTestable _ this)
   have q13 := @SAM.instNonemptyElProdObj _ _ (@SAM.Clock.instNonemptyElTime G (meter p G)) (@SAM.Clock.instNonemptyElTime G (meter p G))
   let q14 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (Sub.dim (head a f) - loss a (oneSlice r f) f - (Sub.dim (head a f) - ravg fun (z : NSA.Obj.El (ProdObj (HFin (SAM.Clock.N (meter p G))) (HFin (SAM.Clock.N (meter p G))))) => loss a
     (rainbow r (ifst z) (isnd z)) f))) (@Scale.R.val G 0)
   have q16 := fun (q10 : Tropic.Cmp q8 q11 q9 q14) => Iff.mp (@Iff.refl _) b (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q10)
   have q17 := @Iff.mp _ (¬Tropic.Cmp q8 q5 (Scale.v G) q9) (@Iff.refl _) (@And.left _ _ (@SAM.Clock.q_trigger G _))
   let q18 := Tropic.Step.two q8
   let q19 := q5 - q11
   let q20 := q5 ^ 128
   let q21 := Nbar p ^ 500
   let q22 := Scale.R.val (Scale.res G (Abar p))
   let q23 := q22 ^ 24
   let q24 := Tropic.Op.inv q8 q23
   let q25 := Abar p - q22
   let q26 := Scale.R.val (loss a (oneSlice r f) f)
   let q27 := @Tropic.Basis.mk q8 (nat_lit 9264153) (@Tropic.fork q8 (nat_lit 15) (Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q19) fun h => q9) (Tropic.fork q8 2 (fun h => q5) fun h => Scale.v G))
     (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 (Scale.v G)) fun h => Tropic.Step.cost q8 q5) (Tropic.fork q8 6 (fun h => q11) fun h => Tropic.Op.sub q8 (Nbar p) q20))) (Tropic.fork q8 11 (Tropic.fork q8 9
     (Tropic.fork q8 8 (fun h => q20) fun h => Nbar p) (Tropic.fork q8 10 (fun h => Tropic.Op.sub q8 (Abar p) q21) fun h => q21)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => Abar p) fun h => q14) (Tropic.fork q8 14 (fun h => q22)
     fun h => q23)))) (@Tropic.fork q8 (nat_lit 23) (@Tropic.fork q8 (nat_lit 19) (@Tropic.fork q8 (nat_lit 17) (Tropic.fork q8 16 (fun h => q24) fun h => Tropic.Step.cost q8 q11) (@Tropic.fork q8 (nat_lit 18) (fun h => q25) (fun
     (x41 : ℕ) => @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val (Scale.res G (Abar p) ^ 24))))) (@Tropic.fork q8 (nat_lit 21) (@Tropic.fork q8 (nat_lit 20) (fun
     (x41 : ℕ) => @Tropic.Op.sub q8 (Scale.R.val q4) (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val (Scale.res G (Abar p) ^ 24)))) (fun h => Scale.R.val q4))
     (Tropic.fork q8 22 (fun h => Scale.R.val (Sub.dim (head a f)) - q26) fun h => q26))) (@Tropic.fork q8 (nat_lit 27) (Tropic.fork q8 (nat_lit 25) (Tropic.fork q8 (nat_lit 24) (fun (h : ℕ) => Scale.R.val (Sub.dim (head a f))) fun
     (h : ℕ) => Scale.R.val (Sub.dim (head a f)) - Scale.R.val (ravg fun (z : NSA.Obj.El (ProdObj (HFin (SAM.Clock.N (meter p G))) (HFin (SAM.Clock.N (meter p G))))) => loss a (rainbow r (ifst z) (isnd z)) f)) (Tropic.fork q8 (nat_lit 26)
     (fun (h : ℕ) => Scale.R.val (Sub.dim (head a f) - loss a (oneSlice r f) f) - Scale.R.val (Sub.dim (head a f) - ravg fun (z : NSA.Obj.El (ProdObj (HFin (SAM.Clock.N (meter p G))) (HFin (SAM.Clock.N (meter p G))))) => loss a (rainbow r
     (ifst z) (isnd z)) f)) fun (h : ℕ) => Tropic.Op.sub q8 q14 (Scale.R.val (Sub.dim (head a f) - loss a (oneSlice r f) f) - Scale.R.val (Sub.dim (head a f) - ravg fun (z : NSA.Obj.El (ProdObj (HFin (SAM.Clock.N (meter p G))) (HFin
     (SAM.Clock.N (meter p G))))) => loss a (rainbow r (ifst z) (isnd z)) f)))) (@Tropic.fork q8 (nat_lit 29) (@Tropic.fork q8 (nat_lit 28) (fun (x41 : ℕ) => @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
     (@Scale.R.val G 1) (Scale.R.val (Scale.res G (Abar p) ^ 25))) (fun h => Tropic.Op.inv q8 (q22 ^ 25))) (@Tropic.fork q8 (nat_lit 30) (fun (x41 : ℕ) => @Tropic.Op.sub q8 q26 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val (Scale.res G (Abar p) ^ 25)))) (fun h => q22 ^ 25))))))
   have q28 := Tropic.spot_intro q8 q27 3 (Scale.v G) 9264153 rfl rfl
   have q29 := Tropic.spot_intro q8 q27 4 (Tropic.Step.cost q8 (Scale.v G)) 9264153 rfl rfl
   have q30 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 q5 (Scale.v G))
   have q31 := Tropic.Mag.weak _ _ _ q18 _ _ q28 _ _ q29 (Tropic.Step.cost_lb q8 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q17) q30
   have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ _ _ _ (@Tropic.spot_intro q8 _ 4 _ 9264153 rfl rfl) (@Tropic.Mag.rightMark q8 _ q5 _ (@Tropic.Mag.rootMark q8 _))) _ q31
   have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 1 q9 9264153 rfl rfl))) _ q32
   have q34 := Tropic.checked q8 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9264153 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9264153 1))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9264153 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 3))))))) 9264153 rfl rfl
   have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q27 1 q9 9264153 rfl rfl) _ _ q28 q17 (Tropic.Step.cmp_z _ _ _ _ q16) _ q33 q34
   have q36 := @Iff.mp _ (¬Tropic.Cmp q8 q18 q5 q9) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))
   have q37 := Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q8 q27 2 q5 9264153 rfl rfl) _ _ (@Tropic.spot_intro q8 q27 5 _ 9264153 rfl rfl) (Tropic.Step.cost_lb q8 q5) (Tropic.Step.cmp_z _ _ _ _ q36) q30
   have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q27 _ q5 _ (@Tropic.spot_intro q8 q27 5 _ 9264153 rfl rfl) (@Tropic.Mag.leftMark q8 _ q5 _ (@Tropic.Mag.rootMark q8 _))) _ q37
   have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q27 _ _ (@Tropic.Mag.ofOne q8 q27 _ (Tropic.spot_intro q8 q27 1 q9 9264153 rfl rfl))) _ q38
   have q42 := fun (q6 : ¬Tropic.Cmp q8 (Scale.v G) q5 q9) => have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q27 1 q9 9264153 rfl rfl) _ _ (Tropic.spot_intro q8 q27 2 q5 9264153 rfl rfl) q6
     (Tropic.Step.cmp_z _ _ _ _ q16) _ q39 (@Tropic.checked q8 q27 _ 9264153 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q35 q40) :)
   have q43 := Tropic.Op.impApp _ _ (@Scale.res_approx G q5) (Classical.byContradiction q42)
   have q44 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q19) (@Iff.refl _) q43
   have q48 := Tropic.spot_intro q8 q27 12 (Abar p) 9264153 rfl rfl
   have q49 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q8 q27 2 q5 9264153 rfl rfl) _ _ (Tropic.spot_intro q8 q27 8 q20 9264153 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q36)
   have q50 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8 (Scale.v G) q5) _ q49
   have q51 := Tropic.spot_intro q8 q27 5 (Tropic.Step.cost q8 q5) 9264153 rfl rfl
   have q52 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Scale.v G) q5)
   have q53 := Tropic.Mag.marked _ _ _ _ _ q51 (Tropic.Mag.rightMark _ _ _ _ q52)
   have q54 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q50 500) _ (Tropic.Mag.times _ _ _ _ q53 64000)
   have q55 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q27 _ _ (@Tropic.Mag.ofOne q8 q27 _ (Tropic.spot_intro q8 q27 1 q9 9264153 rfl rfl))) _ q54
   have q56 := Tropic.spot_intro q8 q27 9 (Nbar p) 9264153 rfl rfl
   have q58 := Tropic.Lin.ofZero _ _ true q20 _ (@Tropic.Lin.rzNeg q8 q27 _ (@Tropic.Lin.radd q8 q27 _ _ (@Tropic.spot_intro q8 q27 7 _ 9264153 rfl rfl) q20 _ (Tropic.spot_intro q8 q27 8 q20 9264153 rfl rfl) _ _ q56
     (@Tropic.Op.subRow q8 _ q20)))
   have q59 := Tropic.spot_intro q8 q27 7 (Tropic.Op.sub q8 (Nbar p) q20) 9264153 rfl rfl
   have q60 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 _ q20) (@Track.link p G _))
   have q64 := fun (q62 : Tropic.Good q8 true true q20) => Tropic.Step.cmp_z _ _ _ _ q36 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q5 q20 127 rfl) (@Tropic.Step.sign_zero q8 q20 (@Tropic.Step.pow_even q8 q5 q20 64 rfl) q62))
   have q66 := fun (q57 : ¬Tropic.Promo q8 true q20 (Nbar p)) => have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 9))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q56 q57) (Tropic.Pack.spot
     (Nat.pow 9264153 7)) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q59 q60) :); (Tropic.Lin.finish q8 q27 true q20 true (Tropic.Pack.spot (Nat.pow 9264153 8)) (Tropic.spot_intro q8 q27 8 q20 9264153 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9264153 7)) (Tropic.Pack.spot (Nat.pow 9264153 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 9264153 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 9))) (Tropic.Pack.spot (Nat.pow 9264153 7))))
                                                                             (Tropic.Lin.plus _ _ _ _ _ q58 _ q61) 0 (@Tropic.checked q8 q27 _ 9264153 rfl rfl) q64 :)
   have q67 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q66)
   have q70 := fun (q68 : Tropic.Good q8 false false q20) => Tropic.Step.cmp_z _ _ _ _ q36 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q5 q20 127 rfl) q68)
   have q71 := Tropic.Mag.ofPow _ _ _ _ q56 _ _ (Tropic.spot_intro q8 q27 11 q21 9264153 rfl rfl) _ rfl (Tropic.Step.cmp_link _ q18 _ _ q67 q70)
   have q72 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8 (Scale.v G) q5) _ q71
   have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q27 _ _ (@Tropic.Mag.weak q8 q27 _ q18 q5 _ (Tropic.spot_intro q8 q27 2 q5 9264153 rfl rfl) _ _ q51 (Tropic.Step.cost_lb q8 q5) (Tropic.Step.cmp_z _ _ _ _ q36)
     (@Tropic.Mag.twoMark q8 _)) 64000) _ q72
   have q76 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 _ q20) (@Track.link p G _))
   have q79 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q66)
   have q81 := fun (q74 : ¬Tropic.Cmp q8 q18 (Nbar p) q20) => have q75 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q27 8 q20 9264153 rfl rfl) q74 :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9264153 8))) q75 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 7))) (Tropic.Lin.ofGood _ _ _ (Nbar p) _ _ _ q59 q76) :); have q78 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q27 _ _ _
     (@Tropic.Lin.radd q8 q27 _ _ q59 q20 _ (Tropic.spot_intro q8 q27 8 q20 9264153 rfl rfl) _ _ q56 (@Tropic.Op.subRow q8 _ q20))) _ q77 :);
     (Tropic.Lin.finish q8 q27 true (Nbar p) true (Tropic.Pack.spot (Nat.pow 9264153 9)) q56 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9264153 7)) (Tropic.Pack.spot (Nat.pow 9264153 8)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 7))))) q78 0
        (@Tropic.checked q8 q27 _ 9264153 rfl rfl) q79 :)
   have q82 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Scale.v G) q5)
   have q83 := Tropic.Mag.weak _ _ _ _ _ _ q56 _ _ (Tropic.spot_intro q8 q27 8 q20 9264153 rfl rfl) (Classical.byContradiction q81) (Tropic.Step.cmp_link _ q18 _ _ q67 q70) q82
   have q86 := Tropic.spot_intro q8 q27 10 (Tropic.Op.sub q8 (Abar p) q21) 9264153 rfl rfl
   have q87 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 _ q21) (@Track.A_rule p))
   have q91 := Tropic.Lin.ofZero _ _ true q21 _ (@Tropic.Lin.rzNeg q8 q27 _ (@Tropic.Lin.radd q8 q27 _ _ q86 q21 _ (Tropic.spot_intro q8 q27 11 q21 9264153 rfl rfl) _ _ q48 (@Tropic.Op.subRow q8 _ q21)))
   have q92 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 _ q21) (@Track.A_rule p))
   have q96 := fun (q94 : Tropic.Good q8 true true q21) => Tropic.Step.cmp_link _ q18 _ _ q67 q70 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 _ q21 499 rfl) (@Tropic.Step.sign_zero q8 q21 (@Tropic.Step.pow_even q8 _ q21 250 rfl) q94))
   have q98 := fun (q90 : ¬Tropic.Promo q8 true q21 (Abar p)) => have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 12))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q48 q90) (Tropic.Pack.spot
     (Nat.pow 9264153 10)) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q86 q92) :); (Tropic.Lin.finish q8 q27 true q21 true (Tropic.Pack.spot (Nat.pow 9264153 11)) (Tropic.spot_intro q8 q27 11 q21 9264153 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9264153 10)) (Tropic.Pack.spot (Nat.pow 9264153 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 9264153 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 12))) (Tropic.Pack.spot (Nat.pow 9264153 10))))
                                                                              (Tropic.Lin.plus _ _ _ _ _ q91 _ q93) 0 (@Tropic.checked q8 q27 _ 9264153 rfl rfl) q96 :)
   have q99 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q98)
   have q101 := fun (q84 : ¬Tropic.Cmp q8 q18 (Abar p) q21) => have q85 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q27 11 q21 9264153 rfl rfl) q84 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9264153 11))) q85 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 10))) (Tropic.Lin.ofGood _ _ _ (Abar p) _ _ _ q86 q87) :); have q89 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q27 _ _ _
     (@Tropic.Lin.radd q8 q27 _ _ (@Tropic.spot_intro q8 q27 10 _ 9264153 rfl rfl) q21 _ (Tropic.spot_intro q8 q27 11 q21 9264153 rfl rfl) _ _ q48 (@Tropic.Op.subRow q8 _ q21))) _ q88 :);
     (Tropic.Lin.finish q8 q27 true (Abar p) true (Tropic.Pack.spot (Nat.pow 9264153 12)) q48 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9264153 10)) (Tropic.Pack.spot (Nat.pow 9264153 11)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 10))))) q89 0
        (@Tropic.checked q8 q27 _ 9264153 rfl rfl) q99 :)
   have q102 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q98)
   have q105 := fun (q103 : Tropic.Good q8 false false q21) => Tropic.Step.cmp_link _ q18 _ _ q67 q70 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 _ q21 499 rfl) q103)
   have q106 := Tropic.Mag.weak _ _ _ _ _ _ q48 _ _ (Tropic.spot_intro q8 q27 11 q21 9264153 rfl rfl) (Classical.byContradiction q101) (Tropic.Step.cmp_link _ q18 _ _ q102 q105) q82
   have q107 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q83 500) _ q106
   have q108 := Tropic.Mag.plus _ _ _ _ q55 _ (Tropic.Mag.plus _ _ _ _ q73 _ q107)
   have q110 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q27 _ _ (@Tropic.Mag.ofOne q8 q27 _ (Tropic.spot_intro q8 q27 1 q9 9264153 rfl rfl))) _ (@Tropic.Mag.plus q8 q27 _ _ (@Tropic.Mag.marked q8 q27 _ _ _ q29
     (@Tropic.Mag.leftMark q8 _ _ q5 q52)) _ (@Tropic.Mag.weak q8 q27 _ q18 _ _ q28 _ _ q29 (Tropic.Step.cost_lb q8 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q17) q82))
   have q111 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q27 1 q9 9264153 rfl rfl) _ _ q28 q17 (Tropic.Step.cmp_z _ _ _ _ q16) _ q110 q34
   have q113 := fun (q47 : ¬Tropic.Cmp q8 (Scale.v G) (Abar p) q9) => have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q27 1 q9 9264153 rfl rfl) _ _ q48 q47 (Tropic.Step.cmp_z _ _ _ _ q16) _ q108
     (@Tropic.checked q8 q27 _ 9264153 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q109 q111) :)
   have q114 := Tropic.Op.impApp _ _ (@Scale.res_approx G (Abar p)) (Classical.byContradiction q113)
   have q115 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q25) (@Iff.refl _) q114
   have q118 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q27 _ (@Tropic.Lin.radd q8 q27 _ _ (@Tropic.spot_intro q8 q27 20 _ 9264153 rfl rfl) _ _ (@Tropic.spot_intro q8 q27 19 _ 9264153 rfl rfl) _ _
     (@Tropic.spot_intro q8 q27 21 _ 9264153 rfl rfl) (@Tropic.Op.subRow q8 _ _))) _ (@Tropic.Lin.radd q8 q27 _ _ (@Tropic.spot_intro q8 q27 22 _ 9264153 rfl rfl) q26 _ (@Tropic.spot_intro q8 q27 23 q26 9264153 rfl rfl) _ _
     (@Tropic.spot_intro q8 q27 24 _ 9264153 rfl rfl) (@Tropic.Op.subRow q8 _ q26))
   have q119 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q8 q27 _ _ (@Tropic.spot_intro q8 q27 19 _ 9264153 rfl rfl) q24 _ (Tropic.spot_intro q8 q27 16 q24 9264153 rfl rfl) 1 1 (@Tropic.Op.scaleMul q8 q9 q24 _ 1 1
     (@Tropic.Op.divRow q8 q9 q23) (@Tropic.Op.oneRow q8))) _ q118
   have q120 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q27 _ _ (@Tropic.spot_intro q8 q27 26 _ 9264153 rfl rfl) _ _ (@Tropic.spot_intro q8 q27 25 _ 9264153 rfl rfl) _ _ (@Tropic.spot_intro q8 q27 22 _ 9264153 rfl rfl)
     (@Tropic.Op.subRow q8 _ _)) _ (@Tropic.Lin.rzNeg q8 q27 _ (@Tropic.Lin.radd q8 q27 _ _ (@Tropic.spot_intro q8 q27 27 _ 9264153 rfl rfl) _ _ (@Tropic.spot_intro q8 q27 26 _ 9264153 rfl rfl) q14 _
     (@Tropic.spot_intro q8 q27 13 q14 9264153 rfl rfl) (@Tropic.Op.subRow q8 q14 _)))
   have q121 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q27 _ (@Tropic.Lin.radd q8 q27 _ _ (@Tropic.spot_intro q8 q27 25 _ 9264153 rfl rfl) _ _ (@Tropic.spot_intro q8 q27 21 _ 9264153 rfl rfl) _ _
     (@Tropic.spot_intro q8 q27 24 _ 9264153 rfl rfl) (@Tropic.Op.subRow q8 _ _))) _ q120
   have q122 := Tropic.Lin.ofZero _ _ true q24 _ (Tropic.Lin.rzPlus _ _ _ q119 _ q121)
   have q129 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q27 1 q9 9264153 rfl rfl)
   have q130 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q129) 64000
   have q139 := Tropic.spot_intro q8 q27 31 (q22 ^ 25 :) 9264153 rfl rfl
   have q147 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q27 q18 _ (@Tropic.Mag.negUnit q8 q27 _ q71)) _ (@Tropic.Mag.times q8 q27 q18 _ (@Tropic.Mag.weak q8 q27 q18 q18 q20 _
     (Tropic.spot_intro q8 q27 8 q20 9264153 rfl rfl) _ _ q56 q67 q70 (@Tropic.Mag.rootMark q8 q18)) 500)
   have q148 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q27 q18 _ (@Tropic.Mag.strong q8 q27 q18 q18 q9 _ (Tropic.spot_intro q8 q27 1 q9 9264153 rfl rfl) q5 _ (Tropic.spot_intro q8 q27 2 q5 9264153 rfl rfl) q36
     (Tropic.Step.cmp_z _ _ _ _ q16)) 63999) _ q147
   have q149 := Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q8 q27 11 q21 9264153 rfl rfl) _ _ q48 q102 q105 (Tropic.Mag.rootMark q8 q18)
   have q151 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q8 q27 _ _ (@Tropic.spot_intro q8 q27 28 _ 9264153 rfl rfl) _ _ (@Tropic.spot_intro q8 q27 29 _ 9264153 rfl rfl) 1 1 (@Tropic.Op.scaleMul q8 q9 _ _ 1 1 (@Tropic.Op.divRow q8 q9 _)
     (@Tropic.Op.oneRow q8)))
   have q152 := Tropic.Lin.rzPlus _ _ _ q151 _ (@Tropic.Lin.radd q8 q27 _ _ (@Tropic.spot_intro q8 q27 30 _ 9264153 rfl rfl) _ _ (@Tropic.spot_intro q8 q27 28 _ 9264153 rfl rfl) q26 _ (Tropic.spot_intro q8 q27 23 q26 9264153 rfl rfl)
     (@Tropic.Op.subRow q8 q26 _))
   have q153 := Tropic.spot_intro q8 q27 30 (@Tropic.Op.sub q8 q26 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val (Scale.res G (Abar p) ^ 25))) :) 9264153 rfl rfl
   have q154 := @Iff.mp (q26 ≤ Scale.R.val (gap p G 25)) (@Tropic.Good q8 true true (@Tropic.Op.sub q8 q26 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val (Scale.res G
     (Abar p) ^ 25)))) :) (@Tropic.Op.leSub q8 q26 _) (@Iff.mp _ _ (@RTrop.le G _ _) h)
   have q164 := Tropic.Lin.ofZero _ _ true q22 _ (@Tropic.Lin.rzNeg q8 q27 _ (@Tropic.Lin.radd q8 q27 q25 _ (Tropic.spot_intro q8 q27 18 q25 9264153 rfl rfl) q22 _ (Tropic.spot_intro q8 q27 14 q22 9264153 rfl rfl) _ _ q48
     (@Tropic.Op.subRow q8 _ q22)))
   have q170 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q27 17 _ 9264153 rfl rfl) (Tropic.Mag.rootMark q8 q11)
   have q188 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q129) 63999
   have q189 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q8 q27 _ q49)
   have q190 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q8 q27 1 q9 9264153 rfl rfl) _ _ (Tropic.spot_intro q8 q27 2 q5 9264153 rfl rfl) q36 (Tropic.Step.cmp_z _ _ _ _ q16)
   have q191 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q189 500) _ (Tropic.Mag.times _ _ _ _ q190 64000)
   have q192 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q8 q27 _ q71)
   have q193 := Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q8 q27 8 q20 9264153 rfl rfl) _ _ q56 q67 q70 (Tropic.Mag.twoMark q8 (Scale.v G))
   have q194 := Tropic.Mag.plus _ _ _ _ q192 _ (Tropic.Mag.times _ _ _ _ q193 500)
   have q196 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q27 18 q25 9264153 rfl rfl) _ _ (Tropic.spot_intro q8 q27 14 q22 9264153 rfl rfl) _ _ q48 (Tropic.Op.subRow q8 (Abar p) q22)
   have q197 := Tropic.Lin.rzPlus _ _ _ q196 _ (@Tropic.Lin.rzNeg q8 q27 _ (@Tropic.Lin.radd q8 q27 _ _ q86 q21 _ (Tropic.spot_intro q8 q27 11 q21 9264153 rfl rfl) _ _ q48 (@Tropic.Op.subRow q8 _ q21)))
   have q217 := Tropic.spot_intro q8 q27 17 (Tropic.Step.cost q8 q11) 9264153 rfl rfl
   have q218 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Scale.v G) q11)
   have q219 := Tropic.Mag.marked _ _ _ _ _ q217 (Tropic.Mag.rightMark _ _ _ _ q218)
   have q220 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q27 _ _ q129) _ (Tropic.Mag.times _ _ _ _ q219 64000)
   have q222 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Scale.v G) q11)
   have q228 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8 (Scale.v G) q11) _ (Tropic.Mag.negUnit _ _ _ q129)
   have q238 := Tropic.Lin.ofGood _ _ true q24 false _ _ (@Tropic.spot_intro q8 q27 27 _ 9264153 rfl rfl) (@Tropic.Op.maxX q8 _ _)
   have q242 := Iff.mpr (Tropic.Step.inv_good q8 q23 q24 rfl true false) (Tropic.Step.pow_even q8 q22 q23 12 rfl)
   have q313 := fun (q311 : Tropic.Good q8 true true q5) => have q312 := (Tropic.Step.sign_zero q8 q5 (trop_hnatCast (SAM.Clock.q (meter p G))) q311 :); (Tropic.Step.cmp_z _ _ _ _ q36 q312 :)
   have q319 := fun (q1 : ¬q4 ≤ gap p G 24) => have q125 := (fun (q123 : (@Not (@Tropic.Good q8 true false (@Tropic.Op.sub q8 (Scale.R.val q4) (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
     (@Scale.R.val G 1) (Scale.R.val (Scale.res G (Abar p) ^ 24))))) :)) => q1 (@Iff.mpr _ _ (@RTrop.le G q4 _) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 _ _) (@Tropic.Step.sign_cover q8 _ q123))) :);
     have q126 := (Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro q8 q27 20 _ 9264153 rfl rfl) (Classical.byContradiction q125) :); have q127 := (Tropic.Lin.plus _ _ _ _ _ q122 (Tropic.Pack.spot (Nat.pow 9264153 20)) q126 :);
     have q306 := (fun (q46 : Tropic.Promo q8 true q5 q11) => have q171 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.weak q8 q27 q11 q18 q11 _ (Tropic.spot_intro q8 q27 6 q11 9264153 rfl rfl) _ _
     (@Tropic.spot_intro q8 q27 17 _ 9264153 rfl rfl) (@Tropic.Step.cost_lb q8 q11) (@Tropic.Step.cmp_link q8 q18 q5 q11 (@Tropic.Step.promo_cmp q8 q5 q11 _ q46) (Tropic.Step.cmp_z _ _ _ _ q36)) (@Tropic.Mag.twoMark q8 q11)) 1536000 :);
     have q172 := (Tropic.Mag.plus _ _ _ _ q171 _ (@Tropic.Mag.times q8 q27 q11 _ (@Tropic.Mag.ofUnit q8 q27 q11 _ q49) 12000) :); have q173 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q170 1536000) _ q172 :);
     have q221 := (Tropic.Step.cmp_link _ q18 _ _ (Tropic.Step.promo_cmp _ _ _ _ q46) (Tropic.Step.cmp_z _ _ _ _ q36) :); have q223 := (Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q8 q27 6 q11 9264153 rfl rfl) _ _ q217
     (Tropic.Step.cost_lb q8 q11) q221 q222 :); have q224 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q223 64000) _ (@Tropic.Mag.times q8 q27 _ _ (@Tropic.Mag.ofUnit q8 q27 _ _ q49) 500) :); have q225 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q8 q27 _ _ (@Tropic.Mag.ofUnit q8 q27 _ _ q71) _ (@Tropic.Mag.times q8 q27 _ _ (@Tropic.Mag.weak q8 q27 _ q18 q5 _ (Tropic.spot_intro q8 q27 2 q5 9264153 rfl rfl) q11 _ (Tropic.spot_intro q8 q27 6 q11 9264153 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q46) (Tropic.Step.cmp_z _ _ _ _ q36) q222) 64000)) _ (@Tropic.Mag.plus q8 q27 _ _ (@Tropic.Mag.times q8 q27 _ _ (@Tropic.Mag.weak q8 q27 _ q18 _ _ q56 q20 _
     (Tropic.spot_intro q8 q27 8 q20 9264153 rfl rfl) (Classical.byContradiction q81) (Tropic.Step.cmp_link _ q18 _ _ q67 q70) q222) 500) _ (@Tropic.Mag.weak q8 q27 _ q18 _ _ q48 q21 _ (Tropic.spot_intro q8 q27 11 q21 9264153 rfl rfl)
     (Classical.byContradiction q101) (Tropic.Step.cmp_link _ q18 _ _ q102 q105) q222)) :); have q226 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q220 _ q224) _ q225 :); have q264 := (fun (q117 : Tropic.Promo q8 true
     (Abar p) q22) => have q131 := (Tropic.Step.cmp_link _ q18 _ _ (Tropic.Step.promo_cmp _ _ _ _ q117) (Tropic.Step.cmp_link _ q18 _ _ q102 q105) :); have q132 := (Tropic.Mag.ofPow _ _ _ _
     (Tropic.spot_intro q8 q27 14 q22 9264153 rfl rfl) _ _ (Tropic.spot_intro q8 q27 15 q23 9264153 rfl rfl) _ rfl q131 :); have q135 := (fun (q133 : Tropic.Good q8 false false q23) => Tropic.Step.cmp_link _ q18 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q117) (Tropic.Step.cmp_link _ q18 _ _ q102 q105) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q22 q23 23 rfl) q133) :); have q136 := (Tropic.Mag.ofInv _ _ _ _
     (Tropic.spot_intro q8 q27 15 q23 9264153 rfl rfl) _ _ (Tropic.spot_intro q8 q27 16 q24 9264153 rfl rfl) rfl q135 :); have q137 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q132) _ (Tropic.Mag.ofUnit _ _ q18 _ q136) :);
     have q138 := (Tropic.Mag.ofUnit _ _ q18 _ (@Tropic.Mag.negUnit q8 q27 _ (@Tropic.Mag.ofPow q8 q27 q22 _ (Tropic.spot_intro q8 q27 14 q22 9264153 rfl rfl) _ _ (@Tropic.spot_intro q8 q27 31 _ 9264153 rfl rfl) 25 rfl q131)) :);
     have q142 := (fun (q140 : (Tropic.Good q8 false false (q22 ^ 25) :)) => Tropic.Step.cmp_link _ q18 _ _ (Tropic.Step.promo_cmp _ _ _ _ q117) (Tropic.Step.cmp_link _ q18 _ _ q102 q105) (@Iff.mp _ _
     (@Tropic.Step.pow_zero_link q8 q22 _ 24 rfl) q140) :); have q143 := (Tropic.Mag.ofInv _ _ _ _ q139 _ _ (@Tropic.spot_intro q8 q27 29 _ 9264153 rfl rfl) rfl q142 :); have q144 := (Tropic.Mag.ofUnit _ _ q18 _
     (Tropic.Mag.negUnit _ _ _ q143) :); have q145 := (Tropic.Mag.plus _ _ _ _ q144 _ (@Tropic.Mag.times q8 q27 q18 _ (@Tropic.Mag.ofUnit q8 q27 q18 _ (@Tropic.Mag.negUnit q8 q27 _ q49)) 500) :); have q146 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q130 _ q137) _ (Tropic.Mag.plus _ _ _ _ q138 _ q145) :); have q168 := (fun (q166 : Tropic.Good q8 false false q24) => Tropic.Step.cmp_link _ q18 _ _ (Tropic.Step.promo_cmp _ _ _ _ q117)
     (Tropic.Step.cmp_link _ q18 _ _ q102 q105) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q22 q23 23 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q23 q24 rfl _ _) q166)) :); have q174 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q8 q27 q11 _ (@Tropic.Mag.ofUnit q8 q27 q11 _ (@Tropic.Mag.negUnit q8 q27 _ q129)) _ (@Tropic.Mag.plus q8 q27 q11 _ (@Tropic.Mag.ofUnit q8 q27 q11 _ q132) _ (@Tropic.Mag.ofUnit q8 q27 q11 _ q136))) _ q173 :);
     have q229 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8 (Scale.v G) q11) _ q136 :); have q230 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q228 2) _ q229 :); have q231 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q27 15 q23 9264153 rfl rfl) _ _ (Tropic.spot_intro q8 q27 1 q9 9264153 rfl rfl) (@Scale.R.mod G (Scale.res G (Abar p) ^ 24 :)) q135 (@Tropic.Mag.leftMark q8 _ _ q11 q218) :); have q236 := (fun
     (q160 : Tropic.Promo q8 true q24 q14) => have q169 := (Tropic.Step.cmp_link _ q18 _ _ (Tropic.Step.promo_cmp _ _ _ _ q160) q168 :); have q177 := (Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q8 q27 16 q24 9264153 rfl rfl) _ _
     (Tropic.spot_intro q8 q27 13 q14 9264153 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q160) q168 (Tropic.Mag.twoMark q8 q11) :); have q178 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q27 q11 _
     (@Tropic.Mag.weak q8 q27 q11 q18 _ _ q48 q21 _ (Tropic.spot_intro q8 q27 11 q21 9264153 rfl rfl) (Classical.byContradiction q101) (Tropic.Step.cmp_link _ q18 _ _ q102 q105) (@Tropic.Mag.twoMark q8 q11)) 24) _ q177 :);
     have q179 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q27 q11 _ (@Tropic.Mag.weak q8 q27 q11 q18 _ _ q56 q20 _ (Tropic.spot_intro q8 q27 8 q20 9264153 rfl rfl) (Classical.byContradiction q81)
     (Tropic.Step.cmp_link _ q18 _ _ q67 q70) (@Tropic.Mag.twoMark q8 q11)) 12000) _ q178 :); have q182 := (fun (q165 : Tropic.Promo q8 true q22 (Abar p)) => have q175 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q27 q11 _
     (@Tropic.Mag.weak q8 q27 q11 q18 q5 _ (Tropic.spot_intro q8 q27 2 q5 9264153 rfl rfl) q11 _ (Tropic.spot_intro q8 q27 6 q11 9264153 rfl rfl) (@Tropic.Step.promo_cmp q8 q5 q11 _ q46) (Tropic.Step.cmp_z _ _ _ _ q36)
     (@Tropic.Mag.twoMark q8 q11)) 1536000) _ (@Tropic.Mag.times q8 q27 q11 _ (@Tropic.Mag.weak q8 q27 q11 q18 q22 _ (Tropic.spot_intro q8 q27 14 q22 9264153 rfl rfl) _ _ q48 (@Tropic.Step.promo_cmp q8 q22 _ _ q165) q131
     (@Tropic.Mag.twoMark q8 q11)) 24) :); have q176 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q27 q11 _ (@Tropic.Mag.ofUnit q8 q27 q11 _ q71) 24) _ q175 :); have q180 := (Tropic.Mag.plus _ _ _ _ q174 _
     (Tropic.Mag.plus _ _ _ _ q176 _ q179) :); have q181 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q27 13 q14 9264153 rfl rfl) _ _ (Tropic.spot_intro q8 q27 1 q9 9264153 rfl rfl) q16 q169 _ q180
     (@Tropic.checked q8 q27 _ 9264153 rfl rfl) :); (Tropic.Mag.finish _ _ q181 :) :); have q186 := (fun (q163 : ¬Tropic.Promo q8 false q22 q25) => have q183 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q8 q27 18 q25 9264153 rfl rfl) q163 :); have q184 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 12))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q48 q182) (Tropic.Pack.spot
     (Nat.pow 9264153 18)) q183 :); (Tropic.Lin.finish q8 q27 true q22 true (Tropic.Pack.spot (Nat.pow 9264153 14)) (Tropic.spot_intro q8 q27 14 q22 9264153 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 9264153 18)) (Tropic.Pack.spot (Nat.pow 9264153 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 12)))
     (Tropic.Pack.spot (Nat.pow 9264153 18)))) (Tropic.Lin.plus _ _ _ _ _ q164 _ q184) 0 (@Tropic.checked q8 q27 _ 9264153 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q117) :) :); have q187 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q186) :); have q201 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q186) :); have q203 := (fun (q200 : Tropic.Promo q8 true q21 q25) => Tropic.Step.promo_sign _ _ _ _ q200
     (Tropic.Step.sign_cover _ _ q201) :); have q204 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q27 18 q25 9264153 rfl rfl) q203 :); have q205 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9264153 18))) q204 (Tropic.Pack.spot (Nat.pow 9264153 10)) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q86 q92) :); have q207 := (fun (q195 : ¬Tropic.Promo q8 true q21 q22) => have q198 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q8 q27 14 q22 9264153 rfl rfl) q195 :); have q199 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q197) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 14))) q198 :);
     (Tropic.Lin.finish q8 q27 true q21 true (Tropic.Pack.spot (Nat.pow 9264153 11)) (Tropic.spot_intro q8 q27 11 q21 9264153 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 9264153 18)) (Tropic.Pack.spot (Nat.pow 9264153 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9264153 10))
     (Tropic.Pack.spot (Nat.pow 9264153 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 12)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9264153 18))) (Tropic.Pack.spot (Nat.pow 9264153 10)))) (Tropic.Lin.plus _ _ _ _ _ q199 _ q205) 0 (@Tropic.checked q8 q27 _ 9264153 rfl rfl) q96 :) :); have q208 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q207) :); have q209 := (Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q8 q27 11 q21 9264153 rfl rfl) _ _ (Tropic.spot_intro q8 q27 14 q22 9264153 rfl rfl) q208 q105 (Tropic.Mag.twoMark q8 (Scale.v G)) :);
     have q210 := (Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q8 q27 14 q22 9264153 rfl rfl) _ _ (Tropic.spot_intro q8 q27 18 q25 9264153 rfl rfl) q187 q131 (Tropic.Mag.twoMark q8 (Scale.v G)) :);
     have q211 := (Tropic.Mag.plus _ _ _ _ q194 _ (Tropic.Mag.plus _ _ _ _ q209 _ q210) :); have q212 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q188 _ q191) _ q211 :); have q214 := (fun (q162 : ¬Tropic.Cmp q8
     (Scale.v G) q9 q25) => have q213 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q27 18 q25 9264153 rfl rfl) _ _ (Tropic.spot_intro q8 q27 1 q9 9264153 rfl rfl) q162 (Tropic.Step.cmp_link _ q18 _ _ q187 q131) _ q212
     (@Tropic.checked q8 q27 _ 9264153 rfl rfl) :); (Tropic.Mag.finish _ _ q213 :) :); have q216 := (fun (q161 : Tropic.Cmp q8 (Scale.v G) (Abar p) q9) => @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q25) (@Iff.refl _) (@Tropic.Op.impApp _ _
     (@Scale.res_approx G (Abar p)) q161) (Classical.byContradiction q214) :); have q227 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q27 1 q9 9264153 rfl rfl) _ _ q48 q216 (Tropic.Step.cmp_z _ _ _ _ q16) _ q226
     (@Tropic.checked q8 q27 _ 9264153 rfl rfl) :); have q232 := (Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q8 q27 16 q24 9264153 rfl rfl) _ _ (Tropic.spot_intro q8 q27 13 q14 9264153 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q160) q168 q222 :); have q233 := (Tropic.Mag.plus _ _ _ _ q230 _ (Tropic.Mag.plus _ _ _ _ q231 _ q232) :); have q234 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q27 13 q14 9264153 rfl rfl) _ _ (Tropic.spot_intro q8 q27 1 q9 9264153 rfl rfl) q16 q169 _ q233 (@Tropic.checked q8 q27 _ 9264153 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q227 q234) :) :);
     have q237 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q27 13 q14 9264153 rfl rfl) q236 :); have q239 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 13))) q237 (Tropic.Pack.spot
     (Nat.pow 9264153 27)) q238 :); have q246 := (fun (q241 : Tropic.Good q8 true true q24) => have q243 := (Iff.mp (Tropic.Step.inv_good q8 q23 q24 rfl false false) (Tropic.Step.sign_zero _ _ q242 q241) :); have q244 := (@Iff.mp
     (Tropic.Good q8 false false q23) (Tropic.Good q8 false false q22) (Tropic.Step.pow_zero_link q8 q22 q23 23 rfl) q243 :); (Tropic.Step.cmp_link _ q18 _ _ (Tropic.Step.promo_cmp _ _ _ _ q117)
     (Tropic.Step.cmp_link _ q18 _ _ q102 q105) q244 :) :); have q248 := (fun (q158 : Tropic.Good q8 true true q26) => have q159 := (Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q8 q27 23 q26 9264153 rfl rfl) q158 :);
     have q240 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 23))) q159 _ q239 :); (Tropic.Lin.finish q8 q27 true q24 true (Tropic.Pack.spot (Nat.pow 9264153 16))
     (Tropic.spot_intro q8 q27 16 q24 9264153 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9264153 19)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9264153 16)) 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9264153 20)) (Tropic.Pack.spot (Nat.pow 9264153 19))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9264153 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9264153 22)) (Tropic.Pack.spot (Nat.pow 9264153 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 24))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9264153 25)) (Tropic.Pack.spot (Nat.pow 9264153 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 24))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9264153 26)) (Tropic.Pack.spot (Nat.pow 9264153 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 9264153 27)) (Tropic.Pack.spot (Nat.pow 9264153 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 13)))))))) (Tropic.Pack.spot (Nat.pow 9264153 20))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9264153 23))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 13))) (Tropic.Pack.spot (Nat.pow 9264153 27))))) (Tropic.Lin.plus _ _ _ _ _ q127 _ q240) 0
     (@Tropic.checked q8 q27 _ 9264153 rfl rfl) q246 :) :); have q250 := (fun (q150 : (¬Tropic.Cmp q8 q18 q26 (Tropic.Op.inv q8 (q22 ^ 25)) :)) => have q155 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (@Tropic.spot_intro q8 q27 29 _ 9264153 rfl rfl) q150 :); have q156 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 29))) q155 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 30)))
     (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q153 q154) :); have q157 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q26 _ q152) _ q156 :); (Tropic.Lin.finish q8 q27 true q26 true (Tropic.Pack.spot (Nat.pow 9264153 23))
     (Tropic.spot_intro q8 q27 23 q26 9264153 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9264153 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 9264153 29)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9264153 30)) (Tropic.Pack.spot (Nat.pow 9264153 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 23)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 30))))) q157 0 (@Tropic.checked q8 q27 _ 9264153 rfl rfl) q248 :) :); have q255 := (fun
     (q251 : Tropic.Good q8 false false q26) => have q252 := (Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q8 q27 23 q26 9264153 rfl rfl) (Tropic.Step.of_zero q8 q26 true q251) :); have q253 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 23))) q252 _ q239 :); (Tropic.Lin.finish q8 q27 true q24 true (Tropic.Pack.spot (Nat.pow 9264153 16)) (Tropic.spot_intro q8 q27 16 q24 9264153 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9264153 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9264153 16)) 1))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9264153 20)) (Tropic.Pack.spot (Nat.pow 9264153 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 21))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 9264153 22)) (Tropic.Pack.spot (Nat.pow 9264153 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 24)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 9264153 25)) (Tropic.Pack.spot (Nat.pow 9264153 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9264153 26)) (Tropic.Pack.spot
     (Nat.pow 9264153 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9264153 27)) (Tropic.Pack.spot (Nat.pow 9264153 26))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9264153 13)))))))) (Tropic.Pack.spot (Nat.pow 9264153 20))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 23))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9264153 13))) (Tropic.Pack.spot (Nat.pow 9264153 27))))) (Tropic.Lin.plus _ _ _ _ _ q127 _ q253) 0 (@Tropic.checked q8 q27 _ 9264153 rfl rfl) q246 :) :); have q256 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q27 23 q26 9264153 rfl rfl) _ _ (@Tropic.spot_intro q8 q27 29 _ 9264153 rfl rfl) (Classical.byContradiction q250) q255 (Tropic.Mag.rootMark q8 q18) :); have q260 := (fun (q128 : Tropic.Cmp q8 q18 q24 q26) =>
     have q257 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q149 _ q256) _ (@Tropic.Mag.plus q8 q27 q18 _ (@Tropic.Mag.weak q8 q27 q18 q18 _ _ q48 q22 _ (Tropic.spot_intro q8 q27 14 q22 9264153 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q117) (Tropic.Step.cmp_link _ q18 _ _ q102 q105) (Tropic.Mag.rootMark q8 q18)) _ (@Tropic.Mag.weak q8 q27 q18 q18 q24 _ (Tropic.spot_intro q8 q27 16 q24 9264153 rfl rfl) q26 _
     (Tropic.spot_intro q8 q27 23 q26 9264153 rfl rfl) q128 q168 (Tropic.Mag.rootMark q8 q18))) :); have q258 := (Tropic.Mag.plus _ _ _ _ q146 _ (Tropic.Mag.plus _ _ _ _ q148 _ q257) :); have q259 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q27 1 q9 9264153 rfl rfl) _ _ (Tropic.spot_intro q8 q27 2 q5 9264153 rfl rfl) q36 (Tropic.Step.cmp_z _ _ _ _ q16) _ q258 (@Tropic.checked q8 q27 _ 9264153 rfl rfl) :); (Tropic.Mag.finish _ _ q259 :) :);
     have q261 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q27 23 q26 9264153 rfl rfl) q260 :); have q262 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 23))) q261 _ q239 :);
     (Tropic.Lin.finish q8 q27 true q24 true (Tropic.Pack.spot (Nat.pow 9264153 16)) (Tropic.spot_intro q8 q27 16 q24 9264153 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9264153 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9264153 16)) 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 9264153 20)) (Tropic.Pack.spot (Nat.pow 9264153 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9264153 22)) (Tropic.Pack.spot
     (Nat.pow 9264153 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 24)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9264153 25)) (Tropic.Pack.spot
     (Nat.pow 9264153 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9264153 26)) (Tropic.Pack.spot (Nat.pow 9264153 25)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9264153 27)) (Tropic.Pack.spot (Nat.pow 9264153 26))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9264153 13)))))))) (Tropic.Pack.spot (Nat.pow 9264153 20))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 23))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 13)))
     (Tropic.Pack.spot (Nat.pow 9264153 27))))) (Tropic.Lin.plus _ _ _ _ _ q127 _ q262) 0 (@Tropic.checked q8 q27 _ 9264153 rfl rfl) q246 :) :); have q265 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q8 q27 14 q22 9264153 rfl rfl) q264 :); have q270 := (fun (q116 : ¬Tropic.Promo q8 true (Abar p) q25) => have q266 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q27 18 q25 9264153 rfl rfl) q116 :);
     have q267 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 14))) q265 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 18))) q266 :); have q268 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q8 q27 _ _ _ (@Tropic.Lin.radd q8 q27 q25 _ (Tropic.spot_intro q8 q27 18 q25 9264153 rfl rfl) q22 _ (@Tropic.spot_intro q8 q27 14 q22 9264153 rfl rfl) _ _ q48 (@Tropic.Op.subRow q8 _ q22))) _ q267 :);
     (Tropic.Lin.finish q8 q27 true (Abar p) true (Tropic.Pack.spot (Nat.pow 9264153 12)) q48 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9264153 18)) (Tropic.Pack.spot (Nat.pow 9264153 14)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 18))))) q268 0
     (@Tropic.checked q8 q27 _ 9264153 rfl rfl) q99 :) :); have q271 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q270) :); have q272 := (Tropic.Step.cmp_link _ q18 _ _ q271 (Tropic.Step.cmp_link _ q18 _ _ q102 q105) :);
     have q278 := (fun (q274 : Tropic.Promo q8 true q21 q25) => have q275 := (Tropic.Mag.plus _ _ _ _ q192 _ (@Tropic.Mag.plus q8 q27 _ _ (Tropic.Mag.times _ _ _ _ q193 500) _ (@Tropic.Mag.weak q8 q27 _ q18 q21 _
     (Tropic.spot_intro q8 q27 11 q21 9264153 rfl rfl) q25 _ (Tropic.spot_intro q8 q27 18 q25 9264153 rfl rfl) (@Tropic.Step.promo_cmp q8 q21 q25 _ q274) q105 (Tropic.Mag.twoMark q8 (Scale.v G)))) :); have q276 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q188 _ q191) _ q275 :); have q277 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q27 18 q25 9264153 rfl rfl) _ _ (Tropic.spot_intro q8 q27 1 q9 9264153 rfl rfl) q115 q272 _ q276
     (@Tropic.checked q8 q27 _ 9264153 rfl rfl) :); (Tropic.Mag.finish _ _ q277 :) :); have q279 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q27 18 q25 9264153 rfl rfl) q278 :); have q280 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 18))) q279 (Tropic.Pack.spot (Nat.pow 9264153 10)) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q86 q92) :); have q284 := (fun (q273 : ¬Tropic.Promo q8 true q21 q22) =>
     have q281 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q27 14 q22 9264153 rfl rfl) q273 :); have q282 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q197) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9264153 14))) q281 :); (Tropic.Lin.finish q8 q27 true q21 true (Tropic.Pack.spot (Nat.pow 9264153 11)) (Tropic.spot_intro q8 q27 11 q21 9264153 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9264153 18)) (Tropic.Pack.spot (Nat.pow 9264153 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 9264153 10)) (Tropic.Pack.spot (Nat.pow 9264153 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 12)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 14)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9264153 18))) (Tropic.Pack.spot (Nat.pow 9264153 10)))) (Tropic.Lin.plus _ _ _ _ _ q282 _ q280) 0 (@Tropic.checked q8 q27 _ 9264153 rfl rfl) q96 :) :); have q285 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q284) :); have q286 := (Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q8 q27 11 q21 9264153 rfl rfl) _ _ (Tropic.spot_intro q8 q27 14 q22 9264153 rfl rfl) q285 q105 (Tropic.Mag.twoMark q8 (Scale.v G)) :);
     have q287 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q193 500) _ q286 :); have q292 := (fun (q290 : ¬Tropic.Good q8 true false q25) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q270)
     (Tropic.Step.sign_cover _ _ q290) :); have q294 := (fun (q289 : Tropic.Promo q8 false q22 q25) => Tropic.Step.promo_sign _ _ _ _ q289 (Classical.byContradiction q292) :); have q295 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q8 q27 18 q25 9264153 rfl rfl) q294 :); have q297 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q284) :); have q299 := (fun (q288 : ¬Tropic.Promo q8 true q22 (Abar p)) =>
     have q296 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 12))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q48 q288) (Tropic.Pack.spot (Nat.pow 9264153 18)) q295 :); (Tropic.Lin.finish q8 q27 true q22 true
     (Tropic.Pack.spot (Nat.pow 9264153 14)) (Tropic.spot_intro q8 q27 14 q22 9264153 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9264153 18)) (Tropic.Pack.spot
     (Nat.pow 9264153 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 12))) (Tropic.Pack.spot (Nat.pow 9264153 18))))
     (Tropic.Lin.plus _ _ _ _ _ q164 _ q296) 0 (@Tropic.checked q8 q27 _ 9264153 rfl rfl) q297 :) :); have q300 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q299) :); have q301 := (Tropic.Mag.weak _ _ _ q18 _ _
     (Tropic.spot_intro q8 q27 14 q22 9264153 rfl rfl) _ _ q48 q300 (Tropic.Step.cmp_link _ q18 _ _ q285 q105) (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q302 := (Tropic.Mag.weak _ _ _ q18 _ _ q48 _ _
     (Tropic.spot_intro q8 q27 18 q25 9264153 rfl rfl) q271 (Tropic.Step.cmp_link _ q18 _ _ q102 q105) (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q303 := (Tropic.Mag.plus _ _ _ _ q287 _ (Tropic.Mag.plus _ _ _ _ q301 _ q302) :);
     have q304 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q27 _ _ (@Tropic.Mag.plus q8 q27 _ _ q188 _ (Tropic.Mag.times _ _ _ _ q189 500)) _ (@Tropic.Mag.plus q8 q27 _ _ (Tropic.Mag.times _ _ _ _ q190 64000) _ q192)) _ q303 :);
     have q305 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q27 18 q25 9264153 rfl rfl) _ _ (Tropic.spot_intro q8 q27 1 q9 9264153 rfl rfl) q115 q272 _ q304 (@Tropic.checked q8 q27 _ 9264153 rfl rfl) :);
     (Tropic.Mag.finish _ _ q305 :) :); have q307 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q27 6 q11 9264153 rfl rfl) q306 :); have q315 := (fun (q45 : ¬Tropic.Promo q8 true q5 q19) =>
     have q308 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q27 0 q19 9264153 rfl rfl) q45 :); have q309 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 6))) q307 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9264153 0))) q308 :); have q310 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q27 _ q5 _ (@Tropic.Lin.radd q8 q27 q19 _ (@Tropic.spot_intro q8 q27 0 q19 9264153 rfl rfl) q11 _
     (@Tropic.spot_intro q8 q27 6 q11 9264153 rfl rfl) q5 _ (Tropic.spot_intro q8 q27 2 q5 9264153 rfl rfl) (@Tropic.Op.subRow q8 q5 q11))) _ q309 :); (Tropic.Lin.finish q8 q27 true q5 true (Tropic.Pack.spot (Nat.pow 9264153 2))
     (Tropic.spot_intro q8 q27 2 q5 9264153 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9264153 0)) (Tropic.Pack.spot (Nat.pow 9264153 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9264153 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9264153 0))))) q310 0 (@Tropic.checked q8 q27 _ 9264153 rfl rfl) q313 :) :);
     have q316 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q315) :); have q317 := (Tropic.Step.cmp_link _ q18 _ _ q316 (Tropic.Step.cmp_z _ _ _ _ q36) :); have q318 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 9264153 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 9264153 rfl rfl) q44 q317 _ (@Tropic.Mag.plus q8 q27 _ _ q190 _ (@Tropic.Mag.weak q8 q27 _ q18 q5 _ (Tropic.spot_intro q8 q27 2 q5 9264153 rfl rfl) q19 _
     (Tropic.spot_intro q8 q27 0 q19 9264153 rfl rfl) q316 (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.twoMark q8 (Scale.v G)))) (@Tropic.checked q8 q27 _ 9264153 rfl rfl) :); (Tropic.Mag.finish _ _ q318 :)
   exact Classical.byContradiction q319)

variable [(meter p G).Fast]

include a in
set_option maxHeartbeats 4000000 in
private theorem menu (s : SAM.Sampling (meter p G) V) (h : SAM.Port (meter p G) V)
    (k : ℕ) (n : ℕˢ) [G.Small (HFin n)] (e : n = (meter p G).q ^ k) :
    ∃ M : SAM.Menu (Axes p) (Tests p) n, M.Solves V (meter p G) (reso p) (gap p G 50) := by
  subst n
  refine s h (by (set_option backward.isDefEq.respectTransparency false in
                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                  let q5 := Tropic.Step.one q4
                  have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Scale.R.val (dim V)) fun h => Tropic.Op.sub q4 (Scale.R.val (dim V)) q5) }) 2 (Tropic.Op.sub q4 (Scale.R.val
                    (dim V)) q5) 7 rfl rfl
                  have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Scale.R.val (dim V)) fun h => Tropic.Op.sub q4 (Scale.R.val (dim V)) q5) }) 0 q5 7 rfl rfl
                  have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Scale.R.val (dim V)) fun h => Tropic.Op.sub q4 (Scale.R.val (dim V)) q5) }) 1 (Scale.R.val (dim V)) 7 rfl rfl
                  have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q4 (Scale.R.val (dim V)) q5)
                  have q13 := Tropic.Lin.ofZero _ _ false (Scale.R.val (dim V)) _ (Tropic.Lin.rzNeg _ _ _ q12)
                  have q14 := Iff.mp (@RTrop.eq G (dim V) 1) (@length G kx C p V a)
                  have q15 := @Iff.mp (@Eq (NSA.Obj.El (fixed ℝ)) (Scale.R.val (dim V)) (@Scale.R.val G 1)) (Tropic.Good q4 false false (Tropic.Op.sub q4 (Scale.R.val (dim V)) q5)) (Tropic.Op.eqSub q4 (Scale.R.val (dim V)) q5) q14
                  have q16 := Tropic.Lin.ofGood _ _ _ (Scale.R.val (dim V)) _ _ _ q9 q15
                  have q20 := Tropic.Mag.twoMark q4 (Scale.R.val (Scale.res G (hnatCast (SAM.Clock.q (meter p G)))))
                  have q23 := fun (q1 : ¬Grow (SAM.Clock.d (meter p G)) (dim V) 1) => have q6 := (fun (q2 : Tropic.Cmp q4 (Scale.R.val (Scale.res G (hnatCast (SAM.Clock.q (meter p G))))) (Scale.R.val (dim V)) q5) => q1 (@Iff.mpr _ _
                    (@RTrop.grow G _ _ _) q2) :); have q7 := (Tropic.Step.cmp_link q4 (Scale.v G) (Scale.R.val (dim V)) q5 (@Scale.R.mod G (dim V)) (Tropic.Step.cmp_z _ _ _ _ q6) :); have q19 := (fun (q8 : ¬Tropic.Cmp q4
                    (Tropic.Step.two q4) (Scale.R.val (dim V)) q5) => have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q10 q8) (Tropic.Pack.spot (Nat.pow 7 2)) q16 :);
                    (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q13 _ q17) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q6) :) :);
                    have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q10 (Classical.byContradiction q19) (Tropic.Step.cmp_z _ _ _ _ q6) q20 :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _
                    (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) q6 q7 _ q21 (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q22 :)
                  exact Classical.byContradiction q23)) _ _
    (by simpa only [Axes,hcard_hFin] using Track.bands_dyadic p)
    (by simpa only [Tests,hcard_hFin] using Track.tests_dyadic p)
    ?_ ?_ _ ?_ ?_ _ ?_ ?_ k
  · rw [Axes,hcard_hFin]; (set_option backward.isDefEq.respectTransparency false in
                           let q2 : (Hy ℝ) := hnatCast (SAM.Clock.q (meter p G))
                           let q3 : (Hy ℝ) := hnatCast (bands p)
                           have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                           let q7 := Tropic.Step.one q6
                           have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                           let q10 := Tropic.Step.two q6
                           have q11 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q2 q7) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))
                           let q12 : (Tropic.Basis q6) := { base := 103207, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q2) fun h => q2))
                                                              (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q2 ^ 128) fun h => Nbar p) (Tropic.fork q6 6 (fun h => Nbar p ^ 200) (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 q3 (Nbar p ^ 200))
                             fun h => Tropic.Op.sub q6 (Nbar p) (q2 ^ 128)))) }
                           have q13 := Tropic.spot_intro q6 q12 2 (Tropic.Step.cost q6 q2) 103207 rfl rfl
                           have q14 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q6 q12 3 q2 103207 rfl rfl) _ _ q13 (Tropic.Step.cost_lb q6 q2) (Tropic.Step.cmp_z _ _ _ _ q11) (Tropic.Mag.twoMark q6 q2)
                           have q15 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 _ q2 _ (@Tropic.Mag.marked q6 _ q2 q2 _ (@Tropic.spot_intro q6 _ 2 _ 103207 rfl rfl) (@Tropic.Mag.rootMark q6 q2)) 25600) _
                             (Tropic.Mag.times _ _ _ _ q14 25600)
                           have q16 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q2 _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 103207 rfl rfl))) _ q15
                           have q17 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q6 q12 q2 _ (@Tropic.Mag.ofPow q6 q12 q2 _ (Tropic.spot_intro q6 q12 3 q2 103207 rfl rfl) _ _ (@Tropic.spot_intro q6 q12 4 _ 103207 rfl rfl) 128 rfl
                             (Tropic.Step.cmp_z _ _ _ _ q11))) 200
                           have q18 := Tropic.spot_intro q6 q12 5 (Nbar p) 103207 rfl rfl
                           have q19 := Tropic.spot_intro q6 q12 6 (Nbar p ^ 200 :) 103207 rfl rfl
                           have q22 := Tropic.spot_intro q6 q12 7 (Tropic.Op.sub q6 q3 (Nbar p ^ 200) :) 103207 rfl rfl
                           have q23 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q3 _) (@Track.bands_rule p))
                           have q36 := Tropic.Lin.ofZero _ _ false (Nbar p) _ (@Tropic.Lin.rzNeg q6 q12 _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 8 _ 103207 rfl rfl) _ _ (@Tropic.spot_intro q6 q12 4 _ 103207 rfl rfl) _ _ q18
                             (@Tropic.Op.subRow q6 _ _)))
                           have q38 := Tropic.spot_intro q6 q12 8 (Tropic.Op.sub q6 (Nbar p) (q2 ^ 128) :) 103207 rfl rfl
                           have q39 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 (Nbar p) (q2 ^ 128)) :) (@Tropic.Op.eqSub q6 _ _) (@Track.link p G track)
                           have q46 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103207 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103207 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 103207 0)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103207 2))) 25600) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 103207 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103207 3)))) 25600))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                             (Nat.pow 103207 3)) 128) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103207 4)))) 200) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 103207 5)) 200) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 103207 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103207 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103207 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 103207 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103207 5)))) 200))))) 103207 rfl rfl
                           have q48 := fun (q1 : ¬Grow q2 q3 1) => have q28 := (fun (q26 : Tropic.Good q6 true true q3) => have q27 := (Tropic.Step.sign_zero q6 q3 (trop_hnatCast (bands p)) q26 :);
                             (Tropic.Step.cmp_z q6 q2 q3 q7 q1 q27 :) :); have q30 := (fun (q21 : (¬Tropic.Cmp q6 q10 q3 (Nbar p ^ 200) :)) => have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103207 6)))
                             (Tropic.Lin.ofSmall _ _ true _ true _ _ q19 q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103207 7))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q22 q23) :); have q25 := (Tropic.Lin.plus _ _ _ _ _
                             (@Tropic.Lin.ofZero q6 q12 _ q3 _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 7 _ 103207 rfl rfl) _ _ q19 q3 _ (Tropic.spot_intro q6 q12 1 q3 103207 rfl rfl) (@Tropic.Op.subRow q6 q3 _))) _ q24 :);
                             (Tropic.Lin.finish q6 q12 true q3 true (Tropic.Pack.spot (Nat.pow 103207 1)) (Tropic.spot_intro q6 q12 1 q3 103207 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 103207 7)) (Tropic.Pack.spot (Nat.pow 103207 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103207 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103207 6))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 103207 7))))) q25 0 (@Tropic.checked q6 q12 _ 103207 rfl rfl) q28 :) :); have q32 := (fun (q20 : Tropic.Good q6 false false (Nbar p)) => Tropic.Step.cmp_link _ _ _ _
                             (Classical.byContradiction q30) (Tropic.Step.cmp_z q6 q2 q3 q7 q1) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 _ _ 199 rfl) q20) :); have q33 := (Tropic.Mag.ofUnit _ _ q2 _
                             (Tropic.Mag.ofPow _ _ _ _ q18 _ _ q19 _ rfl q32) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 1 q3 103207 rfl rfl) _ _ q19 (Classical.byContradiction q30)
                             (Tropic.Step.cmp_z q6 q2 q3 q7 q1) (Tropic.Mag.twoMark q6 q2) :); have q42 := (fun (q35 : (¬Tropic.Cmp q6 q10 (Nbar p) (q2 ^ 128) :)) => have q37 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                             (@Tropic.spot_intro q6 q12 4 _ 103207 rfl rfl) q35 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 103207 4)) q37 (Tropic.Pack.spot (Nat.pow 103207 8)) (Tropic.Lin.ofGood _ _ _
                             (Nbar p) _ _ _ q38 q39) :); (Tropic.Lin.finish q6 q12 false (Nbar p) false (Tropic.Pack.spot (Nat.pow 103207 5)) q18 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 103207 8)) (Tropic.Pack.spot (Nat.pow 103207 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103207 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103207 4)) (Tropic.Pack.spot
                             (Nat.pow 103207 8)))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q40) 0 (@Tropic.checked q6 q12 _ 103207 rfl rfl) q32 :) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q6 q12 4 _ 103207 rfl rfl)
                             (Classical.byContradiction q42) q32 (Tropic.Mag.twoMark q6 q2) :); have q44 := (Tropic.Mag.plus _ _ _ _ q34 _ (Tropic.Mag.times _ _ _ _ q43 200) :); have q45 := (Tropic.Mag.plus _ _ _ _
                             (Tropic.Mag.plus _ _ _ _ q17 _ q33) _ q44 :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q12 0 q7 103207 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q3 103207 rfl rfl) q1 q9 _
                             (Tropic.Mag.plus _ _ _ _ q16 _ q45) q46 :); (Tropic.Mag.finish _ _ q47 :)
                           exact Classical.byContradiction q48)
  · rw [Tests,hcard_hFin]; (set_option backward.isDefEq.respectTransparency false in
                            let q2 : (Hy ℝ) := hnatCast (SAM.Clock.q (meter p G))
                            let q3 : (Hy ℝ) := hnatCast (tests p)
                            have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                            let q7 := Tropic.Step.one q6
                            have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                            let q10 : (Tropic.Basis q6) := { base := 103201607, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.cost q6 q2)) (Tropic.fork q6 3
                                                               (fun h => q2) (Tropic.fork q6 4 (fun h => q2 ^ 128) fun h => Abar p))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Abar p ^ 400) (Tropic.fork q6 7 (fun h => Nbar p) fun h =>
                              Nbar p ^ 500)) (Tropic.fork q6 9 (fun h => Tropic.Op.sub q6 q3 (Abar p ^ 400)) (Tropic.fork q6 10 (fun h => Tropic.Op.sub q6 (Abar p) (Nbar p ^ 500)) fun h => Tropic.Op.sub q6 (Nbar p) (q2 ^ 128)))) }
                            have q11 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q10 0 q7 103201607 rfl rfl)
                            have q12 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q10 2 _ 103201607 rfl rfl) (Tropic.Mag.rootMark q6 q2)
                            have q13 := Tropic.Mag.ofUnit q6 q10 q2 (Tropic.Pack.spot (Nat.pow 103201607 0)) q11
                            have q14 := Tropic.Mag.times _ _ _ _ q12 25600000
                            let q15 := Tropic.Step.two q6
                            have q16 := @Iff.mp _ (¬Tropic.Cmp q6 q15 q2 q7) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))
                            have q17 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q10 3 q2 103201607 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 2 _ 103201607 rfl rfl) (Tropic.Step.cost_lb q6 q2) (Tropic.Step.cmp_z _ _ _ _ q16)
                              (Tropic.Mag.twoMark q6 q2)
                            have q18 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q6 q10 q2 _ (@Tropic.Mag.ofPow q6 q10 q2 _ (Tropic.spot_intro q6 q10 3 q2 103201607 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 4 _ 103201607 rfl rfl) 128 rfl
                              (Tropic.Step.cmp_z _ _ _ _ q16))) 200000
                            have q19 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q17 25600000) _ q18
                            have q20 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q13 _ q14) _ q19
                            have q21 := Tropic.spot_intro q6 q10 5 (Abar p) 103201607 rfl rfl
                            have q22 := Tropic.spot_intro q6 q10 6 (Abar p ^ 400 :) 103201607 rfl rfl
                            have q25 := Tropic.spot_intro q6 q10 9 (Tropic.Op.sub q6 q3 (Abar p ^ 400) :) 103201607 rfl rfl
                            have q26 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q3 _) (@Track.tests_rule p))
                            have q37 := Tropic.spot_intro q6 q10 7 (Nbar p) 103201607 rfl rfl
                            have q38 := Tropic.spot_intro q6 q10 8 (Nbar p ^ 500 :) 103201607 rfl rfl
                            have q41 := Tropic.Lin.ofZero _ _ false (Abar p) _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 10 _ 103201607 rfl rfl) _ _ q38 _ _ q21 (@Tropic.Op.subRow q6 _ _)))
                            have q42 := Tropic.spot_intro q6 q10 10 (Tropic.Op.sub q6 (Abar p) (Nbar p ^ 500) :) 103201607 rfl rfl
                            have q43 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 (Abar p) (Nbar p ^ 500)) :) (Tropic.Op.eqSub q6 (Abar p) (Nbar p ^ 500 :)) (Track.A_rule p)
                            have q53 := Tropic.Lin.ofZero _ _ false (Nbar p) _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 11 _ 103201607 rfl rfl) _ _
                              (@Tropic.spot_intro q6 q10 4 _ 103201607 rfl rfl) _ _ q37 (@Tropic.Op.subRow q6 _ _)))
                            have q55 := Tropic.spot_intro q6 q10 11 (Tropic.Op.sub q6 (Nbar p) (q2 ^ 128) :) 103201607 rfl rfl
                            have q56 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 (Nbar p) (q2 ^ 128)) :) (@Tropic.Op.eqSub q6 _ _) (@Track.link p G track)
                            have q63 := Tropic.checked q6 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103201607 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103201607 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103201607 0)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103201607 2))) 25600000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 103201607 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103201607 3)))) 25600000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                              (Nat.pow 103201607 3)) 128) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103201607 4)))) 200000))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                              (Nat.pow 103201607 5)) 400) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103201607 6)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 103201607 7)) 500) (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 103201607 8)))) 400)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103201607 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103201607 1)))) (Tropic.Pack.plus
                              (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103201607 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103201607 5)))) 400) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 103201607 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103201607 7)))) 200000)))))) 103201607 rfl rfl
                            have q65 := fun (q1 : ¬Grow q2 q3 1) => have q31 := (fun (q29 : Tropic.Good q6 true true q3) => have q30 := (Tropic.Step.sign_zero q6 q3 (trop_hnatCast (tests p)) q29 :);
                              (Tropic.Step.cmp_z q6 q2 q3 q7 q1 q30 :) :); have q33 := (fun (q24 : (¬Tropic.Cmp q6 q15 q3 (Abar p ^ 400) :)) => have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103201607 6)))
                              (Tropic.Lin.ofSmall _ _ true _ true _ _ q22 q24) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103201607 9))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q25 q26) :); have q28 := (Tropic.Lin.plus _ _ _ _ _
                              (@Tropic.Lin.ofZero q6 q10 _ q3 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 9 _ 103201607 rfl rfl) _ _ q22 q3 _ (Tropic.spot_intro q6 q10 1 q3 103201607 rfl rfl)
                              (@Tropic.Op.subRow q6 q3 _))) _ q27 :); (Tropic.Lin.finish q6 q10 true q3 true (Tropic.Pack.spot (Nat.pow 103201607 1)) (Tropic.spot_intro q6 q10 1 q3 103201607 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103201607 9)) (Tropic.Pack.spot (Nat.pow 103201607 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103201607 1)))) (Tropic.Pack.plus (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 103201607 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103201607 9))))) q28 0 (@Tropic.checked q6 q10 _ 103201607 rfl rfl) q31 :) :); have q35 := (fun
                              (q23 : Tropic.Good q6 false false (Abar p)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) (Tropic.Step.cmp_z q6 q2 q3 q7 q1) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 _ _ 399 rfl) q23) :);
                              have q36 := (Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.ofPow _ _ _ _ q21 _ _ q22 _ rfl q35) :); have q46 := (fun (q40 : (¬Tropic.Cmp q6 q15 (Abar p) (Nbar p ^ 500) :)) => have q44 := (Tropic.Lin.plus _ _ _ _
                              (Tropic.Pack.spot (Nat.pow 103201607 8)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q38 q40) (Tropic.Pack.spot (Nat.pow 103201607 10)) (Tropic.Lin.ofGood _ _ _ (Abar p) _ _ _ q42 q43) :);
                              (Tropic.Lin.finish q6 q10 false (Abar p) false (Tropic.Pack.spot (Nat.pow 103201607 5)) q21 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103201607 10))
                              (Tropic.Pack.spot (Nat.pow 103201607 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103201607 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103201607 8)) (Tropic.Pack.spot (Nat.pow 103201607 10))))
                              (Tropic.Lin.plus _ _ _ _ _ q41 _ q44) 0 (@Tropic.checked q6 q10 _ 103201607 rfl rfl) q35 :) :); have q48 := (fun (q39 : Tropic.Good q6 false false (Nbar p)) => Tropic.Step.cmp_link _ _ _ _
                              (Classical.byContradiction q46) q35 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 _ _ 499 rfl) q39) :); have q49 := (Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.ofPow _ _ _ _ q37 _ _ q38 _ rfl q48) :);
                              have q50 := (Tropic.Mag.plus _ _ _ _ q36 _ (Tropic.Mag.times _ _ _ _ q49 400) :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q10 1 q3 103201607 rfl rfl) _ _ q22
                              (Classical.byContradiction q33) (Tropic.Step.cmp_z q6 q2 q3 q7 q1) (Tropic.Mag.twoMark q6 q2) :); have q59 := (fun (q52 : (¬Tropic.Cmp q6 q15 (Nbar p) (q2 ^ 128) :)) =>
                              have q54 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q6 q10 4 _ 103201607 rfl rfl) q52 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 103201607 4)) q54
                              (Tropic.Pack.spot (Nat.pow 103201607 11)) (Tropic.Lin.ofGood _ _ _ (Nbar p) _ _ _ q55 q56) :); (Tropic.Lin.finish q6 q10 false (Nbar p) false (Tropic.Pack.spot (Nat.pow 103201607 7)) q37 (Tropic.Pack.plus
                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103201607 11)) (Tropic.Pack.spot (Nat.pow 103201607 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103201607 7)))))
                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103201607 4)) (Tropic.Pack.spot (Nat.pow 103201607 11)))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q57) 0 (@Tropic.checked q6 q10 _ 103201607 rfl rfl) q48 :) :);
                              have q60 := (Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ (@Tropic.spot_intro q6 q10 4 _ 103201607 rfl rfl) (Classical.byContradiction q59) q48 (Tropic.Mag.twoMark q6 q2) :); have q61 := (Tropic.Mag.plus _ _ _ _
                              (@Tropic.Mag.times q6 q10 q2 _ (@Tropic.Mag.weak q6 q10 q2 q15 _ _ q21 _ _ q38 (Classical.byContradiction q46) q35 (Tropic.Mag.twoMark q6 q2)) 400) _ (Tropic.Mag.times _ _ _ _ q60 200000) :);
                              have q62 := (Tropic.Mag.plus _ _ _ _ q50 _ (Tropic.Mag.plus _ _ _ _ q51 _ q61) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q10 0 q7 103201607 rfl rfl) _ _
                              (Tropic.spot_intro q6 q10 1 q3 103201607 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q20 _ q62) q63 :); (Tropic.Mag.finish _ _ q64 :)
                            exact Classical.byContradiction q65)
  · (set_option backward.isDefEq.respectTransparency false in
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.one q4
     have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
     let q8 := Tropic.Step.two q4
     let q9 : (NSA.Obj.El (fixed ℝ)) := hnatCast (SAM.Clock.q (meter p G)) ^ 128
     let q10 := Abar p ^ 4000
     let q11 := Nbar p ^ 500
     let q12 : (Tropic.Basis q4) := { base := 1032016003, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => hnatCast (SAM.Clock.q (meter p G))) fun h => q9)) (Tropic.fork q4 3 (fun h =>
                                        Abar p) (Tropic.fork q4 4 (fun h => q10) fun h => Nbar p))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => q11) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 (Abar p) q11) fun h => Tropic.Op.sub q4
       (Nbar p) q9)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => 2) fun h => Tropic.Op.sub q4 2 (reso p)) (Tropic.fork q4 11 (fun h => reso p) fun h => Tropic.Op.sub q4 (reso p) q10))) }
     have q13 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q12 0 q5 1032016003 rfl rfl)
     have q14 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q8 _ q13) 255999999
     have q15 := Tropic.spot_intro q4 q12 1 (hnatCast (SAM.Clock.q (meter p G))) 1032016003 rfl rfl
     have q16 := @Iff.mp _ (¬Tropic.Cmp q4 q8 (hnatCast (SAM.Clock.q (meter p G))) q5) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))
     have q17 := Tropic.Mag.ofPow _ _ _ _ q15 _ _ (Tropic.spot_intro q4 q12 2 q9 1032016003 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q16)
     have q18 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q17)
     have q19 := Tropic.Mag.plus _ _ _ _ q14 _ (Tropic.Mag.times _ _ _ _ q18 2000000)
     have q20 := Tropic.spot_intro q4 q12 3 (Abar p) 1032016003 rfl rfl
     have q21 := Tropic.spot_intro q4 q12 4 q10 1032016003 rfl rfl
     have q23 := Tropic.spot_intro q4 q12 6 q11 1032016003 rfl rfl
     have q24 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 7 _ 1032016003 rfl rfl) q11 _ q23 _ _ q20 (@Tropic.Op.subRow q4 _ q11)))
     have q25 := Tropic.spot_intro q4 q12 7 (Tropic.Op.sub q4 (Abar p) q11) 1032016003 rfl rfl
     have q26 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q11) (@Track.A_rule p))
     have q30 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 8 _ 1032016003 rfl rfl) q9 _ (Tropic.spot_intro q4 q12 2 q9 1032016003 rfl rfl) _ _
       (@Tropic.spot_intro q4 q12 5 _ 1032016003 rfl rfl) (@Tropic.Op.subRow q4 _ q9)))
     have q31 := Tropic.spot_intro q4 q12 5 (Nbar p) 1032016003 rfl rfl
     have q32 := Tropic.spot_intro q4 q12 8 (Tropic.Op.sub q4 (Nbar p) q9) 1032016003 rfl rfl
     have q33 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q9) (@Track.link p G _))
     have q37 := fun (q35 : Tropic.Good q4 true true q9) => Tropic.Step.cmp_z _ _ _ _ q16 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q9 127 rfl) (@Tropic.Step.sign_zero q4 q9 (@Tropic.Step.pow_even q4 _ q9 64 rfl) q35))
     have q39 := fun (q29 : ¬Tropic.Promo q4 true q9 (Nbar p)) => have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1032016003 5))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q31 q29) (Tropic.Pack.spot
       (Nat.pow 1032016003 8)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q32 q33) :); (Tropic.Lin.finish q4 q12 true q9 true (Tropic.Pack.spot (Nat.pow 1032016003 2)) (Tropic.spot_intro q4 q12 2 q9 1032016003 rfl rfl) (Tropic.Pack.plus
                                                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1032016003 8)) (Tropic.Pack.spot (Nat.pow 1032016003 2))) (Tropic.Pack.swap
                                                                                 (Tropic.Pack.spot (Nat.pow 1032016003 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1032016003 5))) (Tropic.Pack.spot
                                                                                 (Nat.pow 1032016003 8)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q34) 0 (@Tropic.checked q4 q12 _ 1032016003 rfl rfl) q37 :)
     have q40 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q39)
     have q43 := fun (q41 : Tropic.Good q4 false false q9) => Tropic.Step.cmp_z _ _ _ _ q16 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q9 127 rfl) q41)
     have q45 := fun (q28 : Tropic.Good q4 true true q11) => Tropic.Step.cmp_link _ q8 _ _ q40 q43 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q11 499 rfl) (@Tropic.Step.sign_zero q4 q11 (@Tropic.Step.pow_even q4 _ q11 250 rfl) q28))
     have q47 := fun (q22 : ¬Tropic.Promo q4 true q11 (Abar p)) => have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1032016003 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q20 q22) (Tropic.Pack.spot
       (Nat.pow 1032016003 7)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q25 q26) :); (Tropic.Lin.finish q4 q12 true q11 true (Tropic.Pack.spot (Nat.pow 1032016003 6)) q23 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                  (Tropic.Pack.spot (Nat.pow 1032016003 7)) (Tropic.Pack.spot (Nat.pow 1032016003 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1032016003 3)))))
                                                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1032016003 3))) (Tropic.Pack.spot (Nat.pow 1032016003 7))))
                                                                                  (Tropic.Lin.plus _ _ _ _ _ q24 _ q27) 0 (@Tropic.checked q4 q12 _ 1032016003 rfl rfl) q45 :)
     have q48 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q47)
     have q51 := fun (q49 : Tropic.Good q4 false false q11) => Tropic.Step.cmp_link _ q8 _ _ q40 q43 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q11 499 rfl) q49)
     have q52 := Tropic.Mag.ofPow _ _ _ _ q20 _ _ q21 _ rfl (Tropic.Step.cmp_link _ q8 _ _ q48 q51)
     have q53 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q52)
     have q54 := Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.times q4 q12 q8 _ (@Tropic.Mag.strong q4 q12 q8 q8 q5 _ (Tropic.spot_intro q4 q12 0 q5 1032016003 rfl rfl) _ _ q15 q16 q7) 255999999)
     have q55 := Tropic.Mag.ofUnit _ _ q8 _ (@Tropic.Mag.negUnit q4 q12 _ (@Tropic.Mag.ofPow q4 q12 _ _ q31 q11 _ q23 500 rfl (@Tropic.Step.cmp_link q4 q8 q9 _ q40 q43)))
     have q56 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q55 4000) _ (@Tropic.Mag.times q4 q12 q8 _ (@Tropic.Mag.weak q4 q12 q8 q8 q9 _ (Tropic.spot_intro q4 q12 2 q9 1032016003 rfl rfl) _ _ q31 q40 q43
       (@Tropic.Mag.rootMark q4 q8)) 2000000)
     have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 10 _ 1032016003 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 11 _ 1032016003 rfl rfl) _ _
       (@Tropic.spot_intro q4 q12 9 _ 1032016003 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 12 _ 1032016003 rfl rfl) q10 _ q21 _ _
       (@Tropic.spot_intro q4 q12 11 _ 1032016003 rfl rfl) (@Tropic.Op.subRow q4 _ q10)))
     have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.rscale q4 q12 _ _ (@Tropic.spot_intro q4 q12 9 _ 1032016003 rfl rfl) q5 _ (Tropic.spot_intro q4 q12 0 q5 1032016003 rfl rfl) 1 2
       (@Tropic.Op.castRow q4 2))) _ q58
     have q67 := Tropic.spot_intro q4 q12 12 (Tropic.Op.sub q4 (reso p) q10) 1032016003 rfl rfl
     have q68 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q10) (@Track.reso_rule p))
     have q72 := fun (q70 : Tropic.Good q4 true true q10) => Tropic.Step.cmp_link _ q8 _ _ q48 q51 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q10 3999 rfl) (@Tropic.Step.sign_zero q4 q10 (@Tropic.Step.pow_even q4 _ q10 2000 rfl) q70))
     have q77 := fun (q75 : Tropic.Good q4 false false q10) => Tropic.Step.cmp_link _ q8 _ _ q48 q51 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q10 3999 rfl) q75)
     have q81 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1032016003 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1032016003 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1032016003 0)) 255999999) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1032016003 1)) 128) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 1032016003 2))))) 2000000)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1032016003 3)) 4000) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1032016003 4)))))
       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1032016003 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1032016003 0)))) 255999999))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1032016003 5)) 500) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1032016003 6))))) 4000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1032016003 5))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1032016003 2)))) 2000000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1032016003 3)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 1032016003 6)))) 4000) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1032016003 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1032016003 4)))))))) 1032016003 rfl rfl
     have q83 := fun (q1 : ¬2 ≤ reso p) => have q65 := (fun (q63 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 2 (reso p))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _) (@Tropic.Step.sign_cover q4 _ q63)) :);
       have q66 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q4 q12 10 _ 1032016003 rfl rfl) (Classical.byContradiction q65) :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 1032016003 10)) q66
       (Tropic.Pack.spot (Nat.pow 1032016003 12)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q67 q68) :); have q74 := (fun (q57 : ¬Tropic.Cmp q4 q8 q10 q5) => have q60 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q4 q12 0 q5 1032016003 rfl rfl) q57 :); have q61 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1032016003 0))) q60 2 :); have q62 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q10 _ q59) _ q61 :); (Tropic.Lin.finish q4 q12 true q10 true (Tropic.Pack.spot (Nat.pow 1032016003 4)) q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1032016003 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1032016003 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 1032016003 10)) (Tropic.Pack.spot (Nat.pow 1032016003 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1032016003 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 1032016003 12)) (Tropic.Pack.spot (Nat.pow 1032016003 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1032016003 11))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1032016003 0))) 2))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1032016003 10)) (Tropic.Pack.spot (Nat.pow 1032016003 12)))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q69) 0 (@Tropic.checked q4 q12 _ 1032016003 rfl rfl) q72 :) :);
       have q78 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q4 q12 0 q5 1032016003 rfl rfl) (Classical.byContradiction q74) q77 (Tropic.Mag.rootMark q4 q8) :); have q79 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.times q4 q12 q8 _ (@Tropic.Mag.weak q4 q12 q8 q8 q11 _ q23 _ _ q20 q48 q51 (@Tropic.Mag.rootMark q4 q8)) 4000) _ q78 :); have q80 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q19 _ q54) _
       (Tropic.Mag.plus _ _ _ _ q56 _ q79) :); have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 0 q5 1032016003 rfl rfl) _ _ q15 q16 q7 _ q80 q81 :); (Tropic.Mag.finish _ _ q82 :)
     exact Classical.byContradiction q83)
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hnatCast (SAM.Clock.q (meter p G))
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Step.one q5
     have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
     let q9 : (Tropic.Basis q5) := { base := 1032016007, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => reso p) fun h => Tropic.Step.cost q5 q2)) (Tropic.fork q5 3 (fun h => q2)
                                       (Tropic.fork q5 4 (fun h => q2 ^ 128) fun h => Abar p))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Abar p ^ 4000) (Tropic.fork q5 7 (fun h => Nbar p) fun h => Nbar p ^ 500)) (Tropic.fork q5 9
       (fun h => Tropic.Op.sub q5 (reso p) (Abar p ^ 4000)) (Tropic.fork q5 10 (fun h => Tropic.Op.sub q5 (Abar p) (Nbar p ^ 500)) fun h => Tropic.Op.sub q5 (Nbar p) (q2 ^ 128)))) }
     have q10 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q9 0 q6 1032016007 rfl rfl)
     have q11 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q9 2 _ 1032016007 rfl rfl) (Tropic.Mag.rootMark q5 q2)
     have q12 := Tropic.Mag.ofUnit q5 q9 q2 (Tropic.Pack.spot (Nat.pow 1032016007 0)) q10
     have q13 := Tropic.Mag.times _ _ _ _ q11 256000000
     let q14 := Tropic.Step.two q5
     have q15 := @Iff.mp _ (¬Tropic.Cmp q5 q14 q2 q6) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))
     have q16 := Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q5 q9 3 q2 1032016007 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 2 _ 1032016007 rfl rfl) (Tropic.Step.cost_lb q5 q2) (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Mag.twoMark q5 q2)
     have q17 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q5 q9 q2 _ (@Tropic.Mag.ofPow q5 q9 q2 _ (Tropic.spot_intro q5 q9 3 q2 1032016007 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 4 _ 1032016007 rfl rfl) 128 rfl
       (Tropic.Step.cmp_z _ _ _ _ q15))) 2000000
     have q18 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q16 256000000) _ q17
     have q19 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q12 _ q13) _ q18
     have q20 := Tropic.spot_intro q5 q9 5 (Abar p) 1032016007 rfl rfl
     have q21 := Tropic.spot_intro q5 q9 6 (Abar p ^ 4000 :) 1032016007 rfl rfl
     have q24 := Tropic.spot_intro q5 q9 1 (reso p) 1032016007 rfl rfl
     have q25 := Tropic.Lin.ofZero _ _ false (reso p) _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 9 _ 1032016007 rfl rfl) _ _ q21 _ _ q24 (@Tropic.Op.subRow q5 _ _)))
     have q26 := Tropic.spot_intro q5 q9 9 (Tropic.Op.sub q5 (reso p) (Abar p ^ 4000) :) 1032016007 rfl rfl
     have q27 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (reso p) (Abar p ^ 4000)) :) (Tropic.Op.eqSub q5 (reso p) (Abar p ^ 4000 :)) (Track.reso_rule p)
     have q34 := Tropic.spot_intro q5 q9 7 (Nbar p) 1032016007 rfl rfl
     have q35 := Tropic.spot_intro q5 q9 8 (Nbar p ^ 500 :) 1032016007 rfl rfl
     have q38 := Tropic.Lin.ofZero _ _ false (Abar p) _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 10 _ 1032016007 rfl rfl) _ _ q35 _ _ q20 (@Tropic.Op.subRow q5 _ _)))
     have q39 := Tropic.spot_intro q5 q9 10 (Tropic.Op.sub q5 (Abar p) (Nbar p ^ 500) :) 1032016007 rfl rfl
     have q40 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Abar p) (Nbar p ^ 500)) :) (Tropic.Op.eqSub q5 (Abar p) (Nbar p ^ 500 :)) (Track.A_rule p)
     have q50 := Tropic.Lin.ofZero _ _ false (Nbar p) _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 11 _ 1032016007 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 4 _ 1032016007 rfl rfl) _ _ q34
       (@Tropic.Op.subRow q5 _ _)))
     have q52 := Tropic.spot_intro q5 q9 11 (Tropic.Op.sub q5 (Nbar p) (q2 ^ 128) :) 1032016007 rfl rfl
     have q53 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Nbar p) (q2 ^ 128)) :) (@Tropic.Op.eqSub q5 _ _) (@Track.link p G track)
     have q60 := Tropic.checked q5 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1032016007 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1032016007 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 1032016007 0)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1032016007 2))) 256000000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1032016007 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1032016007 3)))) 256000000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1032016007 3)) 128) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 1032016007 4)))) 2000000))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1032016007 5)) 4000) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1032016007 6))))
       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1032016007 7)) 500) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1032016007 8)))) 4000)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 1032016007 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1032016007 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1032016007 8)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 1032016007 5)))) 4000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1032016007 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1032016007 7)))) 2000000)))))) 1032016007 rfl rfl
     have q62 := fun (q1 : ¬Grow q2 (reso p) 1) => have q30 := (fun (q23 : (¬Tropic.Cmp q5 q14 (reso p) (Abar p ^ 4000) :)) => have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 1032016007 6))
       (Tropic.Lin.ofSmall _ _ false _ false _ _ q21 q23) (Tropic.Pack.spot (Nat.pow 1032016007 9)) (Tropic.Lin.ofGood _ _ _ (reso p) _ _ _ q26 q27) :); (Tropic.Lin.finish q5 q9 false (reso p) false (Tropic.Pack.spot
       (Nat.pow 1032016007 1)) q24 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1032016007 9)) (Tropic.Pack.spot (Nat.pow 1032016007 6))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 1032016007 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1032016007 6)) (Tropic.Pack.spot (Nat.pow 1032016007 9)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q28) 0 (@Tropic.checked q5 q9 _ 1032016007 rfl rfl)
       (Tropic.Step.cmp_z q5 q2 (reso p) q6 q1) :) :); have q32 := (fun (q22 : Tropic.Good q5 false false (Abar p)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) (Tropic.Step.cmp_z q5 q2 (reso p) q6 q1) (@Iff.mpr _ _
       (@Tropic.Step.pow_zero_link q5 _ _ 3999 rfl) q22) :); have q33 := (Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.ofPow _ _ _ _ q20 _ _ q21 _ rfl q32) :); have q43 := (fun (q37 : (¬Tropic.Cmp q5 q14 (Abar p) (Nbar p ^ 500) :)) =>
       have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 1032016007 8)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q35 q37) (Tropic.Pack.spot (Nat.pow 1032016007 10)) (Tropic.Lin.ofGood _ _ _ (Abar p) _ _ _ q39 q40) :);
       (Tropic.Lin.finish q5 q9 false (Abar p) false (Tropic.Pack.spot (Nat.pow 1032016007 5)) q20 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1032016007 10)) (Tropic.Pack.spot
       (Nat.pow 1032016007 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1032016007 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1032016007 8)) (Tropic.Pack.spot (Nat.pow 1032016007 10)))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q41) 0
       (@Tropic.checked q5 q9 _ 1032016007 rfl rfl) q32 :) :); have q45 := (fun (q36 : Tropic.Good q5 false false (Nbar p)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q32 (@Iff.mpr _ _
       (@Tropic.Step.pow_zero_link q5 _ _ 499 rfl) q36) :); have q46 := (Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.ofPow _ _ _ _ q34 _ _ q35 _ rfl q45) :); have q47 := (Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.times _ _ _ _ q46 4000) :);
       have q48 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ q21 (Classical.byContradiction q30) (Tropic.Step.cmp_z q5 q2 (reso p) q6 q1) (Tropic.Mag.twoMark q5 q2) :); have q56 := (fun (q49 : (¬Tropic.Cmp q5 q14 (Nbar p) (q2 ^ 128) :)) =>
       have q51 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q5 q9 4 _ 1032016007 rfl rfl) q49 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 1032016007 4)) q51 (Tropic.Pack.spot
       (Nat.pow 1032016007 11)) (Tropic.Lin.ofGood _ _ _ (Nbar p) _ _ _ q52 q53) :); (Tropic.Lin.finish q5 q9 false (Nbar p) false (Tropic.Pack.spot (Nat.pow 1032016007 7)) q34 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1032016007 11)) (Tropic.Pack.spot (Nat.pow 1032016007 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1032016007 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1032016007 4))
       (Tropic.Pack.spot (Nat.pow 1032016007 11)))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q54) 0 (@Tropic.checked q5 q9 _ 1032016007 rfl rfl) q45 :) :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _ q34 _ _
       (@Tropic.spot_intro q5 q9 4 _ 1032016007 rfl rfl) (Classical.byContradiction q56) q45 (Tropic.Mag.twoMark q5 q2) :); have q58 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q9 q2 _ (@Tropic.Mag.weak q5 q9 q2 q14 _ _ q20 _ _ q35
       (Classical.byContradiction q43) q32 (Tropic.Mag.twoMark q5 q2)) 4000) _ (Tropic.Mag.times _ _ _ _ q57 2000000) :); have q59 := (Tropic.Mag.plus _ _ _ _ q47 _ (Tropic.Mag.plus _ _ _ _ q48 _ q58) :);
       have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q9 0 q6 1032016007 rfl rfl) _ _ q24 q1 q8 _ (Tropic.Mag.plus _ _ _ _ q19 _ q59) q60 :); (Tropic.Mag.finish _ _ q61 :)
     exact Classical.byContradiction q62)
  · (set_option backward.isDefEq.respectTransparency false in
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.one q4
     have q8 := fun (q6 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q6)
     let q9 := Tropic.Step.two q4
     have q10 := @Iff.mp _ (¬Tropic.Cmp q4 q9 (hnatCast (SAM.Clock.q (meter p G))) q5) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))
     let q11 := Scale.R.val (Scale.res G (Abar p))
     let q12 := Abar p - q11
     let q13 : (NSA.Obj.El (fixed ℝ)) := hnatCast (SAM.Clock.q (meter p G)) ^ 128
     let q14 := Nbar p ^ 500
     let q15 := q11 ^ 50
     let q16 := Tropic.Op.inv q4 q15
     let q17 := @Tropic.Basis.mk q4 (nat_lit 258007) (@Tropic.fork q4 (nat_lit 6) (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q12) (Tropic.fork q4 1 (fun h => q5) fun h => hnatCast (SAM.Clock.q (meter p G)))) (Tropic.fork q4 4
       (Tropic.fork q4 3 (fun h => q13) fun h => Nbar p) (Tropic.fork q4 5 (fun h => q14) fun h => Tropic.Op.sub q4 (Nbar p) q13))) (@Tropic.fork q4 (nat_lit 10) (@Tropic.fork q4 (nat_lit 8) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4
       (Abar p) q14) fun h => Abar p) (@Tropic.fork q4 (nat_lit 9) (fun h => q11) (fun (x25 : ℕ) => @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val (Scale.res G
       (Abar p) ^ 50))))) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => q16) fun h => Tropic.Step.cost q4 (hnatCast (SAM.Clock.q (meter p G)))) (Tropic.fork q4 13 (fun h => Scale.v G) fun h => Tropic.Step.cost q4 (Scale.v G)))))
     have q18 := Tropic.spot_intro q4 q17 2 (hnatCast (SAM.Clock.q (meter p G))) 258007 rfl rfl
     have q19 := Tropic.Mag.ofPow _ _ _ _ q18 _ _ (Tropic.spot_intro q4 q17 3 q13 258007 rfl rfl) _ (@Eq.refl (Hy ℝ) q13) (Tropic.Step.cmp_z _ _ _ _ q10)
     let q20 := Tropic.Mag.join q4 (Scale.v G) (hnatCast (SAM.Clock.q (meter p G)))
     have q21 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q19) 500
     have q22 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q20)
     have q23 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q17 12 _ 258007 rfl rfl) q22
     have q24 := Tropic.Mag.plus _ _ _ _ q21 _ (Tropic.Mag.times _ _ _ _ q23 64000)
     have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 1 q5 258007 rfl rfl))) _ q24
     have q26 := Tropic.spot_intro q4 q17 4 (Nbar p) 258007 rfl rfl
     have q28 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q4 q17 _ (@Tropic.Lin.radd q4 q17 _ _ (@Tropic.spot_intro q4 q17 6 _ 258007 rfl rfl) q13 _ (Tropic.spot_intro q4 q17 3 q13 258007 rfl rfl) _ _ q26
       (@Tropic.Op.subRow q4 _ q13)))
     have q29 := Tropic.spot_intro q4 q17 6 (Tropic.Op.sub q4 (Nbar p) q13) 258007 rfl rfl
     have q30 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q13) (@Track.link p G _))
     have q34 := fun (q32 : Tropic.Good q4 true true q13) => Tropic.Step.cmp_z _ _ _ _ q10 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q13 127 (@Eq.refl (Hy ℝ) q13)) (@Tropic.Step.sign_zero q4 q13 (@Tropic.Step.pow_even q4 _ q13 64
       (@Eq.refl (Hy ℝ) q13)) q32))
     have q36 := fun (q27 : ¬Tropic.Promo q4 true q13 (Nbar p)) => have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q26 q27) (Tropic.Pack.spot
       (Nat.pow 258007 6)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q29 q30) :); (Tropic.Lin.finish q4 q17 true q13 true (Tropic.Pack.spot (Nat.pow 258007 3)) (Tropic.spot_intro q4 q17 3 q13 258007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 6)) (Tropic.Pack.spot (Nat.pow 258007 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 258007 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 4))) (Tropic.Pack.spot (Nat.pow 258007 6))))
                                                                              (Tropic.Lin.plus _ _ _ _ _ q28 _ q31) 0 (@Tropic.checked q4 q17 _ 258007 rfl rfl) q34 :)
     have q37 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q36)
     have q40 := fun (q38 : Tropic.Good q4 false false q13) => Tropic.Step.cmp_z _ _ _ _ q10 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q13 127 (@Eq.refl (Hy ℝ) q13)) q38)
     have q41 := Tropic.Mag.ofPow _ _ _ _ q26 _ _ (Tropic.spot_intro q4 q17 5 q14 258007 rfl rfl) _ rfl (Tropic.Step.cmp_link _ q9 _ _ q37 q40)
     have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q17 q20 _ (@Tropic.Mag.weak q4 q17 q20 q9 _ _ q18 _ _ (@Tropic.spot_intro q4 q17 12 _ 258007 rfl rfl) (@Tropic.Step.cost_lb q4 _) (Tropic.Step.cmp_z _ _ _ _ q10)
       (@Tropic.Mag.twoMark q4 q20)) 64000) _ (Tropic.Mag.ofUnit _ _ q20 _ q41)
     have q45 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q13) (@Track.link p G _))
     have q48 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q36)
     have q50 := fun (q43 : ¬Tropic.Cmp q4 q9 (Nbar p) q13) => have q44 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q17 3 q13 258007 rfl rfl) q43 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 258007 3))) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 6))) (Tropic.Lin.ofGood _ _ _ (Nbar p) _ _ _ q29 q45) :); have q47 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q17 _ _ _
       (@Tropic.Lin.radd q4 q17 _ _ q29 q13 _ (Tropic.spot_intro q4 q17 3 q13 258007 rfl rfl) _ _ q26 (@Tropic.Op.subRow q4 _ q13))) _ q46 :);
       (Tropic.Lin.finish q4 q17 true (Nbar p) true (Tropic.Pack.spot (Nat.pow 258007 4)) q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 6)) (Tropic.Pack.spot (Nat.pow 258007 3)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 6))))) q47 0
          (@Tropic.checked q4 q17 _ 258007 rfl rfl) q48 :)
     have q51 := Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ (Tropic.spot_intro q4 q17 3 q13 258007 rfl rfl) (Classical.byContradiction q50) (Tropic.Step.cmp_link _ q9 _ _ q37 q40) (Tropic.Mag.twoMark q4 q20)
     have q52 := Tropic.spot_intro q4 q17 8 (Abar p) 258007 rfl rfl
     have q55 := Tropic.spot_intro q4 q17 7 (Tropic.Op.sub q4 (Abar p) q14) 258007 rfl rfl
     have q56 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q14) (@Track.A_rule p))
     have q60 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzNeg q4 q17 _ (@Tropic.Lin.radd q4 q17 q12 _ (Tropic.spot_intro q4 q17 0 q12 258007 rfl rfl) q11 _ (@Tropic.spot_intro q4 q17 9 q11 258007 rfl rfl) _ _ q52
       (@Tropic.Op.subRow q4 _ q11)))
     have q62 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rscale q4 q17 _ _ (@Tropic.spot_intro q4 q17 10 _ 258007 rfl rfl) q16 _ (Tropic.spot_intro q4 q17 11 q16 258007 rfl rfl) 1 1 (@Tropic.Op.scaleMul q4 q5 q16 _ 1 1
       (@Tropic.Op.divRow q4 q5 q15) (@Tropic.Op.oneRow q4)))
     have q76 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q17 0 q12 258007 rfl rfl) _ _ (Tropic.spot_intro q4 q17 9 q11 258007 rfl rfl) _ _ q52 (Tropic.Op.subRow q4 (Abar p) q11)
     have q77 := Tropic.Lin.rzPlus _ _ _ q76 _ (@Tropic.Lin.rzNeg q4 q17 _ (@Tropic.Lin.radd q4 q17 _ _ q55 q14 _ (Tropic.spot_intro q4 q17 5 q14 258007 rfl rfl) _ _ q52 (@Tropic.Op.subRow q4 _ q14)))
     have q84 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q14) (@Track.A_rule p))
     have q88 := fun (q86 : Tropic.Good q4 true true q14) => Tropic.Step.cmp_link _ q9 _ _ q37 q40 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q14 499 rfl) (@Tropic.Step.sign_zero q4 q14 (@Tropic.Step.pow_even q4 _ q14 250 rfl) q86))
     have q101 := fun (q99 : Tropic.Good q4 false false q14) => Tropic.Step.cmp_link _ q9 _ _ q37 q40 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q14 499 rfl) q99)
     have q107 := Tropic.spot_intro q4 q17 13 (Scale.v G) 258007 rfl rfl
     have q108 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q17 1 q5 258007 rfl rfl)
     have q109 := Tropic.spot_intro q4 q17 14 (Tropic.Step.cost q4 (Scale.v G)) 258007 rfl rfl
     have q110 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q20)
     have q111 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (SAM.Clock.q (meter p G))) (Scale.v G) q5) (@Iff.refl _) (@And.left _ _ (@SAM.Clock.q_trigger G _))
     have q112 := Tropic.Mag.weak _ _ _ q9 _ _ q107 _ _ q109 (Tropic.Step.cost_lb q4 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q111) (Tropic.Mag.twoMark q4 q20)
     have q113 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q109 q110) _ q112
     have q114 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q108) _ q113
     have q115 := Tropic.checked q4 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 1))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 14))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 13))))))) 258007 rfl rfl
     have q116 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q17 1 q5 258007 rfl rfl) _ _ q107 q111 q8 _ q114 q115
     have q121 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q108) 63999
     have q122 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q4 q17 _ q19)
     have q123 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q4 q17 1 q5 258007 rfl rfl) _ _ q18 q10 q8
     have q124 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q122 500) _ (Tropic.Mag.times _ _ _ _ q123 64000)
     have q129 := Tropic.checked q4 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 258007 1)) 63999) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 258007 2)) 128) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 258007 3))))) 500) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 1)))) 64000))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 258007 4)) 500) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 5))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 4)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 258007 3)))) 500) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 5)))))))) 258007 rfl rfl
     have q131 := fun (q1 : ¬0 < gap p G 50) => have q65 := (fun (q63 : (@Not (@Tropic.Good q4 true true (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val (Scale.res G
       (Abar p) ^ 50)))) :)) => q1 (@Iff.mpr _ _ (@RTrop.lt G _ _) (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ _) q63)) :); have q66 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q4 q17 10 _ 258007 rfl rfl)
       (Classical.byContradiction q65) :); have q67 := (Tropic.Lin.plus _ _ _ _ _ q62 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 10))) q66 :); have q69 := (fun (q61 : ¬Tropic.Good q4 true true q16) =>
       Tropic.Lin.finish q4 q17 true q16 true (Tropic.Pack.spot (Nat.pow 258007 11)) (Tropic.spot_intro q4 q17 11 q16 258007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 258007 10)) 1)
       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 258007 11)) 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 10)))) q67 0 (@Tropic.checked q4 q17 _ 258007 rfl rfl) q61 :); have q70 := (Iff.mp
       (Tropic.Step.inv_good q4 q15 q16 rfl true true) (Classical.byContradiction q69) :); have q71 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even q4 q11 q15 25 rfl) q70 :); have q72 := (@Iff.mp (Tropic.Good q4 false false q15)
       (Tropic.Good q4 false false q11) (Tropic.Step.pow_zero_link q4 q11 q15 49 rfl) q71 :); have q73 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q4 q17 9 q11 258007 rfl rfl) (Tropic.Step.of_zero q4 q11 false q72) :);
       have q80 := (fun (q78 : Tropic.Promo q4 true q14 q11) => Tropic.Step.promo_sign _ _ _ _ q78 (Tropic.Step.of_zero q4 q11 true q72) :); have q81 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q4 q17 9 q11 258007 rfl rfl) q80 :); have q82 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q77) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 9))) q81 :); have q90 := (fun
       (q75 : ¬Tropic.Promo q4 true q14 q12) => have q83 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q17 0 q12 258007 rfl rfl) q75 :); have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 258007 0))) q83 (Tropic.Pack.spot (Nat.pow 258007 7)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q55 q84) :); (Tropic.Lin.finish q4 q17 true q14 true (Tropic.Pack.spot (Nat.pow 258007 5))
       (Tropic.spot_intro q4 q17 5 q14 258007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 0)) (Tropic.Pack.spot (Nat.pow 258007 9))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 258007 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 7)) (Tropic.Pack.spot (Nat.pow 258007 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 8))))))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 0))) (Tropic.Pack.spot (Nat.pow 258007 7)))) (Tropic.Lin.plus _ _ _ _ _ q82 _ q85) 0
       (@Tropic.checked q4 q17 _ 258007 rfl rfl) q88 :) :); have q91 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q90) :); have q93 := (fun (q59 : ¬Tropic.Promo q4 true q12 (Abar p)) => have q74 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 258007 9)) q73 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 8))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q52 q59) :); (Tropic.Lin.finish q4 q17 true q12 true (Tropic.Pack.spot (Nat.pow 258007 0))
       (Tropic.spot_intro q4 q17 0 q12 258007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 0)) (Tropic.Pack.spot (Nat.pow 258007 9))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 258007 8))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 8))))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q74) 0 (@Tropic.checked q4 q17 _ 258007 rfl rfl) q91 :) :);
       have q94 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q93) :); have q96 := (fun (q53 : ¬Tropic.Cmp q4 q9 (Abar p) q14) => have q54 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q4 q17 5 q14 258007 rfl rfl) q53 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 5))) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 7)))
       (Tropic.Lin.ofGood _ _ _ (Abar p) _ _ _ q55 q56) :); have q58 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q17 _ _ _ (@Tropic.Lin.radd q4 q17 _ _ (@Tropic.spot_intro q4 q17 7 _ 258007 rfl rfl) q14 _
       (Tropic.spot_intro q4 q17 5 q14 258007 rfl rfl) _ _ q52 (@Tropic.Op.subRow q4 _ q14))) _ q57 :); (Tropic.Lin.finish q4 q17 true (Abar p) true (Tropic.Pack.spot (Nat.pow 258007 8)) q52 (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 7)) (Tropic.Pack.spot (Nat.pow 258007 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 5)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 7))))) q58 0 (@Tropic.checked q4 q17 _ 258007 rfl rfl) q94 :) :); have q97 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q93) :);
       have q98 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q90) :); have q102 := (Tropic.Step.cmp_link _ q9 _ _ q97 (Tropic.Step.cmp_link _ q9 _ _ q98 q101) :); have q103 := (Tropic.Mag.weak _ _ _ _ _ _ q52 _ _
       (Tropic.spot_intro q4 q17 5 q14 258007 rfl rfl) (Classical.byContradiction q96) q102 (Tropic.Mag.twoMark q4 q20) :); have q104 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q51 500) _ q103 :);
       have q105 := (Tropic.Mag.plus _ _ _ _ q25 _ (Tropic.Mag.plus _ _ _ _ q42 _ q104) :); have q118 := (fun (q2 : ¬Tropic.Cmp q4 (Scale.v G) (Abar p) q5) => have q106 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q4 _ 1 q5 258007 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 8 _ 258007 rfl rfl) q2 q8 _ q105 (@Tropic.checked q4 q17 _ 258007 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q106 q116) :) :);
       have q119 := (Tropic.Op.impApp _ _ (@Scale.res_approx G (Abar p)) (Classical.byContradiction q118) :); have q120 := (@Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 q12) (@Iff.refl _) q119 :); have q125 := (Tropic.Mag.weak _ _ _ q9 _ _
       (Tropic.spot_intro q4 q17 5 q14 258007 rfl rfl) _ _ (Tropic.spot_intro q4 q17 0 q12 258007 rfl rfl) q98 q101 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q126 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q17 _ _
       (@Tropic.Mag.weak q4 q17 _ q9 q13 _ (Tropic.spot_intro q4 q17 3 q13 258007 rfl rfl) _ _ q26 q37 q40 (@Tropic.Mag.twoMark q4 _)) 500) _ q125 :); have q127 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q17 _ _
       (@Tropic.Mag.negUnit q4 q17 _ q41)) _ q126 :); have q128 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q121 _ q124) _ q127 :); have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q17 0 q12 258007 rfl rfl) _ _
       (Tropic.spot_intro q4 q17 1 q5 258007 rfl rfl) q120 (Tropic.Step.cmp_link _ q9 _ _ q98 q101) _ q128 q129 :); (Tropic.Mag.finish _ _ q130 :)
     exact Classical.byContradiction q131)
  · (set_option backward.isDefEq.respectTransparency false in
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.one q4
     let q7 : (Hy ℝ) := hnatCast (SAM.Clock.q (meter p G))
     let q8 := Scale.R.val (Scale.res G q7)
     let q9 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val (Scale.res G (Abar p) ^ 50))
     let q11 := Scale.R.val (Scale.res G (Abar p))
     let q12 := Abar p - q11
     let q13 := q7 ^ 128
     let q14 := Nbar p ^ 500
     let q15 := q11 ^ 50
     let q16 := Tropic.Op.inv q4 q15
     let q17 : (Tropic.Basis q4) := { base := 19300309, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => q5) (Tropic.fork q4 2 (fun h => q7) fun h => q13)) (Tropic.fork q4 5
                                        (Tropic.fork q4 4 (fun h => Nbar p) fun h => q14) (Tropic.fork q4 6 (fun h => Abar p) (Tropic.fork q4 7 (fun h => Scale.v G) fun h => Tropic.Step.cost q4 (Scale.v G))))) (Tropic.fork q4 13
       (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q7) fun h => Tropic.Op.sub q4 (Nbar p) q13) (Tropic.fork q4 11 (fun h => Tropic.Op.sub q4 (Abar p) q14) (Tropic.fork q4 12 (fun h => q11) fun h => q9)))
       (Tropic.fork q4 15 (Tropic.fork q4 14 (fun h => q16) fun h => Tropic.Step.cost q4 q8) (Tropic.fork q4 16 (fun h => q8) (Tropic.fork q4 17 (fun h => q15) fun h => q7 - q8)))) }
     have q18 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q17 1 q5 19300309 rfl rfl)
     have q19 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q18)
     let q20 := Tropic.Step.two q4
     have q21 := @Iff.mp _ (¬Tropic.Cmp q4 q20 q7 q5) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))
     have q22 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q17 2 q7 19300309 rfl rfl) _ _ (Tropic.spot_intro q4 q17 3 q13 19300309 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q21)
     have q23 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q22) 500
     have q25 := Tropic.spot_intro q4 q17 7 (Scale.v G) 19300309 rfl rfl
     have q26 := Tropic.spot_intro q4 q17 8 (Tropic.Step.cost q4 (Scale.v G)) 19300309 rfl rfl
     have q27 := @Iff.mp _ (¬Tropic.Cmp q4 q7 (Scale.v G) q5) (@Iff.refl _) (@And.left _ _ (@SAM.Clock.q_trigger G _))
     have q28 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 q7 (Scale.v G))
     have q29 := Tropic.Mag.weak _ _ _ q20 _ _ q25 _ _ q26 (Tropic.Step.cost_lb q4 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q27) q28
     have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 q17 _ _ _ (@Tropic.spot_intro q4 q17 8 _ 19300309 rfl rfl) (@Tropic.Mag.rightMark q4 _ q7 _ (@Tropic.Mag.rootMark q4 _))) _ q29
     have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q17 _ _ q18) _ q30
     have q32 := Tropic.checked q4 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19300309 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19300309 1))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19300309 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 7))))))) 19300309 rfl rfl
     have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 q17 _ q7 _ (@Tropic.spot_intro q4 q17 9 _ 19300309 rfl rfl) (@Tropic.Mag.leftMark q4 _ q7 _ (@Tropic.Mag.rootMark q4 _))) _ (@Tropic.Mag.weak q4 q17 _ q20 q7 _
       (Tropic.spot_intro q4 q17 2 q7 19300309 rfl rfl) _ _ (@Tropic.spot_intro q4 q17 9 _ 19300309 rfl rfl) (@Tropic.Step.cost_lb q4 q7) (Tropic.Step.cmp_z _ _ _ _ q21) q28)
     have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q17 _ _ q18) _ q34
     have q42 := Tropic.spot_intro q4 q17 4 (Nbar p) 19300309 rfl rfl
     have q44 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q4 q17 _ (@Tropic.Lin.radd q4 q17 _ _ (@Tropic.spot_intro q4 q17 10 _ 19300309 rfl rfl) q13 _ (Tropic.spot_intro q4 q17 3 q13 19300309 rfl rfl) _ _ q42
       (@Tropic.Op.subRow q4 _ q13)))
     have q45 := Tropic.spot_intro q4 q17 10 (Tropic.Op.sub q4 (Nbar p) q13) 19300309 rfl rfl
     have q46 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q13) (@Track.link p G _))
     have q50 := fun (q48 : Tropic.Good q4 true true q13) => Tropic.Step.cmp_z _ _ _ _ q21 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q7 q13 127 rfl) (@Tropic.Step.sign_zero q4 q13 (@Tropic.Step.pow_even q4 q7 q13 64 rfl) q48))
     have q52 := fun (q43 : ¬Tropic.Promo q4 true q13 (Nbar p)) => have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q42 q43) (Tropic.Pack.spot
       (Nat.pow 19300309 10)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q45 q46) :); (Tropic.Lin.finish q4 q17 true q13 true (Tropic.Pack.spot (Nat.pow 19300309 3)) (Tropic.spot_intro q4 q17 3 q13 19300309 rfl rfl) (Tropic.Pack.plus
                                                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19300309 10)) (Tropic.Pack.spot (Nat.pow 19300309 3))) (Tropic.Pack.swap
                                                                                 (Tropic.Pack.spot (Nat.pow 19300309 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 4))) (Tropic.Pack.spot
                                                                                 (Nat.pow 19300309 10)))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q47) 0 (@Tropic.checked q4 q17 _ 19300309 rfl rfl) q50 :)
     have q53 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52)
     have q56 := fun (q54 : Tropic.Good q4 false false q13) => Tropic.Step.cmp_z _ _ _ _ q21 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q7 q13 127 rfl) q54)
     have q57 := Tropic.Mag.ofPow _ _ _ _ q42 _ _ (Tropic.spot_intro q4 q17 5 q14 19300309 rfl rfl) _ rfl (Tropic.Step.cmp_link _ q20 _ _ q53 q56)
     have q60 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q13) (@Track.link p G _))
     have q63 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q52)
     have q65 := fun (q58 : ¬Tropic.Cmp q4 q20 (Nbar p) q13) => have q59 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q17 3 q13 19300309 rfl rfl) q58 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 19300309 3))) q59 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 10))) (Tropic.Lin.ofGood _ _ _ (Nbar p) _ _ _ q45 q60) :); have q62 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q17 _ _ _
       (@Tropic.Lin.radd q4 q17 _ _ q45 q13 _ (Tropic.spot_intro q4 q17 3 q13 19300309 rfl rfl) _ _ q42 (@Tropic.Op.subRow q4 _ q13))) _ q61 :);
       (Tropic.Lin.finish q4 q17 true (Nbar p) true (Tropic.Pack.spot (Nat.pow 19300309 4)) q42 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19300309 10)) (Tropic.Pack.spot (Nat.pow 19300309 3)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 10))))) q62 0
          (@Tropic.checked q4 q17 _ 19300309 rfl rfl) q63 :)
     have q66 := Tropic.Mag.weak _ _ _ _ _ _ q42 _ _ (Tropic.spot_intro q4 q17 3 q13 19300309 rfl rfl) (Classical.byContradiction q65) (Tropic.Step.cmp_link _ q20 _ _ q53 q56) (Tropic.Mag.twoMark q4 (Scale.v G))
     have q67 := Tropic.spot_intro q4 q17 6 (Abar p) 19300309 rfl rfl
     have q70 := Tropic.spot_intro q4 q17 11 (Tropic.Op.sub q4 (Abar p) q14) 19300309 rfl rfl
     have q71 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q14) (@Track.A_rule p))
     have q75 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q4 q17 _ (@Tropic.Lin.radd q4 q17 _ _ q70 q14 _ (Tropic.spot_intro q4 q17 5 q14 19300309 rfl rfl) _ _ q67 (@Tropic.Op.subRow q4 _ q14)))
     have q76 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q14) (@Track.A_rule p))
     have q80 := fun (q78 : Tropic.Good q4 true true q14) => Tropic.Step.cmp_link _ q20 _ _ q53 q56 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q14 499 rfl) (@Tropic.Step.sign_zero q4 q14 (@Tropic.Step.pow_even q4 _ q14 250 rfl) q78))
     have q82 := fun (q74 : ¬Tropic.Promo q4 true q14 (Abar p)) => have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 6))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q67 q74) (Tropic.Pack.spot
       (Nat.pow 19300309 11)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q70 q76) :); (Tropic.Lin.finish q4 q17 true q14 true (Tropic.Pack.spot (Nat.pow 19300309 5)) (Tropic.spot_intro q4 q17 5 q14 19300309 rfl rfl) (Tropic.Pack.plus
                                                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19300309 11)) (Tropic.Pack.spot (Nat.pow 19300309 5))) (Tropic.Pack.swap
                                                                                 (Tropic.Pack.spot (Nat.pow 19300309 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 6))) (Tropic.Pack.spot
                                                                                 (Nat.pow 19300309 11)))) (Tropic.Lin.plus _ _ _ _ _ q75 _ q77) 0 (@Tropic.checked q4 q17 _ 19300309 rfl rfl) q80 :)
     have q83 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q82)
     have q85 := fun (q68 : ¬Tropic.Cmp q4 q20 (Abar p) q14) => have q69 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q17 5 q14 19300309 rfl rfl) q68 :); have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 19300309 5))) q69 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 11))) (Tropic.Lin.ofGood _ _ _ (Abar p) _ _ _ q70 q71) :); have q73 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q17 _ _ _
       (@Tropic.Lin.radd q4 q17 _ _ (@Tropic.spot_intro q4 q17 11 _ 19300309 rfl rfl) q14 _ (Tropic.spot_intro q4 q17 5 q14 19300309 rfl rfl) _ _ q67 (@Tropic.Op.subRow q4 _ q14))) _ q72 :);
       (Tropic.Lin.finish q4 q17 true (Abar p) true (Tropic.Pack.spot (Nat.pow 19300309 6)) q67 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19300309 11)) (Tropic.Pack.spot (Nat.pow 19300309 5)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 11))))) q73 0
          (@Tropic.checked q4 q17 _ 19300309 rfl rfl) q83 :)
     have q86 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q82)
     have q89 := fun (q87 : Tropic.Good q4 false false q14) => Tropic.Step.cmp_link _ q20 _ _ q53 q56 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q14 499 rfl) q87)
     have q90 := Tropic.Mag.weak _ _ _ _ _ _ q67 _ _ (Tropic.spot_intro q4 q17 5 q14 19300309 rfl rfl) (Classical.byContradiction q85) (Tropic.Step.cmp_link _ q20 _ _ q86 q89) (Tropic.Mag.twoMark q4 (Scale.v G))
     have q91 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q66 500) _ q90
     have q92 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q57
     have q99 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q17 0 q12 19300309 rfl rfl) _ _ (Tropic.spot_intro q4 q17 12 q11 19300309 rfl rfl) _ _ q67 (Tropic.Op.subRow q4 (Abar p) q11)
     have q100 := Tropic.Lin.rzPlus _ _ _ q99 _ (@Tropic.Lin.rzNeg q4 q17 _ (@Tropic.Lin.radd q4 q17 _ _ q70 q14 _ (Tropic.spot_intro q4 q17 5 q14 19300309 rfl rfl) _ _ q67 (@Tropic.Op.subRow q4 _ q14)))
     have q103 := Tropic.spot_intro q4 q17 15 (Tropic.Step.cost q4 q8) 19300309 rfl rfl
     let q104 := Tropic.Mag.join q4 (Scale.v G) q8
     have q105 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q104)
     have q106 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q103 q105) 64000
     have q107 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q17 _ _ q18) _ q106
     have q118 := fun (q116 : Tropic.Good q4 true true q7) => have q117 := (Tropic.Step.sign_zero q4 q7 (trop_hnatCast (SAM.Clock.q (meter p G))) q116 :); (Tropic.Step.cmp_z _ _ _ _ q21 q117 :)
     have q129 := Tropic.Op.scaleMul _ _ _ q9 _ _ (Tropic.Op.divRow q4 q5 q15) (Tropic.Op.oneRow q4)
     have q130 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q17 13 q9 19300309 rfl rfl) _ _ (Tropic.spot_intro q4 q17 14 q16 19300309 rfl rfl) _ _ q129
     have q134 := Iff.mpr (Tropic.Step.inv_good q4 q15 q16 rfl true false) (Tropic.Step.pow_even q4 q11 q15 25 rfl)
     have q145 := Tropic.Mag.ofUnit _ _ q104 _ (Tropic.Mag.negUnit _ _ _ q18)
     have q151 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q104)
     have q163 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q18)
     have q164 := Tropic.Mag.marked _ _ _ _ _ q103 (Tropic.Mag.rootMark q4 q8)
     have q200 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q18) 63999
     have q201 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q4 q17 _ q22)
     have q206 := Tropic.checked q4 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19300309 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 19300309 1)) 63999) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19300309 2)) 128) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 19300309 3))))) 500) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19300309 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 1)))) 64000))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19300309 4)) 500) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 5))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19300309 4))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 3)))) 500) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19300309 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 5)))))))) 19300309 rfl rfl
     have q208 := fun (q1 : ¬Grow (SAM.Clock.d (meter p G)) 1 (gap p G 50)) => have q10 := (fun (q6 : Tropic.Cmp q4 q8 q5 q9) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q6) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q4 q17 1 q5 19300309 rfl rfl) _ _ q25 q27 (Tropic.Step.cmp_z _ _ _ _ q10) _ q31 q32 :); have q38 := (fun (q24 : ¬Tropic.Cmp q4 (Scale.v G) q7 q5) => have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q4 q17 1 q5 19300309 rfl rfl) _ _ (Tropic.spot_intro q4 q17 2 q7 19300309 rfl rfl) q24 (Tropic.Step.cmp_z _ _ _ _ q10) _ q35 (@Tropic.checked q4 q17 _ 19300309 rfl rfl) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q33 q36) :) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q17 2 q7 19300309 rfl rfl) _ _ (Tropic.spot_intro q4 q17 1 q5 19300309 rfl rfl) (Classical.byContradiction q38)
       (Tropic.Step.cmp_z _ _ _ _ q21) (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q40 := (Tropic.Mag.plus _ _ _ _ q23 _ (Tropic.Mag.times _ _ _ _ q39 64000) :); have q41 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.times _ _ _ _ q19 63999) _ q40 :); have q93 := (Tropic.Mag.plus _ _ _ _ q41 _ (Tropic.Mag.plus _ _ _ _ q92 _ q91) :); have q95 := (fun (q2 : ¬Tropic.Cmp q4 (Scale.v G) (Abar p) q5) =>
       have q94 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 1 q5 19300309 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 19300309 rfl rfl) q2 (Tropic.Step.cmp_z _ _ _ _ q10) _ q93 (@Tropic.checked q4 q17 _ 19300309 rfl rfl) :);
       (Tropic.Mag.finish _ _ q94 :) :); have q96 := (Tropic.Op.impApp _ _ (@Scale.res_approx G (Abar p)) (Classical.byContradiction q95) :); have q97 := (@Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 q12) (@Iff.refl _) q96 :); have q112 := (fun
       (q110 : Tropic.Promo q4 true q7 (q7 - q8)) => have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 q17 18 _ 19300309 rfl rfl) _ _ (Tropic.spot_intro q4 q17 1 q5 19300309 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
       (@Tropic.Op.impApp _ _ (@Scale.res_approx G q7) (Classical.byContradiction q38))) (@Tropic.Step.cmp_link q4 q20 q7 _ (@Tropic.Step.promo_cmp q4 q7 _ _ q110) (Tropic.Step.cmp_z _ _ _ _ q21)) _ (@Tropic.Mag.plus q4 q17 _ _
       (@Tropic.Mag.strong q4 q17 _ q20 q5 _ (Tropic.spot_intro q4 q17 1 q5 19300309 rfl rfl) q7 _ (Tropic.spot_intro q4 q17 2 q7 19300309 rfl rfl) q21 (Tropic.Step.cmp_z _ _ _ _ q10)) _ (@Tropic.Mag.weak q4 q17 _ q20 q7 _
       (Tropic.spot_intro q4 q17 2 q7 19300309 rfl rfl) _ _ (@Tropic.spot_intro q4 q17 18 _ 19300309 rfl rfl) (@Tropic.Step.promo_cmp q4 q7 _ _ q110) (Tropic.Step.cmp_z _ _ _ _ q21) (Tropic.Mag.twoMark q4 (Scale.v G))))
       (@Tropic.checked q4 q17 _ 19300309 rfl rfl) :); (Tropic.Mag.finish _ _ q111 :) :); have q113 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q4 q17 18 _ 19300309 rfl rfl) q112 :); have q120 := (fun
       (q108 : ¬Tropic.Promo q4 true q7 q8) => have q109 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q17 16 q8 19300309 rfl rfl) q108 :); have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 19300309 16))) q109 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 18))) q113 :); have q115 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q17 _ q7 _ (@Tropic.Lin.radd q4 q17 _ _
       (@Tropic.spot_intro q4 q17 18 _ 19300309 rfl rfl) q8 _ (Tropic.spot_intro q4 q17 16 q8 19300309 rfl rfl) q7 _ (Tropic.spot_intro q4 q17 2 q7 19300309 rfl rfl) (@Tropic.Op.subRow q4 q7 q8))) _ q114 :);
       (Tropic.Lin.finish q4 q17 true q7 true (Tropic.Pack.spot (Nat.pow 19300309 2)) (Tropic.spot_intro q4 q17 2 q7 19300309 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19300309 18))
       (Tropic.Pack.spot (Nat.pow 19300309 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 16))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 19300309 18))))) q115 0 (@Tropic.checked q4 q17 _ 19300309 rfl rfl) q118 :) :); have q121 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q120) :); have q122 := (Tropic.Step.cmp_link _ q20 _ _ q121
       (Tropic.Step.cmp_z _ _ _ _ q21) :); have q123 := (Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q4 q17 16 q8 19300309 rfl rfl) _ _ q103 (Tropic.Step.cost_lb q4 q8) q122 (Tropic.Mag.twoMark q4 q104) :);
       have q124 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q123 64000) _ (@Tropic.Mag.times q4 q17 q104 _ (@Tropic.Mag.ofUnit q4 q17 q104 _ q22) 500) :); have q125 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q17 q104 _
       (@Tropic.Mag.ofUnit q4 q17 q104 _ q57) _ (@Tropic.Mag.times q4 q17 q104 _ (@Tropic.Mag.weak q4 q17 q104 q20 q7 _ (Tropic.spot_intro q4 q17 2 q7 19300309 rfl rfl) q8 _ (Tropic.spot_intro q4 q17 16 q8 19300309 rfl rfl) q121
       (Tropic.Step.cmp_z _ _ _ _ q21) (Tropic.Mag.twoMark q4 q104)) 64000)) _ (@Tropic.Mag.plus q4 q17 q104 _ (@Tropic.Mag.times q4 q17 q104 _ (@Tropic.Mag.weak q4 q17 q104 q20 _ _ q42 q13 _
       (Tropic.spot_intro q4 q17 3 q13 19300309 rfl rfl) (Classical.byContradiction q65) (Tropic.Step.cmp_link _ q20 _ _ q53 q56) (Tropic.Mag.twoMark q4 q104)) 500) _ (@Tropic.Mag.weak q4 q17 q104 q20 _ _ q67 q14 _
       (Tropic.spot_intro q4 q17 5 q14 19300309 rfl rfl) (Classical.byContradiction q85) (Tropic.Step.cmp_link _ q20 _ _ q86 q89) (Tropic.Mag.twoMark q4 q104))) :); have q126 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q107 _ q124) _ q125 :); have q165 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q164 3200000) _ (@Tropic.Mag.times q4 q17 q8 _ (@Tropic.Mag.weak q4 q17 q8 q20 q8 _
       (Tropic.spot_intro q4 q17 16 q8 19300309 rfl rfl) _ _ q103 (Tropic.Step.cost_lb q4 q8) q122 (@Tropic.Mag.twoMark q4 q8)) 3200000) :); have q192 := (fun (q101 : Tropic.Promo q4 true q14 q11) => have q138 := (fun
       (q133 : Tropic.Good q4 true true q16) => have q135 := (Iff.mp (Tropic.Step.inv_good q4 q15 q16 rfl false false) (Tropic.Step.sign_zero _ _ q134 q133) :); have q136 := (@Iff.mp (Tropic.Good q4 false false q15)
       (Tropic.Good q4 false false q11) (Tropic.Step.pow_zero_link q4 q11 q15 49 rfl) q135 :); (Tropic.Step.cmp_link _ q20 _ _ (Tropic.Step.promo_cmp _ _ _ _ q101) q89 q136 :) :); have q140 := (fun (q128 : ¬Tropic.Promo q4 true q16 q9) =>
       have q131 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q17 13 q9 19300309 rfl rfl) q128 :); have q132 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q130) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 19300309 13))) q131 :); (Tropic.Lin.finish q4 q17 true q16 true (Tropic.Pack.spot (Nat.pow 19300309 14)) (Tropic.spot_intro q4 q17 14 q16 19300309 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 19300309 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19300309 14)) 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 13)))) q132 0
       (@Tropic.checked q4 q17 _ 19300309 rfl rfl) q138 :) :); have q141 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q140) :); have q144 := (fun (q142 : Tropic.Good q4 false false q16) => Tropic.Step.cmp_link _ q20 _ _
       (Tropic.Step.promo_cmp _ _ _ _ q101) q89 (@Iff.mp _ _ (Tropic.Step.pow_zero_link q4 q11 q15 49 rfl) (@Iff.mp _ _ (Tropic.Step.inv_good q4 q15 q16 rfl false false) q142)) :); have q148 := (fun
       (q146 : Tropic.Good q4 false false q15) => Tropic.Step.cmp_link _ q20 _ _ (Tropic.Step.promo_cmp _ _ _ _ q101) q89 (@Iff.mp _ _ (Tropic.Step.pow_zero_link q4 q11 q15 49 rfl) q146) :); have q149 := (Tropic.Mag.ofInv _ _ _ _
       (Tropic.spot_intro q4 q17 17 q15 19300309 rfl rfl) _ _ (Tropic.spot_intro q4 q17 14 q16 19300309 rfl rfl) rfl q148 :); have q150 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q145 2) _ (Tropic.Mag.ofUnit _ _ q104 _ q149) :);
       have q152 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q17 17 q15 19300309 rfl rfl) _ _ (Tropic.spot_intro q4 q17 1 q5 19300309 rfl rfl) (@Scale.R.mod G (Scale.res G (Abar p) ^ 50 :)) q148 q151 :);
       have q153 := (Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q4 q17 14 q16 19300309 rfl rfl) _ _ (Tropic.spot_intro q4 q17 13 q9 19300309 rfl rfl) q141 q144 (Tropic.Mag.twoMark q4 q104) :);
       have q154 := (Tropic.Mag.plus _ _ _ _ q150 _ (Tropic.Mag.plus _ _ _ _ q152 _ q153) :); have q155 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q17 13 q9 19300309 rfl rfl) _ _
       (Tropic.spot_intro q4 q17 1 q5 19300309 rfl rfl) q10 (Tropic.Step.cmp_link _ q20 _ _ q141 q144) _ q154 (@Tropic.checked q4 q17 _ 19300309 rfl rfl) :); have q157 := (fun (q102 : ¬Tropic.Cmp q4 (Scale.v G) (Abar p) q5) =>
       have q127 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q17 1 q5 19300309 rfl rfl) _ _ q67 q102 (Tropic.Step.cmp_z _ _ _ _ q10) _ q126 (@Tropic.checked q4 q17 _ 19300309 rfl rfl) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q127 q155) :) :); have q158 := (Tropic.Op.impApp _ _ (@Scale.res_approx G (Abar p)) (Classical.byContradiction q157) :); have q159 := (@Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 q12) (@Iff.refl _) q158 :);
       have q166 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q17 q8 _ (@Tropic.Mag.ofPow q4 q17 q11 _ (Tropic.spot_intro q4 q17 12 q11 19300309 rfl rfl) q15 _ (Tropic.spot_intro q4 q17 17 q15 19300309 rfl rfl) 50 rfl
       (@Tropic.Step.cmp_link q4 q20 q14 q11 (Tropic.Step.promo_cmp _ _ _ _ q101) q89))) _ (@Tropic.Mag.plus q4 q17 q8 _ (@Tropic.Mag.ofUnit q4 q17 q8 _ q149) _ (@Tropic.Mag.times q4 q17 q8 _ (@Tropic.Mag.ofUnit q4 q17 q8 _ q22) 25000)) :);
       have q167 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q163 _ q165) _ q166 :); have q170 := (Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q4 q17 14 q16 19300309 rfl rfl) _ _
       (Tropic.spot_intro q4 q17 13 q9 19300309 rfl rfl) q141 q144 (Tropic.Mag.twoMark q4 q8) :); have q171 := (Tropic.Step.cmp_link _ q20 _ _ (Tropic.Step.promo_cmp _ _ _ _ q101) q89 :); have q182 := (fun (q161 : Tropic.Promo q4 true q11
       (Abar p)) => have q168 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q17 q8 _ (@Tropic.Mag.weak q4 q17 q8 q20 q7 _ (Tropic.spot_intro q4 q17 2 q7 19300309 rfl rfl) q8 _ (Tropic.spot_intro q4 q17 16 q8 19300309 rfl rfl) q121
       (Tropic.Step.cmp_z _ _ _ _ q21) (@Tropic.Mag.twoMark q4 q8)) 3200000) _ (@Tropic.Mag.times q4 q17 q8 _ (@Tropic.Mag.weak q4 q17 q8 q20 q11 _ (Tropic.spot_intro q4 q17 12 q11 19300309 rfl rfl) _ _ q67
       (@Tropic.Step.promo_cmp q4 q11 _ _ q161) (@Tropic.Step.cmp_link q4 q20 q14 q11 (Tropic.Step.promo_cmp _ _ _ _ q101) q89) (@Tropic.Mag.twoMark q4 q8)) 50) :); have q169 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q17 q8 _
       (@Tropic.Mag.ofUnit q4 q17 q8 _ q57) 50) _ q168 :); have q172 := (Tropic.Step.cmp_link _ q20 _ _ (Tropic.Step.promo_cmp _ _ _ _ q161) q171 :); have q177 := (fun (q162 : Tropic.Cmp q4 q20 (Abar p) q14) =>
       have q173 := (Tropic.Mag.weak _ _ _ _ _ _ q67 _ _ (Tropic.spot_intro q4 q17 5 q14 19300309 rfl rfl) q162 q172 (Tropic.Mag.twoMark q4 q8) :); have q174 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q17 q8 _
       (@Tropic.Mag.weak q4 q17 q8 q20 _ _ q42 q13 _ (Tropic.spot_intro q4 q17 3 q13 19300309 rfl rfl) (Classical.byContradiction q65) (Tropic.Step.cmp_link _ q20 _ _ q53 q56) (Tropic.Mag.twoMark q4 q8)) 25000) _
       (Tropic.Mag.times _ _ _ _ q173 50) :); have q175 := (Tropic.Mag.plus _ _ _ _ q169 _ (Tropic.Mag.plus _ _ _ _ q170 _ q174) :); have q176 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q17 13 q9 19300309 rfl rfl) _ _
       (Tropic.spot_intro q4 q17 1 q5 19300309 rfl rfl) q10 (Tropic.Step.cmp_link _ q20 _ _ q141 q144) _ (Tropic.Mag.plus _ _ _ _ q167 _ q175) (@Tropic.checked q4 q17 _ 19300309 rfl rfl) :); (Tropic.Mag.finish _ _ q176 :) :);
       have q178 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q17 5 q14 19300309 rfl rfl) q177 :); have q179 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 5))) q178 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 19300309 11))) (Tropic.Lin.ofGood _ _ _ (Abar p) _ _ _ q70 q71) :); have q180 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q17 _ _ _ (@Tropic.Lin.radd q4 q17 _ _ q70 q14 _
       (Tropic.spot_intro q4 q17 5 q14 19300309 rfl rfl) _ _ q67 (@Tropic.Op.subRow q4 _ q14))) _ q179 :); (Tropic.Lin.finish q4 q17 true (Abar p) true (Tropic.Pack.spot (Nat.pow 19300309 6)) q67 (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19300309 11)) (Tropic.Pack.spot (Nat.pow 19300309 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 19300309 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 11))))) q180 0 (@Tropic.checked q4 q17 _ 19300309 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q161) :) :); have q187 := (fun
       (q160 : ¬Tropic.Promo q4 false q11 q12) => have q183 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q17 0 q12 19300309 rfl rfl) q160 :); have q184 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 19300309 6))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q67 q182) (Tropic.Pack.spot (Nat.pow 19300309 0)) q183 :); have q185 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q17 _ q11 _
       (@Tropic.Lin.rzNeg q4 q17 _ q99)) _ q184 :); (Tropic.Lin.finish q4 q17 true q11 true (Tropic.Pack.spot (Nat.pow 19300309 12)) (Tropic.spot_intro q4 q17 12 q11 19300309 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19300309 0)) (Tropic.Pack.spot (Nat.pow 19300309 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 19300309 6))) (Tropic.Pack.spot (Nat.pow 19300309 0)))) q185 0 (@Tropic.checked q4 q17 _ 19300309 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q101) :) :); have q188 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q187) :); have q189 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q19 51) _ (@Tropic.Mag.plus q4 q17 _ _ (@Tropic.Mag.ofUnit q4 q17 _ _ (@Tropic.Mag.ofPow q4 q17 q11 _
       (Tropic.spot_intro q4 q17 12 q11 19300309 rfl rfl) q15 _ (Tropic.spot_intro q4 q17 17 q15 19300309 rfl rfl) 50 rfl q171)) _ (@Tropic.Mag.ofUnit q4 q17 _ _ q149)) :); have q190 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q17 _ _
       (@Tropic.Mag.strong q4 q17 _ q8 q9 _ (Tropic.spot_intro q4 q17 13 q9 19300309 rfl rfl) q5 _ (Tropic.spot_intro q4 q17 1 q5 19300309 rfl rfl) q10 (Tropic.Step.cmp_link _ q20 _ _ q141 q144)) _ (@Tropic.Mag.times q4 q17 _ _
       (@Tropic.Mag.strong q4 q17 _ _ q12 _ (Tropic.spot_intro q4 q17 0 q12 19300309 rfl rfl) q5 _ (Tropic.spot_intro q4 q17 1 q5 19300309 rfl rfl) q159 (Tropic.Step.cmp_link _ q20 _ _ q188 q171)) 49)) _ (@Tropic.Mag.plus q4 q17 _ _
       (@Tropic.Mag.times q4 q17 _ _ (@Tropic.Mag.weak q4 q17 _ q20 q11 _ (Tropic.spot_intro q4 q17 12 q11 19300309 rfl rfl) q12 _ (Tropic.spot_intro q4 q17 0 q12 19300309 rfl rfl) q188 q171 (Tropic.Mag.twoMark q4 (Scale.v G))) 50) _
       (@Tropic.Mag.weak q4 q17 _ q20 q16 _ (Tropic.spot_intro q4 q17 14 q16 19300309 rfl rfl) q9 _ (Tropic.spot_intro q4 q17 13 q9 19300309 rfl rfl) q141 q144 (Tropic.Mag.twoMark q4 (Scale.v G)))) :);
       have q191 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q17 0 q12 19300309 rfl rfl) _ _ (Tropic.spot_intro q4 q17 1 q5 19300309 rfl rfl) q159 (Tropic.Step.cmp_link _ q20 _ _ q188 q171) _
       (Tropic.Mag.plus _ _ _ _ q189 _ q190) (@Tropic.checked q4 q17 _ 19300309 rfl rfl) :); (Tropic.Mag.finish _ _ q191 :) :); have q193 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q17 12 q11 19300309 rfl rfl) q192 :);
       have q194 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q100) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 12))) q193 :); have q198 := (fun (q98 : ¬Tropic.Promo q4 true q14 q12) =>
       have q195 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q17 0 q12 19300309 rfl rfl) q98 :); have q196 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 0))) q195 (Tropic.Pack.spot
       (Nat.pow 19300309 11)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q70 q76) :); (Tropic.Lin.finish q4 q17 true q14 true (Tropic.Pack.spot (Nat.pow 19300309 5)) (Tropic.spot_intro q4 q17 5 q14 19300309 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19300309 0)) (Tropic.Pack.spot (Nat.pow 19300309 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 6)))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19300309 11)) (Tropic.Pack.spot (Nat.pow 19300309 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 19300309 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19300309 0))) (Tropic.Pack.spot (Nat.pow 19300309 11)))) (Tropic.Lin.plus _ _ _ _ _ q194 _ q196) 0
       (@Tropic.checked q4 q17 _ 19300309 rfl rfl) q80 :) :); have q199 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q198) :); have q202 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _
       (Tropic.spot_intro q4 q17 1 q5 19300309 rfl rfl) _ _ (Tropic.spot_intro q4 q17 2 q7 19300309 rfl rfl) q21 (Tropic.Step.cmp_z _ _ _ _ q10) :); have q203 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q201 500) _
       (Tropic.Mag.times _ _ _ _ q202 64000) :); have q204 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q17 _ _ (@Tropic.Mag.negUnit q4 q17 _ q57)) _ (@Tropic.Mag.plus q4 q17 _ _ (@Tropic.Mag.times q4 q17 _ _
       (@Tropic.Mag.weak q4 q17 _ q20 q13 _ (Tropic.spot_intro q4 q17 3 q13 19300309 rfl rfl) _ _ q42 q53 q56 (Tropic.Mag.twoMark q4 (Scale.v G))) 500) _ (@Tropic.Mag.weak q4 q17 _ q20 q14 _
       (Tropic.spot_intro q4 q17 5 q14 19300309 rfl rfl) q12 _ (Tropic.spot_intro q4 q17 0 q12 19300309 rfl rfl) q199 q89 (Tropic.Mag.twoMark q4 (Scale.v G)))) :); have q205 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q200 _ q203) _ q204 :); have q207 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q17 0 q12 19300309 rfl rfl) _ _ (Tropic.spot_intro q4 q17 1 q5 19300309 rfl rfl) q97
       (Tropic.Step.cmp_link _ q20 _ _ q199 q89) _ q205 q206 :); (Tropic.Mag.finish _ _ q207 :)
     exact Classical.byContradiction q208)

set_option maxHeartbeats 4000000 in
/-- One recipe with small loss on head in every step. This uses
the forbidden expansion property `Port` to activate Sampling. -/
theorem synthesize (s : SAM.Sampling (meter p G) V) (h : SAM.Port (meter p G) V) :
    ∃ r : Stories p, ∀ f, a.loss r f ≤ gap p G 19 := by
  obtain ⟨M,m⟩ := a.menu s h _ (Rows p) (Track.rows_pow p G)
  obtain ⟨t,b⟩ := a.select m
  have b' (f) : a.loss (oneSlice (tapestry t) f) f ≤ gap p G 25 := by
    rw [loss,a.diagonal]; exact b f
  have : Testable (meter p G).Time := Scale.Small.testable G _
  obtain ⟨z,q⟩ := shared (lf := by (set_option backward.isDefEq.respectTransparency false in
                                    let q5 := SAM.Clock.Time (meter p G)
                                    let q6 := ProdObj q5 q5
                                    let q9 := HFin (SAM.Clock.N (meter p G))
                                    let q12 := fun (ρ : (_ : PUnit.{1}) × Stage) => Recipe ρ.2
                                    have q13 := NSA.instAllLegalEl (fixed (Option ((_ : Sigma q12) × ℕ)))
                                    have q17 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                                    exact fun (q1 : Probe) => have q27 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q6) (q7 : Plot q4) => have q11 := (fun (q8 : NSA.Obj.El q2.obj) =>
                                      @rainbow._proof_1 p (SAM.Clock.N (meter p G)) (tapestry t) (ifst (q4 q8)) (isnd (q4 q8)) :); have q14 := (@legal_auto _ _ _ q13 (Transfer.Prog.push (Sigma q12) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                      ((_ : PUnit.{1}) × Stage) q12 (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p))
                                      (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (tapestry t)) (SAM.Clock.N (meter p G))) q2 :); have q16 := (fun (q15 : NSA.Obj.El q2.obj) => @ifst._proof_1 q9 q5
                                      (q4 q15) :); have q18 := (@legal_auto _ _ _ q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                      (GermKit.U.standard Type) Transfer.Prog.empty q9) q5) q2 :); have q19 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) q18 q7 :); have q20 := (@Transfer.Prog.plot_push _ _ (fun ρ => Fin ρ.2) _ _
                                      (fun i => ifst (q4 i)) q14 (@Transfer.Prog.plot_read _ _ _ _ _ _ q16 q19) :); have q22 := (fun (q21 : NSA.Obj.El q2.obj) => @isnd._proof_1 q5 q9 (q4 q21) :); have q23 := (@legal_auto _ _ _ q17
                                      (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q5) q9) q2 :);
                                      have q24 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) q23 q7 :); have q25 := (@Transfer.Prog.plot_push _ _ (fun ρ => Fin ρ.1.2) _ _ (fun i => isnd (q4 i)) q20
                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q22 q24) :); (@Plot.app _ _ _ _ _ _ _ _ (@legal_loss G kx C p V a q2) (fun i => rainbow (tapestry t) (ifst (q4 i)) (isnd (q4 i)))
                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q11 q25) :) :); (@plot_fun q1 (fun i => NSA.Obj.El q6) (fun i x => NSA.Obj.El (Steps p) → Scale.R G) (internalSpace Dyn) (Space.hom (internalSpace Dyn)
                                                                                               (Space.witness (internalSpace Dyn))) (fun i => instLawElInternalSpaceDyn q6) (fun i x => instLawForallHom) (fun i z => loss a (rainbow
                                                                                               (tapestry t) (ifst z) (isnd z))) q27 :)))
    (fun z : (meter p G).Time ×ᵢ (meter p G).Time =>
      a.loss (rainbow (tapestry t) (ifst z) (isnd z)))
    (gap p G 24) (fun f => a.mean_loss _ f (b' f)) (fun _ _ => Sub.dim_nonneg _)
  exact ⟨_,fun f => (q f).trans (by (set_option backward.isDefEq.respectTransparency false in
                                     let qq2 : (Hy ℝ) := hnatCast (hcard (Steps p))
                                     let qq3 := Scale.res G qq2 * gap p G 24
                                     have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let qq6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
                                     let qq7 : (NSA.Obj.El (fixed ℝ)) := hnatCast (SAM.Clock.q (meter p G)) ^ 128
                                     let qq8 := Tropic.Step.one qq6
                                     let qq9 := Nbar p ^ 500
                                     let qq10 := Scale.R.val (Scale.res G (Abar p))
                                     let qq11 := Abar p - qq10
                                     let qq12 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val (Scale.res G (Abar p) ^ 19))
                                     let qq13 := qq10 ^ 19
                                     let qq14 := Tropic.Op.inv qq6 qq13
                                     let qq15 := Scale.R.val (Scale.res G qq2)
                                     let qq16 := qq15 * Scale.R.val (gap p G 24)
                                     let qq17 := Tropic.Op.sub qq6 qq16 qq12
                                     let qq18 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val (Scale.res G (Abar p) ^ 24))
                                     let qq19 := qq2 - qq15
                                     let qq20 : (Tropic.Basis qq6) := { base := 774019, env := Tropic.fork qq6 12 (Tropic.fork qq6 5 (Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => Tropic.Op.sub qq6 (Nbar p) qq7) (Tropic.fork qq6 1
                                                                          (fun h => qq7) fun h => Nbar p)) (Tropic.fork qq6 3 (fun h => qq8) (Tropic.fork qq6 4 (fun h => Abar p) fun h => hnatCast (SAM.Clock.q (meter p G)))))
                                                                          (Tropic.fork qq6 8 (Tropic.fork qq6 6 (fun h => Tropic.Step.cost qq6 (hnatCast (SAM.Clock.q (meter p G)))) (Tropic.fork qq6 7 (fun h => qq9) fun h => Scale.v G))
                                                                          (Tropic.fork qq6 10 (Tropic.fork qq6 9 (fun h => Tropic.Step.cost qq6 (Scale.v G)) fun h => qq11) (Tropic.fork qq6 11 (fun h => qq10) fun h => Tropic.Op.sub qq6
                                                                          (Abar p) qq9)))) (Tropic.fork qq6 18 (Tropic.fork qq6 15 (Tropic.fork qq6 13 (fun h => qq12) (Tropic.fork qq6 14 (fun h => qq14) fun h => qq17)) (Tropic.fork qq6 16
                                       (fun h => qq16) (Tropic.fork qq6 17 (fun h => Tropic.Op.sub qq6 qq2 (Abar p ^ 3)) fun h => Abar p ^ 3))) (Tropic.fork qq6 21 (Tropic.fork qq6 19 (fun h => qq2) (Tropic.fork qq6 20 (fun h => qq18)
                                       fun h => Tropic.Op.inv qq6 (qq10 ^ 24))) (Tropic.fork qq6 23 (Tropic.fork qq6 22 (fun h => qq10 ^ 24) fun h => qq15) (Tropic.fork qq6 24 (fun h => qq13) fun h => qq19)))) }
                                     have qq21 := Tropic.spot_intro qq6 qq20 0 (Tropic.Op.sub qq6 (Nbar p) qq7) 774019 rfl rfl
                                     have qq22 := Tropic.spot_intro qq6 qq20 2 (Nbar p) 774019 rfl rfl
                                     have qq23 := Tropic.Lin.radd _ _ _ _ qq21 _ _ (Tropic.spot_intro qq6 qq20 1 qq7 774019 rfl rfl) _ _ qq22 (Tropic.Op.subRow qq6 (Nbar p) qq7)
                                     have qq24 := Tropic.Lin.ofZero _ _ true qq7 _ (Tropic.Lin.rzNeg _ _ _ qq23)
                                     have qq25 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq6 _ qq7) (@Track.link p G _))
                                     have qq29 := fun (qq27 : Tropic.Good qq6 true true qq7) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))) (@Iff.mp _ _
                                       (@Tropic.Step.pow_zero_link qq6 _ qq7 127 rfl) (@Tropic.Step.sign_zero qq6 qq7 (@Tropic.Step.pow_even qq6 _ qq7 64 rfl) qq27))
                                     have qq31 := fun (qq4 : ¬Tropic.Promo qq6 true qq7 (Nbar p)) => have qq26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq22 qq4)
                                       (Tropic.Pack.spot (Nat.pow 774019 0)) (Tropic.Lin.ofGood _ _ _ qq7 _ _ _ qq21 qq25) :);
                                       (Tropic.Lin.finish qq6 qq20 true qq7 true (Tropic.Pack.spot (Nat.pow 774019 1)) (@Tropic.spot_intro qq6 _ 1 qq7 774019 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 774019 0)) (Tropic.Pack.spot (Nat.pow 774019 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 774019 2))) (Tropic.Pack.spot (Nat.pow 774019 0)))) (Tropic.Lin.plus _ _ _ _ _ qq24 _ qq26) 0 (@Tropic.checked qq6 qq20 _ 774019 rfl rfl) qq29 :)
                                     let qq34 := Tropic.Step.two qq6
                                     have qq35 := Tropic.spot_intro qq6 qq20 4 (Abar p) 774019 rfl rfl
                                     have qq38 := Tropic.spot_intro qq6 qq20 10 qq11 774019 rfl rfl
                                     have qq40 := Tropic.spot_intro qq6 qq20 11 qq10 774019 rfl rfl
                                     have qq41 := Tropic.Lin.radd _ _ _ _ qq38 _ _ qq40 _ _ qq35 (Tropic.Op.subRow qq6 (Abar p) qq10)
                                     have qq42 := Tropic.Lin.rzPlus _ _ _ qq41 _ (@Tropic.Lin.rzNeg qq6 qq20 _ (@Tropic.Lin.radd qq6 qq20 _ _ (@Tropic.spot_intro qq6 qq20 12 _ 774019 rfl rfl) qq9 _
                                       (Tropic.spot_intro qq6 qq20 7 qq9 774019 rfl rfl) _ _ qq35 (@Tropic.Op.subRow qq6 _ qq9)))
                                     have qq45 := Tropic.spot_intro qq6 qq20 14 qq14 774019 rfl rfl
                                     have qq46 := Tropic.spot_intro qq6 qq20 13 qq12 774019 rfl rfl
                                     have qq47 := Tropic.Op.scaleMul _ _ _ qq12 _ _ (Tropic.Op.divRow qq6 qq8 qq13) (Tropic.Op.oneRow qq6)
                                     have qq48 := Tropic.Lin.ofZero _ _ true qq14 _ (Tropic.Lin.rscale _ _ _ _ qq46 _ _ qq45 _ _ qq47)
                                     have qq51 := Tropic.spot_intro qq6 qq20 15 qq17 774019 rfl rfl
                                     have qq52 := Tropic.Lin.ofZero _ _ true qq17 _ (@Tropic.Lin.rzNeg qq6 qq20 _ (@Tropic.Lin.radd qq6 qq20 qq17 _ qq51 qq12 _ qq46 qq16 _ (@Tropic.spot_intro qq6 qq20 16 qq16 774019 rfl rfl)
                                       (@Tropic.Op.subRow qq6 qq16 qq12)))
                                     have qq53 := Tropic.spot_intro qq6 qq20 16 qq16 774019 rfl rfl
                                     have qq57 := Tropic.spot_intro qq6 qq20 25 qq19 774019 rfl rfl
                                     have qq59 := Tropic.spot_intro qq6 qq20 23 qq15 774019 rfl rfl
                                     have qq60 := Tropic.Lin.ofZero _ _ false qq15 _ (@Tropic.Lin.rzNeg qq6 qq20 _ (@Tropic.Lin.radd qq6 qq20 qq19 _ qq57 qq15 _ qq59 qq2 _ (Tropic.spot_intro qq6 qq20 19 qq2 774019 rfl rfl)
                                       (@Tropic.Op.subRow qq6 qq2 qq15)))
                                     have qq65 := fun (qq63 : Tropic.Good qq6 false false qq8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true qq63)
                                     have qq66 := Tropic.spot_intro qq6 qq20 5 (hnatCast (SAM.Clock.q (meter p G))) 774019 rfl rfl
                                     have qq67 := @Iff.mp _ (¬Tropic.Cmp qq6 qq34 (hnatCast (SAM.Clock.q (meter p G))) qq8) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))
                                     have qq68 := Tropic.Mag.ofPow _ _ _ _ qq66 _ _ (Tropic.spot_intro qq6 qq20 1 qq7 774019 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ qq67)
                                     let qq69 := Tropic.Mag.join qq6 (Scale.v G) (hnatCast (SAM.Clock.q (meter p G)))
                                     have qq70 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ qq69 _ qq68) 500
                                     have qq71 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark qq6 qq69)
                                     have qq72 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq6 qq20 6 _ 774019 rfl rfl) qq71
                                     have qq73 := Tropic.Mag.plus _ _ _ _ qq70 _ (Tropic.Mag.times _ _ _ _ qq72 64000)
                                     have qq74 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 qq20 _ _ (@Tropic.Mag.ofOne qq6 qq20 _ (Tropic.spot_intro qq6 qq20 3 qq8 774019 rfl rfl))) _ qq73
                                     have qq75 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq31)
                                     have qq78 := fun (qq76 : Tropic.Good qq6 false false qq7) => Tropic.Step.cmp_z _ _ _ _ qq67 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link qq6 _ qq7 127 rfl) qq76)
                                     have qq79 := Tropic.Mag.ofPow _ _ _ _ qq22 _ _ (Tropic.spot_intro qq6 qq20 7 qq9 774019 rfl rfl) _ rfl (Tropic.Step.cmp_link _ qq34 _ _ qq75 qq78)
                                     have qq80 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq6 qq20 qq69 _ (@Tropic.Mag.weak qq6 qq20 qq69 qq34 _ _ qq66 _ _ (@Tropic.spot_intro qq6 qq20 6 _ 774019 rfl rfl) (@Tropic.Step.cost_lb qq6 _)
                                       (Tropic.Step.cmp_z _ _ _ _ qq67) (@Tropic.Mag.twoMark qq6 qq69)) 64000) _ (Tropic.Mag.ofUnit _ _ qq69 _ qq79)
                                     have qq82 := Tropic.Lin.ofZero _ _ false (Abar p) _ (@Tropic.Lin.rzNeg qq6 qq20 _ (@Tropic.Lin.radd qq6 qq20 _ _ (@Tropic.spot_intro qq6 qq20 12 _ 774019 rfl rfl) qq9 _
                                       (Tropic.spot_intro qq6 qq20 7 qq9 774019 rfl rfl) _ _ qq35 (@Tropic.Op.subRow qq6 _ qq9)))
                                     have qq84 := Tropic.spot_intro qq6 qq20 12 (Tropic.Op.sub qq6 (Abar p) qq9) 774019 rfl rfl
                                     have qq85 := @Iff.mp _ (Tropic.Good qq6 false false (Tropic.Op.sub qq6 (Abar p) qq9)) (Tropic.Op.eqSub qq6 (Abar p) qq9) (Track.A_rule p)
                                     have qq89 := Tropic.spot_intro qq6 qq20 18 (Abar p ^ 3 :) 774019 rfl rfl
                                     have qq90 := Tropic.spot_intro qq6 qq20 17 (Tropic.Op.sub qq6 qq2 (Abar p ^ 3) :) 774019 rfl rfl
                                     have qq91 := @Iff.mp _ (Tropic.Good qq6 true true (Tropic.Op.sub qq6 qq2 (Abar p ^ 3)) :) (Tropic.Op.leSub qq6 qq2 (Abar p ^ 3 :)) (Track.step_rule p)
                                     let qq97 := Scale.R.val qq3
                                     let qq98 := Scale.R.val (gap p G 19)
                                     have qq116 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq6 _ qq7) (@Track.link p G _))
                                     have qq117 := Tropic.Lin.ofGood _ _ _ (Nbar p) _ _ _ qq21 qq116
                                     have qq120 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq31)
                                     have qq122 := fun (qq114 : ¬Tropic.Cmp qq6 qq34 (Nbar p) qq7) => have qq115 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq20 1 qq7 774019 rfl rfl) qq114 :);
                                       have qq118 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 1))) qq115 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 0))) qq117 :);
                                       have qq119 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq6 qq20 _ _ _ qq23) _ qq118 :);
                                       (Tropic.Lin.finish qq6 qq20 true (Nbar p) true (Tropic.Pack.spot (Nat.pow 774019 2)) qq22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 0)) (Tropic.Pack.spot
                                          (Nat.pow 774019 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 774019 0))))) qq119 0 (@Tropic.checked qq6 qq20 _ 774019 rfl rfl) qq120 :)
                                     have qq123 := Tropic.Mag.weak _ _ _ _ _ _ qq22 _ _ (Tropic.spot_intro qq6 qq20 1 qq7 774019 rfl rfl) (Classical.byContradiction qq122) (Tropic.Step.cmp_link _ qq34 _ _ qq75 qq78)
                                       (Tropic.Mag.twoMark qq6 qq69)
                                     have qq127 := Tropic.spot_intro qq6 qq20 8 (Scale.v G) 774019 rfl rfl
                                     have qq128 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq6 qq20 3 qq8 774019 rfl rfl)
                                     have qq129 := Tropic.spot_intro qq6 qq20 9 (Tropic.Step.cost qq6 (Scale.v G)) 774019 rfl rfl
                                     have qq130 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark qq6 qq69)
                                     have qq131 := @Iff.mp _ (¬Tropic.Cmp qq6 (hnatCast (SAM.Clock.q (meter p G))) (Scale.v G) qq8) (@Iff.refl _) (@And.left _ _ (@SAM.Clock.q_trigger G _))
                                     have qq132 := Tropic.Mag.weak _ _ _ qq34 _ _ qq127 _ _ qq129 (Tropic.Step.cost_lb qq6 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ qq131) (Tropic.Mag.twoMark qq6 qq69)
                                     have qq133 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq129 qq130) _ qq132
                                     have qq134 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq69 _ qq128) _ qq133
                                     have qq135 := Tropic.checked qq6 qq20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 3)))) (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 774019 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 9)) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 774019 8))))))) 774019 rfl rfl
                                     have qq136 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq20 3 qq8 774019 rfl rfl) _ _ qq127 qq131 qq65 _ qq134 qq135
                                     have qq143 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ qq34 _ qq128) 128000
                                     have qq144 := Tropic.spot_intro qq6 qq20 22 (qq10 ^ 24 :) 774019 rfl rfl
                                     have qq147 := fun (qq145 : Tropic.Good qq6 false false qq9) => Tropic.Step.cmp_link _ qq34 _ _ qq75 qq78 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link qq6 _ qq9 499 rfl) qq145)
                                     have qq158 := Tropic.spot_intro qq6 qq20 24 qq13 774019 rfl rfl
                                     have qq164 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq6 qq20 qq34 _ (@Tropic.Mag.ofUnit qq6 qq20 qq34 _ (@Tropic.Mag.negUnit qq6 qq20 _ qq68)) 1000) _ (@Tropic.Mag.times qq6 qq20 qq34 _
                                       (@Tropic.Mag.strong qq6 qq20 qq34 qq34 qq8 _ (Tropic.spot_intro qq6 qq20 3 qq8 774019 rfl rfl) _ _ qq66 qq67 qq65) 127999)
                                     have qq169 := Tropic.spot_intro qq6 qq20 20 qq18 774019 rfl rfl
                                     have qq171 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale qq6 qq20 qq18 _ qq169 _ _ (@Tropic.spot_intro qq6 qq20 21 _ 774019 rfl rfl) 1 1 (@Tropic.Op.scaleMul qq6 qq8 _ qq18 1 1
                                       (@Tropic.Op.divRow qq6 qq8 _) (Tropic.Op.oneRow qq6)))
                                     have qq183 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ qq46 _ _ qq45 _ _ qq47) _ (@Tropic.Lin.rzNeg qq6 qq20 _ (@Tropic.Lin.radd qq6 qq20 qq17 _ qq51 qq12 _ qq46 qq16 _ qq53
                                       (@Tropic.Op.subRow qq6 qq16 qq12)))
                                     have qq205 := Tropic.Lin.ofGood _ _ _ qq9 _ _ _ qq84 (Tropic.Step.of_zero _ _ false qq85)
                                     have qq209 := fun (qq207 : Tropic.Good qq6 true true qq9) => Tropic.Step.cmp_link _ qq34 _ _ qq75 qq78 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link qq6 _ qq9 499 rfl) (@Tropic.Step.sign_zero qq6 qq9
                                       (@Tropic.Step.pow_even qq6 _ qq9 250 rfl) qq207))
                                     have qq213 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq128) 63999
                                     have qq214 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit qq6 qq20 _ qq68)
                                     have qq215 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro qq6 qq20 3 qq8 774019 rfl rfl) _ _ qq66 qq67 qq65
                                     have qq216 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq214 500) _ (Tropic.Mag.times _ _ _ _ qq215 64000)
                                     have qq229 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq128)
                                     have qq248 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq72 192000) _ (@Tropic.Mag.times qq6 qq20 qq69 _ (@Tropic.Mag.weak qq6 qq20 qq69 qq34 _ _ qq66 _ _
                                       (@Tropic.spot_intro qq6 qq20 6 _ 774019 rfl rfl) (@Tropic.Step.cost_lb qq6 _) (Tropic.Step.cmp_z _ _ _ _ qq67) (Tropic.Mag.twoMark qq6 qq69)) 192000)
                                     have qq249 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq6 qq20 qq69 _ (Tropic.Mag.ofUnit _ _ qq69 _ qq128) _ (@Tropic.Mag.times qq6 qq20 qq69 _ (Tropic.Mag.ofUnit _ _ qq69 _ qq68) 1500)) _ qq248
                                     have qq268 := Tropic.checked qq6 qq20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 12)) (Tropic.Pack.spot
                                       (Nat.pow 774019 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 7)) (Tropic.Pack.spot (Nat.pow 774019 12)))) (Tropic.Pack.swap
                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 774019 4)) 1))) 774019 rfl rfl
                                     have qq320 := fun (qq1 : ¬qq3 ≤ gap p G 19) => have qq101 := (fun (qq96 : Tropic.Good qq6 false false qq17) => have qq99 := (@Iff.mpr (qq97 ≤ qq98) (Tropic.Good qq6 true true qq17)
                                       (Tropic.Op.leSub qq6 qq16 qq12) (Tropic.Step.of_zero _ _ true qq96) :); (qq1 (Iff.mpr (@RTrop.le G qq3 (gap p G 19)) qq99) :) :); have qq187 := (fun (qq185 : ¬Tropic.Good qq6 true false qq17) => qq1
                                       (@Iff.mpr _ _ (@RTrop.le G qq3 (gap p G 19)) (@Iff.mpr _ _ (Tropic.Op.leSub qq6 qq16 qq12) (@Tropic.Step.sign_cover qq6 qq17 qq185))) :); have qq188 := (Tropic.Lin.ofGood _ _ _ qq14 _ _ _ qq51
                                       (Classical.byContradiction qq187) :); have qq235 := (fun (qq231 : qq97 = qq98) => have qq232 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq6 qq16 qq12) qq231) :);
                                       have qq233 := (@Iff.mpr (qq97 ≤ qq98) (Tropic.Good qq6 true true qq17) (Tropic.Op.leSub qq6 qq16 qq12) qq232 :); (qq1 (Iff.mpr (@RTrop.le G qq3 (gap p G 19)) qq233) :) :);
                                       have qq236 := (Tropic.Op.impApp _ _ (@Scale.R.gap G qq3 (gap p G 19)) (Iff.mpr (@Iff.refl _) qq235) :); have qq238 := (fun (qq230 : ¬Tropic.Cmp qq6 (Scale.v G) qq8 qq17) => @Iff.mp _ (¬¬Grow
                                       (Scale.v G) 1 (qq97 - qq98)) (@Iff.refl _) qq236 (@Iff.mpr _ _ (@Iff.refl _) qq230) :); have qq239 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq20 3 qq8 774019 rfl rfl) _ _ qq51
                                       (Classical.byContradiction qq238) qq65 (Tropic.Mag.rootMark qq6 (Scale.v G)) :); have qq276 := (fun (qq54 : Tropic.Promo qq6 true qq17 qq16) => have qq104 := (fun
                                       (qq95 : Tropic.Good qq6 false false qq15) => have qq102 := (Tropic.Step.prod_left qq6 qq15 qq18 qq16 rfl qq95 :); (Tropic.Step.cmp_link _ qq34 _ _
                                       (Tropic.Step.promo_cmp _ _ _ _ qq54) qq101 qq102 :) :); have qq177 := (fun (qq174 : Tropic.Good qq6 false false qq18) => have qq175 := (Tropic.Step.prod_right qq6 qq15 qq18 qq16 rfl qq174 :);
                                       (Tropic.Step.cmp_link _ qq34 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq54) qq101 qq175 :) :); have qq179 := (fun (qq170 : (¬Tropic.Cmp qq6 qq34 qq18 (Tropic.Op.inv qq6 (qq10 ^ 24)) :)) =>
                                       have qq172 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (@Tropic.spot_intro qq6 qq20 21 _ 774019 rfl rfl) qq170 :); have qq173 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq18 _ qq171)
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 21))) qq172 :); (Tropic.Lin.finish qq6 qq20 false qq18 true (Tropic.Pack.spot (Nat.pow 774019 20)) qq169 (Tropic.Pack.plus (Tropic.Pack.swap
                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 774019 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 774019 21)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 774019 21)))) qq173 0 (@Tropic.checked qq6 qq20 _ 774019 rfl rfl) qq177 :) :); have qq180 := (Tropic.Mag.weak _ _ _ _ _ _ qq169 _ _ (@Tropic.spot_intro qq6 qq20 21 _ 774019 rfl rfl)
                                       (Classical.byContradiction qq179) qq177 (Tropic.Mag.rootMark qq6 qq34) :); have qq222 := (fun (qq61 : Tropic.Cmp qq6 qq34 qq15 qq2) => have qq106 := (fun (qq94 : Tropic.Good qq6 true true qq2) =>
                                       have qq105 := (Tropic.Step.sign_zero qq6 qq2 (trop_hnatCast (hcard (Steps p))) qq94 :); (Tropic.Step.cmp_link _ _ _ _ qq61 qq104 qq105 :) :); have qq108 := (fun (qq88 : (¬Tropic.Cmp qq6 qq34 qq2
                                       (Abar p ^ 3) :)) => have qq92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 18))) (Tropic.Lin.ofSmall _ _ true _ true _ _ qq89 qq88) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 774019 17))) (Tropic.Lin.ofGood _ _ _ qq2 _ _ _ qq90 qq91) :); have qq93 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq6 qq20 _ qq2 _ (@Tropic.Lin.radd qq6 qq20 _ _
                                       (@Tropic.spot_intro qq6 qq20 17 _ 774019 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq20 18 _ 774019 rfl rfl) qq2 _ (Tropic.spot_intro qq6 qq20 19 qq2 774019 rfl rfl)
                                       (@Tropic.Op.subRow qq6 qq2 _))) _ qq92 :); (Tropic.Lin.finish qq6 qq20 true qq2 true (Tropic.Pack.spot (Nat.pow 774019 19)) (Tropic.spot_intro qq6 qq20 19 qq2 774019 rfl rfl) (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 17)) (Tropic.Pack.spot (Nat.pow 774019 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 19)))) (Tropic.Pack.plus
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 17))))) qq93 0 (@Tropic.checked qq6 qq20 _ 774019 rfl rfl) qq106 :) :); have qq110 := (fun
                                       (qq87 : Tropic.Good qq6 false false (Abar p)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq108) (Tropic.Step.cmp_link _ _ _ _ qq61 qq104) (@Iff.mpr _ _
                                       (@Tropic.Step.pow_zero_link qq6 _ _ 2 rfl) qq87) :); have qq112 := (fun (qq81 : ¬Tropic.Cmp qq6 qq34 (Abar p) qq9) => have qq83 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                       (Tropic.spot_intro qq6 qq20 7 qq9 774019 rfl rfl) qq81 :); have qq86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 774019 7)) qq83 (Tropic.Pack.spot (Nat.pow 774019 12))
                                       (Tropic.Lin.ofGood _ _ _ (Abar p) _ _ _ qq84 qq85) :); (Tropic.Lin.finish qq6 qq20 false (Abar p) false (Tropic.Pack.spot (Nat.pow 774019 4)) qq35 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 12)) (Tropic.Pack.spot (Nat.pow 774019 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 4))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 774019 7)) (Tropic.Pack.spot (Nat.pow 774019 12)))) (Tropic.Lin.plus _ _ _ _ _ qq82 _ qq86) 0 (@Tropic.checked qq6 qq20 _ 774019 rfl rfl) qq110 :) :);
                                       have qq113 := (Tropic.Mag.weak _ _ _ _ _ _ qq35 _ _ (Tropic.spot_intro qq6 qq20 7 qq9 774019 rfl rfl) (Classical.byContradiction qq112) qq110 (Tropic.Mag.twoMark qq6 qq69) :);
                                       have qq124 := (Tropic.Mag.plus _ _ _ _ qq113 _ (Tropic.Mag.times _ _ _ _ qq123 500) :); have qq125 := (Tropic.Mag.plus _ _ _ _ qq74 _ (Tropic.Mag.plus _ _ _ _ qq80 _ qq124) :); have qq138 := (fun
                                       (qq62 : ¬Tropic.Cmp qq6 (Scale.v G) (Abar p) qq8) => have qq126 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq20 3 qq8 774019 rfl rfl) _ _ qq35 qq62 qq65 _ qq125
                                       (@Tropic.checked qq6 qq20 _ 774019 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq126 qq136) :) :); have qq139 := (Tropic.Op.impApp _ _ (@Scale.res_approx G (Abar p))
                                       (Classical.byContradiction qq138) :); have qq140 := (@Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v G) qq8 qq11) (@Iff.refl _) qq139 :); have qq166 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 qq20 qq34 _
                                       (@Tropic.Mag.ofPow qq6 qq20 _ _ qq35 _ _ qq89 3 rfl qq110)) _ (@Tropic.Mag.times qq6 qq20 qq34 _ (@Tropic.Mag.ofUnit qq6 qq20 qq34 _ (@Tropic.Mag.negUnit qq6 qq20 _ qq79)) 2) :);
                                       have qq167 := (Tropic.Mag.weak _ _ _ _ _ _ qq59 _ _ (Tropic.spot_intro qq6 qq20 19 qq2 774019 rfl rfl) qq61 qq104 (Tropic.Mag.rootMark qq6 qq34) :); have qq168 := (Tropic.Mag.plus _ _ _ _ qq167 _
                                       (@Tropic.Mag.times qq6 qq20 qq34 _ (@Tropic.Mag.weak qq6 qq20 qq34 qq34 qq7 _ (Tropic.spot_intro qq6 qq20 1 qq7 774019 rfl rfl) _ _ qq22 qq75 qq78 (Tropic.Mag.rootMark qq6 qq34)) 1000) :);
                                       have qq203 := (fun (qq142 : Tropic.Promo qq6 true qq9 qq10) => have qq148 := (Tropic.Step.cmp_link _ qq34 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq142) qq147 :);
                                       have qq149 := (Tropic.Mag.ofPow _ _ _ _ qq40 _ _ qq144 _ rfl qq148 :); have qq150 := (Tropic.Mag.ofUnit _ _ qq34 _ (Tropic.Mag.negUnit _ _ _ qq149) :); have qq153 := (fun
                                       (qq151 : (Tropic.Good qq6 false false (qq10 ^ 24) :)) => Tropic.Step.cmp_link _ qq34 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq142) qq147 (@Iff.mp _ _
                                       (@Tropic.Step.pow_zero_link qq6 qq10 _ 23 rfl) qq151) :); have qq154 := (Tropic.Mag.ofInv _ _ _ _ qq144 _ _ (@Tropic.spot_intro qq6 qq20 21 _ 774019 rfl rfl) rfl qq153 :);
                                       have qq155 := (Tropic.Mag.ofUnit _ _ qq34 _ (Tropic.Mag.negUnit _ _ _ qq154) :); have qq156 := (Tropic.Mag.plus _ _ _ _ qq155 _ (@Tropic.Mag.ofUnit qq6 qq20 qq34 _
                                       (@Tropic.Mag.ofMul qq6 qq20 qq15 _ qq59 qq18 _ (@Tropic.spot_intro qq6 qq20 20 qq18 774019 rfl rfl) qq16 _ qq53 rfl (@Tropic.Step.cmp_link qq6 qq34 qq17 qq16
                                       (Tropic.Step.promo_cmp _ _ _ _ qq54) qq101))) :); have qq157 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq143 _ qq150) _ qq156 :); have qq161 := (fun
                                       (qq159 : Tropic.Good qq6 false false qq13) => Tropic.Step.cmp_link _ qq34 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq142) qq147 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link qq6 qq10 qq13 18 rfl) qq159) :);
                                       have qq162 := (Tropic.Mag.ofInv _ _ _ _ qq158 _ _ qq45 rfl qq161 :); have qq163 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 qq20 qq34 _ (@Tropic.Mag.ofPow qq6 qq20 qq10 _ qq40 qq13 _
                                       (@Tropic.spot_intro qq6 qq20 24 qq13 774019 rfl rfl) 19 rfl qq148)) _ (Tropic.Mag.ofUnit _ _ qq34 _ qq162) :); have qq165 := (Tropic.Mag.plus _ _ _ _ qq157 _ (Tropic.Mag.plus _ _ _ _ qq163 _ qq164) :);
                                       have qq181 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq6 qq20 qq34 _ (@Tropic.Mag.weak qq6 qq20 qq34 qq34 qq9 _ (Tropic.spot_intro qq6 qq20 7 qq9 774019 rfl rfl) qq10 _ qq40
                                       (Tropic.Step.promo_cmp _ _ _ _ qq142) qq147 (Tropic.Mag.rootMark qq6 qq34)) 5) _ qq180 :); have qq193 := (fun (qq191 : Tropic.Good qq6 true true qq14) => Tropic.Step.promo_sign _ _ _ _ qq142
                                       (@Iff.mp _ _ (Tropic.Step.pow_odd qq6 qq10 qq13 9 rfl true) (@Iff.mp _ _ (Tropic.Step.inv_good qq6 qq13 qq14 rfl true true) qq191)) :); have qq195 := (fun (qq182 : ¬Tropic.Cmp qq6 qq34 qq14 qq16) =>
                                       have qq184 := (Tropic.Lin.ofSmall _ _ true _ true _ _ qq53 qq182 :); have qq189 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 16))) qq184 (Tropic.Pack.spot
                                       (Nat.pow 774019 15)) qq188 :); have qq190 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq14 _ qq183) _ qq189 :); (Tropic.Lin.finish qq6 qq20 true qq14 true (Tropic.Pack.spot
                                       (Nat.pow 774019 14)) qq45 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 774019 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                       (Nat.pow 774019 14)) 1))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 15)) (Tropic.Pack.spot (Nat.pow 774019 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 774019 16)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 16))) (Tropic.Pack.spot (Nat.pow 774019 15)))) qq190 0
                                       (@Tropic.checked qq6 qq20 _ 774019 rfl rfl) qq193 :) :); have qq198 := (fun (qq196 : Tropic.Good qq6 false false qq14) => Tropic.Step.cmp_link _ qq34 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq142) qq147
                                       (@Iff.mp _ _ (@Tropic.Step.pow_zero_link qq6 qq10 qq13 18 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good qq6 qq13 qq14 rfl _ _) qq196)) :); have qq199 := (Tropic.Mag.weak _ _ _ _ _ _ qq45 _ _ qq53
                                       (Classical.byContradiction qq195) qq198 (Tropic.Mag.rootMark qq6 qq34) :); have qq200 := (Tropic.Mag.plus _ _ _ _ qq199 _ (@Tropic.Mag.plus qq6 qq20 qq34 _ (@Tropic.Mag.weak qq6 qq20 qq34 qq34 qq2 _
                                       (Tropic.spot_intro qq6 qq20 19 qq2 774019 rfl rfl) _ _ qq89 (Classical.byContradiction qq108) (Tropic.Step.cmp_link _ _ _ _ qq61 qq104) (Tropic.Mag.rootMark qq6 qq34)) _
                                       (@Tropic.Mag.times qq6 qq20 qq34 _ (@Tropic.Mag.weak qq6 qq20 qq34 qq34 _ _ qq35 qq9 _ (Tropic.spot_intro qq6 qq20 7 qq9 774019 rfl rfl) (Classical.byContradiction qq112) qq110
                                       (Tropic.Mag.rootMark qq6 qq34)) 3)) :); have qq201 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq166 _ qq168) _ (Tropic.Mag.plus _ _ _ _ qq181 _ qq200) :);
                                       have qq202 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq20 3 qq8 774019 rfl rfl) _ _ qq66 qq67 qq65 _ (Tropic.Mag.plus _ _ _ _ qq165 _ qq201)
                                       (@Tropic.checked qq6 qq20 _ 774019 rfl rfl) :); (Tropic.Mag.finish _ _ qq202 :) :); have qq204 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq9 _ qq42) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 774019 11))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq40 qq203) :); have qq211 := (fun (qq141 : ¬Tropic.Promo qq6 true qq9 qq11) => have qq206 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 774019 10))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq38 qq141) (Tropic.Pack.spot (Nat.pow 774019 12)) qq205 :); (Tropic.Lin.finish qq6 qq20 true qq9 true (Tropic.Pack.spot
                                       (Nat.pow 774019 7)) (Tropic.spot_intro qq6 qq20 7 qq9 774019 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 10))
                                       (Tropic.Pack.spot (Nat.pow 774019 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 12))
                                       (Tropic.Pack.spot (Nat.pow 774019 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 11)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 774019 10))) (Tropic.Pack.spot (Nat.pow 774019 12)))) (Tropic.Lin.plus _ _ _ _ _ qq204 _ qq206) 0 (@Tropic.checked qq6 qq20 _ 774019 rfl rfl) qq209 :) :);
                                       have qq212 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq211) :); have qq217 := (Tropic.Mag.weak _ _ _ qq34 _ _ (Tropic.spot_intro qq6 qq20 7 qq9 774019 rfl rfl) _ _ qq38 qq212 qq147
                                       (Tropic.Mag.twoMark qq6 (Scale.v G)) :); have qq218 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq6 qq20 _ _ (@Tropic.Mag.weak qq6 qq20 _ qq34 qq7 _
                                       (Tropic.spot_intro qq6 qq20 1 qq7 774019 rfl rfl) _ _ qq22 qq75 qq78 (@Tropic.Mag.twoMark qq6 _)) 500) _ qq217 :); have qq219 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 qq20 _ _
                                       (@Tropic.Mag.negUnit qq6 qq20 _ qq79)) _ qq218 :); have qq220 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq213 _ qq216) _ qq219 :); have qq221 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq38 _ _
                                       (Tropic.spot_intro qq6 qq20 3 qq8 774019 rfl rfl) qq140 (Tropic.Step.cmp_link _ qq34 _ _ qq212 qq147) _ qq220 (@Tropic.checked qq6 qq20 _ 774019 rfl rfl) :); (Tropic.Mag.finish _ _ qq221 :) :);
                                       have qq223 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq6 qq20 19 qq2 774019 rfl rfl) qq222 :); have qq227 := (fun (qq58 : ¬Tropic.Cmp qq6 qq34 qq15 qq19) =>
                                       have qq224 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq57 qq58 :); have qq225 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 19))) qq223 (Tropic.Pack.spot
                                       (Nat.pow 774019 25)) qq224 :); (Tropic.Lin.finish qq6 qq20 false qq15 true (Tropic.Pack.spot (Nat.pow 774019 23)) qq59 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 774019 25)) (Tropic.Pack.spot (Nat.pow 774019 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 19))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 774019 19))) (Tropic.Pack.spot (Nat.pow 774019 25)))) (Tropic.Lin.plus _ _ _ _ _ qq60 _ qq225) 0 (@Tropic.checked qq6 qq20 _ 774019 rfl rfl) qq104 :) :);
                                       have qq228 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq227) qq104 :); have qq240 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 qq20 _ _
                                       (@Tropic.Mag.ofMul qq6 qq20 qq15 _ qq59 qq18 _ qq169 qq16 _ qq53 rfl (@Tropic.Step.cmp_link qq6 qq34 qq17 qq16 (Tropic.Step.promo_cmp _ _ _ _ qq54) qq101))) _ qq239 :);
                                       have qq241 := (Tropic.Mag.weak _ _ _ _ _ _ qq169 _ _ (Tropic.spot_intro qq6 qq20 3 qq8 774019 rfl rfl) (@Scale.R.mod G (1 / Scale.res G (Abar p) ^ 24 :)) qq177 (Tropic.Mag.rootMark qq6 (Scale.v G)) :);
                                       have qq242 := (Tropic.Mag.plus _ _ _ _ qq241 _ (@Tropic.Mag.plus qq6 qq20 _ _ (@Tropic.Mag.weak qq6 qq20 _ qq34 qq17 _ qq51 qq16 _ qq53 (Tropic.Step.promo_cmp _ _ _ _ qq54) qq101
                                       (Tropic.Mag.twoMark qq6 (Scale.v G))) _ (@Tropic.Mag.weak qq6 qq20 _ qq34 qq15 _ qq59 qq19 _ qq57 (Classical.byContradiction qq227) qq104 (Tropic.Mag.twoMark qq6 (Scale.v G)))) :);
                                       have qq243 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq229 _ qq240) _ qq242 :); have qq245 := (fun (qq56 : ¬Tropic.Cmp qq6 (Scale.v G) qq8 qq19) =>
                                       have qq244 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq57 _ _ (Tropic.spot_intro qq6 qq20 3 qq8 774019 rfl rfl) qq56 qq228 _ qq243 (@Tropic.checked qq6 qq20 _ 774019 rfl rfl) :);
                                       (Tropic.Mag.finish _ _ qq244 :) :); have qq247 := (fun (qq55 : Tropic.Cmp qq6 (Scale.v G) qq2 qq8) => @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v G) qq8 qq19) (@Iff.refl _) (@Tropic.Op.impApp _ _
                                       (@Scale.res_approx G qq2) qq55) (Classical.byContradiction qq245) :); have qq257 := (fun (qq255 : Tropic.Good qq6 true true qq2) => have qq256 := (Tropic.Step.sign_zero qq6 qq2 (trop_hnatCast (hcard
                                       (Steps p))) qq255 :); (Tropic.Step.cmp_z _ _ _ _ qq247 qq256 :) :); have qq259 := (fun (qq251 : (¬Tropic.Cmp qq6 qq34 qq2 (Abar p ^ 3) :)) =>
                                       have qq252 := (Tropic.Lin.ofSmall _ _ true _ true _ _ qq89 qq251 :); have qq253 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 18))) qq252 (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 774019 17))) (Tropic.Lin.ofGood _ _ _ qq2 _ _ _ qq90 qq91) :); have qq254 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq6 qq20 _ qq2 _
                                       (@Tropic.Lin.radd qq6 qq20 _ _ qq90 _ _ qq89 qq2 _ (Tropic.spot_intro qq6 qq20 19 qq2 774019 rfl rfl) (@Tropic.Op.subRow qq6 qq2 _))) _ qq253 :); (Tropic.Lin.finish qq6 qq20 true qq2 true
                                       (Tropic.Pack.spot (Nat.pow 774019 19)) (Tropic.spot_intro qq6 qq20 19 qq2 774019 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 17)) (Tropic.Pack.spot
                                       (Nat.pow 774019 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 18))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 774019 17))))) qq254 0 (@Tropic.checked qq6 qq20 _ 774019 rfl rfl) qq257 :) :); have qq261 := (fun (qq250 : Tropic.Good qq6 false false (Abar p)) => Tropic.Step.cmp_link _ _ _ _
                                       (Classical.byContradiction qq259) (Tropic.Step.cmp_z _ _ _ _ qq247) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link qq6 _ _ 2 rfl) qq250) :);
                                       have qq262 := (Tropic.Mag.ofPow _ _ _ _ qq35 _ _ qq89 _ rfl qq261 :); have qq263 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq69 _ qq262) _ (@Tropic.Mag.times qq6 qq20 qq69 _
                                       (Tropic.Mag.ofUnit _ _ qq69 _ qq79) 3) :); have qq264 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq20 19 qq2 774019 rfl rfl) _ _ qq89 (Classical.byContradiction qq259)
                                       (Tropic.Step.cmp_z _ _ _ _ qq247) (Tropic.Mag.twoMark qq6 qq69) :); have qq270 := (fun (qq265 : ¬Tropic.Cmp qq6 qq34 (Abar p) qq9) => have qq266 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                       (Tropic.spot_intro qq6 qq20 7 qq9 774019 rfl rfl) qq265 :); have qq267 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 774019 7)) qq266 (Tropic.Pack.spot (Nat.pow 774019 12))
                                       (Tropic.Lin.ofGood _ _ _ (Abar p) _ _ _ qq84 qq85) :); (Tropic.Lin.finish qq6 qq20 false (Abar p) false (Tropic.Pack.spot (Nat.pow 774019 4)) qq35 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 12)) (Tropic.Pack.spot (Nat.pow 774019 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 4))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 774019 7)) (Tropic.Pack.spot (Nat.pow 774019 12)))) (Tropic.Lin.plus _ _ _ _ _ qq82 _ qq267) 0 qq268 qq261 :) :); have qq271 := (Tropic.Mag.weak _ _ _ _ _ _ qq35 _ _
                                       (Tropic.spot_intro qq6 qq20 7 qq9 774019 rfl rfl) (Classical.byContradiction qq270) qq261 (Tropic.Mag.twoMark qq6 qq69) :); have qq272 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq271 3) _
                                       (@Tropic.Mag.times qq6 qq20 qq69 _ qq123 1500) :); have qq273 := (Tropic.Mag.plus _ _ _ _ qq263 _ (Tropic.Mag.plus _ _ _ _ qq264 _ qq272) :); have qq274 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                       (Tropic.spot_intro qq6 qq20 3 qq8 774019 rfl rfl) _ _ (Tropic.spot_intro qq6 qq20 19 qq2 774019 rfl rfl) qq247 qq65 _ (Tropic.Mag.plus _ _ _ _ qq249 _ qq273)
                                       (@Tropic.checked qq6 qq20 _ 774019 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq274 qq136) :) :); have qq280 := (fun (qq278 : Tropic.Good qq6 true true qq17) => qq1 (@Iff.mpr _ _
                                       (@RTrop.le G qq3 (gap p G 19)) (@Iff.mpr _ _ (Tropic.Op.leSub qq6 qq16 qq12) qq278)) :); have qq282 := (fun (qq50 : ¬Tropic.Promo qq6 false qq17 qq12) => have qq277 := (Tropic.Lin.plus _ _ _ _
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 16))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq53 qq276) (Tropic.Pack.spot (Nat.pow 774019 13)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq46 qq50) :);
                                       (Tropic.Lin.finish qq6 qq20 true qq17 true (Tropic.Pack.spot (Nat.pow 774019 15)) qq51 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 15))
                                       (Tropic.Pack.spot (Nat.pow 774019 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 16))) (Tropic.Pack.spot
                                       (Nat.pow 774019 13)))) (Tropic.Lin.plus _ _ _ _ _ qq52 _ qq277) 0 (@Tropic.checked qq6 qq20 _ 774019 rfl rfl) qq280 :) :); have qq283 := (Tropic.Step.promo_sign _ _ _ _
                                       (Classical.byContradiction qq282) :); have qq285 := (fun (qq49 : Tropic.Promo qq6 true qq14 qq12) => Tropic.Step.promo_sign _ _ _ _ qq49 (Tropic.Step.sign_cover _ _ qq283) :);
                                       have qq286 := (Tropic.Lin.plus _ _ _ _ _ qq48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 13))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq46 qq285) :); have qq288 := (fun
                                       (qq44 : ¬Tropic.Good qq6 true true qq14) => Tropic.Lin.finish qq6 qq20 true qq14 true (Tropic.Pack.spot (Nat.pow 774019 14)) qq45 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                       (Tropic.Pack.spot (Nat.pow 774019 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 774019 14)) 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 13)))) qq286 0
                                       (@Tropic.checked qq6 qq20 _ 774019 rfl rfl) qq44 :); have qq289 := (Iff.mp (Tropic.Step.inv_good qq6 qq13 qq14 rfl true true) (Classical.byContradiction qq288) :); have qq290 := (Iff.mp
                                       (Tropic.Step.pow_odd qq6 qq10 qq13 9 rfl true) qq289 :); have qq291 := (fun (qq43 : Tropic.Promo qq6 true qq9 qq10) => Tropic.Step.promo_sign _ _ _ _ qq43 qq290 :);
                                       have qq292 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq9 _ qq42) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 11))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq40 qq291) :);
                                       have qq295 := (fun (qq39 : ¬Tropic.Promo qq6 true qq9 qq11) => have qq293 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 10)))
                                       (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq38 qq39) (Tropic.Pack.spot (Nat.pow 774019 12)) qq205 :); (Tropic.Lin.finish qq6 qq20 true qq9 true (Tropic.Pack.spot (Nat.pow 774019 7))
                                       (Tropic.spot_intro qq6 qq20 7 qq9 774019 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 10)) (Tropic.Pack.spot
                                       (Nat.pow 774019 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 12)) (Tropic.Pack.spot
                                       (Nat.pow 774019 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 774019 10))) (Tropic.Pack.spot (Nat.pow 774019 12)))) (Tropic.Lin.plus _ _ _ _ _ qq292 _ qq293) 0 (@Tropic.checked qq6 qq20 _ 774019 rfl rfl) qq209 :) :);
                                       have qq296 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq295) :); have qq297 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 qq20 _ _ (@Tropic.Mag.negUnit qq6 qq20 _ qq79)) _
                                       (@Tropic.Mag.plus qq6 qq20 _ _ (@Tropic.Mag.times qq6 qq20 _ _ (@Tropic.Mag.weak qq6 qq20 _ qq34 qq7 _ (Tropic.spot_intro qq6 qq20 1 qq7 774019 rfl rfl) _ _ qq22 qq75 qq78 (Tropic.Mag.twoMark qq6
                                       (Scale.v G))) 500) _ (@Tropic.Mag.weak qq6 qq20 _ qq34 qq9 _ (Tropic.spot_intro qq6 qq20 7 qq9 774019 rfl rfl) qq11 _ qq38 qq296 qq147 (Tropic.Mag.twoMark qq6 (Scale.v G)))) :);
                                       have qq298 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq213 _ qq216) _ qq297 :); have qq300 := (fun (qq37 : ¬Tropic.Cmp qq6 (Scale.v G) qq8 qq11) =>
                                       have qq299 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq38 _ _ (Tropic.spot_intro qq6 qq20 3 qq8 774019 rfl rfl) qq37 (Tropic.Step.cmp_link _ qq34 _ _ qq296 qq147) _ qq298
                                       (@Tropic.checked qq6 qq20 _ 774019 rfl rfl) :); (Tropic.Mag.finish _ _ qq299 :) :); have qq302 := (fun (qq36 : Tropic.Cmp qq6 (Scale.v G) (Abar p) qq8) => @Iff.mp _ (¬Tropic.Cmp qq6
                                       (Scale.v G) qq8 qq11) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) qq36) (Classical.byContradiction qq300) :); have qq307 := (fun (qq303 : ¬Tropic.Cmp qq6 qq34 (Abar p) qq9) =>
                                       have qq304 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq6 qq20 7 qq9 774019 rfl rfl) qq303 :); have qq305 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 774019 7)) qq304
                                       (Tropic.Pack.spot (Nat.pow 774019 12)) (Tropic.Lin.ofGood _ _ _ (Abar p) _ _ _ qq84 qq85) :); (Tropic.Lin.finish qq6 qq20 false (Abar p) false (Tropic.Pack.spot (Nat.pow 774019 4)) qq35
                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 12)) (Tropic.Pack.spot (Nat.pow 774019 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 774019 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 7)) (Tropic.Pack.spot (Nat.pow 774019 12)))) (Tropic.Lin.plus _ _ _ _ _ qq82 _ qq305) 0 qq268
                                       (Tropic.Step.cmp_z _ _ _ _ qq302) :) :); have qq308 := (Tropic.Mag.weak _ _ _ _ _ _ qq35 _ _ (Tropic.spot_intro qq6 qq20 7 qq9 774019 rfl rfl) (Classical.byContradiction qq307)
                                       (Tropic.Step.cmp_z _ _ _ _ qq302) (Tropic.Mag.twoMark qq6 qq69) :); have qq313 := (fun (qq33 : Tropic.Cmp qq6 qq34 (Nbar p) qq7) => have qq309 := (Tropic.Mag.plus _ _ _ _ qq308 _
                                       (@Tropic.Mag.times qq6 qq20 qq69 _ (@Tropic.Mag.weak qq6 qq20 qq69 qq34 _ _ qq22 qq7 _ (Tropic.spot_intro qq6 qq20 1 qq7 774019 rfl rfl) qq33 (Tropic.Step.cmp_link _ qq34 _ _ qq75 qq78)
                                       (Tropic.Mag.twoMark qq6 qq69)) 500) :); have qq310 := (Tropic.Mag.plus _ _ _ _ qq74 _ (Tropic.Mag.plus _ _ _ _ qq80 _ qq309) :); have qq311 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                       (Tropic.spot_intro qq6 qq20 3 qq8 774019 rfl rfl) _ _ qq35 qq302 qq65 _ qq310 (@Tropic.checked qq6 qq20 _ 774019 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq311 qq136) :) :);
                                       have qq314 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq20 1 qq7 774019 rfl rfl) qq313 :); have qq315 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 774019 1))) qq314 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 0))) qq117 :); have qq316 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq6 qq20 _ _ _ qq23) _ qq315 :);
                                       have qq318 := (fun (qq32 : ¬Tropic.Good qq6 true true (Nbar p)) => Tropic.Lin.finish qq6 qq20 true (Nbar p) true (Tropic.Pack.spot (Nat.pow 774019 2)) qq22 (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 0)) (Tropic.Pack.spot (Nat.pow 774019 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 774019 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 0))))) qq316 0 (@Tropic.checked qq6 qq20 _ 774019 rfl rfl) qq32 :);
                                       (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq31) (Classical.byContradiction qq318) :)
                                     exact Classical.byContradiction qq320))⟩

end Console
end OAI.NumberTheory.EllipticRank.Geo
