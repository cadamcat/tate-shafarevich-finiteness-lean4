-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Spool
public import OAI.NumberTheory.RankCircuits.Rich.Tokens
public import OAI.NumberTheory.EllipticRank.Oracle.Base

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

attribute [local instance] topSmall

variable {r : Reel} {h : Hall r} {a b c : r.sig.Wire}
open Obj Cable

variable {t : Tune r.G r.L}

variable {s : Spool h} [Sized h t]

open Oracle Filter

private theorem twoway {L : Scale} {I : NSA.Obj} {f : I → L.R} (low : Low L)
    (z : I → Read) (hz : IsInternal z)
    (e : ∀ i, master.eval (z i) =ₐ[L.v] (f i).val)
    (safe : ∀ᶠ ω in master.around, ∀ i, L.Mod (ω.eval (z i))) :
    TwoWay f :=
  ⟨Reward.of_eval low z e (safe.mono (fun _ h i => low.guarded (h i))) hz,
   Reward.of_eval low (fun i => -z i)
    (fun i => by rw [Observer.eval_neg]; (set_option backward.isDefEq.respectTransparency false in
                                          let q2 := master.eval (z i)
                                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                          let q5 := Tropic.Step.one q4
                                          have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v L) q5 (q2 - Scale.R.val (f i))) (@Iff.refl _) (e i)
                                          let q8 := -q2 - Scale.R.val (-f i)
                                          have q9 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2 - Scale.R.val (f i)) fun h => q5) (Tropic.fork q4 2 (fun h => q8) fun h =>
                                                                               -q2)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q2) fun h => Tropic.Step.zero q4) (Tropic.fork q4 6 (fun h => -Scale.R.val (f i)) fun h => Scale.R.val
                                            (f i))) }) 3 (-q2) 15 rfl rfl
                                          have q10 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2 - Scale.R.val (f i)) fun h => q5) (Tropic.fork q4 2 (fun h => q8) fun h =>
                                                                                -q2)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q2) fun h => Tropic.Step.zero q4) (Tropic.fork q4 6 (fun h => -Scale.R.val (f i)) fun h => Scale.R.val
                                            (f i))) }) 4 q2 15 rfl rfl
                                          have q11 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2 - Scale.R.val (f i)) fun h => q5) (Tropic.fork q4 2 (fun h => q8) fun h =>
                                                                                -q2)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q2) fun h => Tropic.Step.zero q4) (Tropic.fork q4 6 (fun h => -Scale.R.val (f i)) fun h => Scale.R.val
                                            (f i))) }) 5 (Tropic.Step.zero q4) 15 rfl rfl
                                          have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.negRow q4 q2)
                                          have q13 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 _ 6 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 7 _ 15 rfl rfl) _ _ q11 (Tropic.Op.negRow q4 (Scale.R.val (f i)))
                                          have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q13
                                          have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ q8 _ (@Tropic.spot_intro q4 _ 2 q8 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 15 rfl rfl) _ _ q9
                                            (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 7 _ 15 rfl rfl) q2 _ q10
                                            (@Tropic.Op.subRow q4 q2 _)))
                                          have q16 := Tropic.Lin.ofZero _ _ false q8 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15)
                                          have q17 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2 - Scale.R.val (f i)) fun h => q5) (Tropic.fork q4 2 (fun h => q8) fun h =>
                                                                                -q2)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q2) fun h => Tropic.Step.zero q4) (Tropic.fork q4 6 (fun h => -Scale.R.val (f i)) fun h => Scale.R.val
                                            (f i))) }) 0 (q2 - Scale.R.val (f i)) 15 rfl rfl
                                          have q26 := fun (q1 : ¬AlmostEq (Scale.v L) (-q2) (Scale.R.val (-f i))) => have q20 := (fun (q19 : ¬Tropic.Cmp q4 (Scale.v L) q5 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q19) :);
                                            have q21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) (Tropic.Step.cmp_z _ _ _ _ q6) :); have q23 := (fun (q7 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q8 (q2 - Scale.R.val
                                            (f i))) => have q18 := (Tropic.Lin.plus _ _ _ _ _ q16 (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q17 q7) :); (Tropic.Lin.finish q4
                                            ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2 - Scale.R.val (f i)) fun h => q5) (Tropic.fork q4 2 (fun h => q8) fun h => -q2)) (Tropic.fork q4 5
                                            (Tropic.fork q4 4 (fun h => q2) fun h => Tropic.Step.zero q4) (Tropic.fork q4 6 (fun h => -Scale.R.val (f i)) fun h => Scale.R.val (f i))) }) false q8 true (Tropic.Pack.spot (Nat.pow 15 2))
                                            (@Tropic.spot_intro q4 _ 2 q8 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                            (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 6)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 15 4))))))) (Tropic.Pack.spot (Nat.pow 15 0))) q18 0 (@Tropic.checked q4 _ _ 15 rfl rfl) q21 :) :); have q24 := (Tropic.Step.cmp_link _ _ _ _
                                            (Classical.byContradiction q23) q21 :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q6 q24 _
                                            (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.weak q4 _ _ _ q5 _ (@Tropic.spot_intro q4 _ 1 q5 15 rfl rfl) q8 _ (@Tropic.spot_intro q4 _ 2 q8 15 rfl rfl) (Classical.byContradiction q20)
                                            (Tropic.Step.cmp_z _ _ _ _ q6) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ _ q8 _ (@Tropic.spot_intro q4 _ 2 q8 15 rfl rfl) _ _ q17 (Classical.byContradiction q23) q21
                                            (@Tropic.Mag.twoMark q4 _))) (@Tropic.checked q4 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q25 :)
                                          exact Classical.byContradiction q26))
    (safe.mono (fun _ h i => by rw [Observer.eval_neg]; exact low.guarded (by (set_option backward.isDefEq.respectTransparency false in
                                                                               rename_i qi1
                                                                               let q2 := -qi1.eval (z i)
                                                                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                               let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                               let q6 := Tropic.Step.one q5
                                                                               have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                                               have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => qi1.eval (z i))
                                                                                 fun h => Tropic.Step.zero q5) }) 1 q2 7 rfl rfl
                                                                               have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => qi1.eval (z i))
                                                                                 fun h => Tropic.Step.zero q5) }) 2 (qi1.eval (z i)) 7 rfl rfl
                                                                               have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => qi1.eval (z i))
                                                                                 fun h => Tropic.Step.zero q5) }) 3 (Tropic.Step.zero q5) 7 rfl rfl
                                                                               have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (Tropic.Op.negRow q5 (qi1.eval (z i)))
                                                                               have q14 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q13)
                                                                               have q19 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => qi1.eval (z i))
                                                                                 fun h => Tropic.Step.zero q5) }) 0 q6 7 rfl rfl
                                                                               have q22 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => qi1.eval (z i))
                                                                                 fun h => Tropic.Step.zero q5) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                 (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                                               have q24 := fun (q1 : ¬Scale.Mod L q2) => have q17 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (qi1.eval (z i))) => have q15 := (Tropic.Lin.plus q5
                                                                                 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => qi1.eval (z i)) fun h =>
                                                                                 Tropic.Step.zero q5) }) false q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ false q2 true _ _ q12 rfl) (Tropic.Pack.spot
                                                                                 (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q9) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _
                                                                                 (Tropic.Lin.plus _ _ _ _ _ q14 _ q15) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v L) q2 q6 q1) :) :);
                                                                                 have q18 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q17) (Tropic.Step.cmp_z q5 (Scale.v L) q2 q6 q1) :);
                                                                                 have q20 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q19 (h i) q18 (Tropic.Mag.rootMark q5 (Scale.v L)) :); have q21 := (Tropic.Mag.plus _ _ _ _ q20 _
                                                                                 (@Tropic.Mag.weak q5 _ _ _ q2 _ q10 _ _ q11 (Classical.byContradiction q17) (Tropic.Step.cmp_z q5 (Scale.v L) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :);
                                                                                 have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q10 q1 q8 _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :)
                                                                               exact Classical.byContradiction q24))))
    (by obtain ⟨_,rfl⟩ := hz; (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1
                               have q50 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1)
                                 (@Transfer.tr_std q1 Type World) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q5 (@Transfer.tr_std q1 Type ℝ) :);
                                 have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q48 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ =>
                                 Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i =>
                                 World → ℝ) q4 q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q47 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q2 (q10.run i) → World → ℝ)
                                 (q12 : Rep q10.stage qi1 q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage)
                                 (Rep.reidx q3 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q10.stage)
                                 (@Transfer.tr_std q10.stage Type World) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q14 (@Transfer.tr_std q10.stage Type ℝ) :);
                                 have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => World → ℝ) q13 q16 :);
                                 have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q41 := (fun (q19 : NSA.Obj.El (Arr I Read)) (q20 : Reidx q10.stage) (q21 : (i : ShelfModel.Sample) → q2 (q10.run
                                 (q20.run i)) → World → ℝ) (q22 : Rep q20.stage q19 q21) => have q39 := (fun (q23 : NSA.Obj.El I) (q24 : Reidx q20.stage) (q25 : (i : ShelfModel.Sample) → q2 (q10.run (q20.run (q24.run i))))
                                 (q26 : Rep q24.stage q23 q25) => have q27 := (@instNegElArrFixed._proof_1 Worlds ℝ Real.instNeg (ieval qi1 q23) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                 (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q24.stage) (@Transfer.tr_std q24.stage Type World) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                                 (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q10.run (q20.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q20) q24) :);
                                 have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => World → ℝ) q29 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q28
                                 (@Transfer.tr_std _ Type ℝ))) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I Read) _ qi1 _ (fun i => q11 (q20.run (q24.run i))) q30 (@Rep.reidx _ _ _ qi1 _
                                 (@Rep.reidx _ _ _ qi1 q11 q12 q20) q24) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q23 _ q25 q31 q26 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
                                 (@ieval._proof_1 I Read qi1 q23) _ q32 :); have q34 := (@Transfer.Prog.models_push q24.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) (Arr Worlds (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                 (GermKit.U.standard Type) Transfer.Prog.empty Worlds) (ieval qi1 q23) (fun i => ⟨PUnit.unit, World⟩) (fun i => q11 (q20.run (q24.run i)) (q25 i)) q28 q33 :); have q35 := (Transfer.Prog.models_push _
                                 (fun ρ => ρ.1.2 → ρ.2) (Arr I Read) _ q19 _ (fun i => q21 (q24.run i)) q30 (@Rep.reidx _ _ _ q19 q21 q22 q24) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q23 _ q25 q35 q26 :);
                                 have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Read q19 q23) _ q36 :); (Transfer.tr_eq _ _ _ (ieval q19 q23) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q34) q37 :) :); (Transfer.tr_all _ _
                                 (fun i => -ieval qi1 i = ieval q19 i) (fun i i_1 => -q11 (q20.run i) i_1 = q21 i i_1) (Rep.reidx (Rep.reidx q3 q10) q20) q39 :) :); have q42 := (@Transfer.tr_ex q10.stage (Arr I Read) (fun i => q2
                                 (q10.run i) → World → ℝ) (fun g => ∀ (i : NSA.Obj.El I), -ieval qi1 i = ieval g i) (fun i g => ∀ (i_1 : q2 (q10.run i)), -q11 i i_1 = g i_1) q18 q41 :); have q45 := (fun (q43 : ShelfModel.Sample) =>
                                 @AutoInt.solve (q2 (q10.run q43)) (World → ℝ) (fun i => -q11 q43 i) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q42 q45) :) :); (Transfer.discharge _ _ (Arr I Read) _ _ q9 q47 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q48 :)
                               exact AutoInt.of_spec (Transfer.doneClose _ _ q50)))⟩

theorem Tune.norm_approx {G L : Scale} (t : Tune G L)
    {x : ℝˢ} {y : G.R} (e : x =ₐ[G.v] y.val) :
    x / t.unit.val =ₐ[G.v] (y / t.unit).val := by
  rw [Scale.R.val_div]
  suffices G.Tiny (x / t.unit.val - y.val / t.unit.val) by (set_option backward.isDefEq.respectTransparency false in
                                                            have q3 := fun (q1 : ¬AlmostEq (Scale.v G) (x / Scale.R.val t.unit) (Scale.R.val y / Scale.R.val t.unit)) => q1 (@Iff.mpr _ _ (@Iff.refl _) (@Iff.mp _ _ (@Iff.refl _) this))
                                                            exact Classical.byContradiction q3)
  rw [← sub_div]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.R.val t.unit
   let q3 := (x - Scale.R.val y) / q2
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q8 := Tropic.Step.one q6
   let q11 := Tropic.Op.inv q6 q2
   have q15 := fun (q10 : Tropic.Good q6 false false q2) => have q12 := (Iff.mpr (Tropic.Step.inv_good q6 q2 q11 rfl false false) q10 :); have q13 := (Iff.mp (Tropic.Step.inv_good q6 q2 q11 rfl true true)
     (Tropic.Step.of_zero _ _ true q12) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q2) (Iff.mp (@RTrop.lt G 0 t.unit) (@pos G L t)) q13 :)
   have q16 := Tropic.Step.cmp_link q6 (Scale.v G) q2 q8 (@Scale.R.mod G t.unit) q15
   let q20 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q2
   have q21 := Tropic.spot_intro q6 ({ base := 15, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => x - Scale.R.val y) (Tropic.fork q6 1 (fun h => q8) fun h => q2)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q11) fun h => q3)
     (Tropic.fork q6 5 (fun h => q20) fun h => Tropic.Step.zero q6)) }) 2 q2 15 rfl rfl
   have q22 := Tropic.spot_intro q6 ({ base := 15, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => x - Scale.R.val y) (Tropic.fork q6 1 (fun h => q8) fun h => q2)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q11) fun h => q3)
     (Tropic.fork q6 5 (fun h => q20) fun h => Tropic.Step.zero q6)) }) 3 q11 15 rfl rfl
   have q23 := Tropic.Mag.ofInv _ _ _ _ q21 _ _ q22 (@Eq.refl (Hy ℝ) q11) q15
   have q24 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q23)
   have q28 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q2))
   have q33 := fun (q29 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q2) => have q30 := (Tropic.Step.of_zero _ _ true (@Iff.mpr _ _ (Tropic.Step.inv_good q6 q2 q11 rfl false false) (@Iff.mp _ _ (@Tropic.Op.eqZero q6 q2) q29)) :);
     have q31 := (Iff.mp (Tropic.Step.inv_good q6 q2 q11 rfl true true) q30 :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q2) (Iff.mp
                                                                                   (@RTrop.lt G 0 t.unit) (@pos G L t)) q31 :)
   have q34 := Tropic.Op.impApp _ _ (@Scale.R.gap G 0 t.unit) (Iff.mpr q28 q33)
   have q36 := fun (q27 : ¬Tropic.Cmp q6 (Scale.v G) q8 q20) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q20) (@Iff.refl _) q34 (@Iff.mpr _ _ (@Iff.refl _) q27)
   have q37 := Tropic.spot_intro q6 ({ base := 15, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => x - Scale.R.val y) (Tropic.fork q6 1 (fun h => q8) fun h => q2)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q11) fun h => q3)
     (Tropic.fork q6 5 (fun h => q20) fun h => Tropic.Step.zero q6)) }) 1 q8 15 rfl rfl
   have q38 := Tropic.spot_intro q6 ({ base := 15, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => x - Scale.R.val y) (Tropic.fork q6 1 (fun h => q8) fun h => q2)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q11) fun h => q3)
     (Tropic.fork q6 5 (fun h => q20) fun h => Tropic.Step.zero q6)) }) 5 q20 15 rfl rfl
   have q39 := Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ q38 (Classical.byContradiction q36) q16 (Tropic.Mag.rootMark q6 (Scale.v G))
   have q41 := Tropic.Lin.ofZero _ _ false q20 _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ q20 _ q38 q2 _ q21 _ _ (@Tropic.spot_intro q6 _ 6 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ q2)))
   have q42 := Tropic.spot_intro q6 ({ base := 15, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => x - Scale.R.val y) (Tropic.fork q6 1 (fun h => q8) fun h => q2)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q11) fun h => q3)
     (Tropic.fork q6 5 (fun h => q20) fun h => Tropic.Step.zero q6)) }) 6 (Tropic.Step.zero q6) 15 rfl rfl
   have q43 := Tropic.Lin.ofGood _ _ false q20 true _ _ q42 (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
   have q45 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q16
   have q47 := fun (q40 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q20 q2) => have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q43 (Tropic.Pack.spot (Nat.pow 15 2))
     (Tropic.Lin.ofSmall _ _ false _ false _ _ q21 q40) :); (Tropic.Lin.finish q6 ({ base := 15, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => x - Scale.R.val y) (Tropic.fork q6 1 (fun h => q8) fun h => q2)) (Tropic.fork q6 4
                                                               (Tropic.fork q6 3 (fun h => q11) fun h => q3) (Tropic.fork q6 5 (fun h => q20) fun h => Tropic.Step.zero q6)) }) false q20 true (Tropic.Pack.spot (Nat.pow 15 5)) q38
                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q44) 0
                                                               (@Tropic.checked q6 _ _ 15 rfl rfl) q45 :)
   have q48 := Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ q21 (Classical.byContradiction q47) q45 (Tropic.Mag.twoMark q6 (Scale.v G))
   have q50 := Tropic.spot_intro q6 ({ base := 15, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => x - Scale.R.val y) (Tropic.fork q6 1 (fun h => q8) fun h => q2)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q11) fun h => q3)
     (Tropic.fork q6 5 (fun h => q20) fun h => Tropic.Step.zero q6)) }) 0 (x - Scale.R.val y) 15 rfl rfl
   have q51 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q8 (x - Scale.R.val y)) (@Iff.refl _) e
   have q52 := Tropic.checked q6 ({ base := 15, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => x - Scale.R.val y) (Tropic.fork q6 1 (fun h => q8) fun h => q2)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q11) fun h => q3)
     (Tropic.fork q6 5 (fun h => q20) fun h => Tropic.Step.zero q6)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
     (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))))) 15 rfl rfl
   have q54 := fun (q1 : ¬Scale.Tiny G q3) => have q9 := (fun (q7 : ¬Tropic.Cmp q6 (Scale.v G) q8 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q7) :); have q19 := (fun (q4 : Tropic.Good q6 false false (x - Scale.R.val y)) =>
     have q17 := (Tropic.Step.prod_left q6 (x - Scale.R.val y) q11 q3 (Tropic.Op.divRow q6 (x - Scale.R.val y) q2) q4 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q9) q16 q17 :) :); have q25 := (Tropic.Mag.plus _ _ _ _ q24 _
     (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofMul q6 _ _ _ (@Tropic.spot_intro q6 _ 0 _ 15 rfl rfl) q11 _ q22 q3 _ (@Tropic.spot_intro q6 _ 4 q3 15 rfl rfl) (Tropic.Op.divRow q6 (x - Scale.R.val y) q2) (@Tropic.Step.cmp_link q6 _ q8 q3
     (Classical.byContradiction q9) q16))) :); have q26 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q8 15 rfl rfl))) _ q25 :); have q49 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q6 _ _ _ q8 _ (@Tropic.spot_intro q6 _ 1 q8 15 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 4 q3 15 rfl rfl) (Classical.byContradiction q9) q16 (@Tropic.Mag.rootMark q6 _)) _ (Tropic.Mag.plus _ _ _ _ q39 _ q48) :);
     have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ q50 _ _ q37 q51 q19 _ (Tropic.Mag.plus _ _ _ _ q26 _ q49) q52 :); (Tropic.Mag.finish _ _ q53 :)
   exact Classical.byContradiction q54)

/-- Length after subtracting baseline. -/
private theorem length_diff {G L : Scale} (t : Tune G L)
    {I : NSA.Obj} {u v w : I → G.R} (low : Low L)
    (r : Readout v (fun i x => u i ≤ x ∧ x ≤ w i))
    (base : Global u)
    (fits : ∀ i, t.Fits (v i - u i))
    (wide : ∀ i, t.Fits (w i - u i)) :
    TwoWay (fun i => t.score (v i - u i)) := by
  obtain ⟨q,hq⟩ := base
  obtain ⟨z,hz,a⟩ := r

  refine twoway low (fun i => t.unit.val⁻¹ • (z i - iconst _ (q i)))
    (by (set_option backward.isDefEq.respectTransparency false in
         let qq6 := fixed ℝ
         have qq41 := @instInvHy._proof_1 ℝ Real.instInv (Scale.R.val t.unit)
         have qq66 := @instSMulHyElArrFixed._proof_1 Worlds ℝ ℝ instSMulOfMul ((Scale.R.val t.unit)⁻¹)
         have qq82 := fun (qq1 : ShelfModel.Stage) => have qq8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 Type World) :);
           have qq9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq6 _ (fun i => ℝ) qq8 (@Transfer.tr_std qq1 Type ℝ) :); have qq10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq9 :);
           have qq80 := (fun (qq2 : ShelfModel.Sample → Type u_1) (qq3 : Rep qq1 I qq2) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :);
           have qq11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => World → ℝ) qq7 qq10 :); have qq12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq11 :); have qq78 := (fun
           (qq4 : ShelfModel.Sample → ℝ) (qq5 : Rep qq1 (Scale.R.val t.unit) qq4) => have qq76 := (fun (qq13 : Reidx qq1) (qq14 : (i : ShelfModel.Sample) → qq2 (qq13.run i) → World → ℝ) (qq15 : Rep qq13.stage z qq14) =>
           have qq16 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq13.run i)) (@Transfer.Prog.models_empty qq13.stage) (Rep.reidx qq3 qq13) :);
           have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq6 _ (fun i => ℝ) qq16 (@Transfer.tr_std qq13.stage Type ℝ) :); have qq18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq17 :);
           have qq75 := (fun (qq19 : Reidx qq13.stage) (qq20 : (i : ShelfModel.Sample) → qq2 (qq13.run (qq19.run i)) → ℝ) (qq21 : Rep qq19.stage q qq20) => have qq22 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
           (Type u_1)) _ I _ (fun i => qq2 (qq13.run (qq19.run i))) (@Transfer.Prog.models_empty qq19.stage) (Rep.reidx (Rep.reidx qq3 qq13) qq19) :); have qq23 := (Transfer.Prog.models_push _ (fun ρ => Type)
           (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty qq19.stage) (@Transfer.tr_std qq19.stage Type World) :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => Type)
           (GermKit.U.standard Type) _ qq6 _ (fun i => ℝ) qq23 (@Transfer.tr_std qq19.stage Type ℝ) :); have qq25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq24 :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type)
           (GermKit.U.standard Type) _ Read _ (fun i => World → ℝ) qq22 qq25 :); have qq27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq26 :); have qq69 := (fun (qq28 : NSA.Obj.El (Arr I Read)) (qq29 : Reidx qq19.stage)
           (qq30 : (i : ShelfModel.Sample) → qq2 (qq13.run (qq19.run (qq29.run i))) → World → ℝ) (qq31 : Rep qq29.stage qq28 qq30) => have qq32 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq13) qq19) qq29 :); have qq42 := (Rep.reidx (Rep.reidx
           (Rep.reidx qq5 qq13) qq19) qq29 :); have qq67 : (∀ (qq33 : NSA.Obj.El I) (qq34 : Reidx qq29.stage) (qq35 : (i : ShelfModel.Sample) → qq2 (qq13.run (qq19.run (qq29.run (qq34.run i))))), Rep qq34.stage (α := fun
                                                 (i : ShelfModel.Sample) => qq2 (qq13.run (qq19.run (qq29.run (qq34.run i))))) qq33 qq35 → Transfer.Tr qq34.stage (Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × (ρ.1.2 → ℝ))
                                                 (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × (ρ.1.2 → ℝ)) => ρ.1.1.2 → ℝ) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × (ρ.1.2 → ℝ)) => HSMul.hSMul (α := ℝ)
                                                 (β := ρ.1.1.2 → ℝ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℝ) => ρ.1.2 → ℝ) (Arr Worlds qq6) (Transfer.Prog.push
                                                 ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => ℝ) qq6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty Worlds)
                                                 (Scale.R.val t.unit)⁻¹) (ieval z qq33 - iconst Worlds (ieval q qq33))) (Arr Worlds qq6) (qq66 (ieval z qq33 - iconst Worlds (ieval q qq33))) = ieval qq28 qq33) fun (i : ShelfModel.Sample) =>
                                                 HSMul.hSMul (α := ℝ) (β := (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => ℝ).snd (β := fun (ρ : Unit) => Type) → ℝ) (Sigma.mk (β := fun
                                                 (ρ : (_ : Unit) × Type) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => Type) () World) (qq4 (qq13.run (qq19.run (qq29.run (qq34.run i)))))⁻¹) (qq14 (qq19.run (qq29.run (qq34.run i))) (qq35 i) - fun
                                                 (x : Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.snd (β := fun (x : PUnit.{1}) => Type) → ℝ) (Sigma.mk (β := fun
                                                 (ρ : (_ : PUnit.{1}) × Type) => ρ.snd (β := fun (x : PUnit.{1}) => Type) → ℝ) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit World) (qq14 (qq19.run (qq29.run (qq34.run i)))
                                                 (qq35 i))))) => qq20 (qq29.run (qq34.run i)) (qq35 i))).1.1.2 → ℝ) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => ℝ).snd (β := fun
                                                 (ρ : Unit) => Type) → ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => Type) () World) (qq4 (qq13.run (qq19.run (qq29.run (qq34.run i)))))⁻¹) (qq14
                                                 (qq19.run (qq29.run (qq34.run i))) (qq35 i) - fun (x : Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.snd (β := fun (x : PUnit.{1}) =>
                                                 Type) → ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.snd (β := fun (x : PUnit.{1}) => Type) → ℝ) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit World) (qq14 (qq19.run
                                                 (qq29.run (qq34.run i))) (qq35 i))))) => qq20 (qq29.run (qq34.run i)) (qq35 i))).1.2 (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => ℝ).snd
                                                 (β := fun (ρ : Unit) => Type) → ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => Type) () World) (qq4 (qq13.run (qq19.run (qq29.run (qq34.run i)))))⁻¹)
                                                 (qq14 (qq19.run (qq29.run (qq34.run i))) (qq35 i) - fun (x : Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.snd (β := fun
                                                 (x : PUnit.{1}) => Type) → ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.snd (β := fun (x : PUnit.{1}) => Type) → ℝ) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit World)
                                                 (qq14 (qq19.run (qq29.run (qq34.run i))) (qq35 i))))) => qq20 (qq29.run (qq34.run i)) (qq35 i))).2 = (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type u_1) × Type) × (ρ.fst (β := fun
                                                 (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type))) => ρ.fst (β := fun
                                                 (ρ : (_ : (_ : Unit) × Type u_1) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) =>
                                                 Type)).fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type) => ρ.fst (β := fun
                                                 (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type u_1) => Type)
                                                 (Sigma.mk (β := fun (ρ : Unit) => Type u_1) () (qq2 (qq13.run (qq19.run (qq29.run (qq34.run i)))))) (World → ℝ)) (qq30 (qq34.run i)))
                                                 (qq35 i) : (ρ : (ρ : (_ : (_ : Unit) × Type u_1) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun
                                                 (ρ : (_ : Unit) × Type u_1) => Type))) × ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) =>
                                                 Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type)).fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1)).1.2 (Sigma.mk (β := fun
                                                 (ρ : (ρ : (_ : (_ : Unit) × Type u_1) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) =>
                                                 Type))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun
                                                 (ρ : (_ : Unit) × Type u_1) => Type)).fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type) =>
                                                 ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type)) (Sigma.mk (β := fun
                                                 (ρ : (_ : Unit) × Type u_1) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type u_1) () (qq2 (qq13.run (qq19.run (qq29.run (qq34.run i)))))) (World → ℝ)) (qq30 (qq34.run i))) (qq35 i)).2) := (fun
           (qq33 : NSA.Obj.El I) (qq34 : Reidx qq29.stage) (qq35 : (i : ShelfModel.Sample) → qq2 (qq13.run (qq19.run (qq29.run (qq34.run i))))) (qq36 : Rep qq34.stage qq33 qq35) => let qq37 := (iconst Worlds (ieval q qq33) :);
           let qq38 := (ieval z qq33 - qq37 :); have qq39 := (@instSMulHyElArrFixed._proof_1 Worlds ℝ ℝ instSMulOfMul ((Scale.R.val t.unit)⁻¹) qq38 :); have qq40 := (Transfer.Prog.models_push _ (fun ρ => Type)
           (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty qq34.stage) (@Transfer.tr_std qq34.stage Type World) :); have qq43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq6 _ (Scale.R.val t.unit) _
           (fun i => qq4 (qq13.run (qq19.run (qq29.run (qq34.run i))))) (@Transfer.Prog.models_empty qq34.stage) (Rep.reidx qq42 qq34) :); have qq44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq6 _ ((Scale.R.val t.unit)⁻¹) _ (fun i =>
           (qq4 (qq13.run (qq19.run (qq29.run (qq34.run i)))))⁻¹) qq40 (Transfer.Prog.rep_read _ _ _ _ _ qq41 _ qq43) :); have qq45 := (@instSubElArrFixed._proof_1 Worlds ℝ Real.instSub (ieval z qq33) qq37 :);
           have qq46 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq13.run (qq19.run (qq29.run (qq34.run i))))) (@Transfer.Prog.models_empty qq34.stage) (Rep.reidx qq32 qq34) :);
           have qq47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq6 _ (fun i => ℝ) qq40 (@Transfer.tr_std qq34.stage Type ℝ) :); have qq48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq47 :);
           have qq49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => World → ℝ) qq46 qq48 :); have qq50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I Read) _ z _ (fun i => qq14
           (qq19.run (qq29.run (qq34.run i)))) qq49 (@Rep.reidx _ _ _ z _ (@Rep.reidx _ _ _ z _ (@Rep.reidx _ _ _ z qq14 qq15 qq19) qq29) qq34) :); have qq51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq33 _ qq35 qq50 qq36 :);
           have qq52 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Read z qq33) _ qq51 :); have qq53 := (@Transfer.Prog.models_push qq34.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) (Arr Worlds qq6)
           (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Worlds) (ieval z qq33) (fun i => ⟨PUnit.unit, World⟩) (fun i => qq14 (qq19.run (qq29.run (qq34.run i))) (qq35 i)) qq40 qq52 :);
           have qq54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq6 _ (fun i => ℝ) qq46 (@Transfer.tr_std qq34.stage Type ℝ) :); have qq55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
           (Arr I qq6) _ q _ (fun i => qq20 (qq29.run (qq34.run i))) qq54 (Rep.reidx (Rep.reidx qq21 qq29) qq34) :); have qq56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq33 _ qq35 qq55 qq36 :);
           have qq57 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq6 q qq33) _ qq56 :); have qq58 := (@Transfer.Prog.models_push qq34.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2) qq6 (Transfer.Prog.push
           ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Worlds) qq6) (ieval q qq33) (fun i => ⟨⟨PUnit.unit, World⟩, ℝ⟩)
           (fun i => qq20 (qq29.run (qq34.run i)) (qq35 i)) qq47 qq57 :); have qq59 := (Transfer.Prog.rep_read _ _ _ _ _ (@iconst._proof_1 qq6 Worlds (ieval q qq33)) _ qq58 :); have qq60 := (@Transfer.Prog.models_push qq34.stage
           ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.2 → ℝ) (Arr Worlds qq6) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) (Arr Worlds qq6) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
           (GermKit.U.standard Type) Transfer.Prog.empty Worlds) (ieval z qq33)) qq37 (fun i => ⟨⟨PUnit.unit, World⟩, qq14 (qq19.run (qq29.run (qq34.run i))) (qq35 i)⟩) (fun i x => qq20 (qq29.run (qq34.run i)) (qq35 i)) qq53 qq59 :);
           have qq61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr Worlds qq6) _ qq38 _ (fun i => qq14 (qq19.run (qq29.run (qq34.run i))) (qq35 i) - fun x => qq20 (qq29.run (qq34.run i)) (qq35 i)) qq44
           (Transfer.Prog.rep_read _ _ _ _ _ qq45 _ qq60) :); have qq62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I Read) _ qq28 _ (fun i => qq30 (qq34.run i)) qq49 (@Rep.reidx _ _ _ qq28 qq30 qq31 qq34) :);
           have qq63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq33 _ qq35 qq62 qq36 :); have qq64 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Read qq28 qq33) _ qq63 :); (Transfer.tr_eq _ _ _ (ieval qq28 qq33) _ _
           (Transfer.Prog.rep_read _ _ _ _ _ qq39 _ qq61) qq64 :) :); (@Transfer.tr_all ((qq29.stage : ShelfModel.Stage) :) ((I : Obj) :) (((fun i => qq2 (qq13.run (qq19.run (qq29.run i)))) : (ShelfModel.Sample → Type u_1)) :) (((fun i =>
           (Scale.R.val t.unit)⁻¹ • (ieval z i - iconst Worlds (ieval q i)) = ieval qq28 i) : (NSA.Obj.El I → Prop)) :) (((fun i i_1 => (qq4 (qq13.run (qq19.run (qq29.run i))))⁻¹ • (qq14 (qq19.run (qq29.run i)) i_1 - fun x => qq20
           (qq29.run i) i_1) = qq30 i i_1) : ((i : ShelfModel.Sample) → qq2 (qq13.run (qq19.run (qq29.run i))) → Prop)) :) qq32 qq67 :) :); have qq70 := (@Transfer.tr_ex qq19.stage (Arr I Read) (fun i => qq2 (qq13.run
           (qq19.run i)) → World → ℝ) (fun g => ∀ (i : NSA.Obj.El I), (Scale.R.val t.unit)⁻¹ • (ieval z i - iconst Worlds (ieval q i)) = ieval g i) (fun i g => ∀ (i_1 : qq2 (qq13.run (qq19.run i))), (qq4 (qq13.run (qq19.run i)))⁻¹ • (qq14
           (qq19.run i) i_1 - fun x => qq20 i i_1) = g i_1) qq27 qq69 :); have qq73 := (fun (qq71 : ShelfModel.Sample) => @AutoInt.solve (qq2 (qq13.run (qq19.run qq71))) (World → ℝ) (fun i => (qq4 (qq13.run (qq19.run qq71)))⁻¹ • (qq14
           (qq19.run qq71) i - fun x => qq20 qq71 i)) :); (Transfer.doneBase qq19.stage _ (Transfer.finish _ _ qq70 qq73) :) :); (Transfer.discharge _ _ (Arr I qq6) _ _ qq18 qq75 :) :); (Transfer.discharge _ _
           (Arr I Read) _ _ qq12 qq76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℝ) qq78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (u_1 + 1)) (Type u_1)) qq80 :)
         exact AutoInt.of_spec (Transfer.doneClose _ _ qq82))) ?_ ?_
  · intro i
    simp only [Observer.eval_smul, Observer.eval_sub, Observer.eval_const]
    rw [mul_comm, ← div_eq_mul_inv]
    have e := (fits i).span
    unfold Tune.Span at e
    have b := t.norm_approx
      (show master.eval (z i) - q i =ₐ[G.v] (v i - u i).val from by (set_option backward.isDefEq.respectTransparency false in
                                                                     let qq2 := master.eval (ieval z i) - ieval q i
                                                                     have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                                                     let qq5 := Tropic.Step.one qq4
                                                                     let qq6 := master.eval (ieval z i) - Scale.R.val (v i)
                                                                     have qq7 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v G) qq5 qq6) (@Iff.refl _) (hz i)
                                                                     let qq9 := Tropic.Step.two qq4
                                                                     let qq10 := qq2 - Scale.R.val (v i - u i)
                                                                     have qq11 := Tropic.Op.subRow qq4 (master.eval (ieval z i)) (ieval q i)
                                                                     have qq12 := Tropic.spot_intro qq4 ({ base := 19, env := Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq6) fun h => qq5) (Tropic.fork qq4 2 (fun h =>
                                                                                                             qq10) (Tropic.fork qq4 3 (fun h => qq2) fun h => ieval q i))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => master.eval
                                                                       (ieval z i)) fun h => Scale.R.val (v i) - Scale.R.val (u i)) (Tropic.fork qq4 7 (fun h => Scale.R.val (u i)) (Tropic.fork qq4 8 (fun h => Scale.R.val (v i)) fun h =>
                                                                       ieval q i - Scale.R.val (u i)))) }) 3 qq2 19 rfl rfl
                                                                     have qq13 := Tropic.spot_intro qq4 ({ base := 19, env := Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq6) fun h => qq5) (Tropic.fork qq4 2 (fun h =>
                                                                                                             qq10) (Tropic.fork qq4 3 (fun h => qq2) fun h => ieval q i))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => master.eval
                                                                       (ieval z i)) fun h => Scale.R.val (v i) - Scale.R.val (u i)) (Tropic.fork qq4 7 (fun h => Scale.R.val (u i)) (Tropic.fork qq4 8 (fun h => Scale.R.val (v i)) fun h =>
                                                                       ieval q i - Scale.R.val (u i)))) }) 4 (ieval q i) 19 rfl rfl
                                                                     have qq14 := Tropic.spot_intro qq4 ({ base := 19, env := Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq6) fun h => qq5) (Tropic.fork qq4 2 (fun h =>
                                                                                                             qq10) (Tropic.fork qq4 3 (fun h => qq2) fun h => ieval q i))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => master.eval
                                                                       (ieval z i)) fun h => Scale.R.val (v i) - Scale.R.val (u i)) (Tropic.fork qq4 7 (fun h => Scale.R.val (u i)) (Tropic.fork qq4 8 (fun h => Scale.R.val (v i)) fun h =>
                                                                       ieval q i - Scale.R.val (u i)))) }) 5 (master.eval (ieval z i)) 19 rfl rfl
                                                                     have qq15 := Tropic.Lin.radd _ _ _ _ qq12 _ _ qq13 _ _ qq14 qq11
                                                                     have qq16 := Tropic.Op.subRow qq4 (Scale.R.val (v i)) (Scale.R.val (u i))
                                                                     have qq17 := Tropic.spot_intro qq4 ({ base := 19, env := Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq6) fun h => qq5) (Tropic.fork qq4 2 (fun h =>
                                                                                                             qq10) (Tropic.fork qq4 3 (fun h => qq2) fun h => ieval q i))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => master.eval
                                                                       (ieval z i)) fun h => Scale.R.val (v i) - Scale.R.val (u i)) (Tropic.fork qq4 7 (fun h => Scale.R.val (u i)) (Tropic.fork qq4 8 (fun h => Scale.R.val (v i)) fun h =>
                                                                       ieval q i - Scale.R.val (u i)))) }) 6 (Scale.R.val (v i) - Scale.R.val (u i)) 19 rfl rfl
                                                                     have qq18 := Tropic.spot_intro qq4 ({ base := 19, env := Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq6) fun h => qq5) (Tropic.fork qq4 2 (fun h =>
                                                                                                             qq10) (Tropic.fork qq4 3 (fun h => qq2) fun h => ieval q i))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => master.eval
                                                                       (ieval z i)) fun h => Scale.R.val (v i) - Scale.R.val (u i)) (Tropic.fork qq4 7 (fun h => Scale.R.val (u i)) (Tropic.fork qq4 8 (fun h => Scale.R.val (v i)) fun h =>
                                                                       ieval q i - Scale.R.val (u i)))) }) 7 (Scale.R.val (u i)) 19 rfl rfl
                                                                     have qq19 := Tropic.spot_intro qq4 ({ base := 19, env := Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq6) fun h => qq5) (Tropic.fork qq4 2 (fun h =>
                                                                                                             qq10) (Tropic.fork qq4 3 (fun h => qq2) fun h => ieval q i))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => master.eval
                                                                       (ieval z i)) fun h => Scale.R.val (v i) - Scale.R.val (u i)) (Tropic.fork qq4 7 (fun h => Scale.R.val (u i)) (Tropic.fork qq4 8 (fun h => Scale.R.val (v i)) fun h =>
                                                                       ieval q i - Scale.R.val (u i)))) }) 8 (Scale.R.val (v i)) 19 rfl rfl
                                                                     have qq20 := Tropic.Lin.radd _ _ _ _ qq17 _ _ qq18 _ _ qq19 qq16
                                                                     have qq21 := Tropic.Lin.rzPlus _ _ _ qq15 _ (Tropic.Lin.rzNeg _ _ _ qq20)
                                                                     have qq22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq4 _ _ _ (@Tropic.spot_intro qq4 _ 9 _ 19 rfl rfl) _ _ qq18 _ _ qq13 (@Tropic.Op.subRow qq4 _ _)) _
                                                                       (@Tropic.Lin.rzNeg qq4 _ _ (@Tropic.Lin.radd qq4 _ qq6 _ (@Tropic.spot_intro qq4 _ 0 qq6 19 rfl rfl) _ _ qq19 _ _ qq14 (@Tropic.Op.subRow qq4 _ _)))
                                                                     have qq23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq4 _ qq10 _ (@Tropic.spot_intro qq4 _ 2 qq10 19 rfl rfl) _ _ qq17 qq2 _ qq12 (@Tropic.Op.subRow qq4 qq2 _)) _ qq22
                                                                     have qq24 := Tropic.Lin.ofZero _ _ false qq10 _ (Tropic.Lin.rzPlus _ _ _ qq21 _ qq23)
                                                                     have qq26 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v G) qq5 (ieval q i - Scale.R.val (u i))) (@Iff.refl _) (hq i)
                                                                     let qq30 := Scale.R.val t.unit
                                                                     have qq31 := Tropic.Step.inv_good qq4 qq30 (Tropic.Op.inv qq4 qq30) rfl true true
                                                                     have qq32 := Tropic.Step.inv_good qq4 qq30 (Tropic.Op.inv qq4 qq30) rfl false false
                                                                     have qq35 := fun (qq29 : Tropic.Good qq4 false false qq30) => have qq33 := (Iff.mp qq31 (Tropic.Step.of_zero _ _ true (Iff.mpr qq32 qq29)) :);
                                                                       (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) qq30) (¬Tropic.Good qq4 true true qq30) (Tropic.Op.ltNot qq4 (Tropic.Step.zero qq4) qq30) (Iff.mp
                                                                          (@RTrop.lt G 0 t.unit) (@Tune.pos G L t)) qq33 :)
                                                                     have qq36 := Tropic.Step.cmp_link qq4 (Scale.v G) qq30 qq5 (@Scale.R.mod G t.unit) qq35
                                                                     have qq38 := Tropic.spot_intro qq4 ({ base := 19, env := Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq6) fun h => qq5) (Tropic.fork qq4 2 (fun h =>
                                                                                                             qq10) (Tropic.fork qq4 3 (fun h => qq2) fun h => ieval q i))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => master.eval
                                                                       (ieval z i)) fun h => Scale.R.val (v i) - Scale.R.val (u i)) (Tropic.fork qq4 7 (fun h => Scale.R.val (u i)) (Tropic.fork qq4 8 (fun h => Scale.R.val (v i)) fun h =>
                                                                       ieval q i - Scale.R.val (u i)))) }) 9 (ieval q i - Scale.R.val (u i)) 19 rfl rfl
                                                                     have qq39 := Tropic.spot_intro qq4 ({ base := 19, env := Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq6) fun h => qq5) (Tropic.fork qq4 2 (fun h =>
                                                                                                             qq10) (Tropic.fork qq4 3 (fun h => qq2) fun h => ieval q i))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => master.eval
                                                                       (ieval z i)) fun h => Scale.R.val (v i) - Scale.R.val (u i)) (Tropic.fork qq4 7 (fun h => Scale.R.val (u i)) (Tropic.fork qq4 8 (fun h => Scale.R.val (v i)) fun h =>
                                                                       ieval q i - Scale.R.val (u i)))) }) 1 qq5 19 rfl rfl
                                                                     have qq41 := Tropic.checked qq4 ({ base := 19, env := Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq6) fun h => qq5) (Tropic.fork qq4 2 (fun h =>
                                                                                                          qq10) (Tropic.fork qq4 3 (fun h => qq2) fun h => ieval q i))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => master.eval (ieval z i))
                                                                       fun h => Scale.R.val (v i) - Scale.R.val (u i)) (Tropic.fork qq4 7 (fun h => Scale.R.val (u i)) (Tropic.fork qq4 8 (fun h => Scale.R.val (v i)) fun h =>
                                                                       ieval q i - Scale.R.val (u i)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
                                                                     have qq45 := Tropic.spot_intro qq4 ({ base := 19, env := Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq6) fun h => qq5) (Tropic.fork qq4 2 (fun h =>
                                                                                                             qq10) (Tropic.fork qq4 3 (fun h => qq2) fun h => ieval q i))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => master.eval
                                                                       (ieval z i)) fun h => Scale.R.val (v i) - Scale.R.val (u i)) (Tropic.fork qq4 7 (fun h => Scale.R.val (u i)) (Tropic.fork qq4 8 (fun h => Scale.R.val (v i)) fun h =>
                                                                       ieval q i - Scale.R.val (u i)))) }) 0 qq6 19 rfl rfl
                                                                     have qq52 := fun (qq1 : ¬AlmostEq (Scale.v G) qq2 (Scale.R.val (v i - u i))) => have qq28 := (fun (qq27 : ¬Tropic.Cmp qq4 (Scale.v G) qq5 qq10) => qq1 (@Iff.mpr _ _
                                                                       (@Iff.refl _) qq27) :); have qq37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq28) qq36 :); have qq43 := (fun (qq25 : Tropic.Cmp qq4 qq9 qq10
                                                                       (ieval q i - Scale.R.val (u i))) => have qq40 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq4 _ _ _ qq5 _ qq39 qq10 _ (@Tropic.spot_intro qq4 _ 2 qq10 19 rfl rfl)
                                                                       (Classical.byContradiction qq28) qq36 (@Tropic.Mag.rootMark qq4 _)) _ (@Tropic.Mag.weak qq4 _ _ qq9 qq10 _
                                                                       (@Tropic.spot_intro qq4 _ 2 qq10 19 rfl rfl) _ _ qq38 qq25 qq37 (@Tropic.Mag.twoMark qq4 _)) :); have qq42 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq38 _ _ qq39 qq26
                                                                       (Tropic.Step.cmp_link _ _ _ _ qq25 qq37) _ qq40 qq41 :); (Tropic.Mag.finish _ _ qq42 :) :); have qq44 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq38 qq43 :);
                                                                       have qq49 := (fun (qq8 : ¬Tropic.Cmp qq4 qq9 qq10 qq6) => have qq46 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq45 qq8 :); have qq47 := (Tropic.Lin.plus _ _ _ _
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) qq44 (Tropic.Pack.spot (Nat.pow 19 0)) qq46 :); (Tropic.Lin.finish qq4
                                                                       ({ base := 19, env := Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq6) fun h => qq5) (Tropic.fork qq4 2 (fun h => qq10) (Tropic.fork qq4 3
                                                                            (fun h => qq2) fun h => ieval q i))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => master.eval (ieval z i)) fun h => Scale.R.val (v i) - Scale.R.val (u i))
                                                                       (Tropic.fork qq4 7 (fun h => Scale.R.val (u i)) (Tropic.fork qq4 8 (fun h => Scale.R.val (v i)) fun h => ieval q i - Scale.R.val (u i)))) }) false qq10 false
                                                                       (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro qq4 _ 2 qq10 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))))) (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 19 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 19 5)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 0))))
                                                                       (Tropic.Lin.plus _ _ _ _ _ qq24 _ qq47) 0 (@Tropic.checked qq4 _ _ 19 rfl rfl) qq37 :) :); have qq50 := (Tropic.Step.cmp_link _ _ _ _
                                                                       (Classical.byContradiction qq49) qq37 :); have qq51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _
                                                                       (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) qq7 qq50 _ (@Tropic.Mag.plus qq4 _ _ _ (@Tropic.Mag.weak qq4 _ _ _ qq5 _ qq39 qq10 _ (@Tropic.spot_intro qq4 _ 2 qq10 19 rfl rfl)
                                                                       (Classical.byContradiction qq28) qq36 (@Tropic.Mag.rootMark qq4 _)) _ (@Tropic.Mag.weak qq4 _ _ qq9 qq10 _ (@Tropic.spot_intro qq4 _ 2 qq10 19 rfl rfl) qq6 _ qq45
                                                                       (Classical.byContradiction qq49) qq37 (@Tropic.Mag.twoMark qq4 _))) (@Tropic.checked qq4 _ _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ qq51 :)
                                                                     exact Classical.byContradiction qq52))
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 := master.eval (ieval z i) - ieval q i
     let qq3 := qq2 / Scale.R.val t.unit
     let qq4 := Scale.R.val (Tune.score t (v i - u i))
     have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
     let qq8 := Tropic.Step.two qq7
     let qq9 := qq3 - qq4
     have qq10 := Tropic.Op.subRow qq7 (Scale.R.val ((v i - u i) / t.unit)) qq4
     let qq11 := Tropic.Step.cost qq7 (Scale.v L)
     let qq12 := Tropic.Step.one qq7
     have qq13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq14 : (Tropic.Basis qq7) := { base := 13, env := Tropic.fork qq7 4 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq11) fun h => qq12) (Tropic.fork qq7 2 (fun h => Scale.v L) (Tropic.fork qq7 3 (fun h =>
                                          qq2 / Scale.R.val t.unit - Scale.R.val ((v i - u i) / t.unit)) fun h => qq9))) (Tropic.fork qq7 7 (Tropic.fork qq7 5 (fun h => qq4) (Tropic.fork qq7 6 (fun h => qq3) fun h => Scale.R.val
       ((v i - u i) / t.unit) - qq4)) (Tropic.fork qq7 8 (fun h => Scale.R.val ((v i - u i) / t.unit)) (Tropic.fork qq7 9 (fun h => 2) fun h => Tropic.Op.sub qq7 2 (Scale.v L)))) }
     have qq15 := Tropic.spot_intro qq7 qq14 7 (Scale.R.val ((v i - u i) / t.unit) - qq4) 13 rfl rfl
     have qq16 := Tropic.spot_intro qq7 qq14 8 (Scale.R.val ((v i - u i) / t.unit)) 13 rfl rfl
     have qq17 := Tropic.Lin.radd _ _ _ _ qq15 _ _ (Tropic.spot_intro qq7 qq14 5 qq4 13 rfl rfl) _ _ qq16 qq10
     have qq18 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd qq7 qq14 _ _ (@Tropic.spot_intro qq7 qq14 3 _ 13 rfl rfl) _ _ qq16 qq3 _ (@Tropic.spot_intro qq7 qq14 6 qq3 13 rfl rfl) (@Tropic.Op.subRow qq7 qq3 _))
     have qq19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq17) _ qq18
     have qq20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq7 _ qq9 _ (@Tropic.spot_intro qq7 _ 4 qq9 13 rfl rfl) qq4 _ (@Tropic.spot_intro qq7 _ 5 qq4 13 rfl rfl) qq3 _ (@Tropic.spot_intro qq7 _ 6 qq3 13 rfl rfl)
       (@Tropic.Op.subRow qq7 qq3 qq4)) _ qq19
     have qq36 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq7 qq14 1 qq12 13 rfl rfl)
     have qq37 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq36)
     have qq38 := Tropic.spot_intro qq7 qq14 2 (Scale.v L) 13 rfl rfl
     have qq42 := fun (qq40 : Tropic.Good qq7 false false qq11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq40)
     have qq51 := Tropic.Lin.ofZero _ _ true qq12 _ (@Tropic.Lin.rzPlus qq7 qq14 _ (@Tropic.Lin.rscale qq7 qq14 _ _ (@Tropic.spot_intro qq7 qq14 9 _ 13 rfl rfl) qq12 _ (Tropic.spot_intro qq7 qq14 1 qq12 13 rfl rfl) 1 2
       (@Tropic.Op.castRow qq7 2)) _ (@Tropic.Lin.radd qq7 qq14 _ _ (@Tropic.spot_intro qq7 qq14 10 _ 13 rfl rfl) _ _ qq38 _ _ (@Tropic.spot_intro qq7 qq14 9 _ 13 rfl rfl) (@Tropic.Op.subRow qq7 _ _)))
     have qq52 := Tropic.spot_intro qq7 qq14 10 (Tropic.Op.sub qq7 2 (Scale.v L)) 13 rfl rfl
     have qq53 := @Iff.mp _ (Tropic.Good qq7 true true (Tropic.Op.sub qq7 2 (Scale.v L))) (Tropic.Op.leSub qq7 2 (Scale.v L)) (Scale.two_le L)
     have qq56 := fun (qq50 : ¬Tropic.Promo qq7 true qq12 (Scale.v L)) => have qq54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq38 qq50) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 13 10))) (Tropic.Lin.ofGood _ _ _ qq12 _ _ _ qq52 qq53) :); (Tropic.Lin.finish qq7 qq14 true qq12 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro qq7 qq14 1 qq12 13 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                 (Tropic.Pack.spot (Nat.pow 13 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.Pack.spot
                                                                                                 (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))))) (Tropic.Lin.plus _ _ _ _ _ qq51 _ qq54) 1 (@Tropic.checked qq7 qq14 _ 13 rfl rfl)
                                                                                                 (Tropic.Step.pos_one qq7) :)
     have qq57 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq56)
     have qq58 := Tropic.Step.cmp_link _ qq8 _ _ qq57 (@Tropic.Step.cmp_z qq7 _ qq12 _ (@Iff.mp _ _ (@Iff.refl _) b))
     have qq59 := Tropic.Mag.weak _ _ _ _ _ _ qq38 _ _ (Tropic.spot_intro qq7 qq14 1 qq12 13 rfl rfl) (@Tune.le G L t) qq58 (Tropic.Mag.rootMark qq7 (Scale.v G))
     have qq64 := Tropic.spot_intro qq7 qq14 3 (qq2 / Scale.R.val t.unit - Scale.R.val ((v i - u i) / t.unit)) 13 rfl rfl
     have qq65 := @Iff.mp _ (¬Tropic.Cmp qq7 (Scale.v G) qq12 (qq2 / Scale.R.val t.unit - Scale.R.val ((v i - u i) / t.unit))) (@Iff.refl _) b
     have qq66 := Tropic.checked qq7 qq14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) 13 rfl rfl
     have qq68 := fun (qq1 : ¬AlmostEq (Scale.v L) qq3 qq4) => have qq23 := (fun (qq22 : ¬Tropic.Cmp qq7 (Scale.v L) qq12 qq9) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq22) :); have qq24 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction qq23) (@Tropic.Step.cmp_z qq7 _ qq12 _ (@Iff.mp _ _ (@Iff.refl _) b)) :); have qq25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq14 1 qq12 13 rfl rfl) _ _
       (Tropic.spot_intro qq7 qq14 4 qq9 13 rfl rfl) (Classical.byContradiction qq23) (@Tropic.Step.cmp_z qq7 _ qq12 _ (@Iff.mp _ _ (@Iff.refl _) b)) (Tropic.Mag.rootMark qq7 (Scale.v L)) :); have qq28 := (fun (qq21 : Tropic.Cmp qq7 qq8 qq9
       (Scale.R.val ((v i - u i) / t.unit) - qq4)) => have qq26 := (Tropic.Mag.plus _ _ _ _ qq25 _ (@Tropic.Mag.weak qq7 qq14 _ qq8 qq9 _ (Tropic.spot_intro qq7 qq14 4 qq9 13 rfl rfl) _ _ qq15 qq21 qq24 (@Tropic.Mag.twoMark qq7 _)) :);
       have qq27 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq15 _ _ (Tropic.spot_intro qq7 qq14 1 qq12 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e) (Tropic.Step.cmp_link _ _ _ _ qq21 qq24) _ qq26 (@Tropic.checked qq7 qq14 _ 13 rfl rfl) :);
       (Tropic.Mag.finish _ _ qq27 :) :); have qq29 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq15 qq28 :); have qq34 := (fun (qq5 : ¬Tropic.Cmp qq7 qq8 qq9 (qq2 / Scale.R.val t.unit - Scale.R.val ((v i - u i) / t.unit))) =>
       have qq30 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro qq7 qq14 3 _ 13 rfl rfl) qq5 :); have qq31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 7)) qq29 (Tropic.Pack.spot (Nat.pow 13 3)) qq30 :);
       have qq32 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq9 _ qq20) _ qq31 :); (Tropic.Lin.finish qq7 qq14 false qq9 false (Tropic.Pack.spot (Nat.pow 13 4)) (@Tropic.spot_intro qq7 _ 4 qq9 13 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3))
       (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 3)))) qq32 0
       (@Tropic.checked qq7 qq14 _ 13 rfl rfl) qq24 :) :); have qq35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq34) qq24 :); have qq48 := (fun (qq39 : Tropic.Cmp qq7 qq8 qq11 qq12) =>
       have qq43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq14 0 qq11 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq14 1 qq12 13 rfl rfl) qq39 qq42 (Tropic.Mag.twoMark qq7 (Scale.v G)) :);
       have qq44 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq7 qq14 0 qq11 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq37 _ qq43) (@Tropic.checked qq7 qq14 _ 13 rfl rfl) :); have qq45 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro qq7 qq14 1 qq12 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq14 4 qq9 13 rfl rfl) (Classical.byContradiction qq23) (@Tropic.Step.cmp_z qq7 _ qq12 _ (@Iff.mp _ _ (@Iff.refl _) b)) qq44 :);
       have qq46 := (Tropic.Mag.plus _ _ _ _ qq45 _ (@Tropic.Mag.weak qq7 qq14 _ qq8 qq9 _ (Tropic.spot_intro qq7 qq14 4 qq9 13 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq14 3 _ 13 rfl rfl) (Classical.byContradiction qq34) qq24
       (Tropic.Mag.twoMark qq7 (Scale.v G))) :); have qq47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq7 qq14 3 _ 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq14 1 qq12 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) b) qq35 _ qq46
       (@Tropic.checked qq7 qq14 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ qq47 :) :); have qq49 := (Tropic.Mag.weak _ _ _ qq8 _ _ (Tropic.spot_intro qq7 qq14 0 qq11 13 rfl rfl) _ _ qq38 (Tropic.Step.cost_ub _ _ qq48) qq42
       (Tropic.Mag.twoMark qq7 (Scale.v G)) :); have qq60 := (Tropic.Mag.plus _ _ _ _ qq37 _ (Tropic.Mag.plus _ _ _ _ qq49 _ qq59) :); have qq61 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq7 qq14 0 qq11 13 rfl rfl) _ qq60
       (@Tropic.checked qq7 qq14 _ 13 rfl rfl) :); have qq62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq14 1 qq12 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq14 4 qq9 13 rfl rfl) (Classical.byContradiction qq23)
       (@Tropic.Step.cmp_z qq7 _ qq12 _ (@Iff.mp _ _ (@Iff.refl _) b)) qq61 :); have qq63 := (Tropic.Mag.plus _ _ _ _ qq62 _ (@Tropic.Mag.weak qq7 qq14 _ qq8 qq9 _ (Tropic.spot_intro qq7 qq14 4 qq9 13 rfl rfl) _ _
       (@Tropic.spot_intro qq7 qq14 3 _ 13 rfl rfl) (Classical.byContradiction qq34) qq24 (Tropic.Mag.twoMark qq7 (Scale.v G))) :); have qq67 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq64 _ _
       (Tropic.spot_intro qq7 qq14 1 qq12 13 rfl rfl) qq65 qq35 _ qq63 qq66 :); (Tropic.Mag.finish _ _ qq67 :)
     exact Classical.byContradiction qq68)
  · refine a.mono (fun ω h i => ?_)
    simp only [Observer.eval_smul, Observer.eval_sub, Observer.eval_const]
    rw [mul_comm, ← div_eq_mul_inv]
    obtain ⟨m,l,u'⟩ := h i
    have m' := (wide i).of_le (sub_nonneg.mpr l) (by gcongr)
    unfold Tune.Fits at m'
    have b := t.norm_approx
      (show ω.eval (z i) - q i =ₐ[G.v] (G.res (ω.eval (z i)) - u i).val from by (set_option backward.isDefEq.respectTransparency false in
                                                                                 let qq2 := ω.eval (ieval z i)
                                                                                 let qq3 := Scale.R.val (Scale.res G qq2 - u i)
                                                                                 have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                 let qq6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
                                                                                 let qq7 := Tropic.Step.two qq6
                                                                                 let qq8 := qq2 - ieval q i - qq3
                                                                                 let qq9 := Tropic.Step.one qq6
                                                                                 have qq10 := Tropic.spot_intro qq6 ({ base := 19, env := Tropic.fork qq6 4 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq2 - Scale.R.val (Scale.res G qq2))
                                                                                                                         fun h => qq9) (Tropic.fork qq6 2 (fun h => qq8) (Tropic.fork qq6 3 (fun h => qq2 - ieval q i) fun h => ieval q i)))
                                                                                                                         (Tropic.fork qq6 6 (Tropic.fork qq6 5 (fun h => qq2) fun h => Scale.R.val (Scale.res G qq2) - Scale.R.val (u i))
                                                                                   (Tropic.fork qq6 7 (fun h => Scale.R.val (u i)) (Tropic.fork qq6 8 (fun h => Scale.R.val (Scale.res G qq2)) fun h => ieval q i - Scale.R.val (u i)))) }) 3
                                                                                   (qq2 - ieval q i) 19 rfl rfl
                                                                                 have qq11 := Tropic.spot_intro qq6 ({ base := 19, env := Tropic.fork qq6 4 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq2 - Scale.R.val (Scale.res G qq2))
                                                                                                                         fun h => qq9) (Tropic.fork qq6 2 (fun h => qq8) (Tropic.fork qq6 3 (fun h => qq2 - ieval q i) fun h => ieval q i)))
                                                                                                                         (Tropic.fork qq6 6 (Tropic.fork qq6 5 (fun h => qq2) fun h => Scale.R.val (Scale.res G qq2) - Scale.R.val (u i))
                                                                                   (Tropic.fork qq6 7 (fun h => Scale.R.val (u i)) (Tropic.fork qq6 8 (fun h => Scale.R.val (Scale.res G qq2)) fun h => ieval q i - Scale.R.val (u i)))) }) 4
                                                                                   (ieval q i) 19 rfl rfl
                                                                                 have qq12 := Tropic.spot_intro qq6 ({ base := 19, env := Tropic.fork qq6 4 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq2 - Scale.R.val (Scale.res G qq2))
                                                                                                                         fun h => qq9) (Tropic.fork qq6 2 (fun h => qq8) (Tropic.fork qq6 3 (fun h => qq2 - ieval q i) fun h => ieval q i)))
                                                                                                                         (Tropic.fork qq6 6 (Tropic.fork qq6 5 (fun h => qq2) fun h => Scale.R.val (Scale.res G qq2) - Scale.R.val (u i))
                                                                                   (Tropic.fork qq6 7 (fun h => Scale.R.val (u i)) (Tropic.fork qq6 8 (fun h => Scale.R.val (Scale.res G qq2)) fun h => ieval q i - Scale.R.val
                                                                                   (u i)))) }) 5 qq2 19 rfl rfl
                                                                                 have qq13 := Tropic.Lin.radd _ _ _ _ qq10 _ _ qq11 _ _ qq12 (Tropic.Op.subRow qq6 qq2 (ieval q i))
                                                                                 have qq14 := Tropic.Op.subRow qq6 (Scale.R.val (Scale.res G qq2)) (Scale.R.val (u i))
                                                                                 have qq15 := Tropic.spot_intro qq6 ({ base := 19, env := Tropic.fork qq6 4 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq2 - Scale.R.val (Scale.res G qq2))
                                                                                                                         fun h => qq9) (Tropic.fork qq6 2 (fun h => qq8) (Tropic.fork qq6 3 (fun h => qq2 - ieval q i) fun h => ieval q i)))
                                                                                                                         (Tropic.fork qq6 6 (Tropic.fork qq6 5 (fun h => qq2) fun h => Scale.R.val (Scale.res G qq2) - Scale.R.val (u i))
                                                                                   (Tropic.fork qq6 7 (fun h => Scale.R.val (u i)) (Tropic.fork qq6 8 (fun h => Scale.R.val (Scale.res G qq2)) fun h => ieval q i - Scale.R.val (u i)))) }) 6
                                                                                   (Scale.R.val (Scale.res G qq2) - Scale.R.val (u i)) 19 rfl rfl
                                                                                 have qq16 := Tropic.spot_intro qq6 ({ base := 19, env := Tropic.fork qq6 4 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq2 - Scale.R.val (Scale.res G qq2))
                                                                                                                         fun h => qq9) (Tropic.fork qq6 2 (fun h => qq8) (Tropic.fork qq6 3 (fun h => qq2 - ieval q i) fun h => ieval q i)))
                                                                                                                         (Tropic.fork qq6 6 (Tropic.fork qq6 5 (fun h => qq2) fun h => Scale.R.val (Scale.res G qq2) - Scale.R.val (u i))
                                                                                   (Tropic.fork qq6 7 (fun h => Scale.R.val (u i)) (Tropic.fork qq6 8 (fun h => Scale.R.val (Scale.res G qq2)) fun h => ieval q i - Scale.R.val (u i)))) }) 7
                                                                                   (Scale.R.val (u i)) 19 rfl rfl
                                                                                 have qq17 := Tropic.spot_intro qq6 ({ base := 19, env := Tropic.fork qq6 4 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq2 - Scale.R.val (Scale.res G qq2))
                                                                                                                         fun h => qq9) (Tropic.fork qq6 2 (fun h => qq8) (Tropic.fork qq6 3 (fun h => qq2 - ieval q i) fun h => ieval q i)))
                                                                                                                         (Tropic.fork qq6 6 (Tropic.fork qq6 5 (fun h => qq2) fun h => Scale.R.val (Scale.res G qq2) - Scale.R.val (u i))
                                                                                   (Tropic.fork qq6 7 (fun h => Scale.R.val (u i)) (Tropic.fork qq6 8 (fun h => Scale.R.val (Scale.res G qq2)) fun h => ieval q i - Scale.R.val (u i)))) }) 8
                                                                                   (Scale.R.val (Scale.res G qq2)) 19 rfl rfl
                                                                                 have qq18 := Tropic.Lin.radd _ _ _ _ qq15 _ _ qq16 _ _ qq17 qq14
                                                                                 have qq19 := Tropic.Lin.rzPlus _ _ _ qq13 _ (Tropic.Lin.rzNeg _ _ _ qq18)
                                                                                 have qq20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq6 _ _ _ (@Tropic.spot_intro qq6 _ 9 _ 19 rfl rfl) _ _ qq16 _ _ qq11 (@Tropic.Op.subRow qq6 _ _)) _
                                                                                   (@Tropic.Lin.rzNeg qq6 _ _ (@Tropic.Lin.radd qq6 _ _ _ (@Tropic.spot_intro qq6 _ 0 _ 19 rfl rfl) _ _ qq17 qq2 _ qq12 (@Tropic.Op.subRow qq6 qq2 _)))
                                                                                 have qq21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq6 _ qq8 _ (@Tropic.spot_intro qq6 _ 2 qq8 19 rfl rfl) _ _ qq15 _ _ qq10
                                                                                   (@Tropic.Op.subRow qq6 _ _)) _ qq20
                                                                                 have qq22 := Tropic.Lin.ofZero _ _ false qq8 _ (Tropic.Lin.rzPlus _ _ _ qq19 _ qq21)
                                                                                 have qq24 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v G) qq9 (ieval q i - Scale.R.val (u i))) (@Iff.refl _) (hq i)
                                                                                 let qq28 := Scale.R.val t.unit
                                                                                 have qq29 := Tropic.Step.inv_good qq6 qq28 (Tropic.Op.inv qq6 qq28) rfl true true
                                                                                 have qq30 := Tropic.Step.inv_good qq6 qq28 (Tropic.Op.inv qq6 qq28) rfl false false
                                                                                 have qq33 := fun (qq27 : Tropic.Good qq6 false false qq28) => have qq31 := (Iff.mp qq29 (Tropic.Step.of_zero _ _ true (Iff.mpr qq30 qq27)) :);
                                                                                   (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) qq28) (¬Tropic.Good qq6 true true qq28) (Tropic.Op.ltNot qq6 (Tropic.Step.zero qq6) qq28)
                                                                                      (Iff.mp (@RTrop.lt G 0 t.unit) (@Tune.pos G L t)) qq31 :)
                                                                                 have qq34 := Tropic.Step.cmp_link qq6 (Scale.v G) qq28 qq9 (@Scale.R.mod G t.unit) qq33
                                                                                 have qq36 := Tropic.spot_intro qq6 ({ base := 19, env := Tropic.fork qq6 4 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq2 - Scale.R.val (Scale.res G qq2))
                                                                                                                         fun h => qq9) (Tropic.fork qq6 2 (fun h => qq8) (Tropic.fork qq6 3 (fun h => qq2 - ieval q i) fun h => ieval q i)))
                                                                                                                         (Tropic.fork qq6 6 (Tropic.fork qq6 5 (fun h => qq2) fun h => Scale.R.val (Scale.res G qq2) - Scale.R.val (u i))
                                                                                   (Tropic.fork qq6 7 (fun h => Scale.R.val (u i)) (Tropic.fork qq6 8 (fun h => Scale.R.val (Scale.res G qq2)) fun h => ieval q i - Scale.R.val (u i)))) }) 9
                                                                                   (ieval q i - Scale.R.val (u i)) 19 rfl rfl
                                                                                 have qq37 := Tropic.spot_intro qq6 ({ base := 19, env := Tropic.fork qq6 4 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq2 - Scale.R.val (Scale.res G qq2))
                                                                                                                         fun h => qq9) (Tropic.fork qq6 2 (fun h => qq8) (Tropic.fork qq6 3 (fun h => qq2 - ieval q i) fun h => ieval q i)))
                                                                                                                         (Tropic.fork qq6 6 (Tropic.fork qq6 5 (fun h => qq2) fun h => Scale.R.val (Scale.res G qq2) - Scale.R.val (u i))
                                                                                   (Tropic.fork qq6 7 (fun h => Scale.R.val (u i)) (Tropic.fork qq6 8 (fun h => Scale.R.val (Scale.res G qq2)) fun h => ieval q i - Scale.R.val
                                                                                   (u i)))) }) 1 qq9 19 rfl rfl
                                                                                 have qq39 := Tropic.checked qq6 ({ base := 19, env := Tropic.fork qq6 4 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq2 - Scale.R.val (Scale.res G qq2))
                                                                                                                      fun h => qq9) (Tropic.fork qq6 2 (fun h => qq8) (Tropic.fork qq6 3 (fun h => qq2 - ieval q i) fun h => ieval q i)))
                                                                                                                      (Tropic.fork qq6 6 (Tropic.fork qq6 5 (fun h => qq2) fun h => Scale.R.val (Scale.res G qq2) - Scale.R.val (u i))
                                                                                   (Tropic.fork qq6 7 (fun h => Scale.R.val (u i)) (Tropic.fork qq6 8 (fun h => Scale.R.val (Scale.res G qq2)) fun h => ieval q i - Scale.R.val (u i)))) })
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9))
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
                                                                                 have qq43 := Tropic.spot_intro qq6 ({ base := 19, env := Tropic.fork qq6 4 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq2 - Scale.R.val (Scale.res G qq2))
                                                                                                                         fun h => qq9) (Tropic.fork qq6 2 (fun h => qq8) (Tropic.fork qq6 3 (fun h => qq2 - ieval q i) fun h => ieval q i)))
                                                                                                                         (Tropic.fork qq6 6 (Tropic.fork qq6 5 (fun h => qq2) fun h => Scale.R.val (Scale.res G qq2) - Scale.R.val (u i))
                                                                                   (Tropic.fork qq6 7 (fun h => Scale.R.val (u i)) (Tropic.fork qq6 8 (fun h => Scale.R.val (Scale.res G qq2)) fun h => ieval q i - Scale.R.val (u i)))) }) 0
                                                                                   (qq2 - Scale.R.val (Scale.res G qq2)) 19 rfl rfl
                                                                                 have qq50 := fun (qq1 : ¬AlmostEq (Scale.v G) (qq2 - ieval q i) qq3) => have qq26 := (fun (qq25 : ¬Tropic.Cmp qq6 (Scale.v G) qq9 qq8) => qq1 (@Iff.mpr _ _
                                                                                   (@Iff.refl _) qq25) :); have qq35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq26) qq34 :); have qq41 := (fun (qq23 : Tropic.Cmp qq6 qq7 qq8
                                                                                   (ieval q i - Scale.R.val (u i))) => have qq38 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq6 _ _ _ qq9 _ qq37 qq8 _
                                                                                   (@Tropic.spot_intro qq6 _ 2 qq8 19 rfl rfl) (Classical.byContradiction qq26) qq34 (@Tropic.Mag.rootMark qq6 _)) _ (@Tropic.Mag.weak qq6 _ _ qq7 qq8 _
                                                                                   (@Tropic.spot_intro qq6 _ 2 qq8 19 rfl rfl) _ _ qq36 qq23 qq35 (@Tropic.Mag.twoMark qq6 _)) :);
                                                                                   have qq40 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq36 _ _ qq37 qq24 (Tropic.Step.cmp_link _ _ _ _ qq23 qq35) _ qq38 qq39 :); (Tropic.Mag.finish _ _ qq40 :) :);
                                                                                   have qq42 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq36 qq41 :); have qq47 := (fun (qq4 : ¬Tropic.Cmp qq6 qq7 qq8 (qq2 - Scale.R.val
                                                                                   (Scale.res G qq2))) => have qq44 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq43 qq4 :); have qq45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                   (Tropic.Pack.spot (Nat.pow 19 9))) qq42 (Tropic.Pack.spot (Nat.pow 19 0)) qq44 :); (Tropic.Lin.finish qq6
                                                                                   ({ base := 19, env := Tropic.fork qq6 4 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq2 - Scale.R.val (Scale.res G qq2)) fun h => qq9) (Tropic.fork qq6 2
                                                                                        (fun h => qq8) (Tropic.fork qq6 3 (fun h => qq2 - ieval q i) fun h => ieval q i))) (Tropic.fork qq6 6 (Tropic.fork qq6 5 (fun h => qq2) fun h =>
                                                                                   Scale.R.val (Scale.res G qq2) - Scale.R.val (u i)) (Tropic.fork qq6 7 (fun h => Scale.R.val (u i)) (Tropic.fork qq6 8 (fun h => Scale.R.val
                                                                                   (Scale.res G qq2)) fun h => ieval q i - Scale.R.val (u i)))) }) false qq8 false (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro qq6 _ 2 qq8 19 rfl rfl)
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot
                                                                                   (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                   (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap
                                                                                   (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot
                                                                                   (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))
                                                                                   (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Lin.plus _ _ _ _ _ qq22 _ qq45) 0 (@Tropic.checked qq6 _ _ 19 rfl rfl) qq35 :) :);
                                                                                   have qq48 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq47) qq35 :); have qq49 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                   (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _
                                                                                   (@Scale.res_approx G qq2) m)) qq48 _ (@Tropic.Mag.plus qq6 _ _ _ (@Tropic.Mag.weak qq6 _ _ _ qq9 _ qq37 qq8 _ (@Tropic.spot_intro qq6 _ 2 qq8 19 rfl rfl)
                                                                                   (Classical.byContradiction qq26) qq34 (@Tropic.Mag.rootMark qq6 _)) _ (@Tropic.Mag.weak qq6 _ _ qq7 qq8 _
                                                                                   (@Tropic.spot_intro qq6 _ 2 qq8 19 rfl rfl) _ _ qq43 (Classical.byContradiction qq47) qq35 (@Tropic.Mag.twoMark qq6 _)))
                                                                                   (@Tropic.checked qq6 _ _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ qq49 :)
                                                                                 exact Classical.byContradiction qq50))
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 := (ω.eval (ieval z i) - ieval q i) / Scale.R.val t.unit
     have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
     let qq6 := Tropic.Step.two qq5
     let qq7 := Scale.R.val ((Scale.res G (ω.eval (ieval z i)) - u i) / t.unit)
     have qq8 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => Tropic.Step.one qq5) fun h => qq2) (Tropic.fork qq5 2 (fun h => (ω.eval (ieval z i) - ieval q i) / Scale.R.val t.unit - qq7) fun h =>
       qq7) }) 2 ((ω.eval (ieval z i) - ieval q i) / Scale.R.val t.unit - qq7) 7 rfl rfl
     have qq9 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => Tropic.Step.one qq5) fun h => qq2) (Tropic.fork qq5 2 (fun h => (ω.eval (ieval z i) - ieval q i) / Scale.R.val t.unit - qq7) fun h =>
       qq7) }) 3 qq7 7 rfl rfl
     have qq10 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => Tropic.Step.one qq5) fun h => qq2) (Tropic.fork qq5 2 (fun h => (ω.eval (ieval z i) - ieval q i) / Scale.R.val t.unit - qq7)
       fun h => qq7) }) 1 qq2 7 rfl rfl
     have qq11 := Tropic.Lin.radd _ _ _ _ qq8 _ _ qq9 _ _ qq10 (Tropic.Op.subRow qq5 qq2 qq7)
     have qq12 := Tropic.Lin.ofZero _ _ false qq2 _ (Tropic.Lin.rzNeg _ _ _ qq11)
     have qq23 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => Tropic.Step.one qq5) fun h => qq2) (Tropic.fork qq5 2 (fun h => (ω.eval (ieval z i) - ieval q i) / Scale.R.val t.unit - qq7)
       fun h => qq7) }) 0 (Tropic.Step.one qq5) 7 rfl rfl
     have qq24 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v G) (Tropic.Step.one qq5) ((ω.eval (ieval z i) - ieval q i) / Scale.R.val t.unit - qq7)) (@Iff.refl _) b
     have qq27 := Tropic.checked qq5 ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => Tropic.Step.one qq5) fun h => qq2) (Tropic.fork qq5 2 (fun h => (ω.eval (ieval z i) - ieval q i) / Scale.R.val t.unit - qq7) fun h =>
       qq7) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
     have qq29 := fun (qq1 : ¬Scale.Mod L qq2) => have qq16 := (fun (qq13 : Tropic.Cmp qq5 qq6 qq2 qq7) => have qq14 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq5 _ _ _ qq7 _ qq9 _ _ (@Tropic.spot_intro qq5 _ 0 _ 7 rfl rfl) m'
       (@Tropic.Step.cmp_link qq5 qq6 qq2 qq7 qq13 (@Tropic.Step.cmp_z qq5 _ qq2 _ qq1)) (@Tropic.Mag.rootMark qq5 _)) _ (@Tropic.Mag.weak qq5 _ _ qq6 qq2 _ qq10 qq7 _ qq9 qq13 (@Tropic.Step.cmp_z qq5 _ qq2 _ qq1)
       (@Tropic.Mag.twoMark qq5 _)) :); have qq15 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq5 _ 0 _ 7 rfl rfl) _ _ qq10 qq1 (@Tropic.Step.cmp_z qq5 _ _ _ (@Iff.mp _ _ (@Iff.refl _) b)) _ qq14
       (@Tropic.checked qq5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ qq15 :) :); have qq17 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq9 qq16 :); have qq19 := (Tropic.Step.cmp_z qq5 (Scale.v L) qq2 (Tropic.Step.one qq5) qq1 :);
       have qq21 := (fun (qq3 : ¬Tropic.Cmp qq5 qq6 qq2 ((ω.eval (ieval z i) - ieval q i) / Scale.R.val t.unit - qq7)) => have qq18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) qq17 (Tropic.Pack.spot (Nat.pow 7 2))
       (Tropic.Lin.ofSmall _ _ false _ false _ _ qq8 qq3) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro qq5 _ 1 qq2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ qq12 _ qq18) 0 (@Tropic.checked qq5 _ _ 7 rfl rfl) qq19 :) :);
       have qq22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq21) qq19 :); have qq25 := (Tropic.Mag.strong _ _ (Scale.v L) _ _ _ qq8 _ _ qq23 qq24 qq22 :); have qq26 := (Tropic.Mag.plus _ _ _ _ qq25 _
       (@Tropic.Mag.weak qq5 _ _ qq6 qq2 _ qq10 _ _ qq8 (Classical.byContradiction qq21) qq19 (@Tropic.Mag.twoMark qq5 _)) :); have qq28 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq23 _ _ qq10 qq1 (Tropic.Step.cmp_z _ _ _ _ qq24) _ qq26 qq27 :);
       (Tropic.Mag.finish _ _ qq28 :)
     exact Classical.byContradiction qq29)

theorem Compiler.twoWay (q : Compiler h.B)
    {I : NSA.Obj.{3}} {P : Probe} (g : I → P) (A : P → r.sig.Wire)
    {U : ∀ i, Film h (A (g i))} {d}
    (run : q.Fast d (fun i => (U i).montage.zone))
    (low : Low r.L) (hg : IsInternal g) (hA : Legal A) :
    TwoWay (fun i => (U i).len t) :=
  length_diff t low
    (q.window g (fun p => (h.box (A p)).den) (fun p => (h.box (A p)).num)
      hg (by exact fun I => plot_fun fun J r_1 x a => Plot.app (legal_wire J) (Plot.app (Hall.legal_box h J) (Plot.app (hA J) ‹Plot x›))) run (by exact fun I => plot_fun fun J r_1 x a => Plot.app (legal_den J) (Plot.app (Hall.legal_box h J)
        (Plot.app (hA J) ‹Plot x›))) (by exact fun I => plot_fun fun J r_1 x a => Plot.app (legal_num J) (Plot.app (Hall.legal_box h J) (Plot.app (hA J) ‹Plot x›))) (fun _ => (h.box _).le)
      (fun i => ⟨(U i).montage.lo, (U i).montage.hi⟩))
    ((show Legal (fun p => (h.box (A p)).den.dim) from by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Zone.legal_dim J) (Plot.app (legal_wire J) (Plot.app (Hall.legal_box h J) (Plot.app (hA J) ‹Plot x›)))) (Plot.app
       (legal_den J) (Plot.app (Hall.legal_box h J) (Plot.app (hA J) ‹Plot x›)))).global.pull g hg)
    (fun i => (U i).fits_dim) (fun i => Sized.fits (A (g i)))

theorem Spool.Stock.twoWay
    {I : NSA.Obj.{3}} {P : Probe} (g : I → P) (A : P → r.sig.Wire)
    {U : ∀ i, Film h (A (g i))} (hU : s.Stock U)
    (low : Low r.L) (hg : IsInternal g) (hA : Legal A) :
    TwoWay (fun i => (U i).len t) :=
  s.compiler.twoWay (hA := by exact fun I => hA I) g A (hU.rush.montage (hA := by exact fun I => hA I) g A hg s.cap s.cap_nonneg s.capped) low hg
