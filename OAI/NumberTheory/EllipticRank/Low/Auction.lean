-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Offer
public import OAI.NumberTheory.EllipticRank.Low.Clip
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Arithmetic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Booth

variable (b : Booth) {a c : b.W}

def τ := factor b.bar * b.L.res b.L.v

theorem v_pos : 0 < b.L.res b.L.v := by (set_option backward.isDefEq.respectTransparency false in
                                         let q2 := Scale.v b.L
                                         let q3 := Scale.res b.L q2
                                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                         let q7 := Tropic.Step.one q6
                                         have q10 := fun (q8 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                                         let q12 := Scale.R.val q3
                                         let q13 := q2 - q12
                                         have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         let q15 := Tropic.Op.sub q6 2 q2
                                         let q16 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q13) (Tropic.fork q6 1 (fun h => q7) fun h => q2)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                           Tropic.Step.cost q6 q2) fun h => 2) (Tropic.fork q6 5 (fun h => q15) fun h => q12)) }
                                         have q17 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q16 4 2 15 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q7 15 rfl rfl) _ _ (Tropic.Op.castRow q6 2)
                                         have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q16 5 q15 15 rfl rfl) _ _ (Tropic.spot_intro q6 q16 2 q2 15 rfl rfl) _ _ (Tropic.spot_intro q6 q16 4 2 15 rfl rfl) (Tropic.Op.subRow q6 2 q2)
                                         have q19 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18)
                                         have q21 := @Iff.mp _ (Tropic.Good q6 true true q15) (Tropic.Op.leSub q6 2 q2) (Scale.two_le b.L)
                                         have q22 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q16 5 q15 15 rfl rfl) q21
                                         have q25 := fun (q11 : ¬Tropic.Promo q6 true q7 q2) => have q20 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q16 2 q2 15 rfl rfl) q11 :); have q23 := (Tropic.Lin.plus _ _ _ _
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q22 :);
                                           (Tropic.Lin.finish q6 q16 true q7 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q6 _ 1 q7 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                              (Tropic.Pack.spot (Nat.pow 15 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5))
                                              (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q23) 1 (@Tropic.checked q6 q16 _ 15 rfl rfl) (Tropic.Step.pos_one q6) :)
                                         have q26 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q25)
                                         let q27 := Tropic.Step.two q6
                                         have q28 := Tropic.spot_intro q6 q16 3 (Tropic.Step.cost q6 q2) 15 rfl rfl
                                         have q29 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q6 q16 2 q2 15 rfl rfl) _ _ q28 (Tropic.Step.cost_lb q6 q2) (Tropic.Step.cmp_link _ q27 _ _ q26 q10) (Tropic.Mag.twoMark q6 q2)
                                         have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q2 q2 _ (@Tropic.spot_intro q6 _ 3 _ 15 rfl rfl) (@Tropic.Mag.rootMark q6 q2)) _ q29
                                         have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q2 _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q7 15 rfl rfl))) _ q30
                                         have q33 := fun (q4 : ¬Tropic.Cmp q6 q2 q2 q7) => have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q7 15 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 2 q2 15 rfl rfl) q4 q10 _ q31
                                           (@Tropic.checked q6 q16 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q32 :)
                                         have q34 := Tropic.Op.impApp _ _ (@Scale.res_approx b.L q2) (Classical.byContradiction q33)
                                         have q35 := @Iff.mp _ (¬Tropic.Cmp q6 q2 q7 q13) (@Iff.refl _) q34
                                         have q37 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q16 _ (@Tropic.Lin.radd q6 q16 q13 _ (@Tropic.spot_intro q6 q16 0 q13 15 rfl rfl) q12 _
                                           (@Tropic.spot_intro q6 q16 6 q12 15 rfl rfl) q2 _ (Tropic.spot_intro q6 q16 2 q2 15 rfl rfl) (@Tropic.Op.subRow q6 q2 q12)) _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18))
                                         have q49 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
                                         have q51 := fun (q1 : ¬0 < q3) => have q40 := (fun (q38 : ¬Tropic.Good q6 true true q12) => q1 (@Iff.mpr _ _ (@RTrop.lt _ _ q3) (@Iff.mpr _ _ (@Tropic.Op.ltNot q6 _ q12) q38)) :);
                                           have q41 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q16 6 q12 15 rfl rfl) (Classical.byContradiction q40) :); have q42 := (Tropic.Lin.plus _ _ _ _ _ q37 (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 15 6))) q41 :); have q46 := (fun (q36 : ¬Tropic.Promo q6 true q7 q13) => have q43 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                           (Tropic.spot_intro q6 q16 0 q13 15 rfl rfl) q36 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q43 (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 15 5))) q22 :); (Tropic.Lin.finish q6 q16 true q7 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q6 q16 1 q7 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q44) 1 (@Tropic.checked q6 q16 _ 15 rfl rfl)
                                           (Tropic.Step.pos_one q6) :) :); have q47 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q46) :); have q48 := (Tropic.Mag.weak _ _ _ q27 _ _
                                           (Tropic.spot_intro q6 q16 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q16 0 q13 15 rfl rfl) q47 q10 (Tropic.Mag.twoMark q6 q2) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                           (Tropic.spot_intro q6 q16 0 q13 15 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q7 15 rfl rfl) q35 (Tropic.Step.cmp_link _ q27 _ _ q47 q10) _ q48 q49 :); (Tropic.Mag.finish _ _ q50 :)
                                         exact Classical.byContradiction q51)
theorem τ_nonneg : 0 ≤ b.τ := mul_nonneg (factor_nonneg _) b.v_pos.le

def limit (a : b.W) := b.τ * (b.s.spool.roof b.t a).dim + 1
theorem legal_limit : Legal b.limit := by unfold limit; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_add J) (Plot.app (Plot.app (Scale.legal_mul J) (legal_auto (τ b) J)) (Plot.app (Plot.app
                                            (Zone.legal_dim J) ‹Plot x›) (Plot.app (Spool.legal_roof J) ‹Plot x›)))) (legal_auto 1 J)

def cost (V : Film b.cold a) := b.t.clip (b.limit a) (b.total V)

def ask (u : b.C.Zone a) (V : Film b.cold a) (v : b.C.Zone a) :=
  b.cost V + b.τ * rink u v

def token {P : Probe} {A : P → b.W} (m : b.s.spool.Shelf A) (p)
    (u : b.C.Zone (A p)) (k : m.T) :=
  b.ask u (m.give p k) (b.s.spool.project b.t _ (m.cheap p k).dubs)

theorem token_beats {P : Probe} {A : P → b.W} (m : b.s.spool.Shelf A) (p)
    (u : b.C.Zone (A p)) {V : Film b.cold (A p)} {v} (hV : b.s.spool.Cheap V)
    (e : Screens V (s := b.s.spool) (t := b.t) v) :
    ∃ k, b.token m p u k ≤ b.ask u V v := by
  obtain ⟨k,w⟩ := m.get_lag p hV
  have s := b.s.spool.screens b.t _ (m.cheap p k).dubs
  refine ⟨k,?_⟩
  rw [token,s.unique (w.symm ▸ e.lag hV.script),w]
  exact add_le_add (Tune.clip_mono (b.total_nonneg _) (b.total_lag V)) le_rfl

theorem penalty_ask {I : NSA.Obj.{3}} {P : Probe} (g : I → P) (A : P → b.W)
    {u v : ∀ i, b.C.Zone (A (g i))} {V : ∀ i, Film b.cold (A (g i))}
    (hu : b.C.rplot u) (hV : b.s.spool.Stock V) (e : ∀ i, Screens (V i) (v i))
    (hg : IsInternal g) (hA : Legal A) :
    Penalty (fun i => b.ask (u i) (V i) (v i)) := by
  have f := hV.fed g A hg hA
  refine Penalty.add ?_ (Penalty.mul_left ?_ (.const b.τ) (fun _ => b.τ_nonneg))
  · obtain ⟨_,fast⟩ := f
    exact Tune.penalty_clip b.s.low b.s.thin
      (b.pair.price (a := fun p => (b.cold.box (A p)).wire) g hg (by exact fun I => plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (Hall.legal_box (cold b) J) (Plot.app (hA J) ‹Plot x›))) fast)
      (fun _ => b.total_nonneg _)
      ((show Legal (fun p => b.limit (A p)) from by exact fun I => plot_fun fun J r x a => Plot.app (legal_limit b J) (Plot.app (hA J) ‹Plot x›)).global.pull g hg)
  obtain ⟨U,hU,w⟩ := Screens.rplot.mp hu
  refine (Fed.penalty (t := b.t) g A (hU.fed g A hg hA) f b.s.low hg hA).congr fun i => ?_
  rw [rink,Zone.leak,Zone.leak,(w i).size,(e i).size,((w i).inf (e i)).size,((e i).inf (w i)).size]
  rfl

theorem penalty_token {I : NSA.Obj.{3}} {P : Probe} (g : I → P) {A : P → b.W}
    (m : b.s.spool.Shelf A) {u : ∀ i, b.C.Zone (A (g i))} (k : I → m.T)
    (hu : b.C.rplot u) (hg : IsInternal g) (hA : Legal A) (hk : IsInternal k) :
    Penalty (fun i => b.token m (g i) (u i) (k i)) :=
  b.penalty_ask g A hu (m.stock g k hg hk) (fun _ => b.s.spool.screens ..) hg hA

theorem auction (u : b.C.Zone a) :
    ∃ x, (∀ {V v}, b.s.spool.Cheap V → Screens V v → x ≤ b.ask u V v) ∧
         (∃ V v, b.s.spool.Cheap V ∧ Screens V v ∧ x = b.ask u V v) := by
  obtain ⟨m⟩ := b.s.shelf (A := fun _ : Probe.solo => a) (by exact fun I => plot_fun fun J r x a_1 => legal_auto a J)
  let p : Probe.solo := std PUnit.unit
  have := m.ne
  obtain ⟨_,cheap,w⟩ := Screens.cheap u
  obtain ⟨k,hk⟩ := Reward.exists_max (b.penalty_token (fun _ => p) m (fun k => k)
    (Screens.rplot.mpr ⟨_,cheap.stock,fun _ => w⟩) (by (set_option backward.isDefEq.respectTransparency false in
                                                        have q4 := high b
                                                        let q9 := Arr m.T Probe.solo.obj
                                                        have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 m.T q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                          (GermKit.U.standard (Type 3)) _ m.T _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                          (Type 3)) _ Probe.solo.obj _ (fun i => PUnit.{4}) q5 (@Transfer.tr_std q1 (Type 3) (PUnit.{4})) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :);
                                                          have q25 := (fun (q8 : NSA.Obj.El q9) (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q2 (q10.run i) → PUnit.{4}) (q12 : Rep q10.stage q8 q11) => have q23 := (fun
                                                          (q13 : NSA.Obj.El m.T) (q14 : Reidx q10.stage) (q15 : (i : ShelfModel.Sample) → q2 (q10.run (q14.run i))) (q16 : Rep q14.stage q13 q15) => have q17 := (@Transfer.tr_std q14.stage
                                                          (PUnit.{4}) PUnit.unit :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ m.T _ (fun i => q2 (q10.run (q14.run i)))
                                                          (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q10) q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                          (Type 3)) _ Probe.solo.obj _ (fun i => PUnit.{4}) q18 (@Transfer.tr_std q14.stage (Type 3) (PUnit.{4})) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q9 _ q8 _
                                                          (fun i => q11 (q14.run i)) q19 (Rep.reidx q12 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) m.T _ q13 _ q15 q20 q16 :);
                                                          have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 m.T Probe.solo.obj q8 q13) _ q21 :); (Transfer.tr_eq _ _ _ (ieval q8 q13) _ _ q17 q22 :) :); (Transfer.tr_all _ _
                                                          (fun i => p = ieval q8 i) (fun i i_1 => PUnit.unit = q11 i i_1) (Rep.reidx q3 q10) q23 :) :); have q26 := (@Transfer.tr_ex q1 q9 (fun i => q2 i → PUnit.{4}) (fun g =>
                                                          ∀ (i : NSA.Obj.El m.T), p = ieval g i) (fun i g => ∀ (i : q2 i), PUnit.unit = g i) q7 q25 :); have q29 := (fun (q27 : ShelfModel.Sample) => @AutoInt.solve (q2 q27) (PUnit.{4})
                                                          (fun i => PUnit.unit) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q26 q29) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q31 :)
                                                        exact AutoInt.of_spec (Transfer.doneClose _ _ q33))) (by exact fun I => plot_fun fun J r x a_1 => legal_auto a J) (by 
                                                                                   (set_option backward.isDefEq.respectTransparency false in
                                                                                    have q4 := high b
                                                                                    have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 m.T q2) =>
                                                                                      have q5 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ m.T _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                      have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ m.T _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _
                                                                                      (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q23 := (fun (q8 : NSA.Obj.El (Arr m.T m.T)) (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q2
                                                                                      (q9.run i)) (q11 : Rep q9.stage q8 q10) => have q21 := (fun (q12 : NSA.Obj.El m.T) (q13 : Reidx q9.stage) (q14 : (i : ShelfModel.Sample) → q2 (q9.run
                                                                                      (q13.run i))) (q15 : Rep q13.stage q12 q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ m.T _ (fun i =>
                                                                                      q2 (q9.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q9) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                      Type 3) (GermKit.U.standard (Type 3)) _ m.T _ (fun i => q2 (q9.run (q13.run i))) q16 (Rep.reidx (Rep.reidx q3 q9) q13) :);
                                                                                      have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr m.T m.T) _ q8 _ (fun i => q10 (q13.run i)) q17 (Rep.reidx q11 q13) :);
                                                                                      have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) m.T _ q12 _ q14 q18 q15 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                      (@ieval._proof_1 m.T m.T q8 q12) _ q19 :); (Transfer.tr_eq _ _ _ (ieval q8 q12) _ _ q15 q20 :) :); (Transfer.tr_all _ _ (fun i => i = ieval q8 i)
                                                                                      (fun i i_1 => i_1 = q10 i i_1) (Rep.reidx q3 q9) q21 :) :); have q24 := (@Transfer.tr_ex q1 (Arr m.T m.T) (fun i => q2 i → q2 i) (fun g =>
                                                                                      ∀ (i : NSA.Obj.El m.T), i = ieval g i) (fun i g => ∀ (i_1 : q2 i), i_1 = g i_1) q7 q23 :); have q26 := (fun (q25 : ShelfModel.Sample) => @AutoInt.solve
                                                                                      (q2 q25) (q2 q25) (fun i => i) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q24 q26) :) :);
                                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q28 :)
                                                                                    exact AutoInt.of_spec (Transfer.doneClose _ _ q30))))
  refine ⟨b.token m p u k, fun {_ _} h e => ?_,_,_,m.cheap p k,b.s.spool.screens ..,rfl⟩
  obtain ⟨_,w⟩ := b.token_beats m p u h e
  exact (neg_le_neg_iff.mp (hk _)).trans w

def ht (u : b.C.Zone a) := (b.auction u).choose

theorem ht_le (u : b.C.Zone a) {V v} (hV : b.s.spool.Cheap V) (e : Screens V v) :
    b.ht u ≤ b.ask u V v := (b.auction u).choose_spec.1 hV e

theorem sold (u : b.C.Zone a) :
    ∃ V v, b.s.spool.Cheap V ∧ Screens V v ∧ b.ht u = b.ask u V v :=
  (b.auction u).choose_spec.2

theorem penalty_ht {I : NSA.Obj.{3}} {P : Probe} (g : I → P) (A : P → b.W)
    {u : ∀ i, b.C.Zone (A (g i))}
    (hu : b.C.rplot u) (hg : IsInternal g) (hA : Legal A) :
    Penalty (fun i => b.ht (u i)) := by
  obtain ⟨m⟩ := b.s.shelf hA
  have le (i k) : b.ht (u i) ≤ b.token m (g i) (u i) k :=
    b.ht_le _ (m.cheap ..) (b.s.spool.screens ..)
  obtain ⟨g,rfl⟩ := hg
  refine Reward.is_max (fun i k => neg_le_neg (le i k)) (fun i => ?_)
    (b.penalty_token (fun z => g (ifst z)) m isnd
      (Wealth.pull ifst (hA.petit.pull g (by (set_option backward.isDefEq.respectTransparency false in
                                              have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                (Type 3)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q41 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 P.obj q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ =>
                                                Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q40 := (fun (q9 : Reidx q1)
                                                (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i)) (q11 : Rep q9.stage g q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _
                                                (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _
                                                (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q34 := (fun (q15 : NSA.Obj.El (Arr I P.obj))
                                                (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run i)) → q4 (q9.run (q16.run i))) (q18 : Rep q16.stage q15 q17) => have q32 := (fun (q19 : NSA.Obj.El I)
                                                (q20 : Reidx q16.stage) (q21 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run (q20.run i)))) (q22 : Rep q20.stage q19 q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                (GermKit.U.standard (Type 3)) _ I _ (fun i => q2 (q9.run (q16.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q20) :);
                                                have q24 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q4 (q9.run (q16.run (q20.run i)))) q23 (Rep.reidx (Rep.reidx
                                                (Rep.reidx q5 q9) q16) q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I P.obj) _ g _ (fun i => q10 (q16.run (q20.run i))) q24 (Rep.reidx
                                                (Rep.reidx q11 q16) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q19 _ q21 q25 q22 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
                                                (@ieval._proof_1 I P.obj g q19) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I P.obj) _ q15 _ (fun i => q17 (q20.run i)) q24
                                                (@Rep.reidx _ _ _ q15 q17 q18 q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q19 _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
                                                (@ieval._proof_1 I P.obj q15 q19) _ q29 :); (Transfer.tr_eq _ _ (ieval g q19) (ieval q15 q19) _ _ q27 q30 :) :); (Transfer.tr_all _ _ (fun i => ieval g i = ieval q15 i) (fun i i_1 => q10
                                                (q16.run i) i_1 = q17 i i_1) (Rep.reidx (Rep.reidx q3 q9) q16) q32 :) :); have q35 := (@Transfer.tr_ex q9.stage (Arr I P.obj) (fun i => q2 (q9.run i) → q4 (q9.run i)) (fun g_1 =>
                                                ∀ (i : NSA.Obj.El I), ieval g i = ieval g_1 i) (fun i g => ∀ (i_1 : q2 (q9.run i)), q10 i i_1 = g i_1) q14 q34 :); have q38 := (fun (q36 : ShelfModel.Sample) => @AutoInt.solve (q2
                                                (q9.run q36)) (q4 (q9.run q36)) (q10 q36) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q35 q38) :) :); (Transfer.discharge _ _ (Arr I P.obj) _ _ q8 q40 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q43 :)
                                              exact AutoInt.of_spec (Transfer.doneClose _ _ q45)))) hu (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                            have q6 := high b
                                                                                                            let q7 := ProdObj I m.T
                                                                                                            let q15 := Arr q7 I
                                                                                                            have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I q2) =>
                                                                                                              have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ q2
                                                                                                              (@Transfer.Prog.models_empty q1) q3 :); have q44 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 m.T q4) =>
                                                                                                              have q9 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ m.T _ q4 q8 q5 :);
                                                                                                              have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                              Type 3) (GermKit.U.standard (Type 3)) _ q7 _ (fun i => q2 i × q4 i) (@Transfer.Prog.models_empty q1) q10 :);
                                                                                                              have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ q2 q11 q3 :);
                                                                                                              have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q38 := (fun (q14 : NSA.Obj.El q15)
                                                                                                              (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → q2 (q16.run i) × q4 (q16.run i) → q2 (q16.run i))
                                                                                                              (q18 : Rep q16.stage q14 q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _
                                                                                                              (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :); have q20 := (Transfer.Prog.models_push _
                                                                                                              (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ m.T _ (fun i => q4 (q16.run i)) q19 (Rep.reidx q5 q16) :);
                                                                                                              have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q20 :); have q36 := (fun (q22 : NSA.Obj.El q7)
                                                                                                              (q23 : Reidx q16.stage) (q24 : (i : ShelfModel.Sample) → q2 (q16.run (q23.run i)) × q4 (q16.run (q23.run i)))
                                                                                                              (q25 : Rep q23.stage q22 q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _
                                                                                                              (fun i => q2 (q16.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q3 q16) q23) :);
                                                                                                              have q27 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ m.T _ (fun i => q4 (q16.run
                                                                                                              (q23.run i))) q26 (Rep.reidx (Rep.reidx q5 q16) q23) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                              ρ.1.2 × ρ.2) q7 _ q22 _ q24 q27 q25 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 I m.T q22) _ q28 :);
                                                                                                              have q30 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q7 _ (fun i => q2 (q16.run
                                                                                                              (q23.run i)) × q4 (q16.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q27) :);
                                                                                                              have q31 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q2 (q16.run
                                                                                                              (q23.run i))) q30 (Rep.reidx (Rep.reidx q3 q16) q23) :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                              ρ.1.2 → ρ.2) q15 _ q14 _ (fun i => q17 (q23.run i)) q31 (Rep.reidx q18 q23) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                              ρ.1.1.2) q7 _ q22 _ q24 q32 q25 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q7 I q14 q22) _ q33 :);
                                                                                                              (Transfer.tr_eq _ _ (ifst q22) (ieval q14 q22) _ _ q29 q34 :) :); (Transfer.tr_all q7 _ (fun i => ifst i = ieval q14 i)
                                                                                                              (fun i i_1 => i_1.1 = q17 i i_1) q21 q36 :) :); have q39 := (@Transfer.tr_ex q1 q15 (fun i => q2 i × q4 i → q2 i) (fun g =>
                                                                                                              ∀ (i : NSA.Obj.El q7), ifst i = ieval g i) (fun i g => ∀ (i_1 : q2 i × q4 i), i_1.1 = g i_1) q13 q38 :); have q42 := (fun
                                                                                                              (q40 : ShelfModel.Sample) => @AutoInt.solve (q2 q40 × q4 q40) (q2 q40) Prod.fst :); (Transfer.doneBase q1 _
                                                                                                              (Transfer.finish _ _ q39 q42) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q44 :) :);
                                                                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q46 :)
                                                                                                            exact AutoInt.of_spec (Transfer.doneClose _ _ q48))))
      (by (set_option backward.isDefEq.respectTransparency false in
           let q4 := GermKit.U.standard (Type 3)
           have q7 := high b
           let q19 := ProdObj I m.T
           let q24 := Arr q19 P.obj
           have q62 := fun (q1 : ShelfModel.Stage) => have q60 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
             have q58 := (fun (q5 : ShelfModel.Sample → Type 3) (q6 : Rep q1 m.T q5) => have q56 := (fun (q8 : ShelfModel.Sample → Type 3) (q9 : Rep q1 P.obj q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ =>
             Type 3) q4 _ P.obj _ q8 q10 q9 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q55 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → q2 (q13.run i) → q8 (q13.run i))
             (q15 : Rep q13.stage g q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I _ (fun i => q2 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13) :);
             have q17 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ m.T _ (fun i => q5 (q13.run i)) q16 (Rep.reidx q6 q13) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q17 :);
             have q20 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ q19 _ (fun i => q2 (q13.run i) × q5 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
             Type 3) q4 _ P.obj _ (fun i => q8 (q13.run i)) q20 (Rep.reidx q9 q13) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q49 := (fun (q23 : NSA.Obj.El q24) (q25 : Reidx q13.stage)
             (q26 : (i : ShelfModel.Sample) → q2 (q13.run (q25.run i)) × q5 (q13.run (q25.run i)) → q8 (q13.run (q25.run i))) (q27 : Rep q25.stage q23 q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I _ (fun i => q2
             (q13.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q3 q13) q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ m.T _ (fun i => q5 (q13.run (q25.run i))) q28 (Rep.reidx
             (Rep.reidx q6 q13) q25) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :); have q47 := (fun (q31 : NSA.Obj.El q19) (q32 : Reidx q25.stage) (q33 : (i : ShelfModel.Sample) → q2 (q13.run (q25.run
             (q32.run i))) × q5 (q13.run (q25.run (q32.run i)))) (q34 : Rep q32.stage q31 q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I _ (fun i => q2 (q13.run (q25.run (q32.run i))))
             (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q25) q32) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ P.obj _ (fun i => q8 (q13.run (q25.run (q32.run i)))) q35 (Rep.reidx
             (Rep.reidx (Rep.reidx q9 q13) q25) q32) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I P.obj) _ g _ (fun i => q14 (q25.run (q32.run i))) q36 (Rep.reidx (Rep.reidx q15 q25) q32) :);
             have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 I m.T q31) _ (@Transfer.Prog.models_push _ _ _ q19 _ q31 _ q33 (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q35 (@Rep.reidx _ q4 _ m.T _ (Rep.reidx
             (Rep.reidx q6 q13) q25) q32)) q34) :); have q39 := (@Transfer.Prog.models_push q32.stage ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type 3) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push
             ((_ : (_ : PUnit.{1}) × Type 3) × Type 3) (fun ρ => ρ.1.2 → ρ.2) (Arr I P.obj) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type 3) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
             Type 3) q4 Transfer.Prog.empty I) P.obj) g) (ifst q31) (fun i => ⟨⟨⟨PUnit.unit, q2 (q13.run (q25.run (q32.run i)))⟩, q8 (q13.run (q25.run (q32.run i)))⟩, q14 (q25.run (q32.run i))⟩) (fun i => (q33 i).1) q37 q38 :);
             have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I P.obj g (ifst q31)) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ q19 _ (fun i => q2 (q13.run (q25.run (q32.run i))) × q5 (q13.run
             (q25.run (q32.run i)))) (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q35 (@Rep.reidx _ q4 _ m.T _ (Rep.reidx (Rep.reidx q6 q13) q25) q32))) :);
             have q42 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ P.obj _ (fun i => q8 (q13.run (q25.run (q32.run i)))) q41 (Rep.reidx (Rep.reidx (Rep.reidx q9 q13) q25) q32) :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
             ρ.1.2 → ρ.2) q24 _ q23 _ (fun i => q26 (q32.run i)) q42 (@Rep.reidx _ q24 _ q23 q26 q27 q32) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q19 _ q31 _ q33 q43 q34 :);
             have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q19 P.obj q23 q31) _ q44 :); (Transfer.tr_eq _ _ (ieval g (ifst q31)) (ieval q23 q31) _ _ q40 q45 :) :); (@Transfer.tr_all q25.stage q19 (fun i => q2 (q13.run
             (q25.run i)) × q5 (q13.run (q25.run i))) (fun i => ieval g (ifst i) = ieval q23 i) (fun i i_1 => q14 (q25.run i) i_1.1 = q26 i i_1) q30 q47 :) :); have q50 := (@Transfer.tr_ex q13.stage q24 (fun i => q2 (q13.run i) × q5
             (q13.run i) → q8 (q13.run i)) (fun g_1 => ∀ (i : NSA.Obj.El q19), ieval g (ifst i) = ieval g_1 i) (fun i g => ∀ (i_1 : q2 (q13.run i) × q5 (q13.run i)), q14 i i_1.1 = g i_1) q22 q49 :); have q53 := (fun
             (q51 : ShelfModel.Sample) => @AutoInt.solve (q2 (q13.run q51) × q5 (q13.run q51)) (q8 (q13.run q51)) (fun i => q14 q51 i.1) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q50 q53) :) :); (Transfer.discharge _ _
             (Arr I P.obj) _ _ q12 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q58 :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q60 :)
           exact AutoInt.of_spec (Transfer.doneClose _ _ q62))) hA (by (set_option backward.isDefEq.respectTransparency false in
                                                                        have q6 := high b
                                                                        let q7 := ProdObj I m.T
                                                                        let q15 := Arr q7 m.T
                                                                        have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          Type 3) (GermKit.U.standard (Type 3)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q44 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 m.T q4) =>
                                                                          have q9 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ m.T _ q4 q8 q5 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                          ρ.1.2 × ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q7 _ (fun i => q2 i × q4 i)
                                                                          (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ m.T _ q4 q11 q5 :);
                                                                          have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q38 := (fun (q14 : NSA.Obj.El q15) (q16 : Reidx q1)
                                                                          (q17 : (i : ShelfModel.Sample) → q2 (q16.run i) × q4 (q16.run i) → q4 (q16.run i)) (q18 : Rep q16.stage q14 q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :);
                                                                          have q20 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ m.T _ (fun i => q4 (q16.run i)) q19 (Rep.reidx q5 q16) :);
                                                                          have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q20 :); have q36 := (fun (q22 : NSA.Obj.El q7) (q23 : Reidx q16.stage)
                                                                          (q24 : (i : ShelfModel.Sample) → q2 (q16.run (q23.run i)) × q4 (q16.run (q23.run i))) (q25 : Rep q23.stage q22 q24) => have q26 := (Transfer.Prog.models_push _
                                                                          (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q2 (q16.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx
                                                                          (Rep.reidx q3 q16) q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ m.T _ (fun i => q4 (q16.run (q23.run i))) q26
                                                                          (Rep.reidx (Rep.reidx q5 q16) q23) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) q7 _ q22 _ q24 q27 q25 :);
                                                                          have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 I m.T q22) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                                          (Type 3)) _ q7 _ (fun i => q2 (q16.run (q23.run i)) × q4 (q16.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage)
                                                                          (@Transfer.Prog.rep_readType _ _ _ _ _ q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ m.T _ (fun i => q4 (q16.run
                                                                          (q23.run i))) q30 (Rep.reidx (Rep.reidx q5 q16) q23) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q15 _ q14 _ (fun i => q17 (q23.run i)) q31
                                                                          (Rep.reidx q18 q23) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q7 _ q22 _ q24 q32 q25 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                          (@ieval._proof_1 q7 m.T q14 q22) _ q33 :); (Transfer.tr_eq _ _ (isnd q22) (ieval q14 q22) _ _ q29 q34 :) :); (Transfer.tr_all q7 _ (fun i => isnd i = ieval q14 i)
                                                                          (fun i i_1 => i_1.2 = q17 i i_1) q21 q36 :) :); have q39 := (@Transfer.tr_ex q1 q15 (fun i => q2 i × q4 i → q4 i) (fun g => ∀ (i : NSA.Obj.El q7), isnd i = ieval g i)
                                                                          (fun i g => ∀ (i_1 : q2 i × q4 i), i_1.2 = g i_1) q13 q38 :); have q42 := (fun (q40 : ShelfModel.Sample) => @AutoInt.solve (q2 q40 × q4 q40) (q4 q40) Prod.snd :);
                                                                          (Transfer.doneBase q1 _ (Transfer.finish _ _ q39 q42) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q44 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q46 :)
                                                                        exact AutoInt.of_spec (Transfer.doneClose _ _ q48))))
  obtain ⟨_,_,cheap,e,w⟩ := b.sold (u i)
  obtain ⟨k,v⟩ := b.token_beats m (g i) (u i) cheap e
  exact ⟨k,neg_inj.mpr (le_antisymm (v.trans_eq w.symm) (le i k))⟩

theorem legal_ht : Legal (@ht b) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → W b), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → (C b).Zone (x i)), Plot x_1 → Plot fun i => ht b (x_1 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => h J_1 (fun j => x
    (ieval r j)) (Plot.reindex ‹Plot x› r) x_1 ‹Plot x_1›
  refine fun P A hA u hu => (?_ : Plot fun i => ht b (u i))
  exact plot_iff_legal.mpr (b.penalty_ht (fun i => i) A
    ((Wealth.probe (plot_iff_legal.mp hA)).mpr (plot_iff_legal.mp hu))
    (by (set_option backward.isDefEq.respectTransparency false in
         have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 P.obj q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ q2
           (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :);
           have q22 := (fun (q7 : NSA.Obj.El (Arr P.obj P.obj)) (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → q2 (q8.run i)) (q10 : Rep q8.stage q7 q9) => have q20 := (fun (q11 : NSA.Obj.El P.obj) (q12 : Reidx q8.stage)
           (q13 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run i))) (q14 : Rep q12.stage q11 q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q8.run (q12.run i)))
           (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q8) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q8.run (q12.run i))) q15 (Rep.reidx
           (Rep.reidx q3 q8) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr P.obj P.obj) _ q7 _ (fun i => q9 (q12.run i)) q16 (Rep.reidx q10 q12) :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
           ρ.1.1.2) P.obj _ q11 _ q13 q17 q14 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P.obj P.obj q7 q11) _ q18 :); (Transfer.tr_eq _ _ _ (ieval q7 q11) _ _ q14 q19 :) :); (Transfer.tr_all _ _ (fun i =>
           i = ieval q7 i) (fun i i_1 => i_1 = q9 i i_1) (Rep.reidx q3 q8) q20 :) :); have q23 := (@Transfer.tr_ex q1 (Arr P.obj P.obj) (fun i => q2 i → q2 i) (fun g => ∀ (i : NSA.Obj.El P.obj), i = ieval g i) (fun i g =>
           ∀ (i_1 : q2 i), i_1 = g i_1) q6 q22 :); have q25 := (fun (q24 : ShelfModel.Sample) => @AutoInt.solve (q2 q24) (q2 q24) (fun i => i) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q23 q25) :) :);
           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q27 :)
         exact AutoInt.of_spec (Transfer.doneClose _ _ q29))) (plot_iff_legal.mp hA)).legal

end Booth
