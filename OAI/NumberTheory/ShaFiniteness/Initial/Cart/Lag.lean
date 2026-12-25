-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Advance

/-!
# Paying with a delayed bid

We must cool a mask (cold relation) on more wires than
OAI.NumberTheory.EllipticRank.Low explicitly reserved. The depth budget can overrun
by a fixed amount. Insert black frames — lagging never increases
total price. See OAI.NumberTheory.EllipticRank.Low.Lag, .Advance.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable

namespace Shoot
variable {r : Reel} {q : Cold r.C} (s : Shoot q) {a : r.sig.Wire}

def behind (n : ℕ) (U : Film s.hall a) :=
  Rush q.toCompiler (fun j => s.budget j + 8*n) (fun _ : Probe.solo => U)

theorem catch_up {U : Film s.hall a} {n : ℕ} (h : s.behind (n+1) U) :
    s.behind n (s.lag U) := by
  intro I g hg j hj
  obtain ⟨j,rfl⟩ := hj
  refine q.piece (fun k => tick (j k) = 0) (by (set_option backward.isDefEq.respectTransparency false in
                                                have qq55 := fun (qq1 : ShelfModel.Stage) => have qq53 := (fun (qq2 : ShelfModel.Sample → Type 3) (qq3 : Rep qq1 I qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                  (GermKit.U.standard (Type 3)) _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq51 := (fun (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 s.n qq4) =>
                                                  have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s.n _ qq4 (@Transfer.Prog.models_empty qq1) qq5 :); have qq8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq7 :);
                                                  have qq9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((hall s).J) _ (fun i => Fin (qq4 i)) qq6 qq8 :); have qq10 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                  ρ.1.2 → ρ.2) _ _ qq9 :); have qq49 := (fun (qq11 : Reidx qq1) (qq12 : (i : ShelfModel.Sample) → qq2 (qq11.run i) → Fin (qq4 (qq11.run i))) (qq13 : Rep qq11.stage j qq12) =>
                                                  have qq14 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => qq2 (qq11.run i)) (@Transfer.Prog.models_empty qq11.stage) (Rep.reidx qq3 qq11) :);
                                                  have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq14 (@Transfer.tr_std qq11.stage Type Prop) :);
                                                  have qq16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq15 :); have qq43 := (fun (qq17 : NSA.Obj.El (Arr I (fixed Prop))) (qq18 : Reidx qq11.stage)
                                                  (qq19 : (i : ShelfModel.Sample) → qq2 (qq11.run (qq18.run i)) → Prop) (qq20 : Rep qq18.stage qq17 qq19) => have qq41 := (fun (qq21 : NSA.Obj.El I) (qq22 : Reidx qq18.stage)
                                                  (qq23 : (i : ShelfModel.Sample) → qq2 (qq11.run (qq18.run (qq22.run i)))) (qq24 : Rep qq22.stage qq21 qq23) => have qq25 := (Rep.reidx (Rep.reidx (Rep.reidx qq5 qq11) qq18) qq22 :);
                                                  have qq26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s.n _ (fun i => qq4 (qq11.run (qq18.run (qq22.run i)))) (@Transfer.Prog.models_empty qq22.stage) qq25 :);
                                                  have qq27 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq11) qq18) qq22 :); have qq28 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => qq2 (qq11.run
                                                  (qq18.run (qq22.run i)))) (@Transfer.Prog.models_empty qq22.stage) qq27 :); have qq29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((hall s).J) _ (fun i => Fin
                                                  (qq4 (qq11.run (qq18.run (qq22.run i))))) qq28 (@Transfer.Prog.rep_readType _ _ _ _ _ qq26) :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (hall s).J) _ j _
                                                  (fun i => qq12 (qq18.run (qq22.run i))) qq29 (Rep.reidx (Rep.reidx qq13 qq18) qq22) :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq21 _ qq23 qq30 qq24 :);
                                                  have qq32 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I ((hall s).J) j qq21) _ qq31 :); have qq33 := (@Transfer.Prog.models_push qq22.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2)
                                                  (HFin s.n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty s.n) (ieval j qq21) (fun i => ⟨PUnit.unit, qq4 (qq11.run (qq18.run (qq22.run i)))⟩) (fun i => qq12
                                                  (qq18.run (qq22.run i)) (qq23 i)) qq26 qq32 :); have qq34 := (Transfer.Prog.rep_read _ _ _ _ _ (@tick._proof_1 s.n (ieval j qq21)) _ qq33 :); have qq35 := (Transfer.tr_eq _ _ (tick
                                                  (ieval j qq21)) _ _ _ qq34 (@Transfer.tr_std qq22.stage ℝ 0) :); have qq36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq28
                                                  (@Transfer.tr_std qq22.stage Type Prop) :); have qq37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) _ qq17 _ (fun i => qq19 (qq22.run i)) qq36
                                                  (Rep.reidx qq20 qq22) :); have qq38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq21 _ qq23 qq37 qq24 :); have qq39 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I
                                                  (fixed Prop) qq17 qq21) _ qq38 :); (Transfer.tr_eq _ _ _ (ieval qq17 qq21) _ _ (Transfer.rep_truthData _ _ qq35) qq39 :) :); (Transfer.tr_all _ _ (fun i => truthData (tick
                                                  (ieval j i) = 0) = ieval qq17 i) (fun (i : ShelfModel.Sample) => fun (x34 : qq2 (qq11.run (qq18.run i))) => @Eq Prop (@Eq ℝ (Nat.cast (qq12 (qq18.run i) x34).val) 0) (qq19 i x34)) (Rep.reidx
                                                  (Rep.reidx qq3 qq11) qq18) qq41 :) :); have qq44 := (Transfer.tr_ex (Arr I (fixed Prop)) _ (fun g => ∀ (i : NSA.Obj.El I), truthData (tick (ieval j i) = 0) = ieval g i) (fun
                                                  (i : ShelfModel.Sample) => fun (x30 : qq2 (qq11.run i) → Prop) => ∀ (x31 : qq2 (qq11.run i)), @Eq Prop (@Eq ℝ (Nat.cast (qq12 i x31).val) 0) (x30 x31)) qq16 qq43 :); have qq47 := (fun
                                                  (qq45 : ShelfModel.Sample) => @AutoInt.solve (qq2 (qq11.run qq45)) Prop (fun (i : qq2 (qq11.run qq45)) => @Eq ℝ (Nat.cast (qq12 qq45 i).val) 0) :); (Transfer.doneBase qq11.stage _
                                                  (Transfer.finish _ _ qq44 qq47) :) :); (Transfer.discharge _ _ (Arr I (hall s).J) _ _ qq10 qq49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq51 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq53 :)
                                                exact AutoInt.of_pred (AutoInt.of_spec (Transfer.doneClose _ _ qq55)))) ?_ ?_
    ((s.wall (A := fun _ => a) (by exact fun I => plot_fun fun J r_1 x a_1 => legal_auto a J)).1 g hg _ (isInternal_arr j))
    (h g hg (fun k => prev (j k)) (by (set_option backward.isDefEq.respectTransparency false in
                                       let qq7 := (hall s).J
                                       let qq15 := Arr I qq7
                                       have qq54 := fun (qq1 : ShelfModel.Stage) => have qq52 := (fun (qq2 : ShelfModel.Sample → Type 3) (qq3 : Rep qq1 I qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                         (Type 3)) _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq50 := (fun (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 s.n qq4) => have qq8 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                         (fixed ℕ) _ s.n _ qq4 (@Transfer.Prog.models_empty qq1) qq5 :); have qq9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq8 :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                         (GermKit.U.standard Type) _ qq7 _ (fun i => Fin (qq4 i)) qq6 qq9 :); have qq11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq10 :); have qq49 := (fun (qq12 : Reidx qq1)
                                         (qq13 : (i : ShelfModel.Sample) → qq2 (qq12.run i) → Fin (qq4 (qq12.run i))) (qq14 : Rep qq12.stage j qq13) => have qq16 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                         (Type 3)) _ I _ (fun i => qq2 (qq12.run i)) (@Transfer.Prog.models_empty qq12.stage) (Rep.reidx qq3 qq12) :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                         (GermKit.U.standard Type) _ qq7 _ (fun i => Fin (qq4 (qq12.run i))) qq16 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                         (@Transfer.Prog.models_empty qq12.stage) (@Rep.reidx qq1 _ _ s.n qq4 qq5 qq12))) :); have qq18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq17 :); have qq43 := (fun
                                         (qq19 : NSA.Obj.El qq15) (qq20 : Reidx qq12.stage) (qq21 : (i : ShelfModel.Sample) → qq2 (qq12.run (qq20.run i)) → Fin (qq4 (qq12.run (qq20.run i)))) (qq22 : Rep qq20.stage qq19 qq21) =>
                                         have qq41 := (fun (qq23 : NSA.Obj.El I) (qq24 : Reidx qq20.stage) (qq25 : (i : ShelfModel.Sample) → qq2 (qq12.run (qq20.run (qq24.run i)))) (qq26 : Rep qq24.stage qq23 qq25) =>
                                         have qq27 := (Rep.reidx (Rep.reidx (Rep.reidx qq5 qq12) qq20) qq24 :); have qq28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s.n _ (fun i => qq4 (qq12.run (qq20.run (qq24.run i))))
                                         (@Transfer.Prog.models_empty qq24.stage) qq27 :); have qq29 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq12) qq20) qq24 :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                         (GermKit.U.standard (Type 3)) _ I _ (fun i => qq2 (qq12.run (qq20.run (qq24.run i)))) (@Transfer.Prog.models_empty qq24.stage) qq29 :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                         (GermKit.U.standard Type) _ qq7 _ (fun i => Fin (qq4 (qq12.run (qq20.run (qq24.run i))))) qq30 (@Transfer.Prog.rep_readType _ _ _ _ _ qq28) :); have qq32 := (Transfer.Prog.models_push _ (fun ρ =>
                                         ρ.1.2 → ρ.2) qq15 _ j _ (fun i => qq13 (qq20.run (qq24.run i))) qq31 (Rep.reidx (Rep.reidx qq14 qq20) qq24) :); have qq33 := (Transfer.Prog.models_push _ (fun ρ =>
                                         ρ.1.1.2) I _ qq23 _ qq25 qq32 qq26 :); have qq34 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq7 j qq23) _ qq33 :); have qq35 := (@Transfer.Prog.models_push qq24.stage
                                         ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin s.n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty s.n) (ieval j qq23) (fun i => ⟨PUnit.unit, qq4 (qq12.run (qq20.run
                                         (qq24.run i)))⟩) (fun i => qq13 (qq20.run (qq24.run i)) (qq25 i)) qq28 qq34 :); have qq36 := (Transfer.Prog.rep_read _ _ _ _ _ (@prev._proof_2 s.n (ieval j qq23)) _ qq35 :);
                                         have qq37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq15 _ qq19 _ (fun i => qq21 (qq24.run i)) qq31 (@Rep.reidx _ qq15 _ qq19 qq21 qq22 qq24) :);
                                         have qq38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq23 _ qq25 qq37 qq26 :); have qq39 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq7 qq19 qq23) _ qq38 :);
                                         (Transfer.tr_eq _ _ (prev (ieval j qq23)) (ieval qq19 qq23) _ _ qq36 qq39 :) :); (Transfer.tr_all _ _ (fun i => prev (ieval j i) = ieval qq19 i) (fun i i_1 => ⟨if (qq13
                                         (qq20.run i) i_1).val = 0 then qq4 (qq12.run (qq20.run i)) - 1 else (qq13 (qq20.run i) i_1).val - 1, prev._proof_1 ⟨⟨PUnit.unit, qq4 (qq12.run (qq20.run i))⟩, qq13 (qq20.run i) i_1⟩⟩ = qq21 i i_1)
                                         (Rep.reidx (Rep.reidx qq3 qq12) qq20) qq41 :) :); have qq44 := (@Transfer.tr_ex qq12.stage qq15 (fun i => qq2 (qq12.run i) → Fin (qq4 (qq12.run i))) (fun g => ∀ (i : NSA.Obj.El I), prev
                                         (ieval j i) = ieval g i) (fun i g => ∀ (i_1 : qq2 (qq12.run i)), ⟨if (qq13 i i_1).val = 0 then qq4 (qq12.run i) - 1 else (qq13 i i_1).val - 1, prev._proof_1 ⟨⟨PUnit.unit, qq4
                                         (qq12.run i)⟩, qq13 i i_1⟩⟩ = g i_1) qq18 qq43 :); have qq47 := (fun (qq45 : ShelfModel.Sample) => @AutoInt.solve (qq2 (qq12.run qq45)) (Fin (qq4 (qq12.run qq45))) (fun i => ⟨if
                                         (qq13 qq45 i).val = 0 then qq4 (qq12.run qq45) - 1 else (qq13 qq45 i).val - 1, prev._proof_1 ⟨⟨PUnit.unit, qq4 (qq12.run qq45)⟩, qq13 qq45 i⟩⟩) :); (Transfer.doneBase qq12.stage _
                                         (Transfer.finish _ _ qq44 qq47) :) :); (Transfer.discharge _ _ qq15 _ _ qq11 qq49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq50 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq52 :)
                                       exact AutoInt.of_spec (Transfer.doneClose _ _ qq54))))
  · intro k h; rw [frame_lag,if_pos h]
    exact ⟨rfl, le_add_of_nonneg_right (by positivity)⟩
  · intro k h; rw [frame_lag,if_neg h]
    refine ⟨rfl,?_⟩
    unfold budget
    push_cast
    linarith [tick_prev h]

end Shoot

namespace Booth
variable (b : Booth) {w : b.W}

theorem lag_bid {n} {U : Film b.cold w} {u : b.C.Zone w}
    (h : b.s.spool.Script U) (k : b.s.behind n U)
    (e : Screens U u) :
    (b.gauge.ht u).val ≤ₐ[b.L.v] (b.total U / b.t.unit).val := by
  induction n generalizing U with
  | zero =>
    refine b.ht_vs _ ⟨fun _ => h,?_⟩ e
    unfold Shoot.behind at k
    simp only [Nat.cast_zero,mul_zero,add_zero] at k
    exact k
  | succ _ ih =>
    have a := ih (b.s.spool.lag_script h) (b.s.catch_up k) (e.lag h)
    change (b.gauge.ht u).val ≤ₐ[b.L.v] (b.total (b.s.lag U) / b.t.unit).val at a
    have d := div_le_div_of_nonneg_right (b.total_lag U) b.t.pos.le
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := light b
     let q3 := (t b).unit
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Scale.R.val ((gauge b).ht u) - Scale.R.val (total b U / q3)
     let q7 := Scale.R.val q3
     let q8 := max q6 0
     let q9 := Tropic.Step.zero q5
     let q10 := Tropic.Op.sub q5 q8 q9
     have q11 := high b
     let q12 := Tropic.Step.one q5
     let q13 : (Tropic.Basis q5) := { base := 25, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => Scale.R.val (total b U) / q7) fun h => Scale.R.val ((gauge b).ht u))) (Tropic.fork q5 3
                                        (fun h => Tropic.Op.sub q5 q8 q6) (Tropic.fork q5 4 (fun h => q8) fun h => q10))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q9) (Tropic.fork q5 7 (fun h => Scale.R.val
       ((gauge b).ht u) - Scale.R.val (total b (Shoot.lag (s b) U) / q3)) fun h => Scale.R.val (total b (Shoot.lag (s b) U)) / q7)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 (max (Scale.R.val
       ((gauge b).ht u) - Scale.R.val (total b (Shoot.lag (s b) U) / q3)) 0) (Scale.R.val ((gauge b).ht u) - Scale.R.val (total b (Shoot.lag (s b) U) / q3))) fun h => max (Scale.R.val ((gauge b).ht u) - Scale.R.val (total b (Shoot.lag
       (s b) U) / q3)) 0) (Tropic.fork q5 11 (fun h => Tropic.Op.sub q5 (Scale.R.val (total b (Shoot.lag (s b) U)) / q7) (Scale.R.val (total b U) / q7)) fun h => q12))) }
     have q14 := Tropic.spot_intro q5 q13 3 (Tropic.Op.sub q5 q8 q6) 25 rfl rfl
     have q15 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro q5 q13 0 q6 25 rfl rfl) _ _ (Tropic.spot_intro q5 q13 4 q8 25 rfl rfl) (Tropic.Op.subRow q5 q8 q6)
     have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 5 q10 25 rfl rfl) _ _ (Tropic.spot_intro q5 q13 6 q9 25 rfl rfl) _ _ (Tropic.spot_intro q5 q13 4 q8 25 rfl rfl) (Tropic.Op.subRow q5 q8 q9)
     have q17 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q16)
     have q18 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q13 q6 _ (Tropic.spot_intro q5 q13 0 q6 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 1 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 2 _ 25 rfl rfl) (@Tropic.Op.subRow q5 _ _))
     have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 9 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 7 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 10 _ 25 rfl rfl)
       (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 1 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 8 _ 25 rfl rfl) (@Tropic.Op.subRow q5 _ _))
     have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 7 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 8 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 2 _ 25 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ q19
     have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q18 _ q17) _ q20
     have q22 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q9)
     have q23 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q5 q13 6 q9 25 rfl rfl) q22
     have q29 := Iff.mp (@RTrop.lt ((reel b).G) 0 q3) (@Tune.pos ((reel b).G) ((reel b).L) (t b))
     have q30 := Tropic.Step.inv_good q5 q7 (Tropic.Op.inv q5 q7) rfl true true
     have q31 := Tropic.Step.inv_good q5 q7 (Tropic.Op.inv q5 q7) rfl false false
     have q34 := fun (q28 : Tropic.Good q5 false false q7) => have q32 := (Iff.mp q30 (Tropic.Step.of_zero _ _ true (Iff.mpr q31 q28)) :);
       (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val ((reel b).G) 0) (Scale.R.val q3)) (¬Tropic.Good q5 true true q7) (Tropic.Op.ltNot q5 q9 q7) q29 q32 :)
     have q35 := Tropic.Step.cmp_link q5 (Scale.v b.G) q7 q12 (@Scale.R.mod ((reel b).G) q3) q34
     have q37 := Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q5 q13 6 q9 25 rfl rfl) rfl
     have q41 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 4)) 1))) 25 rfl rfl
     have q55 := Tropic.spot_intro q5 q13 11 (Tropic.Op.sub q5 (Scale.R.val (total b (Shoot.lag (s b) U)) / q7) (Scale.R.val (total b U) / q7)) 25 rfl rfl
     have q56 := @Iff.mp (Scale.R.val (total b (Shoot.lag (s b) U) / q3) ≤ Scale.R.val (total b U / q3)) (Tropic.Good q5 true true (Tropic.Op.sub q5 (Scale.R.val (total b (Shoot.lag (s b) U)) / q7) (Scale.R.val (total b U) / q7)))
       (@Tropic.Op.leSub q5 _ _) (@Iff.mp _ _ (@RTrop.le _ _ _) d)
     have q57 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q5 q13 9 _ 25 rfl rfl) (@Tropic.Op.maxX q5 _ q9)
     have q58 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 9)) q57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q55 q56)
     have q65 := fun (q1 : ¬AlmostLE (Scale.v b.L) (Scale.R.val ((gauge b).ht u)) (Scale.R.val (total b U / q3))) => have q27 := (fun (q26 : ¬Tropic.Cmp q5 (Scale.v b.L) q12 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :);
       have q36 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) q35 :); have q43 := (fun (q25 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q8 q10) => have q38 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q5 q13 5 q10 25 rfl rfl) q25 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 6)) q37 (Tropic.Pack.spot (Nat.pow 25 5)) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q5 q13 _ q8 _ (Tropic.Lin.rzNeg _ _ _ q16)) _ q39 :); (Tropic.Lin.finish q5 q13 false q8 false (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.spot_intro q5 q13 4 q8 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot
       (Nat.pow 25 5)))) q40 0 q41 q36 :) :); have q45 := (fun (q24 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q8 q6)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q36 (Tropic.Op.maxComp q5 q6 q9 q24) :);
       have q46 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q45) :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 6)) q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))
       (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q14 q46) :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q21) _ q47 :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 12 q12 25 rfl rfl) _ _
       (Tropic.spot_intro q5 q13 4 q8 25 rfl rfl) (Classical.byContradiction q27) q35 (Tropic.Mag.rootMark q5 (Scale.v b.L)) :); have q53 := (fun (q49 : Tropic.Promo q5 true q10 (max (Scale.R.val ((gauge b).ht u) - Scale.R.val (total b
       (Shoot.lag (s b) U) / q3)) 0)) => have q51 := (Tropic.Mag.plus _ _ _ _ q50 _ (@Tropic.Mag.plus q5 q13 _ _ (@Tropic.Mag.weak q5 q13 _ _ q8 _ (Tropic.spot_intro q5 q13 4 q8 25 rfl rfl) q10 _ (Tropic.spot_intro q5 q13 5 q10 25 rfl rfl)
       (Classical.byContradiction q43) q36 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q13 _ _ q10 _ (Tropic.spot_intro q5 q13 5 q10 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 10 _ 25 rfl rfl) (@Tropic.Step.promo_cmp q5 q10 _ _ q49)
       (@Tropic.Step.cmp_link q5 _ q8 q10 (Classical.byContradiction q43) q36) (@Tropic.Mag.twoMark q5 _))) :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q13 10 _ 25 rfl rfl) _ _
       (Tropic.spot_intro q5 q13 12 q12 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) a) (@Tropic.Step.cmp_link q5 _ q10 _ (@Tropic.Step.promo_cmp q5 q10 _ _ q49) (@Tropic.Step.cmp_link q5 _ q8 q10 (Classical.byContradiction q43) q36)) _ q51
       (@Tropic.checked q5 q13 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q52 :) :); have q54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q13 10 _ 25 rfl rfl) q53 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 25 10))) q54 _ q58 :); have q63 := (fun (q60 : Tropic.Good q5 true true q10) => have q61 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q5 q6 q9) q60 :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q43) q36 q61 :) :); (Tropic.Lin.finish q5 q13 true q10 true (Tropic.Pack.spot (Nat.pow 25 5)) (@Tropic.spot_intro _ _ 5 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))
                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))))))
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))
                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))))))
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q59) 0
                                                         (@Tropic.checked q5 q13 _ 25 rfl rfl) q63 :)
     exact Classical.byContradiction q65)

def soon {w' : b.reel.K.Wire} (n : ℕ) (U : b.Q.C.Zone w') :=
  Quick (r := b.reel) b.pair.cold.toCompiler (b.s.start + 8*n) U

theorem beat_soon {n} {U : b.Q.C.Zone (core w)} {u : b.C.Zone w}
    (k : b.soon n U) (e : b.pale.Hit U u) :
    (b.gauge.ht u).val ≤ₐ[b.L.v] (b.Q.ht U / b.s.unit).val := by
  have script : b.s.spool.Script (b.white U) := by intro _ _ _; exact le_rfl
  have ready : b.s.behind n (b.white U) := by
    intro _ _ _ j _
    simp only [b.frame_white e.has]
    unfold soon at k
    refine k.fast.relax (fun i => ?_)
    unfold Shoot.budget
    linarith [(Shoot.bounds (j i)).1]
  have h := b.lag_bid script ready e.screens
  rw [total_sum] at h
  simp only [b.frame_white e.has] at h
  rw [b.s.sum_const] at h
  rw [← mul_div_mul_left _ _ b.s.count_pos.ne']
  exact h

theorem soon_image_prod {x y z : b.reel.K.Wire} {U : b.Q.C.Zone x} {V : b.Q.C.Zone y} {n}
    (h : b.soon 0 U) (k : b.soon n V) (f : b.reel.K.Arr (Knobs.prod x y) z) :
    b.soon (n+1) ((U.prod V).image f) := by
  let g : Probe.solo → Probe.solo := fun i => i
  unfold soon Quick at *
  have p := Compiler.Fast.product (hg := by (set_option backward.isDefEq.respectTransparency false in
                                  have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                  have q2 := @Transfer.tr_std ShelfModel.Stage.first (Type 3) (PUnit.{4})
                                  let q3 := Probe.solo.obj
                                  have q4 := Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q3 _ (fun i => PUnit.{4}) q1 q2
                                  have q5 := Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q3 _ (fun i => PUnit.{4}) q4 q2
                                  have q6 := Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5
                                  let q8 := Arr q3 q3
                                  have q23 := fun (q7 : NSA.Obj.El q8) (q9 : Reidx ShelfModel.Stage.first) (q10 : ShelfModel.Sample → PUnit.{4} → PUnit.{4}) (q11 : Rep q9.stage q7 q10) => have q21 := (fun (q12 : NSA.Obj.El q3)
                                    (q13 : Reidx q9.stage) (q14 : ShelfModel.Sample → PUnit.{4}) (q15 : Rep q13.stage q12 q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q3 _ (fun i =>
                                    PUnit.{4}) (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage (Type 3) (PUnit.{4})) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q3 _
                                    (fun i => PUnit.{4}) q16 (@Transfer.tr_std q13.stage (Type 3) (PUnit.{4})) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q8 _ q7 _ (fun i => q10 (q13.run i)) q17
                                    (Rep.reidx q11 q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q3 _ q12 _ q14 q18 q15 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q3 q3 q7 q12) _ q19 :);
                                    (Transfer.tr_eq _ _ _ (ieval q7 q12) _ _ q15 q20 :) :); (@Transfer.tr_all q9.stage q3 (fun i => PUnit.{4}) (fun i => g i = ieval q7 i) (fun i i_1 => i_1 = q10 i i_1) (@Transfer.tr_std q9.stage (Type 3)
                                                                                               (PUnit.{4})) q21 :)
                                  have q24 := Transfer.tr_ex q8 _ (fun g_1 => ∀ (i : NSA.Obj.El q3), g i = ieval g_1 i) (fun i g => ∀ (i : PUnit.{4}), i = g i) q6 q23
                                  have q26 := @AutoInt.solve (PUnit.{4}) (PUnit.{4}) (fun i => i)
                                  have q27 := Transfer.finish _ _ q24 (fun (q25 : ShelfModel.Sample) => q26)
                                  exact AutoInt.of_spec q27)) (ha := by exact fun I => plot_fun fun J r x_1 a => legal_auto x J) (hb := by exact fun I => plot_fun fun J r x a => legal_auto y J) g (fun _ => x) (fun _ => y)
    (U := fun _ => U) (h.relax (by intro; simp)) k
  exact (p.image (ha := by exact fun I => plot_fun fun J r x_1 a => legal_auto (Knobs.prod x y) J) (hb := by exact fun I => plot_fun fun J r x a => legal_auto z J) (hf := by exact fun I => plot_fun fun J r x_1 a => legal_auto f J)
                (hg := by (set_option backward.isDefEq.respectTransparency false in
                 have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                 have q2 := @Transfer.tr_std ShelfModel.Stage.first (Type 3) (PUnit.{4})
                 let q3 := Probe.solo.obj
                 have q4 := Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q3 _ (fun i => PUnit.{4}) q1 q2
                 have q5 := Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q3 _ (fun i => PUnit.{4}) q4 q2
                 have q6 := Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5
                 let q8 := Arr q3 q3
                 have q23 := fun (q7 : NSA.Obj.El q8) (q9 : Reidx ShelfModel.Stage.first) (q10 : ShelfModel.Sample → PUnit.{4} → PUnit.{4}) (q11 : Rep q9.stage q7 q10) => have q21 := (fun (q12 : NSA.Obj.El q3) (q13 : Reidx q9.stage)
                   (q14 : ShelfModel.Sample → PUnit.{4}) (q15 : Rep q13.stage q12 q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q3 _ (fun i => PUnit.{4})
                   (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage (Type 3) (PUnit.{4})) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q3 _ (fun i => PUnit.{4}) q16
                   (@Transfer.tr_std q13.stage (Type 3) (PUnit.{4})) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q8 _ q7 _ (fun i => q10 (q13.run i)) q17 (Rep.reidx q11 q13) :);
                   have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q3 _ q12 _ q14 q18 q15 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q3 q3 q7 q12) _ q19 :); (Transfer.tr_eq _ _ _
                   (ieval q7 q12) _ _ q15 q20 :) :); (@Transfer.tr_all q9.stage q3 (fun i => PUnit.{4}) (fun i => g i = ieval q7 i) (fun i i_1 => i_1 = q10 i i_1) (@Transfer.tr_std q9.stage (Type 3) (PUnit.{4})) q21 :)
                 have q24 := Transfer.tr_ex q8 _ (fun g_1 => ∀ (i : NSA.Obj.El q3), g i = ieval g_1 i) (fun i g => ∀ (i : PUnit.{4}), i = g i) q6 q23
                 have q26 := @AutoInt.solve (PUnit.{4}) (PUnit.{4}) (fun i => i)
                 have q27 := Transfer.finish _ _ q24 (fun (q25 : ShelfModel.Sample) => q26)
                 exact AutoInt.of_spec q27)) g (fun _ => Knobs.prod x y) (fun _ => z) (fun _ => f)).relax
    (by intro; push_cast; linarith)

end Booth
end OAI.NumberTheory.EllipticRank.Low
