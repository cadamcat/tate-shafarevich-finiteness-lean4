-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Grade.Moment

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

namespace Sub

variable (A B : V.Sub)

theorem lift_flag (f : V.Sub → G.R) (l : Legal f) :
    A.flag.lift f = f A - f ⊥ := by
  have h := Piece.integral_pulse 0 1 (by (set_option backward.isDefEq.respectTransparency false in
                                          have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                          have q4 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                          have q6 := fun (q1 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q3 (Scale.v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                                          exact Classical.byContradiction q6)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                    have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                    let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                    let q4 := Tropic.Step.one q3
                                                                                    let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                                                                                    have q7 := fun (q1 : ¬Scale.Mod G 1) => have q6 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _
                                                                                      (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 (Tropic.Step.cmp_z q3 (Scale.v G) q4 q4 q1) _ (Tropic.Mag.zero q3 q5 (Scale.v G))
                                                                                      (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q6 :)
                                                                                    exact Classical.byContradiction q7)) (f A - f ⊥)
  simp at h
  rw [← h]; (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), f ((flag A).cut t) - f (Flag.cut 0 t) = if 0 < t ∧ t ≤ 1 then f A - f ⊥ else 0 from (by
                set_option backward.isDefEq.respectTransparency false in
                have q2 := Flag.lift_layer (flag A) _ (fun (q1 : Probe) => l q1)
                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                let q6 := Tropic.Step.one q5
                have q7 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
                have q9 := fun (q3 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q5 (Scale.v G) (Tropic.Step.zero q5) q6 q3 q7
                have q10 := Classical.byContradiction q9
                let q12 : (Tropic.Basis q5) := { base := 3, env := fun h => q6 }
                have q14 := fun (q11 : ¬Scale.Mod G 1) => have q13 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 3 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 q6 3 rfl rfl) q11 (Tropic.Step.cmp_z q5
                  (Scale.v G) q6 q6 q11) _ (Tropic.Mag.zero q5 q12 (Scale.v G)) (@Tropic.checked q5 q12 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q13 :)
                have q15 := Classical.byContradiction q14
                let q16 := Piece.pulse 0 1 q10 q15 (f A - f ⊥)
                have q17 := congrFun' (@congrArg _ (Scale.R G → Prop) _ _ Eq q2) (Piece.integral q16)
                have q20 := fun (q19 : Probe) => l q19
                have q22 := fun (q18 : NSA.Obj.El (fixed ℝ)) => @id (Piece.Layer.Rule.Goal Eq q18 ((Flag.density (flag A) f q20).val q18) (q16.val q18)) (q0 q18)
                exact Eq.mpr (id q17) (Piece.Layer.both q22)); intro t); rw [cut_flag,Flag.cut_zero]
  rcases lt_or_ge 1 t with k|k
  · simp [k, k.not_ge, show ¬t ≤ 0 by (set_option backward.isDefEq.respectTransparency false in
                                       have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                       let q4 := Tropic.Step.one q3
                                       have q5 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 t q4) (Tropic.fork q3 1 (fun h => q4) fun h => t) }) 0 (Tropic.Op.sub q3 t q4) 7 rfl rfl
                                       have q6 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 t q4) (Tropic.fork q3 1 (fun h => q4) fun h => t) }) 1 q4 7 rfl rfl
                                       have q7 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 t q4) (Tropic.fork q3 1 (fun h => q4) fun h => t) }) 2 t 7 rfl rfl
                                       have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 t q4)
                                       have q9 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzNeg _ _ _ q8)
                                       have q15 := fun (q13 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 t q4)) => @Iff.mp (1 < t) _ (Tropic.Op.ltNot q3 q4 t) k (@Iff.mpr _ _ (@Tropic.Op.leSub q3 t q4) (@Tropic.Step.sign_cover q3 _ q13))
                                       have q16 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q5 (Classical.byContradiction q15)
                                       have q19 := fun (q1 : ¬¬t ≤ 0) => have q11 := (fun (q10 : ¬Tropic.Good q3 true true t) => q1 (@Iff.mpr _ _ (@Iff.refl _) q10) :); have q12 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q7
                                         (Classical.byContradiction q11) :); have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q12 (Tropic.Pack.spot (Nat.pow 7 0)) q16 :);
                                         (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q9 _ q17) 0 (@Tropic.checked q3 _ _ 7 rfl rfl) (Tropic.Step.pos_one q3) :)
                                       exact Classical.byContradiction q19)]
  rcases le_or_gt t 0 with q|q
  · simp [k,k.not_gt,q,q.not_gt]
  · simp [k,k.not_gt,q,q.not_ge]

theorem moment_flag : A.flag.moment B = (B ⊓ A).dim := by
  rw [Flag.moment, lift_flag (l := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_dim J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (legal_inf J) (legal_auto V J)) (legal_auto B J)) ‹Plot x›)) A (fun x =>
    (B ⊓ x).dim)]
  simp

theorem tr_flag : A.flag.tr = A.dim := by rw [← Flag.moment_top,moment_flag,top_inf_eq]

theorem pair_flag (X : V.Flag) : A.flag.pair X = X.moment A := by
  rw [Flag.pair,lift_flag (l := by exact fun I => Plot.app (Plot.app (Flag.legal_moment I) (legal_auto V I)) (legal_auto X I)) A X.moment,Flag.moment_bot,sub_zero]

theorem d₁_flag_zero : A.flag.d₁ 0 = A.dim := by
  have e := (Sub.flag_le_flag.mpr (show ⊥ ≤ A from bot_le))
  rw [flag_bot] at e
  rw [Flag.d₁_comm, Flag.d₁_of_le e,tr_flag]
  simp

end Sub

namespace Bins
variable (g : Bins G) (X Y : V.Flag) (A : V.Sub)

theorem incidence :
    |g.ht * ravg (fun p => Scale.sum (fun i => ((g.part p X i).lo ⊓ A).dim)) -
      ((g.trim X).moment A - G.res g.a * A.dim)| ≤ g.err * A.dim := by
  simpa only [Sub.moment_flag, Sub.tr_flag, Sub.pair_flag, Sub.d₁_flag_zero]
    using g.moments A.flag X

theorem lo_volume :
    |g.ht * ravg (fun p => Scale.sum (fun i => (g.part p X i).lo.dim)) -
      ((g.trim X).tr - G.res g.a * V.dim)| ≤ g.err * V.dim := by
  simpa using g.incidence X ⊤

private theorem lower_inf (p i) :
    (g.part p (X ⊓ Y) i).lo = (g.part p X i).lo ⊓ (g.part p Y i).lo := by
  change g.post p _ (hval i+1) = g.post p X _ ⊓ g.post p Y _
  simp only [post_succ]
  split
  · rfl
  · simp

theorem lo_leak :
    g.ht * ravg (fun p => Scale.sum (fun i =>
      (g.part p X i).lo.leak (g.part p Y i).lo)) ≤
      X.over Y + 2 * g.err * V.dim := by
  let q (Z : V.Flag) :=
    g.ht * ravg (fun p => Scale.sum (fun i => (g.part p Z i).lo.dim))
  apply le_trans (b:=q X - q (X ⊓ Y))
  · unfold q; (suffices qqq0 : ∀ (i : NSA.Obj.El (Shift g)), (ht g * Scale.sum fun i_1 => Sub.leak (part g i X i_1).lo (part g i Y i_1).lo) ≤ (ht g * Scale.sum fun i_1 => Sub.dim (part g i X i_1).lo) - ht g * Scale.sum fun i_1 => Sub.dim
                 (part g i (X ⊓ Y) i_1).lo from (by
                  set_option backward.isDefEq.respectTransparency false in
                  let qq3 := Shift g
                  let qq5 : (Space.{1}) := internalSpace Dyn
                  let qq24 := Space.witness qq5
                  have qq26 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El qq3) (qq4 : Plot qq2) => have qq6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Row g) qq1 :); have qq8 := (fun
                    (qq7 : NSA.Obj.El qq1.obj) => @instSmallRow G g :); have qq9 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Scale.legal_sum.{0} G qq1) qq6) qq8 (plot_proof qq8) :); have qq23 := (fun (qq10 : Probe) (qq11 : NSA.Obj.El
                    (Arr qq10.obj qq1.obj)) (qq12 : NSA.Obj.El qq10.obj → NSA.Obj.El (Row g)) (qq13 : Plot qq12) => have qq14 := (Plot.app (@Sub.legal_leak G κ C qq10) (@legal_auto _ _ _ (@instAllLegal G κ C) V qq10) :);
                    have qq15 := (Plot.app (@Sector.legal_lo G κ C qq10) (@legal_auto _ _ _ (@instAllLegal G κ C) V qq10) :); have qq16 := (Plot.app (@legal_part G κ C g qq10) (@legal_auto _ _ _ (@instAllLegal G κ C) V qq10) :);
                    have qq17 := (Plot.app (@legal_ieval_const qq10.obj qq1.obj qq11 qq10) (plot_id qq10) :); have qq18 := (Plot.app qq16 (Plot.app (Plot.asLegal qq4 qq10) qq17) :); have qq19 := (@legal_auto _ _ _
                    (@Flag.instAllLegal G κ C V) X qq10 :); have qq20 := (Plot.app qq15 (Plot.app (Plot.app qq18 qq19) qq13) :); have qq21 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Y qq10 :); have qq22 := (Plot.app qq15 (Plot.app
                    (Plot.app qq18 qq21) qq13) :); (Plot.app (Plot.app qq14 qq20) qq22 :) :); have qq25 := (@plot_fun qq1 (fun i => NSA.Obj.El (Row g)) (fun i x => Scale.R G) qq5 qq24 (fun i => instLawElInternalSpaceDyn (Row g)) (fun i x =>
                    Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Sub.leak (part g (qq2 i) X i_1).lo (part g (qq2 i) Y i_1).lo) qq23 :); (Plot.app qq9 qq25 :)
                  have qq27 := @instSmallRow G g
                  have qq28 := @legal_fun (NSA.Obj.El qq3) (fun x => Scale.R G) qq5 qq24 (instLawElInternalSpaceDyn qq3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Scale.sum fun i_1 => Sub.leak (part g i X i_1).lo
                    (part g i Y i_1).lo) qq26
                  have qq29 := instHFiniteHFin g.k
                  have qq30 := @instNonemptyElShift G g
                  let qq31 := HDist.measure (HDist.unif qq3)
                  have qq32 := @HMeasure.slim_of_testable _ qq31 (@Scale.Small.testable _ _ (@instSmallShift G g))
                  have qq33 := @instModMassMeasure qq3 G (HDist.unif qq3)
                  have qq34 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El qq3) ravg (instSummatorRElReval qq31) (fun i => Scale.sum fun i_1 => Sub.leak (part g i X i_1).lo (part g i Y i_1).lo) qq28
                  have qq55 := fun (qq35 : Probe) (qq36 : NSA.Obj.El qq35.obj → NSA.Obj.El qq3) (qq37 : Plot qq36) => have qq38 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Row g) qq35 :); have qq40 := (plot_proof
                    (fun (qq39 : NSA.Obj.El qq35.obj) => qq27) :); have qq41 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Scale.legal_sum.{0} G qq35) qq38) (fun (qq39 : NSA.Obj.El qq35.obj) => qq27) qq40 :); have qq53 := (fun (qq42 : Probe)
                    (qq43 : NSA.Obj.El (Arr qq42.obj qq35.obj)) (qq44 : NSA.Obj.El qq42.obj → NSA.Obj.El (Row g)) (qq45 : Plot qq44) => have qq46 := (Plot.app (@Sub.legal_dim G κ C qq42) (@legal_auto _ _ _ (@instAllLegal G κ C) V qq42) :);
                    have qq47 := (Plot.app (@Sector.legal_lo G κ C qq42) (@legal_auto _ _ _ (@instAllLegal G κ C) V qq42) :); have qq48 := (Plot.app (@legal_part G κ C g qq42) (@legal_auto _ _ _ (@instAllLegal G κ C) V qq42) :);
                    have qq49 := (Plot.app (@legal_ieval_const qq42.obj qq35.obj qq43 qq42) (plot_id qq42) :); have qq50 := (Plot.app qq48 (Plot.app (Plot.asLegal qq37 qq42) qq49) :); have qq51 := (@legal_auto _ _ _
                    (@Flag.instAllLegal G κ C V) X qq42 :); have qq52 := (Plot.app qq47 (Plot.app (Plot.app qq50 qq51) qq45) :); (Plot.app qq46 qq52 :) :); have qq54 := (@plot_fun qq35 (fun i => NSA.Obj.El (Row g)) (fun i x =>
                    Scale.R G) qq5 qq24 (fun i => instLawElInternalSpaceDyn (Row g)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Sub.dim (part g (qq36 i) X i_1).lo) qq53 :); (Plot.app qq41 qq54 :)
                  have qq56 := @legal_fun (NSA.Obj.El qq3) (fun x => Scale.R G) qq5 qq24 (instLawElInternalSpaceDyn qq3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Scale.sum fun i_1 => Sub.dim (part g i X i_1).lo) qq55
                  have qq57 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El qq3) ravg (instSummatorRElReval qq31) (fun i => Scale.sum fun i_1 => Sub.dim (part g i X i_1).lo) qq56
                  have qq78 := fun (qq58 : Probe) (qq59 : NSA.Obj.El qq58.obj → NSA.Obj.El qq3) (qq60 : Plot qq59) => have qq61 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Row g) qq58 :); have qq63 := (plot_proof
                    (fun (qq62 : NSA.Obj.El qq58.obj) => qq27) :); have qq64 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Scale.legal_sum.{0} G qq58) qq61) (fun (qq62 : NSA.Obj.El qq58.obj) => qq27) qq63 :); have qq76 := (fun (qq65 : Probe)
                    (qq66 : NSA.Obj.El (Arr qq65.obj qq58.obj)) (qq67 : NSA.Obj.El qq65.obj → NSA.Obj.El (Row g)) (qq68 : Plot qq67) => have qq69 := (Plot.app (@Sub.legal_dim G κ C qq65) (@legal_auto _ _ _ (@instAllLegal G κ C) V qq65) :);
                    have qq70 := (Plot.app (@Sector.legal_lo G κ C qq65) (@legal_auto _ _ _ (@instAllLegal G κ C) V qq65) :); have qq71 := (Plot.app (@legal_part G κ C g qq65) (@legal_auto _ _ _ (@instAllLegal G κ C) V qq65) :);
                    have qq72 := (Plot.app (@legal_ieval_const qq65.obj qq58.obj qq66 qq65) (plot_id qq65) :); have qq73 := (Plot.app qq71 (Plot.app (Plot.asLegal qq60 qq65) qq72) :); have qq74 := (@legal_auto _ _ _
                    (@Flag.instAllLegal G κ C V) (X ⊓ Y) qq65 :); have qq75 := (Plot.app qq70 (Plot.app (Plot.app qq73 qq74) qq68) :); (Plot.app qq69 qq75 :) :); have qq77 := (@plot_fun qq58 (fun i => NSA.Obj.El (Row g)) (fun i x =>
                    Scale.R G) qq5 qq24 (fun i => instLawElInternalSpaceDyn (Row g)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Sub.dim (part g (qq59 i) (X ⊓ Y) i_1).lo) qq76 :); (Plot.app qq64 qq77 :)
                  have qq79 := @legal_fun (NSA.Obj.El qq3) (fun x => Scale.R G) qq5 qq24 (instLawElInternalSpaceDyn qq3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Scale.sum fun i_1 => Sub.dim (part g i
                    (X ⊓ Y) i_1).lo) qq78
                  have qq80 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El qq3) ravg (instSummatorRElReval qq31) (fun i => Scale.sum fun i_1 => Sub.dim (part g i (X ⊓ Y) i_1).lo) qq79
                  have qq81 := Sums.sub _ (Sums.mul_left _ (ht g) qq57) (Sums.mul_left _ (ht g) qq80)
                  have qq82 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq32 qq33 _ (@instSupportSupp qq3 qq31)
                  have qq83 := @Scale.instIsStrictOrderedRingR G
                  exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (Sums.mul_left _ (ht g) qq34) qq81 True.intro qqq0)); intro; 
                                (suffices qqq0 : (by rename_i qqi1; exact (∀ (i : NSA.Obj.El (Row g)), ht g * Sub.leak (part g qqi1 X i).lo (part g qqi1 Y i).lo ≤ ht g * Sub.dim (part g qqi1 X i).lo - ht g * Sub.dim (part g qqi1
                                                       (X ⊓ Y) i).lo) : Prop) from (by
                                    rename_i qqi1
                                    set_option backward.isDefEq.respectTransparency false in
                                    have qq12 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El (Row g)) (qq3 : Plot qq2) => have qq4 := (Plot.app (@Sub.legal_leak G κ C qq1) (@legal_auto _ _ _ (@instAllLegal G κ C) V qq1) :);
                                      have qq5 := (Plot.app (@Sector.legal_lo G κ C qq1) (@legal_auto _ _ _ (@instAllLegal G κ C) V qq1) :); have qq6 := (Plot.app (@legal_part G κ C g qq1) (@legal_auto _ _ _ (@instAllLegal G κ C) V qq1) :);
                                      have qq7 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Shift g)) qqi1 qq1 :); have qq8 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X qq1 :); have qq9 := (Plot.app qq5 (Plot.app (Plot.app
                                      (Plot.app qq6 qq7) qq8) qq3) :); have qq10 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Y qq1 :); have qq11 := (Plot.app qq5 (Plot.app (Plot.app (Plot.app qq6 qq7) qq10) qq3) :);
                                      (Plot.app (Plot.app qq4 qq9) qq11 :)
                                    let qq13 : (Space.{1}) := Space.witness (internalSpace Dyn)
                                    have qq14 := @legal_fun (NSA.Obj.El (Row g)) (fun x => Scale.R G) (internalSpace Dyn) qq13 (instLawElInternalSpaceDyn (Row g)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak
                                      (part g qqi1 X i).lo (part g qqi1 Y i).lo) qq12
                                    have qq15 := @instSmallRow G g
                                    have qq16 := @Scale.small_hFinite _ _ qq15
                                    let qq17 := HMeasure.count (HFinset.univ (Row g))
                                    have qq18 := @testable_sub _ (HFinset.pred (HFinset.univ (Row g))) (@Scale.Small.testable _ _ qq15)
                                    have qq19 := @Scale.instSlimSupportCountOfTestableISubPred _ _ qq18
                                    have qq20 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qq15)
                                    have qq21 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Row g)) Scale.sum (instSummatorRElReval qq17) (fun i => Sub.leak (part g qqi1 X i).lo (part g qqi1 Y i).lo) qq14
                                    have qq31 := fun (qq22 : Probe) (qq23 : NSA.Obj.El qq22.obj → NSA.Obj.El (Row g)) (qq24 : Plot qq23) => have qq25 := (Plot.app (@Sub.legal_dim G κ C qq22) (@legal_auto _ _ _
                                      (@instAllLegal G κ C) V qq22) :); have qq26 := (Plot.app (@Sector.legal_lo G κ C qq22) (@legal_auto _ _ _ (@instAllLegal G κ C) V qq22) :); have qq27 := (Plot.app (@legal_part G κ C g qq22)
                                      (@legal_auto _ _ _ (@instAllLegal G κ C) V qq22) :); have qq28 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Shift g)) qqi1 qq22 :); have qq29 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X qq22 :);
                                      have qq30 := (Plot.app (Plot.app (Plot.app qq27 qq28) qq29) qq24 :); (Plot.app qq25 (Plot.app qq26 qq30) :)
                                    have qq32 := @legal_fun (NSA.Obj.El (Row g)) (fun x => Scale.R G) (internalSpace Dyn) qq13 (instLawElInternalSpaceDyn (Row g)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.dim
                                      (part g qqi1 X i).lo) qq31
                                    have qq33 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Row g)) Scale.sum (instSummatorRElReval qq17) (fun i => Sub.dim (part g qqi1 X i).lo) qq32
                                    have qq43 := fun (qq34 : Probe) (qq35 : NSA.Obj.El qq34.obj → NSA.Obj.El (Row g)) (qq36 : Plot qq35) => have qq37 := (Plot.app (@Sub.legal_dim G κ C qq34) (@legal_auto _ _ _
                                      (@instAllLegal G κ C) V qq34) :); have qq38 := (Plot.app (@Sector.legal_lo G κ C qq34) (@legal_auto _ _ _ (@instAllLegal G κ C) V qq34) :); have qq39 := (Plot.app (@legal_part G κ C g qq34)
                                      (@legal_auto _ _ _ (@instAllLegal G κ C) V qq34) :); have qq40 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Shift g)) qqi1 qq34 :); have qq41 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V)
                                      (X ⊓ Y) qq34 :); have qq42 := (Plot.app (Plot.app (Plot.app qq39 qq40) qq41) qq36 :); (Plot.app qq37 (Plot.app qq38 qq42) :)
                                    have qq44 := @legal_fun (NSA.Obj.El (Row g)) (fun x => Scale.R G) (internalSpace Dyn) qq13 (instLawElInternalSpaceDyn (Row g)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.dim
                                      (part g qqi1 (X ⊓ Y) i).lo) qq43
                                    have qq45 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Row g)) Scale.sum (instSummatorRElReval qq17) (fun i => Sub.dim (part g qqi1 (X ⊓ Y) i).lo) qq44
                                    have qq46 := Sums.sub _ (Sums.mul_left _ (ht g) qq33) (Sums.mul_left _ (ht g) qq45)
                                    have qq47 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq19 qq20 _ (@instSupportCount (Row g) (HFinset.univ (Row g)))
                                    have qq48 := @Scale.instIsStrictOrderedRingR G
                                    exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ (Sums.mul_left _ (ht g) qq21) qq46 True.intro qqq0)); intro
    rw [lower_inf,← mul_sub]
    exact le_rfl
  have h : (g.trim X).tr - (g.trim (X ⊓ Y)).tr ≤ X.over Y := by
    unfold trim; (suffices qqq0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → min (max x g.a) (b g) - min (max (min x y) g.a) (b g) ≤ max (x - y) 0 from (by
                     set_option backward.isDefEq.respectTransparency false in
                     have qq1 := Stage.Eval.clamp (@Stage.Eval.x G κ C V X Y (stageOf X Y)) _ _ (@ma G g) (@mb G g)
                     have qq2 := Stage.Eval.inf (@Stage.Eval.x G κ C V X Y (stageOf X Y)) (@Stage.Eval.y G κ C V X Y (stageOf X Y))
                     have qq3 := Stage.Eval.tr (Stage.Eval.clamp qq2 _ _ (@ma G g) (@mb G g))
                     have qq4 := Stage.Eval.over (@Stage.Eval.x G κ C V X Y (stageOf X Y)) (@Stage.Eval.y G κ C V X Y (stageOf X Y))
                     have qq5 := Stage.le (Stage.Val.sub (Stage.Eval.tr qq1) qq3) qq4
                     exact Stage.finish _ qq5 qqq0)); intros; (set_option backward.isDefEq.respectTransparency false in
                                                               rename_i qqi1 qqi2 _ _
                                                               let qq2 := min (max qqi1 g.a) (b g) - min (max (min qqi1 qqi2) g.a) (b g)
                                                               have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               let qq4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                                               let qq5 := Tropic.Op.sub qq4 (max (min qqi1 qqi2) g.a) (min (max (min qqi1 qqi2) g.a) (b g))
                                                               let qq6 := Tropic.Op.sub qq4 qq2 (max (qqi1 - qqi2) 0)
                                                               let qq7 : (Tropic.Basis qq4) := { base := 35, env := Tropic.fork qq4 12 (Tropic.fork qq4 5 (Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => Tropic.Op.sub qq4 (max qqi1 g.a) qqi1)
                                                                                                   (Tropic.fork qq4 1 (fun h => qqi1) fun h => max qqi1 g.a)) (Tropic.fork qq4 3 (fun h => Tropic.Op.sub qq4 (max qqi1 g.a) (min (max qqi1 g.a)
                                                                                                   (b g))) (Tropic.fork qq4 4 (fun h => min (max qqi1 g.a) (b g)) fun h => Tropic.Op.sub qq4 qqi1 (min qqi1 qqi2)))) (Tropic.fork qq4 8
                                                                                                   (Tropic.fork qq4 6 (fun h => min qqi1 qqi2) (Tropic.fork qq4 7 (fun h => Tropic.Op.sub qq4 (max (min qqi1 qqi2) g.a) (min qqi1 qqi2))
                                                                                                   fun h => max (min qqi1 qqi2) g.a)) (Tropic.fork qq4 10 (Tropic.fork qq4 9 (fun h => qq5) fun h => min (max (min qqi1 qqi2) g.a) (b g))
                                                                                                   (Tropic.fork qq4 11 (fun h => qq2) fun h => Tropic.Op.sub qq4 (max (qqi1 - qqi2) 0) (Tropic.Step.zero qq4))))) (Tropic.fork qq4 18
                                                                 (Tropic.fork qq4 15 (Tropic.fork qq4 13 (fun h => Tropic.Step.zero qq4) (Tropic.fork qq4 14 (fun h => max (qqi1 - qqi2) 0) fun h => qq6)) (Tropic.fork qq4 16 (fun h =>
                                                                 Tropic.Op.sub qq4 (max qqi1 g.a) g.a) (Tropic.fork qq4 17 (fun h => g.a) fun h => Tropic.Op.sub qq4 (max (min qqi1 qqi2) g.a) g.a))) (Tropic.fork qq4 21 (Tropic.fork qq4 19
                                                                 (fun h => Tropic.Op.sub qq4 (b g) (min (max qqi1 g.a) (b g))) (Tropic.fork qq4 20 (fun h => b g) fun h => Tropic.Op.sub qq4 (b g) (min (max (min qqi1 qqi2) g.a) (b g))))
                                                                 (Tropic.fork qq4 23 (Tropic.fork qq4 22 (fun h => Tropic.Op.sub qq4 qqi2 (min qqi1 qqi2)) fun h => qqi2) (Tropic.fork qq4 24 (fun h => qqi1 - qqi2) fun h => Tropic.Op.sub qq4
                                                                 (max (qqi1 - qqi2) 0) (qqi1 - qqi2))))) }
                                                               have qq8 := Tropic.spot_intro qq4 qq7 0 (Tropic.Op.sub qq4 (max qqi1 g.a) qqi1) 35 rfl rfl
                                                               have qq9 := Tropic.spot_intro qq4 qq7 2 (max qqi1 g.a) 35 rfl rfl
                                                               have qq10 := Tropic.Lin.radd _ _ _ _ qq8 _ _ (Tropic.spot_intro qq4 qq7 1 qqi1 35 rfl rfl) _ _ qq9 (Tropic.Op.subRow qq4 (max qqi1 g.a) qqi1)
                                                               have qq11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd qq4 qq7 _ _ (@Tropic.spot_intro qq4 qq7 3 _ 35 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq7 4 _ 35 rfl rfl) _ _ qq9
                                                                 (@Tropic.Op.subRow qq4 _ _))
                                                               have qq12 := Tropic.spot_intro qq4 qq7 5 (Tropic.Op.sub qq4 qqi1 (min qqi1 qqi2)) 35 rfl rfl
                                                               have qq13 := Tropic.spot_intro qq4 qq7 6 (min qqi1 qqi2) 35 rfl rfl
                                                               have qq14 := Tropic.Lin.radd _ _ _ _ qq12 _ _ qq13 _ _ (Tropic.spot_intro qq4 qq7 1 qqi1 35 rfl rfl) (Tropic.Op.subRow qq4 qqi1 (min qqi1 qqi2))
                                                               have qq15 := Tropic.Lin.rzPlus _ _ _ qq14 _ (@Tropic.Lin.rzNeg qq4 qq7 _ (@Tropic.Lin.radd qq4 qq7 _ _ (@Tropic.spot_intro qq4 qq7 7 _ 35 rfl rfl) _ _ qq13 _ _
                                                                 (@Tropic.spot_intro qq4 qq7 8 _ 35 rfl rfl) (@Tropic.Op.subRow qq4 _ _)))
                                                               have qq16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq10 _ qq11) _ qq15
                                                               have qq17 := Tropic.spot_intro qq4 qq7 10 (min (max (min qqi1 qqi2) g.a) (b g)) 35 rfl rfl
                                                               have qq18 := Tropic.spot_intro qq4 qq7 8 (max (min qqi1 qqi2) g.a) 35 rfl rfl
                                                               have qq19 := Tropic.Op.subRow qq4 (max (min qqi1 qqi2) g.a) (min (max (min qqi1 qqi2) g.a) (b g))
                                                               have qq20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq4 qq7 9 qq5 35 rfl rfl) _ _ qq17 _ _ qq18 qq19
                                                               have qq21 := Tropic.Lin.rzPlus _ _ _ qq20 _ (@Tropic.Lin.rzNeg qq4 qq7 _ (@Tropic.Lin.radd qq4 qq7 qq2 _ (@Tropic.spot_intro qq4 qq7 11 qq2 35 rfl rfl) _ _ qq17 _ _
                                                                 (@Tropic.spot_intro qq4 qq7 4 _ 35 rfl rfl) (@Tropic.Op.subRow qq4 _ _)))
                                                               have qq22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq4 qq7 _ (@Tropic.Lin.radd qq4 qq7 _ _ (@Tropic.spot_intro qq4 qq7 12 _ 35 rfl rfl) _ _
                                                                 (@Tropic.spot_intro qq4 qq7 13 _ 35 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq7 14 _ 35 rfl rfl) (@Tropic.Op.subRow qq4 _ _))) _ (@Tropic.Lin.rzNeg qq4 qq7 _
                                                                 (@Tropic.Lin.radd qq4 qq7 qq6 _ (@Tropic.spot_intro qq4 qq7 15 qq6 35 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq7 14 _ 35 rfl rfl) qq2 _
                                                                 (@Tropic.spot_intro qq4 qq7 11 qq2 35 rfl rfl) (@Tropic.Op.subRow qq4 qq2 _)))
                                                               have qq23 := Tropic.Lin.rzPlus _ _ _ qq16 _ (Tropic.Lin.rzPlus _ _ _ qq21 _ qq22)
                                                               have qq24 := Tropic.spot_intro qq4 qq7 13 (Tropic.Step.zero qq4) 35 rfl rfl
                                                               have qq25 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero qq4)
                                                               have qq26 := Tropic.Lin.ofGood _ _ _ qq6 _ _ _ qq24 (Tropic.Step.of_zero _ _ false qq25)
                                                               have qq27 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq6 _ qq23) (Tropic.Pack.spot (Nat.pow 35 13)) qq26
                                                               have qq29 := Tropic.Lin.rzPlus _ _ _ qq11 _ (@Tropic.Lin.rzNeg qq4 qq7 _ (@Tropic.Lin.radd qq4 qq7 _ _ (@Tropic.spot_intro qq4 qq7 18 _ 35 rfl rfl) _ _
                                                                 (@Tropic.spot_intro qq4 qq7 17 _ 35 rfl rfl) _ _ qq18 (@Tropic.Op.subRow qq4 _ _)))
                                                               have qq30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq4 qq7 _ _ (@Tropic.spot_intro qq4 qq7 16 _ 35 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq7 17 _ 35 rfl rfl) _ _ qq9
                                                                 (@Tropic.Op.subRow qq4 _ _)) _ qq29
                                                               have qq31 := Tropic.Lin.rzPlus _ _ _ qq30 _ (Tropic.Lin.rzPlus _ _ _ qq21 _ qq22)
                                                               have qq32 := Tropic.spot_intro qq4 qq7 16 (Tropic.Op.sub qq4 (max qqi1 g.a) g.a) 35 rfl rfl
                                                               have qq36 := Tropic.Lin.ofGood _ _ true qq6 false _ _ (@Tropic.spot_intro qq4 qq7 3 _ 35 rfl rfl) (Tropic.Op.minX qq4 (max qqi1 g.a) (b g))
                                                               have qq37 := Tropic.Lin.ofGood _ _ true qq6 false _ _ (@Tropic.spot_intro qq4 qq7 18 _ 35 rfl rfl) (Tropic.Op.maxY qq4 (min qqi1 qqi2) g.a)
                                                               have qq38 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 3)) qq36 (Tropic.Pack.spot (Nat.pow 35 18)) qq37
                                                               have qq40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq4 qq7 _ (@Tropic.Lin.radd qq4 qq7 _ _ (@Tropic.spot_intro qq4 qq7 19 _ 35 rfl rfl) _ _
                                                                 (@Tropic.spot_intro qq4 qq7 4 _ 35 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq7 20 _ 35 rfl rfl) (@Tropic.Op.subRow qq4 _ _))) _ (@Tropic.Lin.radd qq4 qq7 _ _
                                                                 (@Tropic.spot_intro qq4 qq7 21 _ 35 rfl rfl) _ _ qq17 _ _ (@Tropic.spot_intro qq4 qq7 20 _ 35 rfl rfl) (@Tropic.Op.subRow qq4 _ _))
                                                               have qq41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq4 qq7 _ (@Tropic.Lin.radd qq4 qq7 qq2 _ (@Tropic.spot_intro qq4 qq7 11 qq2 35 rfl rfl) _ _ qq17 _ _
                                                                 (@Tropic.spot_intro qq4 qq7 4 _ 35 rfl rfl) (@Tropic.Op.subRow qq4 _ _))) _ qq22
                                                               have qq42 := Tropic.Lin.ofZero _ _ true qq6 _ (Tropic.Lin.rzPlus _ _ _ qq40 _ qq41)
                                                               have qq43 := Tropic.Lin.plus _ _ _ _ _ qq42 (Tropic.Pack.spot (Nat.pow 35 13)) qq26
                                                               have qq44 := Tropic.spot_intro qq4 qq7 21 (Tropic.Op.sub qq4 (b g) (min (max (min qqi1 qqi2) g.a) (b g))) 35 rfl rfl
                                                               have qq46 := Tropic.Op.maxY qq4 (qqi1 - qqi2) (Tropic.Step.zero qq4)
                                                               have qq47 := Tropic.Lin.ofGood _ _ true qq6 false _ _ (@Tropic.spot_intro qq4 qq7 12 _ 35 rfl rfl) qq46
                                                               have qq49 := Tropic.Lin.ofGood _ _ true qq6 false _ _ (@Tropic.spot_intro qq4 qq7 19 _ 35 rfl rfl) (Tropic.Op.minY qq4 (max qqi1 g.a) (b g))
                                                               have qq65 := Tropic.spot_intro qq4 qq7 22 (Tropic.Op.sub qq4 qqi2 (min qqi1 qqi2)) 35 rfl rfl
                                                               have qq66 := Tropic.Lin.radd _ _ _ _ qq65 _ _ qq13 _ _ (Tropic.spot_intro qq4 qq7 23 qqi2 35 rfl rfl) (Tropic.Op.subRow qq4 qqi2 (min qqi1 qqi2))
                                                               have qq67 := Tropic.Lin.rzPlus _ _ _ qq66 _ (@Tropic.Lin.rzNeg qq4 qq7 _ (@Tropic.Lin.radd qq4 qq7 _ _ (@Tropic.spot_intro qq4 qq7 7 _ 35 rfl rfl) _ _ qq13 _ _ qq18
                                                                 (@Tropic.Op.subRow qq4 _ _)))
                                                               have qq68 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq10 _ qq11) _ qq67
                                                               have qq69 := Tropic.spot_intro qq4 qq7 24 (qqi1 - qqi2) 35 rfl rfl
                                                               have qq70 := Tropic.Lin.radd _ _ _ _ qq69 _ _ (Tropic.spot_intro qq4 qq7 23 qqi2 35 rfl rfl) _ _ (Tropic.spot_intro qq4 qq7 1 qqi1 35 rfl rfl) (Tropic.Op.subRow qq4 qqi1 qqi2)
                                                               have qq71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq4 qq7 _ (@Tropic.Lin.radd qq4 qq7 _ _ (@Tropic.spot_intro qq4 qq7 25 _ 35 rfl rfl) _ _ qq69 _ _
                                                                 (@Tropic.spot_intro qq4 qq7 14 _ 35 rfl rfl) (@Tropic.Op.subRow qq4 _ _))) _ (@Tropic.Lin.rzNeg qq4 qq7 _ (@Tropic.Lin.radd qq4 qq7 qq6 _
                                                                 (Tropic.spot_intro qq4 qq7 15 qq6 35 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq7 14 _ 35 rfl rfl) qq2 _ (@Tropic.spot_intro qq4 qq7 11 qq2 35 rfl rfl)
                                                                 (@Tropic.Op.subRow qq4 qq2 _)))
                                                               have qq72 := Tropic.Lin.rzPlus _ _ _ qq21 _ (Tropic.Lin.rzPlus _ _ _ qq70 _ qq71)
                                                               have qq73 := Tropic.Lin.ofZero _ _ true qq6 _ (Tropic.Lin.rzPlus _ _ _ qq68 _ qq72)
                                                               have qq75 := Tropic.Lin.ofGood _ _ true qq6 false _ _ (@Tropic.spot_intro qq4 qq7 7 _ 35 rfl rfl) (Tropic.Op.maxX qq4 (min qqi1 qqi2) g.a)
                                                               have qq84 := Tropic.Op.maxX qq4 (qqi1 - qqi2) (Tropic.Step.zero qq4)
                                                               have qq85 := Tropic.Lin.ofGood _ _ true qq6 false _ _ (@Tropic.spot_intro qq4 qq7 25 _ 35 rfl rfl) qq84
                                                               have qq95 := fun (qq1 : ¬qq2 ≤ max (qqi1 - qqi2) 0) => have qq53 := (fun (qq51 : Tropic.Good qq4 true true qq6) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub qq4 qq2 _) qq51) :);
                                                                 have qq55 := (fun (qq39 : ¬Tropic.Good qq4 false false qq5) => have qq45 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp _ _ _ qq39) :);
                                                                 have qq48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Lin.ofGood _ _ _ qq6 _ _ _ qq44 qq45) (Tropic.Pack.spot
                                                                 (Nat.pow 35 12)) qq47 :); have qq50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 19)) qq49 _ qq48 :); (Tropic.Lin.finish qq4 qq7 true qq6 true (Tropic.Pack.spot
                                                                 (Nat.pow 35 15)) (Tropic.spot_intro qq4 qq7 15 qq6 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 20))))) (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 21)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 20))))) (Tropic.Pack.plus
                                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 35 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 13)))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot
                                                                 (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))))))) (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19))
                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.spot (Nat.pow 35 12))))) (Tropic.Lin.plus _ _ _ _ _ qq43 _ qq50) 0
                                                                 (@Tropic.checked qq4 qq7 _ 35 rfl rfl) qq53 :) :); have qq56 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq55) :);
                                                                 have qq57 := (Tropic.Lin.ofGood _ _ _ qq6 _ _ _ (Tropic.spot_intro qq4 qq7 9 qq5 35 rfl rfl) qq56 :); have qq58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 35 9))) qq57 (Tropic.Pack.spot (Nat.pow 35 12)) qq47 :); have qq61 := (fun (qq28 : ¬Tropic.Good qq4 false false (Tropic.Op.sub qq4 (max qqi1 g.a) qqi1)) =>
                                                                 have qq33 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp qq4 qqi1 g.a qq28) :); have qq34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 13)) qq26
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Lin.ofGood _ _ _ qq6 _ _ _ qq32 qq33) :); have qq35 := (Tropic.Lin.plus _ _ _ _ _
                                                                 (Tropic.Lin.ofZero _ _ true qq6 _ qq31) _ qq34 :); have qq59 := (Tropic.Lin.plus _ _ _ _ _ qq35 _ (Tropic.Lin.plus _ _ _ _ _ qq38 _ qq58) :);
                                                                 (Tropic.Lin.finish qq4 qq7 true qq6 true (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.spot_intro qq4 qq7 15 qq6 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 4)))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.Pack.spot
                                                                 (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                 (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                 (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14)))))
                                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 35 11)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                 (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.spot
                                                                 (Nat.pow 35 12))))) qq59 0 (@Tropic.checked qq4 qq7 _ 35 rfl rfl) qq53 :) :); have qq62 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq61) :);
                                                                 have qq63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Lin.ofGood _ _ _ qq6 _ _ _ qq8 qq62) (Tropic.Pack.spot
                                                                 (Nat.pow 35 3)) qq36 :); have qq80 := (fun (qq78 : Tropic.Good qq4 false false qq6) => have qq79 := (@Iff.mpr _ (Tropic.Good qq4 true true qq6) (Tropic.Op.leSub qq4 qq2 (max
                                                                 (qqi1 - qqi2) 0)) (Tropic.Step.of_zero _ _ true qq78) :); (qq1 qq79 :) :); have qq82 := (fun (qq77 : Tropic.Cmp qq4 (Tropic.Step.two qq4) qq6 qq5) =>
                                                                 Tropic.Step.cmp_link _ _ _ _ qq77 qq80 (Classical.byContradiction qq55) :); have qq83 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                 (Tropic.spot_intro qq4 qq7 9 qq5 35 rfl rfl) qq82 :); have qq86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) qq83 (Tropic.Pack.spot
                                                                 (Nat.pow 35 25)) qq85 :); have qq89 := (fun (qq64 : ¬Tropic.Good qq4 false false (Tropic.Op.sub qq4 qqi1 (min qqi1 qqi2))) => have qq74 := (Tropic.Step.of_zero _ _ true
                                                                 (Tropic.Op.minComp qq4 qqi1 qqi2 qq64) :); have qq76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22)))
                                                                 (Tropic.Lin.ofGood _ _ _ qq6 _ _ _ qq65 qq74) (Tropic.Pack.spot (Nat.pow 35 7)) qq75 :); have qq87 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq73 _ qq63) _
                                                                 (Tropic.Lin.plus _ _ _ _ _ qq76 _ qq86) :); (Tropic.Lin.finish qq4 qq7 true qq6 true (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.spot_intro qq4 qq7 15 qq6 35 rfl rfl)
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0))
                                                                 (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                 (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                 (Tropic.Pack.spot (Nat.pow 35 22)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))))) (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 35 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 35 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 24)) (Tropic.Pack.spot (Nat.pow 35 23)))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 25))
                                                                 (Tropic.Pack.spot (Nat.pow 35 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                 (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 35 0))) (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22))) (Tropic.Pack.spot
                                                                 (Nat.pow 35 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.spot (Nat.pow 35 25))))) qq87 0
                                                                 (@Tropic.checked qq4 qq7 _ 35 rfl rfl) qq53 :) :); have qq90 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq89) :); have qq91 := (Tropic.Lin.plus _ _ _ _
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Lin.ofGood _ _ _ qq6 _ _ _ qq12 qq90) (Tropic.Pack.spot (Nat.pow 35 7)) qq75 :);
                                                                 have qq92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) qq83 (Tropic.Pack.spot (Nat.pow 35 12)) qq47 :);
                                                                 have qq93 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq27 _ qq63) _ (Tropic.Lin.plus _ _ _ _ _ qq91 _ qq92) :);
                                                                 (Tropic.Lin.finish qq4 qq7 true qq6 true (Tropic.Pack.spot (Nat.pow 35 15)) (@Tropic.spot_intro _ _ 15 _ 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot
                                                                    (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5))
                                                                    (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                    (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.swap
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))))
                                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 35 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 14)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))))))) (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))
                                                                    (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.spot (Nat.pow 35 7)))
                                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.spot (Nat.pow 35 12))))) qq93 0 (@Tropic.checked qq4 qq7 _ 35 rfl rfl) qq53 :)
                                                               exact Classical.byContradiction qq95)
  unfold q
  linarith only [h,(abs_le.mp (g.lo_volume X)).2,(abs_le.mp (g.lo_volume (X ⊓ Y))).1]

theorem hi_leak :
    g.ht * ravg (fun p => Scale.sum (fun i =>
      (g.part p X i).hi.leak (g.part p Y i).hi)) ≤
      X.over Y + 2 * g.err * V.dim := by
  apply le_trans _ (g.lo_leak X Y)
  (suffices q0 : ∀ (i : NSA.Obj.El (Shift g)), (ht g * Scale.sum fun i_1 => Sub.leak (part g i X i_1).hi (part g i Y i_1).hi) ≤ ht g * Scale.sum fun i_1 => Sub.leak (part g i X i_1).lo (part g i Y i_1).lo from (by
      set_option backward.isDefEq.respectTransparency false in
      let q3 := Shift g
      let q5 : (Space.{1}) := internalSpace Dyn
      let q24 := Space.witness q5
      have q26 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Row g) q1 :); have q8 := (fun (q7 : NSA.Obj.El q1.obj) =>
        @instSmallRow G g :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Scale.legal_sum.{0} G q1) q6) q8 (plot_proof q8) :); have q23 := (fun (q10 : Probe) (q11 : NSA.Obj.El (Arr q10.obj q1.obj))
        (q12 : NSA.Obj.El q10.obj → NSA.Obj.El (Row g)) (q13 : Plot q12) => have q14 := (Plot.app (@Sub.legal_leak G κ C q10) (@legal_auto _ _ _ (@instAllLegal G κ C) V q10) :); have q15 := (Plot.app (@Sector.legal_hi G κ C q10)
        (@legal_auto _ _ _ (@instAllLegal G κ C) V q10) :); have q16 := (Plot.app (@legal_part G κ C g q10) (@legal_auto _ _ _ (@instAllLegal G κ C) V q10) :); have q17 := (Plot.app (@legal_ieval_const q10.obj q1.obj q11 q10)
        (plot_id q10) :); have q18 := (Plot.app q16 (Plot.app (Plot.asLegal q4 q10) q17) :); have q19 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X q10 :); have q20 := (Plot.app q14 (Plot.app q15 (Plot.app
        (Plot.app q18 q19) q13)) :); have q21 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Y q10 :); (Plot.app q20 (Plot.app q15 (Plot.app (Plot.app q18 q21) q13)) :) :); have q25 := (@plot_fun q1 (fun i => NSA.Obj.El (Row g))
        (fun i x => Scale.R G) q5 q24 (fun i => instLawElInternalSpaceDyn (Row g)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Sub.leak (part g (q2 i) X i_1).hi (part g (q2 i) Y i_1).hi) q23 :); (Plot.app q9 q25 :)
      have q27 := @instSmallRow G g
      have q28 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q24 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Scale.sum fun i_1 => Sub.leak (part g i X i_1).hi (part g i Y i_1).hi) q26
      have q29 := instHFiniteHFin g.k
      have q30 := @instNonemptyElShift G g
      let q31 := HDist.measure (HDist.unif q3)
      have q32 := @HMeasure.slim_of_testable _ q31 (@Scale.Small.testable _ _ (@instSmallShift G g))
      have q33 := @instModMassMeasure q3 G (HDist.unif q3)
      have q34 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q31) (fun i => Scale.sum fun i_1 => Sub.leak (part g i X i_1).hi (part g i Y i_1).hi) q28
      have q57 := fun (q35 : Probe) (q36 : NSA.Obj.El q35.obj → NSA.Obj.El q3) (q37 : Plot q36) => have q38 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Row g) q35 :); have q40 := (plot_proof (fun
        (q39 : NSA.Obj.El q35.obj) => q27) :); have q41 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Scale.legal_sum.{0} G q35) q38) (fun (q39 : NSA.Obj.El q35.obj) => q27) q40 :); have q55 := (fun (q42 : Probe) (q43 : NSA.Obj.El
        (Arr q42.obj q35.obj)) (q44 : NSA.Obj.El q42.obj → NSA.Obj.El (Row g)) (q45 : Plot q44) => have q46 := (Plot.app (@Sub.legal_leak G κ C q42) (@legal_auto _ _ _ (@instAllLegal G κ C) V q42) :); have q47 := (Plot.app
        (@Sector.legal_lo G κ C q42) (@legal_auto _ _ _ (@instAllLegal G κ C) V q42) :); have q48 := (Plot.app (@legal_part G κ C g q42) (@legal_auto _ _ _ (@instAllLegal G κ C) V q42) :); have q49 := (Plot.app
        (@legal_ieval_const q42.obj q35.obj q43 q42) (plot_id q42) :); have q50 := (Plot.app q48 (Plot.app (Plot.asLegal q37 q42) q49) :); have q51 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X q42 :); have q52 := (Plot.app q46
        (Plot.app q47 (Plot.app (Plot.app q50 q51) q45)) :); have q53 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Y q42 :); (Plot.app q52 (Plot.app q47 (Plot.app (Plot.app q50 q53) q45)) :) :); have q56 := (@plot_fun q35 (fun i =>
        NSA.Obj.El (Row g)) (fun i x => Scale.R G) q5 q24 (fun i => instLawElInternalSpaceDyn (Row g)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Sub.leak (part g (q36 i) X i_1).lo (part g (q36 i) Y i_1).lo) q55 :);
        (Plot.app q41 q56 :)
      have q58 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q24 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Scale.sum fun i_1 => Sub.leak (part g i X i_1).lo (part g i Y i_1).lo) q57
      have q59 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q31) (fun i => Scale.sum fun i_1 => Sub.leak (part g i X i_1).lo (part g i Y i_1).lo) q58
      have q60 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q32 q33 _ (@instSupportSupp q3 q31)
      have q61 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (Sums.mul_left _ (ht g) q34) (Sums.mul_left _ (ht g) q59) True.intro q0)); intro p
  apply mul_le_mul_of_nonneg_left _ g.ht_nn
  let f j := ((g.slices p X).U j).leak ((g.slices p Y).U j)
  have h : f (g.n+1) - f 0 = 0 := by simp [f,Slices.stop,Slices.start]
  rw [← sub_nonneg, ← h,← (show Legal f by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sub.legal_leak J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Plot.app (Slices.legal_U J) (legal_auto V J)) (legal_auto
                                             (g.n + 1) J)) (legal_auto (slices g p X) J)) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Plot.app (Slices.legal_U J) (legal_auto V J)) (legal_auto (g.n + 1) J)) (legal_auto
    (slices g p Y) J)) ‹Plot x›)).sum_step]
  (suffices q0 : ∀ (i : NSA.Obj.El (HFin (g.n + 1))), f (hval i + 1) - f (hval i) ≤ Sub.leak (part g p X i).lo (part g p Y i).lo - Sub.leak (part g p X i).hi (part g p Y i).hi from (by
      set_option backward.isDefEq.respectTransparency false in
      let q3 := g.n + 1
      let q4 := HFin q3
      have q16 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
      have q28 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q4) (q5 : Plot q2) => have q6 := (Plot.app (@Sub.legal_leak G κ C q1) (@legal_auto _ _ _ (@instAllLegal G κ C) V q1) :); have q7 := (Plot.app (@Slices.legal_U G κ C q1)
        (@legal_auto _ _ _ (@instAllLegal G κ C) V q1) :); have q8 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) q3 q1 :); have q9 := (@legal_auto _ _ _ (@Slices.instAllLegal G κ C V q3) (slices g p X) q1 :); have q12 := (fun
        (q10 : NSA.Obj.El q1.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (q2 q10)) 1 :); have q13 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q1 :); have q15 := (fun (q14 : NSA.Obj.El q1.obj) =>
        @hval._proof_1 q3 (q2 q14) :); have q17 := (@legal_auto _ _ _ q16 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q3) q1 :); have q18 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q17 q5 :);
        have q19 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q2 i)) q13 (@Transfer.Prog.plot_read _ _ _ _ _ _ q15 q18) :); have q20 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q1 :);
        have q21 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q12 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q19 q20) :); have q22 := (Plot.app q6 (Plot.app (Plot.app (Plot.app q7 q8) q9) q21) :); have q23 := (@legal_auto _ _ _
        (@Slices.instAllLegal G κ C V q3) (slices g p Y) q1 :); have q24 := (Plot.app q22 (Plot.app (Plot.app (Plot.app q7 q8) q23) q21) :); have q25 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q7 q8) q23) (fun i => hval (q2 i))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q15 q18) :); have q26 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q7 q8) q9) (fun i => hval (q2 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q15 q18) :);
        (Plot.app (Plot.app (@Scale.legal_sub G q1) q24) (Plot.app (Plot.app q6 q26) q25) :)
      let q29 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q30 := @legal_fun (NSA.Obj.El q4) (fun x => Scale.R G) (internalSpace Dyn) q29 (instLawElInternalSpaceDyn q4) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f (hval i + 1) - f (hval i)) q28
      have q31 := @instSmallRow G g
      have q32 := @Scale.small_hFinite _ _ q31
      let q33 := HMeasure.count (HFinset.univ q4)
      have q34 := @testable_sub _ (HFinset.pred (HFinset.univ q4)) (@Scale.Small.testable _ _ q31)
      have q35 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q34
      have q36 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q31)
      have q37 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q4) Scale.sum (instSummatorRElReval q33) (fun i => f (hval i + 1) - f (hval i)) q30
      have q49 := fun (q38 : Probe) (q39 : NSA.Obj.El q38.obj → NSA.Obj.El q4) (q40 : Plot q39) => have q41 := (Plot.app (@Sub.legal_leak G κ C q38) (@legal_auto _ _ _ (@instAllLegal G κ C) V q38) :); have q42 := (Plot.app
        (@Sector.legal_lo G κ C q38) (@legal_auto _ _ _ (@instAllLegal G κ C) V q38) :); have q43 := (Plot.app (@legal_part G κ C g q38) (@legal_auto _ _ _ (@instAllLegal G κ C) V q38) :); have q44 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (Shift g)) p q38 :); have q45 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X q38 :); have q46 := (Plot.app q42 (Plot.app (Plot.app (Plot.app q43 q44) q45) q40) :); have q47 := (@legal_auto _ _ _
        (@Flag.instAllLegal G κ C V) Y q38 :); have q48 := (Plot.app q42 (Plot.app (Plot.app (Plot.app q43 q44) q47) q40) :); (Plot.app (Plot.app q41 q46) q48 :)
      have q50 := @legal_fun (NSA.Obj.El q4) (fun x => Scale.R G) (internalSpace Dyn) q29 (instLawElInternalSpaceDyn q4) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak (part g p X i).lo (part g p Y i).lo) q49
      have q51 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q4) Scale.sum (instSummatorRElReval q33) (fun i => Sub.leak (part g p X i).lo (part g p Y i).lo) q50
      have q63 := fun (q52 : Probe) (q53 : NSA.Obj.El q52.obj → NSA.Obj.El q4) (q54 : Plot q53) => have q55 := (Plot.app (@Sub.legal_leak G κ C q52) (@legal_auto _ _ _ (@instAllLegal G κ C) V q52) :); have q56 := (Plot.app
        (@Sector.legal_hi G κ C q52) (@legal_auto _ _ _ (@instAllLegal G κ C) V q52) :); have q57 := (Plot.app (@legal_part G κ C g q52) (@legal_auto _ _ _ (@instAllLegal G κ C) V q52) :); have q58 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (Shift g)) p q52 :); have q59 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X q52 :); have q60 := (Plot.app q56 (Plot.app (Plot.app (Plot.app q57 q58) q59) q54) :); have q61 := (@legal_auto _ _ _
        (@Flag.instAllLegal G κ C V) Y q52 :); have q62 := (Plot.app q56 (Plot.app (Plot.app (Plot.app q57 q58) q61) q54) :); (Plot.app (Plot.app q55 q60) q62 :)
      have q64 := @legal_fun (NSA.Obj.El q4) (fun x => Scale.R G) (internalSpace Dyn) q29 (instLawElInternalSpaceDyn q4) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak (part g p X i).hi (part g p Y i).hi) q63
      have q65 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q4) Scale.sum (instSummatorRElReval q33) (fun i => Sub.leak (part g p X i).hi (part g p Y i).hi) q64
      have q66 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q35 q36 _ (@instSupportCount q4 (HFinset.univ q4))
      have q67 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ q37 (Sums.sub _ q51 q65) True.intro q0)); intro; exact le_rfl

end Bins
end OAI.NumberTheory.RankCircuits.HX.Obj
