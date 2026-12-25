-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Dense.Cursor

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
set_option synthInstance.maxSize 4096

namespace Params
variable (z : Params)

def parcelNo (i : ℕˢ) := z.natMat (base z.n ^ i)

set_option maxHeartbeats 4000000 in
lemma parcel_pass {k : ℕˢ} (wk : z.Width k) (i : HFin k) :
    z.Pass 1 k (z.parcelNo (hval i)) := by
  have : (1:ℝˢ) + hval i ≤ k := by
    (suffices q0 : ∀ {x5 : ℕ}, ∀ (x6 : Fin x5), @LE.le ℝ _ (1 + Nat.cast x6.val) (Nat.cast x5) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q9 := @instAddHy._proof_1 ℝ Real.instAdd 1 (hnatCast (hval i))
        have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q24 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i))) (q8 : Rep q6.stage i q7) => have q10 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q6.stage) (@Transfer.tr_std q6.stage ℝ 1) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q6.run i))
          (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin k) _ i _ q7 q11 q8 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 k i) _ q12 :);
          have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 i).val) (@Transfer.Prog.models_empty q6.stage) q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast
          (hval i)) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hval i)) _ (fun i => Nat.cast (q7 i).val) q10 q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (1 + hnatCast
          (hval i)) _ (fun i => 1 + Nat.cast (q7 i).val) (@Transfer.Prog.models_empty q6.stage) (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q16) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast k) _ q11 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast k) _ (fun i => Nat.cast (q2 (q6.run i))) q17 q18 :); have q20 := (Transfer.Prog.tr_readProp _
          (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q19 :); have q22 := (fun (q21 : ShelfModel.Sample) => @q0 (q2 (q6.run q21)) (q7 q21) :); (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q20 q22) :) :); (Transfer.discharge _ _
          (HFin k) _ _ q5 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q25 :)
        exact Transfer.doneClose _ _ q27); clear k wk i; intro k i); rw [add_comm]; exact_mod_cast i.isLt
  exact z.pass_nat (by (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                        let q4 := Tropic.Step.one q3
                        let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                        have q9 := fun (q7 : ¬Tropic.Good q3 true false q4) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q7)
                        have q12 := @Iff.mp _ (¬Tropic.Cmp q3 (Tropic.Step.two q3) (Scale.v z.G) q4) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                        have q13 := Tropic.Step.cmp_link q3 (Scale.v z.sharp) (Scale.v z.G) q4 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q12)
                        have q15 := fun (q1 : ¬Width z 1) => have q11 := (fun (q6 : Tropic.Cmp q3 (Scale.v (d z)) q4 q4) => have q10 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (Scale.Mod (d z) 1)
                          (Classical.byContradiction q9) q6 :); (q1 q10 :) :); have q14 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q11 q13 _
                          (Tropic.Mag.zero q3 q5 (Scale.v (d z))) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q14 :)
                        exact Classical.byContradiction q15)) wk (by (set_option backward.isDefEq.respectTransparency false in
                                                                      let q2 := z.toSettings
                                                                      let q3 := logSize z (base q2.n ^ hval i)
                                                                      let q4 := 1 + q3
                                                                      let q5 : (Hy ℝ) := hnatCast k
                                                                      have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                      let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                      let q8 := Tropic.Step.one q7
                                                                      let q9 := q4 - q5
                                                                      let q10 := max q9 0
                                                                      let q11 := Tropic.Step.zero q7
                                                                      let q12 := Tropic.Op.sub q7 q10 q11
                                                                      let q13 := Tropic.Op.sub q7 (hlog (hnatCast (base q2.n ^ hval i)) / hnatCast q2.n) (hnatCast (hval i))
                                                                      let q14 : (NSA.Obj.El (fixed ℝ)) := 1 + hnatCast (hval i)
                                                                      let q15 := Tropic.Op.sub q7 q14 q5
                                                                      let q16 : (Tropic.Basis q7) := { base := 27, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => hlog (hnatCast
                                                                                                         (base q2.n ^ hval i)) / hnatCast q2.n) fun h => q4)) (Tropic.fork q7 3 (fun h => q9) (Tropic.fork q7 4 (fun h => q5) fun h =>
                                                                                                         Tropic.Op.sub q7 q10 q9))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q10) (Tropic.fork q7 7 (fun h => q12) fun h => q11))
                                                                        (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q13) fun h => hnatCast (hval i)) (Tropic.fork q7 11 (fun h => q14) fun h => q15))) }
                                                                      have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q16 3 q9 27 rfl rfl) _ _ (Tropic.spot_intro q7 q16 4 q5 27 rfl rfl) _ _
                                                                        (Tropic.spot_intro q7 q16 2 q4 27 rfl rfl) (Tropic.Op.subRow q7 q4 q5)
                                                                      have q18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q16 5 _ 27 rfl rfl) _ _ (Tropic.spot_intro q7 q16 3 q9 27 rfl rfl) _ _
                                                                        (Tropic.spot_intro q7 q16 6 q10 27 rfl rfl) (Tropic.Op.subRow q7 q10 q9)
                                                                      have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q18
                                                                      have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q16 0 q8 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 1 _ 27 rfl rfl) _ _
                                                                        (Tropic.spot_intro q7 q16 2 q4 27 rfl rfl) rfl
                                                                      have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 q12 _ (@Tropic.spot_intro q7 q16 7 q12 27 rfl rfl) q11 _
                                                                        (@Tropic.spot_intro q7 q16 8 q11 27 rfl rfl) q10 _ (Tropic.spot_intro q7 q16 6 q10 27 rfl rfl) (@Tropic.Op.subRow q7 q10 q11))) _ (@Tropic.Lin.radd q7 q16 q13 _
                                                                        (@Tropic.spot_intro q7 q16 9 q13 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 10 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 1 _ 27 rfl rfl) (@Tropic.Op.subRow q7 _ _))
                                                                      have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q16 12 q15 27 rfl rfl) _ _ (Tropic.spot_intro q7 q16 4 q5 27 rfl rfl) _ _
                                                                        (Tropic.spot_intro q7 q16 11 q14 27 rfl rfl) (Tropic.Op.subRow q7 q14 q5)
                                                                      have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 q8 _ (Tropic.spot_intro q7 q16 0 q8 27 rfl rfl) _ _
                                                                        (@Tropic.spot_intro q7 q16 10 _ 27 rfl rfl) q14 _ (@Tropic.spot_intro q7 q16 11 q14 27 rfl rfl) rfl)) _ q22
                                                                      have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q20 _ q19) _ (Tropic.Lin.rzPlus _ _ _ q21 _ q23)
                                                                      have q25 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11)
                                                                      have q26 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q7 q16 8 q11 27 rfl rfl) q25
                                                                      have q27 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q24) (Tropic.Pack.spot (Nat.pow 27 8)) q26
                                                                      have q29 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 q12 _ (@Tropic.spot_intro q7 q16 7 q12 27 rfl rfl) q11 _
                                                                        (Tropic.spot_intro q7 q16 8 q11 27 rfl rfl) q10 _ (Tropic.spot_intro q7 q16 6 q10 27 rfl rfl) (@Tropic.Op.subRow q7 q10 q11)))
                                                                      have q30 := Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q7 q16 8 q11 27 rfl rfl) rfl
                                                                      have q35 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q2.bar q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                      have q36 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q2.bar q8 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q35)
                                                                      have q42 := @Iff.mp (q3 ≤ hnatCast (hval i)) (Tropic.Good q7 true true q13) (@Tropic.Op.leSub q7 _ _) (base_pow_le z (hval i))
                                                                      have q43 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q7 q16 9 q13 27 rfl rfl) q42
                                                                      have q44 := @Iff.mp _ (Tropic.Good q7 true true q15) (Tropic.Op.leSub q7 q14 q5) this
                                                                      have q45 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q7 q16 12 q15 27 rfl rfl) q44
                                                                      have q46 := Tropic.Lin.plus q7 q16 true q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) q45
                                                                      have q55 := fun (q1 : ¬AlmostLE (Scale.v q2.sharp) q4 q5) => have q34 := (fun (q33 : ¬Tropic.Cmp q7 (Scale.v q2.sharp) q8 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q33) :);
                                                                        have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q36 :); have q39 := (fun (q28 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q10 q9)) =>
                                                                        have q31 := (Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q7 q16 7 q12 27 rfl rfl) (Tropic.Op.maxComp q7 q9 q11 q28) :);
                                                                        have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 8)) q30 (Tropic.Pack.spot (Nat.pow 27 7)) q31 :); (Tropic.Lin.finish q7 q16 false q10 false
                                                                        (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.spot_intro q7 q16 6 q10 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                        (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8))
                                                                        (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q32) 0 (@Tropic.checked q7 q16 _ 27 rfl rfl) q37 :) :); have q40 := (Tropic.Step.of_zero _ _ true
                                                                        (Classical.byContradiction q39) :); have q41 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q7 q16 5 _ 27 rfl rfl) q40 :);
                                                                        have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q41 _ q46 :); have q53 := (fun (q48 : Tropic.Good q7 true true q12) =>
                                                                        have q49 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxY q7 q9 q11) q48 :); have q50 := (Tropic.Lin.ofGood _ _ false q10 false _ _
                                                                        (Tropic.spot_intro q7 q16 7 q12 27 rfl rfl) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 8)) q30 (Tropic.Pack.spot (Nat.pow 27 7)) q50 :);
                                                                        (Tropic.Lin.finish q7 q16 false q10 false (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.spot_intro q7 q16 6 q10 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q51) 0
                                                                        (@Tropic.checked q7 q16 _ 27 rfl rfl) q37 :) :); (Tropic.Lin.finish q7 q16 true q12 true (Tropic.Pack.spot (Nat.pow 27 7)) (@Tropic.spot_intro _ _ 7 _ 27 rfl rfl)
                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                            (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                            (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                            (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))
                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 3)))
                                                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 8)))
                                                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                            (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))))
                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
                                                                                                                            (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))) (Tropic.Pack.plus
                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap
                                                                                                                            (Tropic.Pack.spot (Nat.pow 27 11))))))) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                            (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))
                                                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q47) 0
                                                                                                                            (@Tropic.checked q7 q16 _ 27 rfl rfl) q53 :)
                                                                      exact Classical.byContradiction q55))

end Params
namespace Plates
variable {plain : Bool} (z : Plates plain)

/-- Pack digits into an integer width. -/
def parcel (k : ℕˢ) [z.G.Small (HFin k)] : (z.V 1).pow (HFin k) ⟶ₕ z.V k :=
  Hom.copi fun i => z.vx 1 k (z.parcelNo (hval i))
lemma legal_parcel : Legal z.parcel := by unfold parcel; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_copi J_1) (Transfer.Prog.plot_readType
                                            ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                            (legal_ieval_const r J_1) (plot_id J_1)))))) (plot_proof fun i => x_1 i)) (Plot.app (Sheets.legal_V z.toSheets J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2)
                                            (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))) (plot_fun
                                            fun J_2 r_1 x_2 a => legal_auto (Sheets.V z.toSheets 1) J_2)) (plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (legal_vx z J_2) (legal_auto 1 J_2)) (Transfer.Prog.plot_read
  ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
  (legal_ieval_const r_1 J_2) (plot_id J_2))))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun ρ =>
  Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ => ρ.1.2 • ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (Transfer.Prog.plot_push
  ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => ρ.1.1.2.K) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
  ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) z.L) z.L) J_2) (Transfer.Prog.plot_read
  ((_ : (_ : PUnit.{1}) × StationField) × ℕ) (fun ρ => ρ.1.2.K) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
  (fixed StationField) Transfer.Prog.empty z.k) J_2) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 ^ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (base z.n)) J_2) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ =>
  Fin ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
  (plot_id J_2))))) ‹Plot x_2›))))))) (legal_auto 1 J_2))))

end Plates

namespace Marquee
variable {z : Plates true} (m : Marquee z) {s : Obs z.G} {x y : ℝˢ}
variable (U : (z.V 1).Sub)

/-- Restriction to any width. -/
abbrev reach (x : ℝˢ) := z.restrict (m.spread U).zone x

lemma legal_reach : Legal m.reach := by unfold reach; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Sheets.legal_restrict z.toSheets J_1) (Plot.app (Plot.app (Sub.legal_zone J_1) (legal_auto
                                          (hub m) J_1)) (Plot.app (legal_spread m J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) ‹Plot x_1›

lemma mem_reach (a : (z.V x).El s) : a ∈ₕ m.reach U x ↔ m.enter x a ∈ₕ m.spread U := by
  rw [← El.raw_sub_mem, ← El.raw_sub_mem (x := m.enter x a),raw_enter]
  simp [reach, Sheets.restrict, Obj.hull]
  exact fun _ => a.raw_num

lemma head_width {k : ℕˢ} (wk : z.Width k) : k < m.W := by
  suffices (k : ℝˢ) < m.W by exact_mod_cast this
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast m.W
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := z.toSettings
   let q7 := Scale.v q6.G
   let q8 := Tropic.Step.one q4
   have q9 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q7 q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
   have q10 := Tropic.Step.cmp_link q4 (Scale.v q6.sharp) q7 q8 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
   let q14 := Tropic.Op.sub q4 q2 (hnatCast k)
   let q16 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q2) (Tropic.fork q4 2 (fun h => hnatCast k) fun h => q14) }
   have q18 := Tropic.spot_intro q4 q16 2 (hnatCast k) 7 rfl rfl
   let q24 := Scale.v (Params.d z.toParams)
   have q25 := @Iff.mp _ (¬Tropic.Cmp q4 q24 q2 q8) (@Iff.refl _) (Canopy.large (@canopy z m))
   have q26 := fun (q22 : Tropic.Good q4 true true q2) => have q23 := (Tropic.Step.sign_zero q4 q2 (trop_hnatCast m.W) q22 :); (Tropic.Step.cmp_z _ _ _ _ q25 q23 :)
   have q32 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q34 := fun (q1 : ¬hnatCast k < q2) => have q13 := (fun (q12 : ¬Tropic.Op.le q4 q2 (hnatCast k)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ q2) q12) :); have q15 := (@Iff.mp _ (Tropic.Good q4 true true q14) (Tropic.Op.leSub q4 q2
     (hnatCast k)) (Classical.byContradiction q13) :); have q17 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q4 q16 3 q14 7 rfl rfl) q15 :); have q28 := (fun (q11 : ¬Tropic.Cmp q4 q5 q2 (hnatCast k)) =>
     have q19 := (Tropic.Lin.ofSmall q4 q16 true q2 true (hnatCast k) (Tropic.Pack.spot (Nat.pow 7 2)) q18 q11 :); have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q19 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 3))) q17 :); have q21 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q2 _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) q2 _
     (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q4 q2 _))) _ q20 :); (Tropic.Lin.finish q4 q16 true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 3))))) q21 0 (@Tropic.checked q4 q16 _ 7 rfl rfl) q26 :) :); have q29 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q25) :);
     have q30 := (Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q4 q16 0 q8 7 rfl rfl) (And.right wk) q29 (Tropic.Mag.rootMark q4 q24) :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 1 q2 7 rfl rfl) _ _ q18
     (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.twoMark q4 q24) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 0 q8 7 rfl rfl) _ _
     (Tropic.spot_intro q4 q16 1 q2 7 rfl rfl) q25 q10 _ (Tropic.Mag.plus _ _ _ _ q30 _ q31) q32 :); (Tropic.Mag.finish _ _ q33 :)
   exact Classical.byContradiction q34)

lemma big : 1 < m.W := m.head_width (by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 := z.toParams
                                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                    let q5 := Tropic.Step.one q4
                                                    have q6 := Tropic.spot_intro q4 ({ base := 3, env := fun h => q5 }) 0 q5 3 rfl rfl
                                                    have q10 := fun (q8 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q8)
                                                    let q13 := q2.toSettings
                                                    have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) (Scale.v q13.G) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                    have q15 := Tropic.Step.cmp_link q4 (Scale.v q13.sharp) (Scale.v q13.G) q5 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q14)
                                                    have q16 := Tropic.Mag.zero q4 ({ base := 3, env := fun h => q5 }) (Scale.v (Params.d q2))
                                                    have q17 := Tropic.checked q4 ({ base := 3, env := fun h => q5 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 3 0)))) Tropic.Pack.zero) 3 rfl rfl
                                                    have q19 := fun (q1 : ¬Params.Width q2 1) => have q12 := (fun (q7 : Tropic.Cmp q4 (Scale.v (Params.d q2)) q5 q5) => have q11 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (Scale.Mod
                                                      (Params.d q2) 1) (Classical.byContradiction q10) q7 :); (q1 q11 :) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q6 q12 q15 _ q16 q17 :); (Tropic.Mag.finish _ _ q18 :)
                                                    exact Classical.byContradiction q19))

variable [SectionPage z]

set_option maxHeartbeats 4000000 in
/-- Extract a single digit. -/
lemma ear {i} (hi : i < m.W) :
    ∃ f : m.hub ⟶ₕ z.V 1,
    f.image (m.spread U) ≤ U ∧
    ∀ (j) (a : (z.V 1).El ⊤), f (m.bar j a) = if i = j then a else 0 := by
  obtain ⟨p,rfl⟩ : ∃ p : HFin m.W, hval p = i := by
    (suffices q0 : ∀ {i : ℕ} (capture : ℕ), i < capture → ∃ (p : Fin capture), p.val = i from (by
        set_option backward.isDefEq.respectTransparency false in
        have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q24 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 m.W q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m.W _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
          have q23 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q19 := (fun (q11 : NSA.Obj.El (HFin m.W)) (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → Fin (q4 (q9.run
          (q12.run i)))) (q14 : Rep q12.stage q11 q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m.W _ (fun i => q4 (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx
          (Rep.reidx q5 q9) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin m.W) _ q11 _ q13 q15 q14 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 m.W q11) _ q16 :); (Transfer.tr_eq _ _
          (hval q11) _ _ _ q17 (Rep.reidx (Rep.reidx q3 q9) q12) :) :); have q20 := (Transfer.tr_ex (HFin m.W) _ (fun p => hval p = i) (fun i p => p.val = q2 (q9.run i)) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ m.W q4 q5 q9))) q19 :); have q22 := (Transfer.finish _ _ q20 (fun (q21 : ShelfModel.Sample) => q0 _ (q10 q21)) :); (Transfer.doneBase q9.stage _ q22 :) :);
          (Transfer.dischargeProof _ _ _ hi _ q8 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :)
        exact Transfer.doneClose _ _ q28); clear i hi; intro i capture hi); exact ⟨⟨i,hi⟩,rfl⟩
  refine ⟨(Hom.eval _ p).comp (m.digits.inv m.digits_fill), Hom.image_le_iff.mpr ?_,?_⟩
  · intro a ha
    obtain ⟨a,rfl⟩ := m.digits_fill.2 a
    simpa using (m.mem_spread U a).mp ha p
  intro j a
  rcases lt_or_ge j m.W with h | h
  · obtain ⟨q,rfl⟩ : ∃ q : HFin m.W, hval q = j := by
      (suffices q0 : ∀ (x10 : ℕ), ∀ (capture : ℕ), (@LT.lt ℕ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLT x10 capture) → ∃ (q : Fin capture), q.val = x10 from (by
          set_option backward.isDefEq.respectTransparency false in
          have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q25 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 m.W q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m.W _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
            have q24 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q19 := (fun (q11 : NSA.Obj.El (HFin m.W)) (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → Fin (q4 (q9.run
            (q12.run i)))) (q14 : Rep q12.stage q11 q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m.W _ (fun i => q4 (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx
            (Rep.reidx q5 q9) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin m.W) _ q11 _ q13 q15 q14 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 m.W q11) _ q16 :); (Transfer.tr_eq _ _
            (hval q11) _ _ _ q17 (Rep.reidx (Rep.reidx q3 q9) q12) :) :); have q20 := (Transfer.tr_ex (HFin m.W) _ (fun q => hval q = j) (fun i q => q.val = q2 (q9.run i)) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ m.W q4 q5 q9))) q19 :); have q22 := (fun (q21 : ShelfModel.Sample) => q0 _ _ (q10 q21) :); (Transfer.doneBase q9.stage _
            (Transfer.finish _ _ q20 q22) :) :); (Transfer.dischargeProof _ _ _ h _ q8 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q25 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q27 :)
          exact Transfer.doneClose _ _ q29); clear j h; intro j capture h); exact ⟨⟨j,h⟩,rfl⟩
    rw [show m.bar _ a = m.digits (Hom.single _ q a) from
          (Hom.copi_single (hA := by exact fun I => plot_fun fun J r x a => legal_auto (Sheets.V z.toSheets 1) J) (hf := by exact fun I => plot_fun fun J r x a => Plot.app (legal_bar m J) (Transfer.Prog.plot_read
             ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
             (fixed ℕ) Transfer.Prog.empty m.W) J) ‹Plot x›))) (f := fun q => m.bar (hval q))).symm]
    classical
    simp
    rw [Hom.eval_single]
    simp only [show hval p = hval q ↔ p = q by (suffices qqq0 : ∀ (capture : ℕ) (p q : Fin capture), p.val = q.val ↔ p = q from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   have qq27 := fun (qq1 : ShelfModel.Stage) => have qq25 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 m.W qq2) => have qq23 := (fun (qq4 : Reidx qq1)
                                                     (qq5 : (i : ShelfModel.Sample) → Fin (qq2 (qq4.run i))) (qq6 : Rep qq4.stage p qq5) => have qq21 := (fun (qq7 : Reidx qq4.stage) (qq8 : (i : ShelfModel.Sample) → Fin (qq2 (qq4.run
                                                     (qq7.run i)))) (qq9 : Rep qq7.stage q qq8) => have qq10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m.W _ (fun i => qq2 (qq4.run (qq7.run i)))
                                                     (@Transfer.Prog.models_empty qq7.stage) (Rep.reidx (Rep.reidx qq3 qq4) qq7) :); have qq11 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin m.W) _ p _ (fun i => qq5
                                                     (qq7.run i)) qq10 (Rep.reidx qq6 qq7) :); have qq12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 m.W p) _ qq11 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2)
                                                     (HFin m.W) _ q _ qq8 qq10 qq9 :); have qq14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 m.W q) _ qq13 :); have qq15 := (Transfer.tr_eq _ _ (hval p) (hval q) _ _ qq12 qq14 :);
                                                     have qq16 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx qq6 qq7) qq9 :); have qq19 := (fun (qq17 : ShelfModel.Sample) => qqq0 (qq2 (qq4.run (qq7.run qq17))) (qq5 (qq7.run qq17))
                                                     (qq8 qq17) :); have qq20 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ qq15 qq16) qq19 :); (Transfer.doneBase qq7.stage _ qq20 :) :); (Transfer.discharge _ _ (HFin m.W) _ _
                                                     (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx qq1 _ _ m.W qq2 qq3 qq4))) qq21 :) :);
                                                     (Transfer.discharge _ _ (HFin m.W) _ _ (@Transfer.Prog.rep_readType qq1 _ _ _ _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ _ _ qq2
                                                     (@Transfer.Prog.models_empty qq1) qq3)) qq23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq25 :)
                                                   exact Transfer.doneClose _ _ qq27); clear p hi q h; intro capture p q); exact Fin.ext_iff.symm]

  · rw [if_neg (hi.trans_le h).ne,m.bar_tail h]; simp

lemma enter_reach (h : z.Pass x y 1) (a : (z.V x).El s) :
    z.vx x y 1 a ∈ₕ m.reach U y ↔ a ∈ₕ m.reach U x := by
  rw [mem_reach,mem_reach,m.enter_inc h]

lemma reach_one : m.reach U 1 = U := by
  obtain ⟨f,hf,e⟩ := m.ear U m.pos
  ext a
  rw [mem_reach,← m.bar_zero]
  constructor
  · intro h; simpa only [e,↓reduceIte] using hf (Hom.mem_image_of_mem _ h)
  · exact fun h => m.bar_into U 0 (Hom.mem_image_of_mem _ h)

variable {k : ℕˢ} [z.G.Small (HFin k)]

lemma parcel_single (wk : z.Width k) (i : HFin k) (a : (z.V 1).El ⊤) :
    m.enter k (z.parcel k (Hom.single _ i a)) = m.bar (hval i) a := by
  rw [Plates.parcel,Hom.copi_single (hA := by exact fun I => plot_fun fun J r x a => legal_auto (Sheets.V z.toSheets 1) J)
    (hf := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plates.legal_vx z J) (legal_auto 1 J)) (legal_auto (↑k) J)) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ => ρ.1.2 • ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => ρ.1.1.2.K)
    (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) z.L) z.L) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × StationField) × ℕ) (fun ρ => ρ.1.2.K) (fun ρ => ↑ρ.2)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) J) (Transfer.Prog.plot_read
    ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 ^ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (base z.n)) J)
    (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
    (fixed ℕ) Transfer.Prog.empty k) J) ‹Plot x›))))))) (legal_auto 1 J)))),Params.parcelNo,m.enter_nat (z.parcel_pass wk i)]
  simp [bar,move]

lemma parcel_ear (wk : z.Width k) (i : HFin k) :
    ∃ f : z.V k ⟶ₕ z.V 1, f.image (m.reach U k) ≤ U ∧
      ∀ (a : ((z.V 1).pow (HFin k)).El ⊤), f (z.parcel k a) = a.eval i := by
  obtain ⟨f,hf,e⟩ := m.ear U ((Runner.val_lt i).trans (m.head_width wk))
  refine ⟨f.comp (m.enter k),Hom.image_le_iff.mpr ?_,?_⟩
  · intro a ha
    rw [mem_reach] at ha
    rw [Hom.comp_apply]
    exact hf (Hom.mem_image_of_mem _ ha)
  have eq : (f.comp (m.enter k)).comp (z.parcel k) = Hom.eval _ i := by
    classical
    refine Hom.pi_left_ext (hA := by exact fun I => plot_fun fun J r x a => legal_auto (Sheets.V z.toSheets 1) J) ?_
    intro j; ext b
    simp only [Hom.comp_apply,m.parcel_single wk,e,Hom.eval_apply,Hom.eval_single]
    simp only [show hval i = hval j ↔ i = j by (suffices q0 : ∀ {k : ℕ} (i j : Fin k), i.val = j.val ↔ i = j from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2
                                                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q25 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2
                                                     (q6.run i))) (q8 : Rep q6.stage i q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage)
                                                     (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q24 := (fun (q11 : Reidx q6.stage) (q12 : (i : ShelfModel.Sample) → Fin (q2 (q6.run
                                                     (q11.run i)))) (q13 : Rep q11.stage j q12) => have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 k i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _
                                                     (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ k _ (Rep.reidx q3 q6) q11)) (@Rep.reidx _ _ _ i q7 q8 q11)) :);
                                                     have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q6.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q6) q11) :);
                                                     have q16 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin k) _ j _ q12 q15 q13 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 k j) _ q16 :);
                                                     have q18 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q8 q11) q13 :); have q19 := (Transfer.tr_iff _ _ _ _ (Transfer.tr_eq _ _ (hval i) (hval j) _ _ q14 q17) q18 :); have q22 := (fun
                                                     (q20 : ShelfModel.Sample) => @q0 (q2 (q6.run (q11.run q20))) (q7 (q11.run q20)) (q12 q20) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q19 q22) :) :); (Transfer.discharge _ _
                                                     (HFin k) _ _ q10 q24 :) :); (Transfer.discharge _ _ (HFin k) _ _ q5 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :)
                                                   exact Transfer.doneClose _ _ q28); rename_i qc0; clear k qc0 parcel_ear wk i e j; intro k i j); exact Fin.ext_iff.symm]
  intro a
  rw [← Hom.eval_apply,← eq,Hom.comp_apply]; simp

include m in
lemma parcel_fill (wk : z.Width k) : (z.parcel k).Bijective := by
  refine Hom.Injective.bijective ?_ ?_
  · rw [Hom.injective_iff_top]
    intro a b h; ext i
    obtain ⟨f,_,e⟩ := m.parcel_ear ⊥ wk i
    rw [← e,← e,h]

  · rw [Obj.dim_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto (Sheets.V z.toSheets 1) J) (fun _ : HFin k => z.V 1), Scale.sum_const (I := HFin k) (z.V 1).dim,
      hcard_hFin, z.dim_V_mass wk, z.dim_V_mass (by (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 := z.toParams
                                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                     let q5 := Tropic.Step.one q4
                                                     have q6 := Tropic.spot_intro q4 ({ base := 3, env := fun h => q5 }) 0 q5 3 rfl rfl
                                                     have q10 := fun (q8 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q8)
                                                     let q13 := q2.toSettings
                                                     have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) (Scale.v q13.G) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                     have q15 := Tropic.Step.cmp_link q4 (Scale.v q13.sharp) (Scale.v q13.G) q5 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q14)
                                                     have q16 := Tropic.Mag.zero q4 ({ base := 3, env := fun h => q5 }) (Scale.v (Params.d q2))
                                                     have q17 := Tropic.checked q4 ({ base := 3, env := fun h => q5 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 3 0)))) Tropic.Pack.zero) 3 rfl rfl
                                                     have q19 := fun (q1 : ¬Params.Width q2 1) => have q12 := (fun (q7 : Tropic.Cmp q4 (Scale.v (Params.d q2)) q5 q5) => have q11 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1)
                                                       (Scale.Mod (Params.d q2) 1) (Classical.byContradiction q10) q7 :); (q1 q11 :) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q6 q12 q15 _ q16 q17 :);
                                                       (Tropic.Mag.finish _ _ q18 :)
                                                     exact Classical.byContradiction q19)), Scale.res_one,mul_one,mul_comm]

/-- Restricted spread cut is digitwise. -/
lemma parcel_image (wk : z.Width k) :
    (z.parcel k).image (U.pow (HFin k)) = m.reach U k := by
  apply le_antisymm
  · rw [Plates.parcel,Hom.image_copi_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto (Sheets.V z.toSheets 1) J)
      (hf := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plates.legal_vx z J) (legal_auto 1 J)) (legal_auto (↑k) J)) (Transfer.Prog.plot_read
      ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ => ρ.1.2 • ρ.2) (Transfer.Prog.plot_push
      ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => ρ.1.1.2.K)
      (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type)
      (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) z.L) z.L) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × StationField) × ℕ) (fun ρ => ρ.1.2.K) (fun ρ => ↑ρ.2)
      (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) J) (Transfer.Prog.plot_read
      ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 ^ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (base z.n)) J)
      (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
      (fixed ℕ) Transfer.Prog.empty k) J) ‹Plot x›))))))) (legal_auto 1 J)))) (hU := by exact fun I => plot_fun fun J r x a => legal_auto U J)]
    refine Sub.join_le (hU := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto (Sheets.V z.toSheets 1) J)) (legal_auto (Sheets.V z.toSheets ↑k) J)) (Plot.app (Plot.app
                                   (Plot.app (Plates.legal_vx z J) (legal_auto 1 J)) (legal_auto (↑k) J)) (Transfer.Prog.plot_read
                                   ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ => ρ.1.2 • ρ.2)
                                   (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (Transfer.Prog.plot_push
                                   ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => ρ.1.1.2.K) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                   (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                   (fixed StationField) Transfer.Prog.empty z.k) z.L) z.L) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × StationField) × ℕ) (fun ρ => ρ.1.2.K) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
                                   ((_ : PUnit.{1}) × StationField) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) J) (Transfer.Prog.plot_read
                                   ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 ^ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                   (fixed ℕ) Transfer.Prog.empty (base z.n)) J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2)
                                   (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) J) ‹Plot x›))))))) (legal_auto 1 J))))) (legal_auto U J)) fun i => Hom.image_le_iff.mpr ?_
    intro a ha
    rw [mem_reach,Params.parcelNo,m.enter_nat (z.parcel_pass wk i),
      show m.wheel (base z.n ^ hval i) (m.enter _ a) = m.bar (hval i) a by simp [bar,move]]
    exact m.bar_into _ _ (Hom.mem_image_of_mem _ ha)
  · rw [Sub.le_iff]
    intro a ha
    obtain ⟨b,rfl⟩ := (m.parcel_fill wk).2 a
    apply Hom.mem_image_of_mem
    rw [Sub.mem_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto (Sheets.V z.toSheets 1) J) (hU := by exact fun I => plot_fun fun J r x a => legal_auto U J)]
    intro i
    obtain ⟨f,hf,e⟩ := m.parcel_ear U wk i
    rw [← e]
    exact hf (Hom.mem_image_of_mem _ ha)

omit [z.G.Small (HFin k)] in
lemma dim_integer (wk : z.Width k) :
    (m.reach U k).dim = z.G.res k * U.dim := by
  have : z.G.Small (HFin k) := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 := z.toSettings
                                                     let q3 := q2.G
                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                     let q6 := q2.bar
                                                     let q7 := Tropic.Step.one q5
                                                     have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q6 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                     let q9 := Scale.v q2.r
                                                     have q10 := Tropic.Step.cmp_link q5 q9 q6 q7 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                     let q11 := Scale.v q2.h
                                                     let q12 := Scale.v q3
                                                     let q13 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v (Params.d z.toParams)) q9) q11) q12
                                                     have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q13)
                                                     have q15 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                                                     let q16 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q6) fun h => q11)) (Tropic.fork q5 4 (Tropic.fork q5 3
                                                       (fun h => Tropic.Step.cost q5 q11) fun h => q12) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q12) fun h => hnatCast k)) }
                                                     have q17 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 q7 7 rfl rfl) (And.right (Settings.on_r q2))
                                                       (Tropic.Step.cmp_z _ _ _ _ q8) q15
                                                     have q18 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                       (@Params.gaps_d _))) q10 _ q17 (@Tropic.checked q5 q16 _ 7 rfl rfl)
                                                     have q19 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                     have q20 := @Iff.mp _ (¬Tropic.Cmp q5 q9 q11 q7) (@Iff.refl _) (And.left (And.right q19))
                                                     have q21 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q16 0 q7 7 rfl rfl)
                                                     have q22 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q21) _ (@Tropic.Mag.plus q5 q16 q13 _ (@Tropic.Mag.marked q5 q16 q13 q11 _ (@Tropic.spot_intro q5 q16 3 _ 7 rfl rfl)
                                                       (@Tropic.Mag.rightMark q5 q13 _ q11 q14)) _ (@Tropic.Mag.weak q5 q16 q13 _ q11 _ (Tropic.spot_intro q5 q16 2 q11 7 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 3 _ 7 rfl rfl)
                                                       (@Tropic.Step.cost_lb q5 q11) (@Tropic.Step.cmp_z q5 q9 q11 q7 q20) (@Tropic.Mag.twoMark q5 q13)))
                                                     have q23 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q5 q16 2 q11 7 rfl rfl) q20 q10 _ q22 (@Tropic.checked q5 q16 _ 7 rfl rfl)
                                                     have q24 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q16 5 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 q13 _ q12 (Tropic.Mag.rootMark q5 q13))
                                                     have q25 := @Iff.mp _ (¬Tropic.Cmp q5 q11 q12 q7) (@Iff.refl _) (@And.right _ _ (And.right q19))
                                                     have q26 := Tropic.spot_intro q5 q16 5 (Tropic.Step.cost q5 q12) 7 rfl rfl
                                                     have q27 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _ (Tropic.spot_intro q5 q16 4 q12 7 rfl rfl) _ _ q26 (Tropic.Step.cost_lb q5 q12) (Tropic.Step.cmp_z _ _ _ _ q25)
                                                       (Tropic.Mag.twoMark q5 q13)
                                                     have q28 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q21) _ (Tropic.Mag.plus _ _ _ _ q24 _ q27)
                                                     have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q5 q16 4 q12 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                       (And.right q19))) q10 _ q28 (@Tropic.checked q5 q16 _ 7 rfl rfl)
                                                     have q30 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q18 q23) q29
                                                     have q32 := fun (q1 : ¬Scale.Mod q3 (hnatCast k)) => have q31 := (Tropic.Mag.joinOut _ _ _ _ q30 (@Tropic.Mag.forceOut q5 q16 q13 q12 q7 _ (Tropic.spot_intro q5 q16 0 q7 7 rfl rfl) _ _
                                                       (@Tropic.spot_intro q5 q16 6 _ 7 rfl rfl) q1 q10 _ (@Tropic.Mag.weak q5 q16 q13 _ _ _ (@Tropic.spot_intro q5 q16 6 _ 7 rfl rfl) q7 _ (Tropic.spot_intro q5 q16 0 q7 7 rfl rfl)
                                                       (@And.right _ _ wk) (@Tropic.Step.cmp_z q5 q12 _ q7 q1) (@Tropic.Mag.leftMark q5 q13 _ q9 (Tropic.Mag.leftMark _ _ _ _ q14))) (@Tropic.checked q5 q16 _ 7 rfl rfl)) :);
                                                       (Tropic.Mag.finish _ _ q31 :)
                                                     exact Classical.byContradiction q32))
  rw [← m.parcel_image U wk,(m.parcel_fill wk).1.dim_image,
    Sub.dim_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto (Sheets.V z.toSheets 1) J) (hU := by exact fun I => plot_fun fun J r x a => legal_auto U J) (fun _ : HFin k => U),Scale.sum_const,hcard_hFin]

end Marquee
end OAI.NumberTheory.RankCircuits.Square
