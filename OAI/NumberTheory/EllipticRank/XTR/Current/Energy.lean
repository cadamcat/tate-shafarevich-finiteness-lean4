-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Metric
public import OAI.NumberTheory.EllipticRank.XTR.Current.Room
public import OAI.NumberTheory.EllipticRank.XTR.Stage

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM

def e (x y : V.Flag) := x.d y ^ 2
theorem legal_e : Legal (@e G κ C) := by unfold e; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Scale.legal_pow 2 J_2) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_2) (Plot.app
  (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)
@[simp] theorem e_self (x : V.Flag) : e x x = 0 := by simp [e]
theorem e_comm (x y : V.Flag) : e x y = e y x := by unfold e; rw [Flag.d_comm]
theorem e_nonneg (x y : V.Flag) : 0 ≤ e x y := sq_nonneg _

theorem e_via (x y z : V.Flag) : e x z ≤ 2 * e x y + 2 * e y z := by
  unfold e
  refine (pow_le_pow_left₀ (x.d_nonneg z) (x.d_triangle y z) 2).trans ?_
  linarith only [sq_nonneg (x.d y - y.d z)]

variable (dim : V.dim = 1) {x y z w : V.Flag}
include dim

theorem e_unit (hx : x.Within 0 1) (hy : y.Within 0 1) : e x y ≤ 1 := by
  rw [← dim]; unfold e
  (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → 0 ≤ x ∧ x ≤ 1 → 0 ≤ y ∧ y ≤ 1 → (x - y) ^ 2 ≤ 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := Stage.Eval.d (@Stage.Eval.x G κ C V x y (stageOf x y)) (@Stage.Eval.y G κ C V x y (stageOf x y))
      have q2 := Stage.le q1 (@Stage.dim G κ C V x y (stageOf x y))
      have q3 := Stage.usingHyp _ q2 (@Stage.Two.hyp G κ C V x y _ _ _ (@Stage.Eval.within_iff G κ C V x y _ y _ (@Stage.Eval.y G κ C V x y (stageOf x y)) _ _)) hy
      have q4 := Stage.usingHyp _ q3 (@Stage.Two.hyp G κ C V x y _ _ _ (@Stage.Eval.within_iff G κ C V x y _ x _ (@Stage.Eval.x G κ C V x y (stageOf x y)) _ _)) hx
      exact Stage.finish _ q4 q0))
  intros
  simp
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _ _ qi3 qi4
   let q2 := qi1 - qi2
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Op.neg q4 q2
   let q6 := Tropic.Op.sub q4 |q2| (Tropic.Step.one q4)
   let q7 : (Tropic.Basis q4) := { base := 21, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q2) (Tropic.fork q4 1 (fun h => qi2) fun h => qi1)) (Tropic.fork q4 3 (fun h => q5) (Tropic.fork q4 4 (fun h =>
                                     Tropic.Step.zero q4) fun h => Tropic.Op.sub q4 |q2| q5))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => |q2|) (Tropic.fork q4 7 (fun h => q6) fun h => Tropic.Step.one q4)) (Tropic.fork q4 9 (fun h =>
     Tropic.Op.sub q4 qi2 (Tropic.Step.one q4)) (Tropic.fork q4 10 (fun h => Tropic.Op.sub q4 |q2| q2) fun h => Tropic.Op.sub q4 qi1 (Tropic.Step.one q4)))) }
   have q8 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q7 0 q2 21 rfl rfl) _ _ (Tropic.spot_intro q4 q7 1 qi2 21 rfl rfl) _ _ (Tropic.spot_intro q4 q7 2 qi1 21 rfl rfl) (Tropic.Op.subRow q4 qi1 qi2)
   have q9 := Tropic.spot_intro q4 q7 4 (Tropic.Step.zero q4) 21 rfl rfl
   have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q7 3 q5 21 rfl rfl) _ _ (Tropic.spot_intro q4 q7 0 q2 21 rfl rfl) _ _ q9 (Tropic.Op.negRow q4 q2)
   have q11 := Tropic.Lin.rzPlus _ _ _ q8 _ (Tropic.Lin.rzNeg _ _ _ q10)
   have q12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q7 _ (@Tropic.Lin.radd q4 q7 q6 _ (@Tropic.spot_intro q4 q7 7 q6 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q7 8 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q7 6 _ 21 rfl rfl)
     (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.radd q4 q7 _ _ (@Tropic.spot_intro q4 q7 9 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q7 8 _ 21 rfl rfl) qi2 _ (Tropic.spot_intro q4 q7 1 qi2 21 rfl rfl) (@Tropic.Op.subRow q4 qi2 _))
   have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q7 _ _ (@Tropic.spot_intro q4 q7 5 _ 21 rfl rfl) q5 _ (Tropic.spot_intro q4 q7 3 q5 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q7 6 _ 21 rfl rfl) (@Tropic.Op.subRow q4 _ q5)) _ q12
   have q14 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q13)
   have q15 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
   have q16 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ q9 (Tropic.Step.of_zero _ _ true q15)
   have q17 := Tropic.Lin.plus _ _ _ _ _ q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) q16
   have q18 := Tropic.Lin.ofGood _ _ true q6 false _ _ (Tropic.spot_intro q4 q7 2 qi1 21 rfl rfl) (And.left qi3)
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q7 _ (@Tropic.Lin.radd q4 q7 q6 _ (Tropic.spot_intro q4 q7 7 q6 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q7 8 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q7 6 _ 21 rfl rfl)
     (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.radd q4 q7 _ _ (@Tropic.spot_intro q4 q7 11 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q7 8 _ 21 rfl rfl) qi1 _ (Tropic.spot_intro q4 q7 2 qi1 21 rfl rfl) (@Tropic.Op.subRow q4 qi1 _))
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q7 _ (@Tropic.Lin.rzNeg q4 q7 _ q8) _ (@Tropic.Lin.radd q4 q7 _ _ (@Tropic.spot_intro q4 q7 10 _ 21 rfl rfl) q2 _ (Tropic.spot_intro q4 q7 0 q2 21 rfl rfl) _ _
     (@Tropic.spot_intro q4 q7 6 _ 21 rfl rfl) (@Tropic.Op.subRow q4 _ q2))) _ q20
   have q22 := Tropic.Lin.ofGood _ _ true q6 false _ _ (Tropic.spot_intro q4 q7 1 qi2 21 rfl rfl) (And.left qi4)
   have q23 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q21) (Tropic.Pack.spot (Nat.pow 21 1)) q22
   have q24 := Tropic.spot_intro q4 q7 10 (Tropic.Op.sub q4 |q2| q2) 21 rfl rfl
   have q26 := Tropic.spot_intro q4 q7 11 (Tropic.Op.sub q4 qi1 (Tropic.Step.one q4)) 21 rfl rfl
   have q27 := @Iff.mp (qi1 ≤ 1) (Tropic.Good q4 true true (Tropic.Op.sub q4 qi1 (Tropic.Step.one q4))) (Tropic.Op.leSub q4 qi1 (Tropic.Step.one q4)) (And.right qi3)
   have q35 := Tropic.spot_intro q4 q7 9 (Tropic.Op.sub q4 qi2 (Tropic.Step.one q4)) 21 rfl rfl
   have q36 := @Iff.mp (qi2 ≤ 1) (Tropic.Good q4 true true (Tropic.Op.sub q4 qi2 (Tropic.Step.one q4))) (Tropic.Op.leSub q4 qi2 (Tropic.Step.one q4)) (And.right qi4)
   have q40 := fun (q1 : ¬|q2| ≤ 1) => have q30 := (fun (q29 : Tropic.Good q4 true true q6) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _) q29) :); have q32 := (fun (q19 : Tropic.Good q4 false false (Tropic.Op.sub q4 |q2| q2)) =>
     have q25 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q24 (Tropic.Step.of_zero _ _ true q19) :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) q25 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 11))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q26 q27) :); (Tropic.Lin.finish q4 q7 true q6 true (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.spot_intro q4 q7 7 q6 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7))
     (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 2)))))) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q28) 0
     (@Tropic.checked q4 q7 _ 21 rfl rfl) q30 :) :); have q33 := (Tropic.Step.of_zero _ (Tropic.Op.sub q4 |q2| q5) true (Tropic.Op.maxComp q4 q2 q5 q32) :); have q34 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _
     (@Tropic.spot_intro q4 q7 5 _ 21 rfl rfl) q33 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))
     (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q35 q36) :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 2)) q18 _ q37 :);
     (Tropic.Lin.finish q4 q7 true q6 true (Tropic.Pack.spot (Nat.pow 21 7)) (@Tropic.spot_intro _ _ 7 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot
        (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q38) 0
        (@Tropic.checked q4 q7 _ 21 rfl rfl) q30 :)
   exact Classical.byContradiction q40)

theorem perturb (hx : x.Within 0 1) (hy : y.Within 0 1) {ε : G.R}
    (h : x.d z + y.d w ≤ ε) :
    e x y ≤ e z w + 2*ε := by
  have a : x.d y ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    simpa [e] using e_unit dim hx hy
  unfold e
  have b : x.d y - z.d w ≤ ε := by
    linarith only [x.d_triangle z y, z.d_triangle w y, w.d_comm y, h]
  linarith only [mul_le_mul_of_nonneg_left b (x.d_nonneg y),
    mul_le_mul_of_nonneg_right a ((add_nonneg (x.d_nonneg z) (y.d_nonneg w)).trans h),
    sq_nonneg (x.d y - z.d w)]

theorem step_one (hx : x.Within 0 1) (hw : w.Within 0 1) {ε : G.R}
    (h : x.d (y.mid z) ≤ ε) :
    e x w ≤ (e y w + e z w)/2 - e y z/4 + 2*ε :=
  (perturb dim hx hw (by simpa using h)).trans
    (add_le_add_left (y.d_mid_sq z w) _)

omit dim
variable {I : NSA.Obj.{0}} [Testable I] [Nonempty I]

/-- Mean square along a generator. -/
def cost (X : I → V.Flag) (g : HPerm I) := ravg fun i => e (X i) (X (g i))
theorem legal_cost : Legal (@cost G κ C) := by unfold cost; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                                 fun J_5 r_4 x_5 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_5) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app
                                                 (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (plot_proof fun i => x_2 (ieval r_2 (ieval r_3 (ieval r_4 i)))))
                                                 (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => x_3 (ieval r_3 (ieval r_4 i)))) (plot_fun fun J_6 r_5 x_6 a => Plot.app (Plot.app (Plot.app (legal_e J_6) (Plot.app
  (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app
  (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_4› J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))) ‹Plot x_6›)) (Plot.app (Plot.app
  (Plot.asLegal ‹Plot x_4› J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ =>
  ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2)
  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_6) (Plot.app (Plot.asLegal ‹Plot x_1› J_6) (Plot.app (legal_ieval_const r_1 J_6)
  (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_6) (Plot.app
  (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))))) (Plot.app
  (Plot.asLegal ‹Plot x_5› J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))) ‹Plot x_6›))))

theorem variance_via {X Y : I → V.Flag} (lx : Legal X) (ly : Legal Y) :
    variance X ≤ 4 * variance Y + 6 * ravg (fun i => e (Y i) (X i)) := by
  let f i := e (Y i) (X i)
  have lf : Legal f := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_e J) (legal_auto V J)) (Plot.app (ly J) ‹Plot x›)) (Plot.app (lx J) ‹Plot x›)
  change _ ≤ 4 * variance Y + 6 * ravg f
  rw [show 6 * ravg f = 2 * ravg f + 4 * ravg f by ring]
  conv_rhs =>
    rhs; rhs; rw [← ravg_const (I:=I) (4 * ravg f)]
  unfold variance
  (suffices q0 : ∀ (i : NSA.Obj.El I), (ravg fun i' => Flag.d (X i) (X i') ^ 2) ≤ (4 * ravg fun i' => Flag.d (Y i) (Y i') ^ 2) + (2 * f i + 4 * ravg f) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      let q4 : (Space.{1}) := internalSpace Dyn
      let q23 := Space.witness q4
      have q25 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
        (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi1)) :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi1 :); have q11 := (plot_proof (fun
        (q10 : NSA.Obj.El q1.obj) => qi2) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : NSA.Obj.El q1.obj) => qi2) q11 :); have q22 := (fun (q13 : Probe) (q14 : NSA.Obj.El
        (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El I) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q13 :); have q18 := (Plot.app (@legal_ieval_const q13.obj q1.obj q14 q13)
        (plot_id q13) :); have q19 := (Plot.app (lx q13) (Plot.app (Plot.asLegal q3 q13) q18) :); have q20 := (Plot.app (Plot.app (@Flag.legal_d G κ C q13) q17) q19 :); (Plot.app (@Scale.legal_pow G 2 q13) (Plot.app q20 (Plot.app
        (lx q13) q16)) :) :); have q24 := (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q23 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i' => Flag.d (X (q2 i))
        (X i') ^ 2 :) q22 :); (Plot.app q12 q24 :)
      have q26 := @instHFiniteOfTestable _ qi1
      have q27 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q23 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i' => Flag.d (X i) (X i') ^ 2 :) q25
      let q28 := HDist.measure (HDist.unif I)
      have q29 := @HMeasure.slim_of_testable _ q28 qi1
      have q30 := @instModMassMeasure I G (HDist.unif I)
      have q31 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q28) (fun i => ravg fun i' => Flag.d (X i) (X i') ^ 2 :) q27
      have q56 := fun (q32 : Probe) (q33 : NSA.Obj.El q32.obj → NSA.Obj.El I) (q34 : Plot q33) => have q35 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q32 :); have q37 := (plot_proof (fun
        (q36 : NSA.Obj.El q32.obj) => qi1) :); have q38 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q32) q35) (fun (q36 : NSA.Obj.El q32.obj) => qi1) q37 :); have q40 := (plot_proof (fun (q39 : NSA.Obj.El q32.obj) => q26) :);
        have q41 := (@Plot.app _ _ _ _ _ _ _ _ q38 (fun (q39 : NSA.Obj.El q32.obj) => q26) q40 :); have q43 := (plot_proof (fun (q42 : NSA.Obj.El q32.obj) => qi2) :); have q44 := (@Plot.app _ _ _ _ _ _ _ _ q41 (fun
        (q42 : NSA.Obj.El q32.obj) => qi2) q43 :); have q54 := (fun (q45 : Probe) (q46 : NSA.Obj.El (Arr q45.obj q32.obj)) (q47 : NSA.Obj.El q45.obj → NSA.Obj.El I) (q48 : Plot q47) => have q49 := (@legal_auto _ _ _
        (@Obj.instAllLegal G κ C) V q45 :); have q50 := (Plot.app (@legal_ieval_const q45.obj q32.obj q46 q45) (plot_id q45) :); have q51 := (Plot.app (ly q45) (Plot.app (Plot.asLegal q34 q45) q50) :); have q52 := (Plot.app (Plot.app
        (@Flag.legal_d G κ C q45) q49) q51 :); (Plot.app (@Scale.legal_pow G 2 q45) (Plot.app q52 (Plot.app (ly q45) q48)) :) :); have q55 := (@plot_fun q32 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q23 (fun i =>
        instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i' => Flag.d (Y (q33 i)) (Y i') ^ 2 :) q54 :); (Plot.app q44 q55 :)
      have q57 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q23 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i' => Flag.d (Y i) (Y i') ^ 2 :) q56
      have q58 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q28) (fun i => ravg fun i' => Flag.d (Y i) (Y i') ^ 2 :) q57
      have q59 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
      have q63 := fun (q60 : Probe) (q61 : NSA.Obj.El q60.obj → NSA.Obj.El I) (q62 : Plot q61) => Plot.app (lf q60) q62
      have q64 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q23 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f i) q63
      have q65 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q28) (fun i => f i) q64
      have q66 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q71 := fun (q67 : Probe) (q68 : NSA.Obj.El q67.obj → NSA.Obj.El I) (q69 : Plot q68) => @legal_auto _ _ _ (Scale.instAllLegalR G) (4 * ravg f) q67
      have q72 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q23 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => 4 * ravg f) q71
      have q73 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q28) (fun i => 4 * ravg f) q72
      have q74 := Sums.add _ (Sums.mul_left _ 4 q58) (Sums.add _ (Sums.mul_left _ 2 q65) q73)
      have q75 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q29 q30 _ (@instSupportSupp I q28)
      have q76 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q31 q74 True.intro q0)); intro i
  (suffices q0 : ∀ (i_1 : NSA.Obj.El I), Flag.d (X i) (X i_1) ^ 2 ≤ 4 * Flag.d (Y i) (Y i_1) ^ 2 + (2 * f i + 4 * f i_1) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (Plot.app (@Flag.legal_d G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q5 := (@legal_auto _ _ _
        (@Flag.instAllLegal G κ C V) (X i) q1 :); (Plot.app (@Scale.legal_pow G 2 q1) (Plot.app (Plot.app q4 q5) (Plot.app (lx q1) q3)) :)
      let q8 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q9 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.d (X i) (X i_1) ^ 2 :) q7
      have q10 := @instHFiniteOfTestable _ qi1
      let q11 := HDist.measure (HDist.unif I)
      have q12 := @HMeasure.slim_of_testable _ q11 qi1
      have q13 := @instModMassMeasure I G (HDist.unif I)
      have q14 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i_1 => Flag.d (X i) (X i_1) ^ 2 :) q9
      have q22 := fun (q15 : Probe) (q16 : NSA.Obj.El q15.obj → NSA.Obj.El I) (q17 : Plot q16) => have q18 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q15 :); have q19 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) (Y i) q15 :);
        have q20 := (Plot.app (Plot.app (@Flag.legal_d G κ C q15) q18) q19 :); (Plot.app (@Scale.legal_pow G 2 q15) (Plot.app q20 (Plot.app (ly q15) q17)) :)
      have q23 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.d (Y i) (Y i_1) ^ 2 :) q22
      have q24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i_1 => Flag.d (Y i) (Y i_1) ^ 2 :) q23
      have q25 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
      have q26 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q27 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q12) (2 * f i) rfl
      have q31 := fun (q28 : Probe) (q29 : NSA.Obj.El q28.obj → NSA.Obj.El I) (q30 : Plot q29) => Plot.app (lf q28) q30
      have q32 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f i) q31
      have q33 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => f i) q32
      have q34 := Sums.add _ (Sums.mul_left _ 4 q24) (Sums.add _ q27 (Sums.mul_left _ 4 q33))
      have q35 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q12 q13 _ (@instSupportSupp I q11)
      have q36 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q14 q34 True.intro q0)); intro j
  change e (X i) (X j) ≤ 4 * e (Y i) (Y j) + _
  unfold f
  rw [e_comm (Y i) (X i)]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q3 := e (Y i) (Y j)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 := e (Y j) (X j)
   let q6 := 4 * q5
   let q7 := 4 * q3 + (2 * e (X i) (Y i) + q6)
   have q8 := @Scale.instIsStrictOrderedRingR G
   let q9 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q8 }
   have q10 := Tropic.Op.scaleMul q9 4 q5 q6 1 4 rfl (Tropic.Op.castRow q9 4)
   let q11 := Tropic.Op.sub q9 (e (X i) (X j)) q7
   let q12 := e (Y i) (X j)
   let q13 := 2 * q12
   let q14 := Tropic.Op.sub q9 (e (X i) (X j)) (2 * e (X i) (Y i) + q13)
   let q15 := 2 * q3
   let q16 := Tropic.Op.sub q9 q12 (q15 + 2 * q5)
   let q17 : (Tropic.Basis q9) := { base := 57, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => 4 * q3) fun h => q3) (Tropic.fork q9 2 (fun h => q6) fun h => q5)) (Tropic.fork q9 5 (Tropic.fork q9 4
                                      (fun h => 2 * e (X i) (Y i)) fun h => 2 * e (X i) (Y i) + q6) (Tropic.fork q9 6 (fun h => q7) fun h => q11))) (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => e (X i) (X j)) fun h =>
     q13) (Tropic.fork q9 10 (fun h => q12) fun h => 2 * e (X i) (Y i) + q13)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => q14) fun h => q15) (Tropic.fork q9 14 (fun h => 2 * q5) (Tropic.fork q9 15 (fun h => q15 + 2 * q5) fun h =>
     q16)))) }
   have q18 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q17 2 q6 57 rfl rfl) _ _ (Tropic.spot_intro q9 q17 3 q5 57 rfl rfl) _ _ q10
   have q19 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 4 _ 57 rfl rfl) q6 _ (Tropic.spot_intro q9 q17 2 q6 57 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 5 _ 57 rfl rfl) rfl)
   have q20 := Tropic.Op.scaleMul q9 4 q3 (4 * q3) 1 4 rfl (Tropic.Op.castRow q9 4)
   have q21 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q17 0 (4 * q3) 57 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q3 57 rfl rfl) _ _ q20
   have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
   have q23 := Tropic.Op.scaleMul q9 2 q12 q13 1 2 rfl (Tropic.Op.castRow q9 2)
   have q24 := Tropic.Lin.rscale q9 q17 q13 (Tropic.Pack.spot (Nat.pow 57 9)) (Tropic.spot_intro q9 q17 9 q13 57 rfl rfl) q12 (Tropic.Pack.spot (Nat.pow 57 10)) (Tropic.spot_intro q9 q17 10 q12 57 rfl rfl) 1 2 q23
   have q25 := Tropic.Lin.rzNeg q9 q17 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 10)) 2))) q24
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 q11 _ (@Tropic.spot_intro q9 q17 7 q11 57 rfl rfl) q7 _ (@Tropic.spot_intro q9 q17 6 q7 57 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 8 _ 57 rfl rfl)
     (@Tropic.Op.subRow q9 _ q7))) _ q25
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 _ _ (Tropic.spot_intro q9 q17 0 (4 * q3) 57 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 5 _ 57 rfl rfl) q7 _
     (@Tropic.spot_intro q9 q17 6 q7 57 rfl rfl) rfl)) _ q26
   have q28 := Tropic.Op.scaleMul q9 2 q3 q15 1 2 rfl (Tropic.Op.castRow q9 2)
   have q29 := Tropic.Lin.rscale q9 q17 q15 (Tropic.Pack.spot (Nat.pow 57 13)) (Tropic.spot_intro q9 q17 13 q15 57 rfl rfl) q3 (Tropic.Pack.spot (Nat.pow 57 1)) (Tropic.spot_intro q9 q17 1 q3 57 rfl rfl) 1 2 q28
   have q30 := Tropic.Lin.rzNeg q9 q17 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 1)) 2))) q29
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q17 q14 _ (@Tropic.spot_intro q9 q17 12 q14 57 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 11 _ 57 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 8 _ 57 rfl rfl) (@Tropic.Op.subRow q9 _ _)) _
     (Tropic.Lin.rzTimes _ _ _ q30 2)
   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 4 _ 57 rfl rfl) q13 _ (Tropic.spot_intro q9 q17 9 q13 57 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 11 _ 57 rfl rfl) rfl) _ q31
   have q33 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.rscale q9 q17 _ _ (@Tropic.spot_intro q9 q17 14 _ 57 rfl rfl) q5 _ (Tropic.spot_intro q9 q17 3 q5 57 rfl rfl) 1 2 (@Tropic.Op.scaleMul q9 _ q5 _ 1 2 rfl
     (Tropic.Op.castRow q9 2)))) 2
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q9 q17 _ (@Tropic.Lin.radd q9 q17 q15 _ (Tropic.spot_intro q9 q17 13 q15 57 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 14 _ 57 rfl rfl) _ _
     (@Tropic.spot_intro q9 q17 15 _ 57 rfl rfl) rfl) 2) _ (@Tropic.Lin.rzTimes q9 q17 _ (@Tropic.Lin.radd q9 q17 q16 _ (@Tropic.spot_intro q9 q17 16 q16 57 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 15 _ 57 rfl rfl) q12 _
     (Tropic.spot_intro q9 q17 10 q12 57 rfl rfl) (@Tropic.Op.subRow q9 q12 _)) 2)
   have q35 := Tropic.Lin.rzPlus _ _ _ q32 _ (Tropic.Lin.rzPlus _ _ _ q33 _ q34)
   have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q22 _ q27) _ q35
   have q37 := @Iff.mp _ (Tropic.Good q9 true true q14) (@Tropic.Op.leSub q9 _ _) (@e_via G κ C V (X i) (Y i) (X j))
   have q38 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q9 q17 12 q14 57 rfl rfl) q37
   have q39 := @Iff.mp _ (Tropic.Good q9 true true q16) (@Tropic.Op.leSub q9 q12 _) (@e_via G κ C V (Y i) (Y j) (X j))
   have q40 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q9 q17 16 q16 57 rfl rfl) q39
   have q41 := Tropic.Lin.times q9 q17 true q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 16))) q40 2
   have q42 := Tropic.Lin.plus q9 q17 true q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 12))) q38 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 16))) 2) q41
   have q43 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q36) _ q42
   have q47 := fun (q1 : ¬e (X i) (X j) ≤ q7) => have q45 := (fun (q44 : Tropic.Good q9 true true q11) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q9 _ q7) q44) :);
     (Tropic.Lin.finish q9 q17 true q11 true (Tropic.Pack.spot (Nat.pow 57 7)) (@Tropic.spot_intro _ _ 7 _ 57 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 57 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 1)) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 2)) 1) (Tropic.Pack.swap
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 3)) 4))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 4)) (Tropic.Pack.spot (Nat.pow 57 2))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 57 5))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 0)) (Tropic.Pack.spot (Nat.pow 57 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 6)))))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 7)) (Tropic.Pack.spot (Nat.pow 57 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 8))))) (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 10)) 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 57 4)) (Tropic.Pack.spot (Nat.pow 57 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 12)) (Tropic.Pack.spot (Nat.pow 57 11)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 8)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 57 1)) 2)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 57 3)) 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 13)) (Tropic.Pack.spot (Nat.pow 57 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 15)))) 2)
        (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 16)) (Tropic.Pack.spot (Nat.pow 57 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 10)))) 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 57 12))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 16))) 2))) q43 0 (@Tropic.checked q9 q17 _ 57 rfl rfl) q45 :)
   exact Classical.byContradiction q47)

include dim
theorem variance_step {X Y : I → V.Flag} (lx : Legal X) (ly : Legal Y)
    (wx : ∀ i, (X i).Within 0 1) (wy : ∀ i, (Y i).Within 0 1)
    {ε : G.R} {g : HPerm I} (h : ∀ i, (Y i).d ((X i).mid (X (g i))) ≤ ε) :
    variance Y ≤ variance X - cost X g/2 + 4*ε := by
  let c := cost X g/4 - 2*ε
  have one (w : V.Flag) (m : w.Within 0 1) :
      ravg (fun i => e w (Y i)) ≤ ravg (fun i => e (X i) w) - c := by
    rw [show ravg (fun i => e (X i) w) = (ravg (fun i => e (X i) w) +
        ravg (fun i => e (X (g i)) w))/2 from by
      rw [ravg_equiv (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_e J) (legal_auto V J)) (Plot.app (lx J) ‹Plot x›)) (legal_auto w J)) g (fun i => e (X i) w)]; ring]
    unfold c cost
    (suffices q0 : ∀ (i : NSA.Obj.El I), e w (Y i) ≤ (e (X i) w + e (X (HEquiv.eval g i)) w) / 2 - (e (X i) (X (HEquiv.eval g i)) / 4 - 2 * ε) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        let q4 : (Space.{1}) := internalSpace Dyn
        have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (Plot.app (@legal_e G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q6 := (@legal_auto _ _ _
          (@Flag.instAllLegal G κ C V) w q1 :); (Plot.app (Plot.app q5 q6) (Plot.app (ly q1) q3) :)
        let q8 := Space.witness q4
        have q9 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e w (Y i)) q7
        have q10 := @instHFiniteOfTestable _ qi1
        let q11 := HDist.measure (HDist.unif I)
        have q12 := @HMeasure.slim_of_testable _ q11 qi1
        have q13 := @instModMassMeasure I G (HDist.unif I)
        have q14 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => e w (Y i)) q9
        have q21 := fun (q15 : Probe) (q16 : NSA.Obj.El q15.obj → NSA.Obj.El I) (q17 : Plot q16) => have q18 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q15 :); have q19 := (Plot.app (Plot.app (@legal_e G κ C q15) q18) (Plot.app
          (lx q15) q17) :); have q20 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) w q15 :); (Plot.app q19 q20 :)
        have q22 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X i) w) q21
        have q23 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => e (X i) w) q22
        have q30 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
        let q31 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) g
        have q36 := fun (q24 : Probe) (q25 : NSA.Obj.El q24.obj → NSA.Obj.El I) (q26 : Plot q25) => have q27 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q24 :); have q29 := (fun (q28 : NSA.Obj.El q24.obj) =>
          @HEquiv.eval._proof_1 I I g (q25 q28) :); have q32 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q30 q31 q24) q26 :); have q33 := (@Plot.app _ _ _ _ _ _ _ _ (lx q24) (fun i => HEquiv.eval g (q25 i))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q29 q32) :); have q34 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) w q24 :); (Plot.app (Plot.app (Plot.app (@legal_e G κ C q24) q27) q33) q34 :)
        have q37 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X (HEquiv.eval g i)) w) q36
        have q38 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => e (X (HEquiv.eval g i)) w) q37
        have q39 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q49 := fun (q40 : Probe) (q41 : NSA.Obj.El q40.obj → NSA.Obj.El I) (q42 : Plot q41) => have q43 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q40 :); have q44 := (Plot.app (Plot.app (@legal_e G κ C q40) q43) (Plot.app
          (lx q40) q42) :); have q46 := (fun (q45 : NSA.Obj.El q40.obj) => @HEquiv.eval._proof_1 I I g (q41 q45) :); have q47 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q30 q31 q40) q42 :);
          have q48 := (@Plot.app _ _ _ _ _ _ _ _ (lx q40) (fun i => HEquiv.eval g (q41 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q46 q47) :); (Plot.app q44 q48 :)
        have q50 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X i) (X (HEquiv.eval g i))) q49
        have q51 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => e (X i) (X (HEquiv.eval g i))) q50
        have q52 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
        have q53 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q12) (2 * ε) rfl
        have q54 := Sums.sub _ (Sums.div _ 2 (Sums.add _ q23 q38)) (Sums.sub _ (Sums.div _ 4 q51) q53)
        have q55 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q12 q13 _ (@instSupportSupp I q11)
        have q56 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q14 q54 True.intro q0)); intro i
    rw [e_comm w, ← sub_add]
    exact step_one dim (wy i) m (h i)
  have A : variance Y ≤ ravg (fun i => ravg (fun j => e (X j) (Y i))) - c := by
    unfold variance; (suffices q0 : ∀ (i : NSA.Obj.El I), (ravg fun i' => Flag.d (Y i) (Y i') ^ 2) ≤ (ravg fun j => e (X j) (Y i)) - c from (by
                         set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1 qi2
                         let q4 : (Space.{1}) := internalSpace Dyn
                         let q23 := Space.witness q4
                         have q25 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _
                           (Plot.app (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi1)) :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi1 :);
                           have q11 := (plot_proof (fun (q10 : NSA.Obj.El q1.obj) => qi2) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : NSA.Obj.El q1.obj) => qi2) q11 :);
                           have q22 := (fun (q13 : Probe) (q14 : NSA.Obj.El (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El I) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q13 :);
                           have q18 := (Plot.app (@legal_ieval_const q13.obj q1.obj q14 q13) (plot_id q13) :); have q19 := (Plot.app (ly q13) (Plot.app (Plot.asLegal q3 q13) q18) :); have q20 := (Plot.app (Plot.app
                           (@Flag.legal_d G κ C q13) q17) q19 :); (Plot.app (@Scale.legal_pow G 2 q13) (Plot.app q20 (Plot.app (ly q13) q16)) :) :); have q24 := (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q23 (fun i =>
                           instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i' => Flag.d (Y (q2 i)) (Y i') ^ 2 :) q22 :); (Plot.app q12 q24 :)
                         have q26 := @instHFiniteOfTestable _ qi1
                         have q27 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q23 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i' => Flag.d (Y i) (Y i') ^ 2 :) q25
                         let q28 := HDist.measure (HDist.unif I)
                         have q29 := @HMeasure.slim_of_testable _ q28 qi1
                         have q30 := @instModMassMeasure I G (HDist.unif I)
                         have q31 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q28) (fun i => ravg fun i' => Flag.d (Y i) (Y i') ^ 2 :) q27
                         have q55 := fun (q32 : Probe) (q33 : NSA.Obj.El q32.obj → NSA.Obj.El I) (q34 : Plot q33) => have q35 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q32 :); have q37 := (plot_proof (fun
                           (q36 : NSA.Obj.El q32.obj) => qi1) :); have q38 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q32) q35) (fun (q36 : NSA.Obj.El q32.obj) => qi1) q37 :); have q40 := (plot_proof (fun
                           (q39 : NSA.Obj.El q32.obj) => q26) :); have q41 := (@Plot.app _ _ _ _ _ _ _ _ q38 (fun (q39 : NSA.Obj.El q32.obj) => q26) q40 :); have q43 := (plot_proof (fun (q42 : NSA.Obj.El q32.obj) => qi2) :);
                           have q44 := (@Plot.app _ _ _ _ _ _ _ _ q41 (fun (q42 : NSA.Obj.El q32.obj) => qi2) q43 :); have q53 := (fun (q45 : Probe) (q46 : NSA.Obj.El (Arr q45.obj q32.obj)) (q47 : NSA.Obj.El q45.obj → NSA.Obj.El I)
                           (q48 : Plot q47) => have q49 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q45 :); have q50 := (Plot.app (Plot.app (@legal_e G κ C q45) q49) (Plot.app (lx q45) q48) :); have q51 := (Plot.app
                           (@legal_ieval_const q45.obj q32.obj q46 q45) (plot_id q45) :); have q52 := (Plot.app (ly q45) (Plot.app (Plot.asLegal q34 q45) q51) :); (Plot.app q50 q52 :) :); have q54 := (@plot_fun q32 (fun i => NSA.Obj.El I)
                           (fun i x => Scale.R G) q4 q23 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => e (X j) (Y (q33 i))) q53 :); (Plot.app q44 q54 :)
                         have q56 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q23 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => e (X j) (Y i)) q55
                         have q57 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q28) (fun i => ravg fun j => e (X j) (Y i)) q56
                         have q58 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q29) c rfl
                         have q59 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q29 q30 _ (@instSupportSupp I q28)
                         have q60 := @Scale.instIsStrictOrderedRingR G
                         exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q31 (Sums.sub _ q57 q58) True.intro q0)); intro i; exact one _ (wy i)
  rw [ravg_swap (hf := by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (legal_e J_1) (legal_auto V J_1)) (Plot.app (lx J_1) ‹Plot x_1›)) (Plot.app (ly J_1) (Plot.app
    (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) _] at A
  have B : ravg (fun j => ravg (fun i => e (X j) (Y i))) ≤ variance X - c := by
    unfold variance
    rw [ravg_swap (hf := by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Scale.legal_pow 2 J_1) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_1) (legal_auto V J_1)) (Plot.app (lx J_1) (Plot.app
      (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (lx J_1) ‹Plot x_1›))) (fun i j => (X i).d (X j)^2)]
    (suffices q0 : ∀ (i : NSA.Obj.El I), (ravg fun i_1 => e (X i) (Y i_1)) ≤ (ravg fun i_1 => Flag.d (X i_1) (X i) ^ 2) - c from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        let q4 : (Space.{1}) := internalSpace Dyn
        let q22 := Space.witness q4
        have q24 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
          (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi1)) :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi1 :); have q11 := (plot_proof (fun
          (q10 : NSA.Obj.El q1.obj) => qi2) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : NSA.Obj.El q1.obj) => qi2) q11 :); have q21 := (fun (q13 : Probe) (q14 : NSA.Obj.El
          (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El I) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q13 :); have q18 := (Plot.app (@legal_ieval_const q13.obj q1.obj q14 q13)
          (plot_id q13) :); have q19 := (Plot.app (lx q13) (Plot.app (Plot.asLegal q3 q13) q18) :); (Plot.app (Plot.app (Plot.app (@legal_e G κ C q13) q17) q19) (Plot.app (ly q13) q16) :) :); have q23 := (@plot_fun q1 (fun i =>
          NSA.Obj.El I) (fun i x => Scale.R G) q4 q22 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => e (X (q2 i)) (Y i_1)) q21 :); (Plot.app q12 q23 :)
        have q25 := @instHFiniteOfTestable _ qi1
        have q26 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q22 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => e (X i) (Y i_1)) q24
        let q27 := HDist.measure (HDist.unif I)
        have q28 := @HMeasure.slim_of_testable _ q27 qi1
        have q29 := @instModMassMeasure I G (HDist.unif I)
        have q30 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q27) (fun i => ravg fun i_1 => e (X i) (Y i_1)) q26
        have q55 := fun (q31 : Probe) (q32 : NSA.Obj.El q31.obj → NSA.Obj.El I) (q33 : Plot q32) => have q34 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q31 :); have q36 := (plot_proof (fun
          (q35 : NSA.Obj.El q31.obj) => qi1) :); have q37 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q31) q34) (fun (q35 : NSA.Obj.El q31.obj) => qi1) q36 :); have q39 := (plot_proof (fun (q38 : NSA.Obj.El q31.obj) =>
          q25) :); have q40 := (@Plot.app _ _ _ _ _ _ _ _ q37 (fun (q38 : NSA.Obj.El q31.obj) => q25) q39 :); have q42 := (plot_proof (fun (q41 : NSA.Obj.El q31.obj) => qi2) :); have q43 := (@Plot.app _ _ _ _ _ _ _ _ q40 (fun
          (q41 : NSA.Obj.El q31.obj) => qi2) q42 :); have q53 := (fun (q44 : Probe) (q45 : NSA.Obj.El (Arr q44.obj q31.obj)) (q46 : NSA.Obj.El q44.obj → NSA.Obj.El I) (q47 : Plot q46) => have q48 := (@legal_auto _ _ _
          (@Obj.instAllLegal G κ C) V q44 :); have q49 := (Plot.app (Plot.app (@Flag.legal_d G κ C q44) q48) (Plot.app (lx q44) q47) :); have q50 := (Plot.app (@legal_ieval_const q44.obj q31.obj q45 q44) (plot_id q44) :);
          have q51 := (Plot.app (lx q44) (Plot.app (Plot.asLegal q33 q44) q50) :); (Plot.app (@Scale.legal_pow G 2 q44) (Plot.app q49 q51) :) :); have q54 := (@plot_fun q31 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q22 (fun i =>
          instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (X i_1) (X (q32 i)) ^ 2 :) q53 :); (Plot.app q43 q54 :)
        have q56 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q22 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => Flag.d (X i_1) (X i) ^ 2 :) q55
        have q57 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q27) (fun i => ravg fun i_1 => Flag.d (X i_1) (X i) ^ 2 :) q56
        have q58 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q28) c rfl
        have q59 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q28 q29 _ (@instSupportSupp I q27)
        have q60 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q30 (Sums.sub _ q57 q58) True.intro q0)); intro j; exact one _ (wx j)
  unfold c at *
  linarith only [A,B]
