-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.NSA.IPredTelescope
public import OAI.NumberTheory.RankCircuits.NSA.RSum
public import OAI.NumberTheory.RankCircuits.NSA.Cast
public import Mathlib.Algebra.Ring.Subring.Defs

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA.Scale

set_option synthInstance.maxSize 4096
variable {G H : Scale}

def intRing (G : Scale) : Subring ℤˢ where
  carrier := {a | G.Mod a}
  zero_mem' := by change G.Mod ((0 : ℤˢ) : ℝˢ); push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                            let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                            have q4 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                                            have q6 := fun (q1 : ¬Mod G 0) => Tropic.Step.cmp_z q3 (v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                                                            exact Classical.byContradiction q6)
  one_mem' := by change G.Mod ((1 : ℤˢ) : ℝˢ); push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                           let q4 := Tropic.Step.one q3
                                                           let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                                                           have q7 := fun (q1 : ¬Mod G 1) => have q6 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1
                                                             (Tropic.Step.cmp_z q3 (v G) q4 q4 q1) _ (Tropic.Mag.zero q3 q5 (v G)) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q6 :)
                                                           exact Classical.byContradiction q7)
  add_mem' {a b} ha hb := by change G.Mod ↑(a+b); push_cast; exact Mod.add ha hb
  neg_mem' {a} ha := by change G.Mod ↑(-a); push_cast; exact Mod.neg ha
  mul_mem' {a b} ha hb := by change G.Mod ↑(a*b); push_cast; exact Mod.mul ha hb

/-- Value-moderate internal integers at `G`; a signed sum of a small number of
  ones (`pos_sub_neg`), useful e.g. for telescoping over that many steps. -/
abbrev Integer (G : Scale) := ↥G.intRing
namespace Integer

variable (a b : G.Integer)

theorem mod : G.Mod (a : ℤˢ) := a.property

theorem legal_add : Legal (fun a b : G.Integer => a+b) := by
  change Legal (fun a b : G.Integer =>
    (⟨a.val + b.val, (a+b).property⟩ : G.Integer))
  exact fun I =>
          plot_fun fun J r x a =>
            plot_fun fun J_1 r x_1 a_1 =>
              plot_subtype_mk
                (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 + ρ.2)
                  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ)
                    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J_1)
                      (plot_val
                        (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))
                    (plot_val a_1)))

theorem legal_sub : Legal (fun a b : G.Integer => a-b) := by
  change Legal (fun a b : G.Integer =>
    (⟨a.val - b.val, (a-b).property⟩ : G.Integer))
  exact fun I =>
          plot_fun fun J r x a =>
            plot_fun fun J_1 r x_1 a_1 =>
              plot_subtype_mk
                (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 - ρ.2)
                  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ)
                    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J_1)
                      (plot_val
                        (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))
                    (plot_val a_1)))

theorem legal_mul : Legal (fun a b : G.Integer => a*b) := by
  change Legal (fun a b : G.Integer =>
    (⟨a.val * b.val, (a*b).property⟩ : G.Integer))
  exact fun I =>
          plot_fun fun J r x a =>
            plot_fun fun J_1 r x_1 a_1 =>
              plot_subtype_mk
                (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 * ρ.2)
                  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ)
                    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J_1)
                      (plot_val
                        (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))
                    (plot_val a_1)))

theorem legal_neg : Legal (fun a : G.Integer => -a) := by
  change Legal (fun a : G.Integer =>
    (⟨-a.val, (-a).property⟩ : G.Integer))
  exact fun I =>
          plot_fun fun J r x a =>
            plot_subtype_mk
              (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fun ρ => -ρ.2)
                (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J)
                  (plot_val a)))

/-- Scalar inclusion into a larger growth bound. -/
def widen (h : G ≤ H) (a : G.Integer) : H.Integer := ⟨a.val,a.mod.mono h⟩
theorem legal_widen : Legal (@widen G H) := by unfold widen; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : Obj.El (Arr ↑J ↑I)) (x : ∀ (j : Obj.El ↑J), G ≤ H) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : Obj.El (Arr ↑J_1 ↑J))
                                                 (x_1 : Obj.El ↑J_1 → Integer G) (a : Plot x_1) => @plot_subtype_mk J_1 (fun (i : Obj.El ↑J_1) => Obj.El (fixed ℤ)) (internalSpace Dyn) (fun (i : Obj.El ↑J_1) => instLawElInternalSpaceDyn
                                                 (fixed ℤ)) (fun (i : Obj.El ↑J_1) (x : Obj.El (fixed ℤ)) => x ∈ intRing H) (fun (i : Obj.El ↑J_1) => ↑(x_1 i)) (fun (i : Obj.El ↑J_1) => (fun {G H : Scale} (h : G ≤ H) (a : Integer G) =>
                                                 Mod.mono (mod a) h) (x (ieval r i)) (x_1 i)) (plot_val a)
@[simp] theorem coe_widen (h : G ≤ H) : (widen h a : ℤˢ) = (a : ℤˢ) := rfl

universe u
variable {I : Obj.{u}} [G.Small I]

def real (a : G.Integer) : ℝˢ := (a : ℤˢ)

theorem legal_real : Legal (@real G) := by unfold real; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ)
  (legal_auto Transfer.Prog.empty J) (plot_val a))
theorem real_mod : G.Mod (real a) := a.mod

theorem round_sum {f : I → G.Integer} (hf : Legal f) :
    (haveI := G.small_hFinite I
     let r := hsum (fun i => real (f i))
     (hfloor r : ℝˢ) = r) := by
  have := G.small_hFinite I
  have fi : Legal (fun i => (f i : ℤˢ)) := by exact fun I_1 => plot_fun fun J r x a => plot_val (Plot.app (hf J) a)
  obtain ⟨g,hg⟩ := fi.internal
  unfold real
  simp_rw [fun i => congrFun hg i]
  (suffices q0 : ∀ {x10 : Type u}, ∀ (capture : Finite x10), ∀ (x12 : x10 → ℤ), @Eq ℝ (@Int.cast ℝ _ (@Int.floor ℝ _ _ _ (@FMeasure.eval x10 (@FMeasure.count x10 (@Finset.univ x10 (@Fintype.ofFinite x10 (HFinset.univ._proof_1
     ⟨⟨PUnit.unit, x10⟩, capture⟩)))) (fun i => Int.cast (x12 i))))) (@FMeasure.eval x10 (@FMeasure.count x10 (@Finset.univ x10 (@Fintype.ofFinite x10 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x10⟩, capture⟩)))) (fun i => Int.cast (x12 i))) from
     (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q13 := @small_hFinite _ _ qi1
      let q14 := hsum fun i => hintCast (ieval g i)
      let q15 := hfloor q14
      let q16 := HMeasure.count (HFinset.univ I)
      let q17 : (Obj.El (Arr I (fixed ℝ))) := opackOn (HFinset.pred (HMeasure.supp q16)) fun i => hintCast (ieval g i)
      have q55 := fun (q1 : ShelfModel.Stage) => have q53 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q51 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u)
        (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i =>
        ℤ) q7 (@Transfer.tr_std q5.stage Type ℤ) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q49 := (fun (q10 : Reidx q5.stage) (q11 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run i)) → ℤ)
        (q12 : Rep q10.stage g q11) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q5.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
        (Rep.reidx q3 q5) q10) :); have q20 := (fun (q19 : ShelfModel.Sample) => q6 (q10.run q19) :); have q21 := (@Transfer.Prog.models_assumeProof q10.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finite ρ.2) _
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) q13 (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run i))⟩) q20 q18 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.univ._proof_2 _ q13) _ q21 :); have q23 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
        (Type u)) Transfer.Prog.empty I) (HFinset.univ I) (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run i))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q5.run (q10.run i))) (Fintype.ofFinite (q2 (q5.run (q10.run i))))) q18 q22 :);
        have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 I (HFinset.univ I)) _ q23 :); have q25 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) q16 (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run i))⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count (q2 (q5.run (q10.run i)))
        (@Finset.univ (q2 (q5.run (q10.run i))) (Fintype.ofFinite (q2 (q5.run (q10.run i)))))) q18 q24 :); have q37 := (fun (q26 : Obj.El I) (q27 : Reidx q10.stage) (q28 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run (q27.run i))))
        (q29 : Rep q27.stage q26 q28) => have q30 := (@hintCast._proof_1 ℝ Real.instIntCast (ieval g q26) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q5.run (q10.run
        (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q31
        (@Transfer.tr_std q27.stage Type ℤ) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℤ)) _ g _ (fun i => q11 (q27.run i)) q32 (Rep.reidx q12 q27) :); have q34 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) I _ q26 _ q28 q33 q29 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℤ) g q26) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (ieval g q26) _ (fun i => q11
        (q27.run i) (q28 i)) (@Transfer.Prog.models_empty q27.stage) q35 :); (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q36 :) :); have q38 := (opackOn_rep _ _ (fun i => hintCast (ieval g i)) _ _ (fun i i_1 => Int.cast (q11 i i_1)) (Rep.reidx
        (Rep.reidx q3 q5) q10) (@Transfer.tr_std q10.stage Type ℝ) q37 (HFinset.pred (HMeasure.supp q16)) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I (fixed ℝ)) _ q17 _ (fun i i_1 => Int.cast
        (q11 i i_1)) q25 q38 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 I q16 q17) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q14 _ (fun (i : ShelfModel.Sample) =>
        @FMeasure.eval (q2 (q5.run (q10.run i))) (@FMeasure.count (q2 (q5.run (q10.run i))) (@Finset.univ (q2 (q5.run (q10.run i))) (Fintype.ofFinite (q2 (q5.run (q10.run i)))))) (fun i_1 => Int.cast (q11 i i_1)))
        (@Transfer.Prog.models_empty q10.stage) q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (hfloor._proof_1 q14) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q15 _ (fun (i : ShelfModel.Sample) =>
        @Int.floor ℝ _ _ _ (@FMeasure.eval (q2 (q5.run (q10.run i))) (@FMeasure.count (q2 (q5.run (q10.run i))) (@Finset.univ (q2 (q5.run (q10.run i))) (Fintype.ofFinite (q2 (q5.run (q10.run i)))))) (fun i_1 => Int.cast (q11 i i_1))))
        (@Transfer.Prog.models_empty q10.stage) q42 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast q15) _ q43 :); have q45 := (Transfer.tr_eq _ _ (hintCast q15) q14 _ _ q44 q40 :); have q47 := (fun
        (q46 : ShelfModel.Sample) => q0 (q6 (q10.run q46)) (q11 q46) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q45 q47) :) :); (Transfer.discharge _ _ (Arr I (fixed ℤ)) _ _ q9 q49 :) :); (Transfer.dischargeProof _ _ _ (id
        (@small_hFinite _ _ qi1)) _ q4 q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q53 :)
      exact Transfer.doneClose _ _ q55); rename_i qc0; clear I qc0 round_sum f hf this fi g hg; intro I capture g)
  simp
  norm_cast
  exact Int.floor_intCast _

open Classical in
/-- Hyperfinite sum (expects a legal family); through `real_sum` agnostic to
  implementation via floors. -/
def sum (f : I → G.Integer) : G.Integer :=
 if hf : Legal f then
  haveI := G.small_hFinite I
  ⟨hfloor (hsum (fun i => real (f i))), by
    change G.Mod (hfloor _)
    rw [round_sum hf]
    exact heval_mod _ (by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_real J) (Plot.app (hf J) a)) (fun i _ => (f i).mod)⟩
 else 0

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem legal_sum : Legal (@sum G) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Obj), Plot x → ∀ (x_1 : ∀ (i : Obj.El ↑I), Small G (x i)), Plot x_1 → ∀ (x_2 : (i : Obj.El ↑I) → Obj.El (x i) → Integer G), Plot x_2 → Plot fun i => sum (x_2 i) from fun I => plot_fun
    fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex a r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex a_1 r_1) x_2 a_2
  refine fun T I hI m hm f hf => (?_ : Plot fun i => sum (f i))
  simp only [sum, dif_pos (hf.legal _)]
  (set_option backward.isDefEq.respectTransparency false in
   have q21 : (∀ (I : Obj) [Small G I], HFinite I) := small_hFinite G
   have q22 : (∀ (q1 : Obj.El T.obj), @Membership.mem (Obj.El (fixed ℤ)) (Subring (Obj.El (fixed ℤ))) _ (intRing G) (@hfloor (@hsum (I q1) (q21 (I q1)) (fun i => real (f q1 i))))) := fun (q1 : Obj.El T.obj) =>
     have q2 : (HFinite (I q1)) := (@small_hFinite _ _ (m q1) :); have q3 : (have r : Obj.El (fixed Real) := @hsum (I q1) q2 fun (i : Obj.El (I q1)) => @real G (f q1 i); @Eq (Hy Real) (@hintCast Real Real.instIntCast
                                                                    (hfloor r)) r) := (@round_sum _ _ (m q1) _ (@Plot.legal T _ _ _ f hf q1) :);
     have q4 : (@Eq Prop (@Mod G (@hintCast ℝ _ (@hfloor (@hsum (I q1) q2 (fun i => real (f q1 i)))))) (@Mod G (@hsum (I q1) q2 (fun i => real (f q1 i))))) := (id (@congrArg _ Prop _ _ (fun _a => Mod G _a) q3) :);
     have q5 : (@Testable (@ISub (I q1) (@HFinset.pred (I q1) (@HFinset.univ (I q1) q2)))) := (@testable_sub _ (@HFinset.pred (I q1) (@HFinset.univ (I q1) q2)) (@Small.testable _ _ (m q1)) :);
     have q6 : (@Light (I q1) G (@HFinset.univ (I q1) q2)) := (@instLightOfSmall _ _ (m q1) (@HFinset.univ (I q1) q2) :); have q15 : (∀ (q7 : Probe), Plot fun (i : Obj.El q7.obj) (i_1 : Obj.El (I q1)) => real (f q1 i_1)) := (fun
     (q7 : Probe) => have q13 : (∀ (q8 : Probe) (q9 : Obj.El (Arr q8.obj q7.obj)) (q10 : Obj.El q8.obj → Obj.El (I q1)), Plot q10 → Plot fun i => real (f q1 (q10 i))) := (fun (q8 : Probe) (q9 : Obj.El (Arr q8.obj q7.obj))
     (q10 : Obj.El q8.obj → Obj.El (I q1)) (q11 : Plot q10) => have q12 : (Plot fun i => real (f q1 (q10 i))) := (Plot.app (@legal_real G q8) (Plot.app (Plot.legal hf q1 q8) q11) :); (q12 :) :);
     have q14 : (Plot fun (i : Obj.El q7.obj) (i_1 : Obj.El (I q1)) => real (f q1 i_1)) := (@plot_fun q7 (fun i => Obj.El (I q1)) (fun i x => Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn
     (I q1)) (fun i x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i i_1 => real (f q1 i_1)) q13 :); (q14 :) :);
     have q18 : (∀ (q16 : Obj.El (I q1)), (@Membership.mem (Obj.El (I q1)) (Obj.El (HFinset (I q1))) _ (@HMeasure.supp (I q1) (@HMeasure.count (I q1) (@HFinset.univ (I q1) q2))) q16) → Mod G (hintCast (f q1 q16).val)) := (fun (q16 : Obj.El
     (I q1)) (q17 : @Membership.mem (Obj.El (I q1)) (Obj.El (HFinset (I q1))) _ (@HMeasure.supp (I q1) (@HMeasure.count (I q1) (@HFinset.univ (I q1) q2))) q16) => @mod G (f q1 q16) :);
     have q19 : (@Mod G (@heval (I q1) (@HMeasure.count (I q1) (@HFinset.univ (I q1) q2)) (fun i => real (f q1 i)))) := (@heval_mod _ _ _ (@instSlimSupportCountOfTestableISubPred _ _ q5) _ (@instModMassCountOfLight _ _ _ q6) q15 q18 :);
     have q20 : (@Membership.mem (Obj.El (fixed ℤ)) (Subring (Obj.El (fixed ℤ))) _ (intRing G) (@hfloor (@hsum (I q1) q2 (fun i => real (f q1 i))))) := (@id (@Membership.mem (Obj.El (fixed ℤ)) (Subring (Obj.El (fixed ℤ))) _ (intRing G)
     (@hfloor (@hsum (I q1) q2 (fun i => real (f q1 i))))) (Eq.mpr q4 q19) :); (q20 :)
   have q26 : (∀ (q23 : Obj.El T.obj), @Transfer.Prog.Fits ((_ : PUnit.{1}) × ℝ) (fun ρ => ℤ) (fun ρ => ⌊ρ.2⌋) (@Transfer.Prog.push (PUnit.{1}) (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (@hsum (I q23) (q21 (I q23)) (fun i => real
     (f q23 i)))) (fixed ℤ)) := fun (q23 : Obj.El T.obj) => have q24 : (HFinite (I q23)) := (@small_hFinite _ _ (m q23) :);
     have q25 : (@Transfer.Prog.Fits ((_ : PUnit.{1}) × ℝ) (fun ρ => ℤ) (fun ρ => ⌊ρ.2⌋) (@Transfer.Prog.push (PUnit.{1}) (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (@hsum (I q23) q24 (fun i => real (f q23 i))))
       (fixed ℤ)) := (hfloor._proof_1 (@hsum (I q23) q24 (fun i => real (f q23 i))) :); (q25 :)
   have q27 : (Plot fun (x : Obj.El T.obj) => Transfer.Prog.empty) := @legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty T
   have q31 : (∀ (q28 : Obj.El T.obj), @HMeasure.SlimSupport (I q28) (@HMeasure.count (I q28) (@HFinset.univ (I q28) (q21 (I q28))))) := fun (q28 : Obj.El T.obj) => have q29 : (HFinite (I q28)) := (@small_hFinite _ _ (m q28) :);
     have q30 : (@Testable (@ISub (I q28) (@HFinset.pred (I q28) (@HFinset.univ (I q28) q29)))) := (@testable_sub _ (@HFinset.pred (I q28) (@HFinset.univ (I q28) q29)) (@Small.testable _ _ (m q28)) :);
     (@instSlimSupportCountOfTestableISubPred _ _ q30 :)
   have q35 : (∀ (q32 : Obj.El T.obj), @Transfer.Prog.Fits ((ρ : (_ : PUnit.{1}) × Type _) × Finset ρ.2) (fun ρ => FMeasure ρ.1.2) (fun ρ => FMeasure.count ρ.2) (@Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Finset ρ.2) (HFinset
     (I q32)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty (I q32)) (@HFinset.univ (I q32) (q21 (I q32)))) (HMeasure (I q32))) := fun (q32 : Obj.El T.obj) =>
     have q33 : (HFinite (I q32)) := (@small_hFinite _ _ (m q32) :); have q34 : (@Transfer.Prog.Fits ((ρ : (_ : PUnit.{1}) × Type _) × Finset ρ.2) (fun ρ => FMeasure ρ.1.2) (fun ρ => FMeasure.count ρ.2) (@Transfer.Prog.push
                                                                       ((_ : PUnit.{1}) × Type _) (fun ρ => Finset ρ.2) (HFinset (I q32)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty
                                                                       (I q32)) (@HFinset.univ (I q32) q33)) (HMeasure (I q32))) := (@HMeasure.count._proof_1 (I q32) (@HFinset.univ (I q32) q33) :); (q34 :)
   have q36 : (Plot fun i => Transfer.Prog.push Unit (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty (I i)) := Transfer.Prog.plot_push _ (fun ρ => Type _) q27 hI
   have q40 : (∀ (q37 : Obj.El T.obj), @Transfer.Prog.Fits ({ ρ : (_ : PUnit.{1}) × Type _ // Finite ρ.2 }) (fun ρ => Finset ρ.1.2) (fun (ρ : { ρ : (_ : PUnit.{1}) × Type _ // Finite ρ.2 }) => @Finset.univ ρ.1.2 (@Fintype.ofFinite ρ.1.2
     (HFinset.univ._proof_1 ρ))) (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × Type _) (fun ρ => Finite ρ.2) (HFinite (I q37)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty (I q37)) (q21
     (I q37))) (HFinset (I q37))) := fun (q37 : Obj.El T.obj) => have q38 : (HFinite (I q37)) := (@small_hFinite _ _ (m q37) :);
     have q39 : (@Transfer.Prog.Fits ({ ρ : (_ : PUnit.{1}) × Type _ // Finite ρ.2 }) (fun ρ => Finset ρ.1.2) (fun (ρ : { ρ : (_ : PUnit.{1}) × Type _ // Finite ρ.2 }) => @Finset.univ ρ.1.2 (@Fintype.ofFinite ρ.1.2
       (HFinset.univ._proof_1 ρ))) (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × Type _) (fun ρ => Finite ρ.2) (HFinite (I q37)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty (I q37)) q38)
       (HFinset (I q37))) := (@HFinset.univ._proof_2 _ (@small_hFinite _ _ (m q37)) :); (q39 :)
   have q42 : (∀ (q41 : Obj.El T.obj), HFinite (I q41)) := fun (q41 : Obj.El T.obj) => @small_hFinite _ _ (m q41)
   have q43 : (Plot fun i => Transfer.Prog.assumeProof ((_ : Unit) × Type _) (fun ρ => Finite ρ.snd) (HFinite (I i)) (Transfer.Prog.push Unit (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty (I i))
     (q42 i)) := @Transfer.Prog.plot_assumeProof _ _ (fun ρ => Finite ρ.2) _ _ q42 q36
   have q44 : (@Plot T (fun i => Transfer.Prog.Env ((ρ : (_ : Unit) × Type _) × Finset ρ.snd)) (internalSpace Dyn) _ (fun (i : Obj.El T.obj) => @Transfer.Prog.push ((_ : Unit) × Type _) (fun ρ => Finset ρ.snd) (HFinset (I i))
     (Transfer.Prog.push Unit (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty (I i)) (@HFinset.univ (I i) (q21 (I i))))) := @Transfer.Prog.plot_push _ _ (fun ρ => Finset ρ.2) _ _ (fun (i : Obj.El T.obj) => @HFinset.univ
     (I i) (q21 (I i))) q36 (@Transfer.Prog.plot_read _ _ _ _ _ _ q40 q43)
   have q51 : (∀ (q45 : Probe) (q46 : Obj.El (Arr q45.obj T.obj)) (q47 : (j : Obj.El q45.obj) → Obj.El (I (ieval q46 j))), Plot q47 → Plot fun i => real (f (ieval q46 i) (q47 i))) := fun (q45 : Probe) (q46 : Obj.El (Arr q45.obj T.obj))
     (q47 : (j : Obj.El q45.obj) → Obj.El (I (ieval q46 j))) (q48 : Plot q47) => have q49 : (Plot fun i => ieval q46 i) := (Plot.app (@legal_ieval_const q45.obj T.obj q46 q45) (plot_id q45) :);
     have q50 : (Plot fun i => f (ieval q46 i) (q47 i)) := (Plot.app (Plot.app (Plot.asLegal hf q45) q49) q48 :); (Plot.app (@legal_real G q45) q50 :)
   have q52 : (Plot fun i i_1 => real (f i i_1)) := @plot_fun T (fun i => Obj.El (I i)) (fun i x => Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn (I i)) (fun i x => instLawElInternalSpaceDyn
     (fixed ℝ)) (fun i i_1 => real (f i i_1)) q51
   have q53 : (@Plot T (fun i => Obj.El (fixed ℝ)) (internalSpace Dyn) _ (fun (i : Obj.El T.obj) => @heval (I i) (@HMeasure.count (I i) (@HFinset.univ (I i) (q21 (I i)))) (fun i_1 => real (f i i_1)))) := @plot_heval _ _ _ q31 _ hI
     (@Transfer.Prog.plot_read _ _ _ _ _ _ q35 q44) q52
   have q54 : (@Plot T (fun i => Obj.El (fixed ℤ)) (internalSpace Dyn) _ (fun (i : Obj.El T.obj) => @Transfer.Prog.read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℤ) (fun ρ => ⌊ρ.2⌋) (@Transfer.Prog.push (PUnit.{1}) (fun ρ => ℝ)
     (fixed ℝ) Transfer.Prog.empty (@hsum (I i) (q21 (I i)) (fun i_1 => real (f i i_1)))) (fixed ℤ) (q26 i))) := @Transfer.Prog.plot_read _ _ _ _ _ _ q26 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q27 q53)
   exact @plot_subtype_mk _ _ _ _ _ _ q22 q54)

theorem real_sum {f : I → G.Integer} (hf : Legal f) :
    (haveI := G.small_hFinite I; real (sum f) = hsum (fun i => real (f i))) := by rw [sum, dif_pos hf]; exact round_sum hf

theorem real_inj : Function.Injective (@real G) := by
  intro a b h
  apply Subtype.ext
  unfold real at h
  exact_mod_cast h

@[simp] theorem real_add : real (a + b) = real a + real b := by simp [real]; push_cast; rfl
@[simp] theorem real_sub : real (a - b) = real a - real b := by simp [real]; push_cast; rfl
@[simp] theorem real_mul : real (a * b) = real a * real b := by simp [real]; push_cast; rfl
@[simp] theorem real_zero : real (0 : G.Integer) = 0 := by simp [real]
@[simp] theorem real_one : real (1 : G.Integer) = 1 := by simp [real]

@[simp] theorem sum_zero : sum (fun _ : I => (0 : G.Integer)) = 0 := by
  apply real_inj; have := G.small_hFinite I
  rw [real_sum (hf := by exact fun I_1 => plot_fun fun J r x a => legal_auto 0 J)]; simp only [real_zero]
  (suffices q0 : ∀ {x5 : Type u}, ∀ (capture : Finite x5), @Eq ℝ (@FMeasure.eval x5 (@FMeasure.count x5 (@Finset.univ x5 (@Fintype.ofFinite x5 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x5⟩, capture⟩)))) (fun i => 0)) 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q7 := @small_hFinite _ _ qi1
      let q8 := HMeasure.count (HFinset.univ I)
      let q9 : (Obj.El (Arr I (fixed ℝ))) := opackOn (HFinset.pred (HMeasure.supp q8)) fun i => 0
      have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q27 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u)
        (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q11 := (@Transfer.Prog.models_assumeProof q5.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finite ρ.2) _
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) q7 (fun i => ⟨PUnit.unit, q2 (q5.run i)⟩) q6 q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.univ._proof_2 _ q7) _ q11 :); have q13 := (@Transfer.Prog.models_push q5.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
        (Type u)) Transfer.Prog.empty I) (HFinset.univ I) (fun i => ⟨PUnit.unit, q2 (q5.run i)⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q5.run i)) (Fintype.ofFinite (q2 (q5.run i)))) q10 q12 :);
        have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 I (HFinset.univ I)) _ q13 :); have q15 := (@Transfer.Prog.models_push q5.stage ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) q8 (fun i => ⟨PUnit.unit, q2 (q5.run i)⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count (q2 (q5.run i)) (@Finset.univ (q2
        (q5.run i)) (Fintype.ofFinite (q2 (q5.run i))))) q10 q14 :); have q20 := (fun (q16 : Obj.El I) (q17 : Reidx q5.stage) (q18 : (i : ShelfModel.Sample) → q2 (q5.run (q17.run i))) (q19 : Rep q17.stage q16 q18) =>
        @Transfer.tr_std q17.stage ℝ 0 :); have q21 := (opackOn_rep _ _ (fun i => 0) _ _ (fun i i_1 => 0) (Rep.reidx q3 q5) (@Transfer.tr_std q5.stage Type ℝ) q20 (HFinset.pred (HMeasure.supp q8)) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I (fixed ℝ)) _ q9 _ (fun i i_1 => 0) q15 q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 I q8 q9) _ q22 :);
        have q24 := (Transfer.tr_eq _ _ (hsum fun (i : Obj.El I) => OfNat.ofNat (nat_lit 0)) _ _ _ q23 (@Transfer.tr_std q5.stage ℝ 0) :); have q26 := (Transfer.finish _ _ q24 (fun (q25 : ShelfModel.Sample) => q0 (q6 q25)) :);
        (Transfer.doneBase q5.stage _ q26 :) :); (Transfer.dischargeProof _ _ _ (id (@small_hFinite _ _ qi1)) _ q4 q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q29 :)
      exact Transfer.doneClose _ _ q31); rename_i qc0; clear I qc0 sum_zero this; intro I capture); simp

theorem sum_congr {f g : I → G.Integer}
    (h : ∀ i, f i = g i) : sum f = sum g := by cases funext h; rfl

theorem sum_eq_single (i : I) (f : I → G.Integer)
    (h : ∀ j, j ≠ i → f j = 0) (hf : Legal f) :
    sum f = f i := by
  apply real_inj; have := G.small_hFinite I
  rw [real_sum (hf := by exact fun I => hf I)]
  classical
  rw [show (fun j => (f j).real) = fun j => if j = i then (f i).real else 0 from
    funext (fun j => by by_cases e:j=i <;> simp [e,h])]
  generalize (f i).real = r
  (suffices q0 : ∀ {x10 : Type u}, ∀ (capture : Finite x10), ∀ (x12 : x10), ∀ (x13 : ℝ), @Eq ℝ (@FMeasure.eval x10 (@FMeasure.count x10 (@Finset.univ x10 (@Fintype.ofFinite x10 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x10⟩, capture⟩))))
     (fun j => if j = x12 then x13 else 0)) x13 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q12 := @small_hFinite _ _ qi1
      let q13 := HMeasure.count (HFinset.univ I)
      let q14 := opackOn (HFinset.pred (HMeasure.supp q13)) fun j => if j = i then r else 0
      have q50 := fun (q1 : ShelfModel.Stage) => have q48 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q46 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q44 := (fun (q7 : Reidx q5.stage)
        (q8 : (i : ShelfModel.Sample) → q2 (q5.run (q7.run i))) (q9 : Rep q7.stage i q8) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q5.run (q7.run i)))
        (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q17 := (@Transfer.Prog.models_assumeProof q7.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
        (GermKit.U.standard (Type u)) Transfer.Prog.empty I) q12 (fun i => ⟨PUnit.unit, q2 (q5.run (q7.run i))⟩) (fun (q16 : ShelfModel.Sample) => q6 (q7.run q16)) q15 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.univ._proof_2 _ q12) _ q17 :); have q19 := (@Transfer.Prog.models_push q7.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
        (Type u)) Transfer.Prog.empty I) (HFinset.univ I) (fun i => ⟨PUnit.unit, q2 (q5.run (q7.run i))⟩) (fun (x26 : ShelfModel.Sample) => @Finset.univ (q2 (q5.run (q7.run x26))) (Fintype.ofFinite (q2 (q5.run (q7.run x26))))) q15 q18 :);
        have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 I (HFinset.univ I)) _ q19 :); have q21 := (@Transfer.Prog.models_push q7.stage ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) q13 (fun i => ⟨PUnit.unit, q2 (q5.run (q7.run i))⟩) (fun (x28 : ShelfModel.Sample) => @FMeasure.count (q2 (q5.run (q7.run x28)))
        (@Finset.univ (q2 (q5.run (q7.run x28))) (Fintype.ofFinite (q2 (q5.run (q7.run x28)))))) q15 q20 :); have q42 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q7.stage r q10) => have q34 := (fun (q22 : Obj.El I)
        (q23 : Reidx q7.stage) (q24 : (i : ShelfModel.Sample) → q2 (q5.run (q7.run (q23.run i)))) (q25 : Rep q23.stage q22 q24) => have q26 := (@ite_internal (fixed ℝ) (q22 = i) (Classical.propDecidable (q22 = i)) r 0 :);
        have q27 := (@icond._proof_1 (fixed ℝ) (truthData (q22 = i)) r 0 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) (@Transfer.Prog.models_empty q23.stage)
        (@Transfer.tr_std q23.stage Type ℝ) :); have q29 := (Transfer.tr_eq _ _ _ _ _ _ q25 (Rep.reidx q9 q23) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (truthData (q22 = i)) _ (fun i => q24 i = q8
        (q23.run i)) q28 (Transfer.rep_truthData _ _ q29) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed ℝ) _ r _ (fun i => q10 (q23.run i)) q30 (Rep.reidx q11 q23) :); have q32 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) (fixed ℝ) _ 0 _ (fun i => 0) q31 (@Transfer.tr_std q23.stage ℝ 0) :); (Transfer.rep_rewrite _ _ _ q26 _ _ (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q32) :) :); have q35 := (opackOn_rep _ _ (fun j =>
        if j = i then r else 0) _ _ (fun i j => if j = q8 i then q10 i else 0) (Rep.reidx (Rep.reidx q3 q5) q7) (@Transfer.tr_std q7.stage Type ℝ) q34 (HFinset.pred (HMeasure.supp q13)) :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ℝ) (Arr I (fixed ℝ)) _ q14 _ (fun i j => if j = q8 i then q10 i else 0) q21 q35 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 I q13 q14) _ q36 :); have q38 := (Transfer.tr_eq _ _ (hsum fun j =>
        if j = i then r else 0) _ _ _ q37 q11 :); have q40 := (fun (q39 : ShelfModel.Sample) => q0 (q6 (q7.run q39)) (q8 q39) (q10 q39) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q38 q40) :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℝ) q42 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q5) q44 :) :); (Transfer.dischargeProof _ _ _ (id (@small_hFinite _ _ qi1)) _ q4 q46 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q48 :)
      exact Transfer.doneClose _ _ q50); rename_i qc0; clear I qc0 sum_eq_single i f h hf this r; intro I capture i r); simp

theorem sum_add {f g : I → G.Integer}
    (hf : Legal f) (hg : Legal g) :
    sum (fun i => f i + g i) = sum f + sum g := by
  apply real_inj; have := G.small_hFinite I
  rw [real_sum (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_add J) (Plot.app (hf J) a)) (Plot.app (hg J) a)),real_add,real_sum (hf := by exact fun I => hf I),real_sum (hf := by exact fun I => hg I)]
  obtain ⟨r,hr⟩ := (show Legal (fun i => real (f i)) by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_real J) (Plot.app (hf J) a)).internal
  obtain ⟨s,hs⟩ := (show Legal (fun i => real (g i)) by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_real J) (Plot.app (hg J) a)).internal
  simp only [real_add,fun i => congrFun hr i,fun i => congrFun hs i]
  (suffices q0 : ∀ {x13 : Type u}, ∀ (capture : Finite x13), ∀ (x15 : x13 → ℝ), ∀ (x16 : x13 → ℝ), @Eq ℝ (@FMeasure.eval x13 (@FMeasure.count x13 (@Finset.univ x13 (@Fintype.ofFinite x13 (HFinset.univ._proof_1
     ⟨⟨PUnit.unit, x13⟩, capture⟩)))) (fun i => x15 i + x16 i)) (@HAdd.hAdd ℝ ℝ ℝ _ (@FMeasure.eval x13 (@FMeasure.count x13 (@Finset.univ x13 (@Fintype.ofFinite x13 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x13⟩, capture⟩)))) (fun i => x15 i))
     (@FMeasure.eval x13 (@FMeasure.count x13 (@Finset.univ x13 (@Fintype.ofFinite x13 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x13⟩, capture⟩)))) (fun i => x16 i))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q19 := @small_hFinite _ _ qi1
      have q20 := @HMeasure.eval._proof_1 I (HMeasure.count (HFinset.univ I)) (opackOn (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ I)))) fun i => ieval r i + ieval s i)
      have q48 := @instAddHy._proof_1 ℝ Real.instAdd (hsum fun i => ieval r i) (hsum fun i => ieval s i)
      have q49 := @HMeasure.eval._proof_1 I (HMeasure.count (HFinset.univ I)) (opackOn (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ I)))) fun i => ieval r i)
      have q64 := @HMeasure.eval._proof_1 I (HMeasure.count (HFinset.univ I)) (opackOn (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ I)))) fun i => ieval s i)
      have q92 := fun (q1 : ShelfModel.Stage) => have q90 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q88 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u)
        (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i =>
        ℝ) q7 (@Transfer.tr_std q5.stage Type ℝ) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q86 := (fun (q10 : Reidx q5.stage) (q11 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run i)) → ℝ)
        (q12 : Rep q10.stage r q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q5.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
        (Rep.reidx q3 q5) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q13 (@Transfer.tr_std q10.stage Type ℝ) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q14 :); have q84 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run (q16.run i))) → ℝ) (q18 : Rep q16.stage s q17) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u)
        (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q5.run (q10.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q16) :); have q23 := (fun (q22 : ShelfModel.Sample) => q6 (q10.run
        (q16.run q22)) :); have q24 := (@Transfer.Prog.models_assumeProof q16.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) q19
        (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run (q16.run i)))⟩) q23 q21 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ q19) _ q24 :); have q26 := (@Transfer.Prog.models_push q16.stage
        ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (HFinset.univ I) (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run
        (q16.run i)))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q5.run (q10.run (q16.run i)))) (Fintype.ofFinite (q2 (q5.run (q10.run (q16.run i)))))) q21 q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HMeasure.count._proof_1 I (HFinset.univ I)) _ q26 :); have q28 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
        (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (HMeasure.count (HFinset.univ I)) (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run (q16.run i)))⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count (q2 (q5.run (q10.run (q16.run i))))
        (@Finset.univ (q2 (q5.run (q10.run (q16.run i)))) (Fintype.ofFinite (q2 (q5.run (q10.run (q16.run i))))))) q21 q27 :); have q45 := (fun (q29 : Obj.El I) (q30 : Reidx q16.stage) (q31 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run
        (q16.run (q30.run i))))) (q32 : Rep q30.stage q29 q31) => have q33 := (@instAddHy._proof_1 ℝ Real.instAdd (ieval r q29) (ieval s q29) :); have q34 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q16) q30 :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q5.run (q10.run (q16.run (q30.run i))))) (@Transfer.Prog.models_empty q30.stage) q34 :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q35 (@Transfer.tr_std q30.stage Type ℝ) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I
        (fixed ℝ)) _ r _ (fun i => q11 (q16.run (q30.run i))) q36 (Rep.reidx (Rep.reidx q12 q16) q30) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q29 _ q31 q37 q32 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I (fixed ℝ) r q29) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval r q29) _ (fun i => q11 (q16.run (q30.run i)) (q31 i)) (@Transfer.Prog.models_empty q30.stage) q39 :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℝ)) _ s _ (fun i => q17 (q30.run i)) q36 (@Rep.reidx _ _ _ s q17 q18 q30) :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ q29 _ q31 q41 q32 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℝ) s q29) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval s q29) _ (fun i => q17
        (q30.run i) (q31 i)) q40 q43 :); (Transfer.Prog.rep_read _ _ _ _ _ q33 _ q44 :) :); have q46 := (opackOn_rep _ _ (fun i => ieval r i + ieval s i) _ _ (fun i i_1 => q11 (q16.run i) i_1 + q17 i i_1) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q10) q16) (@Transfer.tr_std q16.stage Type ℝ) q45 (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ I)))) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I (fixed ℝ)) _ (opackOn
        (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ I)))) fun i => ieval r i + ieval s i) _ (fun i i_1 => q11 (q16.run i) i_1 + q17 i i_1) q28 q46 :); have q60 := (fun (q50 : Obj.El I) (q51 : Reidx q16.stage)
        (q52 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run (q16.run (q51.run i))))) (q53 : Rep q51.stage q50 q52) => have q54 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q16) q51 :); have q55 := (Transfer.Prog.models_push _
        (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q5.run (q10.run (q16.run (q51.run i))))) (@Transfer.Prog.models_empty q51.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q55 (@Transfer.tr_std q51.stage Type ℝ) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℝ)) _ r _ (fun i => q11 (q16.run (q51.run i))) q56
        (Rep.reidx (Rep.reidx q12 q16) q51) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q50 _ q52 q57 q53 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℝ) r q50) _ q58 :) :);
        have q61 := (opackOn_rep _ _ (fun i => ieval r i) _ _ (fun i i_1 => q11 (q16.run i) i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q16) (@Transfer.tr_std q16.stage Type ℝ) q60 (HFinset.pred (HMeasure.supp (HMeasure.count
        (HFinset.univ I)))) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I (fixed ℝ)) _ (opackOn (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ I)))) fun i => ieval r i) _ (fun i i_1 => q11
        (q16.run i) i_1) q28 q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hsum fun i => ieval r i) _ (fun (i : ShelfModel.Sample) => @FMeasure.eval (q2 (q5.run (q10.run (q16.run i)))) (@FMeasure.count (q2
        (q5.run (q10.run (q16.run i)))) (@Finset.univ (q2 (q5.run (q10.run (q16.run i)))) (Fintype.ofFinite (q2 (q5.run (q10.run (q16.run i))))))) (fun i_1 => q11 (q16.run i) i_1)) (@Transfer.Prog.models_empty q16.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q49 _ q62) :); have q75 := (fun (q65 : Obj.El I) (q66 : Reidx q16.stage) (q67 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run (q16.run (q66.run i))))) (q68 : Rep q66.stage q65 q67) =>
        have q69 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q16) q66 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q5.run (q10.run (q16.run (q66.run i)))))
        (@Transfer.Prog.models_empty q66.stage) q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q70 (@Transfer.tr_std q66.stage Type ℝ) :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℝ)) _ s _ (fun i => q17 (q66.run i)) q71 (Rep.reidx q18 q66) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q65 _ q67 q72 q68 :);
        (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℝ) s q65) _ q73 :) :); have q76 := (opackOn_rep _ _ (fun i => ieval s i) _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q16) (@Transfer.tr_std q16.stage Type ℝ) q75
        (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ I)))) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I (fixed ℝ)) _ (opackOn (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ I))))
        fun i => ieval s i) _ (fun i i_1 => q17 i i_1) q28 q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hsum fun i => ieval s i) _ (fun (i : ShelfModel.Sample) => @FMeasure.eval (q2 (q5.run (q10.run
        (q16.run i)))) (@FMeasure.count (q2 (q5.run (q10.run (q16.run i)))) (@Finset.univ (q2 (q5.run (q10.run (q16.run i)))) (Fintype.ofFinite (q2 (q5.run (q10.run (q16.run i))))))) (fun i_1 => q17 i i_1)) q63
        (Transfer.Prog.rep_read _ _ _ _ _ q64 _ q77) :); have q79 := (Transfer.tr_eq _ _ (hsum fun i => ieval r i + ieval s i) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q47) (Transfer.Prog.rep_read _ _ _ _ _ q48 _ q78) :);
        have q82 := (fun (q80 : ShelfModel.Sample) => q0 (q6 (q10.run (q16.run q80))) (q11 (q16.run q80)) (q17 q80) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q79 q82) :) :); (Transfer.discharge _ _ (Arr I
        (fixed ℝ)) _ _ q15 q84 :) :); (Transfer.discharge _ _ (Arr I (fixed ℝ)) _ _ q9 q86 :) :); (Transfer.dischargeProof _ _ _ (id (@small_hFinite _ _ qi1)) _ q4 q88 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q90 :)
      exact Transfer.doneClose _ _ q92); rename_i qc0; clear I qc0 sum_add f g hf hg this r hr s hs; intro I capture r s); simp [Finset.sum_add_distrib]

theorem sum_ite_eq [DecidableEq I] (i : I) (a : G.Integer) :
    sum (fun j => if j = i then a else 0) = a := by
  rw [sum_eq_single (hf := by exact fun I_1 => plot_fun fun J r x a_1 => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto I J)) a_1) (legal_auto i J)) (legal_auto a J) (legal_auto 0 J)) i _
    (by simp +contextual),if_pos rfl]

open Classical in
def partSum (f : I → G.Integer) (p : IPred I) : G.Integer :=
  sum (fun i => if i ∈ p then f i else 0)

theorem legal_partSum : Legal (@partSum G) := by unfold partSum; exact fun I => plot_fun (α := fun i => Obj) (β := fun i x => [Small G x] → (Obj.El x → Integer G) → Obj.El (IPred x) → Integer G) fun J r x a => plot_fun (α := fun i =>
                                                   Small.{u_1} G (x i)) (β := fun i x_1 => (Obj.El (x i) → Integer G) → Obj.El (IPred (x i)) → Integer G) fun J_1 r x_1 a_1 => plot_fun (α := fun i => Obj.El (x (ieval r i)) → Integer G)
                                                   (β := fun i x_2 => Obj.El (IPred (x (ieval r i))) → Integer G) fun J_2 r_1 x_2 a_2 => plot_fun (α := fun i => Obj.El (IPred (x (ieval r (ieval r_1 i))))) (β := fun i x => Integer G)
                                                   fun J_3 r_2 x_3 a_3 => Plot.app (α := fun i => Obj.El (x (ieval r (ieval r_1 (ieval r_2 i)))) → Integer G) (β := fun i x => Integer G) (f := fun i => sum) (Plot.app (α := fun i =>
                                                   Small.{u_1} G (x (ieval r (ieval r_1 (ieval r_2 i))))) (β := fun i x_4 => (Obj.El (x (ieval r (ieval r_1 (ieval r_2 i)))) → Integer G) → Integer G) (Plot.app (α := fun i => Obj)
                                                   (β := fun i x => [Small G x] → (Obj.El x → Integer G) → Integer G) (legal_sum J_3) (Plot.app (α := fun i => Obj.El ↑J) (β := fun i x => Obj) (Plot.asLegal (α := fun i => Obj) a J_3)
                                                   (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj.El ↑J) (legal_ieval_const r J_3) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_3)
                                                   (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (x := fun i => x_1 (ieval r_1 (ieval r_2 i))) (plot_proof (p := fun i =>
                                                   Small.{u_1} G (x (ieval r (ieval r_1 (ieval r_2 i))))) fun i => x_1 (ieval r_1 (ieval r_2 i)))) (x := fun i i_1 => ite (i_1 ∈ x_3 i) (h := Classical.propDecidable (i_1 ∈ x_3 i)) (x_2
                                                   (ieval r_2 i) i_1) 0) (plot_fun (α := fun i => Obj.El (x (ieval r (ieval r_1 (ieval r_2 i))))) (β := fun i x => Integer G) fun J_4 r_3 x_4 a_4 => @plot_ite _ (fun i => Integer G) _ _
  (fun i => Membership.mem (γ := Obj.El (IPred (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))))) (x_3 (ieval r_3 i)) (x_4 i)) (fun i => Classical.propDecidable (Membership.mem (γ := Obj.El (IPred (x (ieval r (ieval r_1 (ieval r_2
  (ieval r_3 i))))))) (x_3 (ieval r_3 i)) (x_4 i))) _ _ (Plot.app (α := fun i => Hy Prop) (β := fun i x => Prop) (f := fun x => Truth) (legal_truth J_4) (Plot.app (α := fun i => Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))))
  (β := fun i x => Obj.El (fixed Prop)) (Plot.app (α := fun i => Obj.El (Arr (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (fixed Prop))) (β := fun i x_5 => Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) → Obj.El
  (fixed Prop)) (Plot.app (α := fun i => Obj) (β := fun i x_5 => Obj.El (Arr (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) x_5) → Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) → Obj.El x_5) (Plot.app (α := fun i => Obj)
  (β := fun i x => (B : Obj.{0}) → Obj.El (Arr x B) → Obj.El x → Obj.El B) (legal_ieval J_4) (Plot.app (α := fun i => Obj.El ↑J) (β := fun i x => Obj) (Plot.asLegal (α := fun i => Obj) a J_4) (Plot.app (α := fun i => Obj.El ↑J_1)
  (β := fun i x => Obj.El ↑J) (legal_ieval_const r J_4) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_4) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2)
  (legal_ieval_const r_2 J_4) (Plot.app (α := fun i => Obj.El ↑J_4) (β := fun i x => Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (legal_auto (fixed Prop) J_4)) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x_5 => Obj.El
  (IPred (x (ieval r (ieval r_1 (ieval r_2 x_5)))))) (Plot.asLegal (α := fun i => Obj.El (IPred (x (ieval r (ieval r_1 (ieval r_2 i)))))) a_3 J_4) (Plot.app (α := fun i => Obj.El ↑J_4) (β := fun i x => Obj.El ↑J_3)
  (legal_ieval_const r_3 J_4) (plot_id J_4)))) a_4)) (Plot.app (α := fun i => Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (β := fun i x => Integer G) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x_5 => Obj.El (x
  (ieval r (ieval r_1 x_5))) → Integer G) (Plot.asLegal (α := fun i => Obj.El (x (ieval r (ieval r_1 i))) → Integer G) a_2 J_4) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_4) (Plot.app
  (α := fun i => Obj.El ↑J_4) (β := fun i x => Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4)))) a_4) (legal_auto 0 J_4))

@[simp] theorem partSum_emptyP (f : I → G.Integer) : partSum f IPred.emptyP = 0 := by simp [partSum]
@[simp] theorem partSum_fullP (f : I → G.Integer) : partSum f IPred.fullP = sum f := by simp [partSum]

theorem partSum_plus (f : I → G.Integer) {p : IPred I} {i : I} (hi : i ∉ p)
    (hf : Legal f) : partSum f (IPred.plus i p) = f i + partSum f p := by
  classical
  unfold partSum
  rw [←sum_ite_eq i (f i), ←sum_add (hf := by exact fun I_1 => plot_fun fun J r x a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto I J)) a) (legal_auto i J)) (legal_auto (f i) J) (legal_auto 0 J))
    (hg := by exact fun I_1 => plot_fun fun J r x a => plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const p J) a)) (Plot.app (hf J) a) (legal_auto 0 J))]
  apply sum_congr; intro j
  by_cases h : j = i
  · subst j; simp [hi]
  · simp [h]

def posZ (a : ℤˢ) : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℕ) (fun ρ => Int.toNat (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty a) (fixed ℕ) (by
                              (set_option backward.isDefEq.respectTransparency false in
                               have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 a q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ q2
                                 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Int.toNat ρ.2) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q6 :)
                               exact Transfer.doneClose _ _ q8))

def pos (a : G.Integer) : ℕˢ := posZ a.val
theorem legal_pos : Legal (@pos G) := by unfold pos; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℕ) (fun ρ => Int.toNat ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ)
  (legal_auto Transfer.Prog.empty J) (plot_val a))

theorem pos_real : (pos a : ℝˢ) = max (real a) 0 := by
  unfold pos real; generalize (a : ℤˢ) = z
  (suffices q0 : ∀ (x4 : ℤ), @Eq ℝ (Nat.cast (Int.toNat x4)) (max (Int.cast x4) 0) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → ℤ) (q6 : Rep q4 z q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ z _ q5 (@Transfer.Prog.models_empty q4) q6 :);
        have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Int.toNat ρ.2) _ (fixed ℕ) _ q7 (@Transfer.tr_std q4 Type ℕ) :); (Transfer.doneBase q4 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type ℤ) q9 :)
      have q16 := @instMaxHy._proof_1 ℝ Real.instMax (hintCast z) 0
      have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 z q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ z _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (posZ z) _ (fun i => Int.toNat (q2 i)) (@Transfer.Prog.models_empty q1) q13 :);
        have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (posZ z)) _ q14 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast z) _ q12 :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast z) _ (fun i => Int.cast (q2 i)) (@Transfer.Prog.models_empty q1) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i =>
        0) q18 (@Transfer.tr_std q1 ℝ 0) :); have q20 := (Transfer.tr_eq _ _ (hnatCast (posZ z)) _ _ _ q15 (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q19) :); have q22 := (Transfer.finish _ _ q20 (fun (q21 : ShelfModel.Sample) => q0
        (q2 q21)) :); (Transfer.doneBase q1 _ q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q23 :)
      exact Transfer.doneClose _ _ q25); clear z; intro z); norm_cast; omega

theorem mod_pos : G.Mod (pos a) := by
  rw [pos_real]; exact a.real_mod.max (by (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                           have q4 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                           have q6 := fun (q1 : ¬Mod G 0) => Tropic.Step.cmp_z q3 (v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                                           exact Classical.byContradiction q6))

instance small_pos : G.Small (HFin (pos a)) := small_hFin a.mod_pos

theorem real_pos_sum :
    real (sum (fun _ : HFin (pos a) => (1 : G.Integer))) = pos a := by
  rw [real_sum (hf := by exact fun I => plot_fun fun J r x a => legal_auto 1 J)]; simp only [real_one]
  exact (show ∀ n : ℕˢ, hsum (fun _ : HFin n => 1) = n by
    intro n; (suffices q0 : ∀ (x4 : ℕ), ∀ (capture : Finite (Fin x4)), @Eq ℝ (@FMeasure.eval (Fin x4) (@FMeasure.count (Fin x4) (@Finset.univ (Fin x4) (@Fintype.ofFinite (Fin x4) (HFinset.univ._proof_1 ⟨⟨PUnit.unit, Fin x4⟩, capture⟩))))
                (fun x => 1)) (Nat.cast x4) from (by
                 set_option backward.isDefEq.respectTransparency false in
                 have q10 := instHFiniteHFin n
                 let q11 := HMeasure.count (HFinset.univ (HFin n))
                 let q12 : (Obj.El (Arr (HFin n) (fixed ℝ))) := opackOn (HFinset.pred (HMeasure.supp q11)) fun x => 1
                 have q16 := @HMeasure.count._proof_1 (HFin n) (HFinset.univ (HFin n))
                 have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                   have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q2 i))
                   (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q6 :); have q33 := (fun (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), Finite (Fin (q2 (q8.run i)))) =>
                   have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                   Fin ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) q14 :);
                   have q17 := (@Transfer.Prog.models_assumeProof q8.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin n)) q10 (fun i =>
                   ⟨PUnit.unit, Fin (q2 (q8.run i))⟩) q9 q15 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ q10) _ q17 :); have q19 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
                   Finset ρ.2) (HFinset (HFin n)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin n)) (HFinset.univ (HFin n)) (fun i => ⟨PUnit.unit, Fin (q2 (q8.run i))⟩) (fun
                   (i : ShelfModel.Sample) => @Finset.univ (Fin (q2 (q8.run i))) (Fintype.ofFinite (Fin (q2 (q8.run i))))) q15 q18 :); have q20 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2)
                   (HMeasure (HFin n)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin n)) q11 (fun i => ⟨PUnit.unit, Fin (q2 (q8.run i))⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count
                   (Fin (q2 (q8.run i))) (@Finset.univ (Fin (q2 (q8.run i))) (Fintype.ofFinite (Fin (q2 (q8.run i)))))) q15 (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q19) :); have q25 := (fun (q21 : Obj.El (HFin n)) (q22 : Reidx q8.stage)
                   (q23 : (i : ShelfModel.Sample) → Fin (q2 (q8.run (q22.run i)))) (q24 : Rep q22.stage q21 q23) => @Transfer.tr_std q22.stage ℝ 1 :); have q26 := (opackOn_rep (HFin n) _ (fun x => 1) _ _ (fun i x => 1) q14
                   (@Transfer.tr_std q8.stage Type ℝ) q25 (HFinset.pred (HMeasure.supp q11)) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr (HFin n) (fixed ℝ)) _ q12 _ (fun i x => 1) q20 q26 :);
                   have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 (HFin n) q11 q12) _ q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q13 :);
                   have q30 := (Transfer.tr_eq _ _ (hsum fun (x : Obj.El (HFin n)) => OfNat.ofNat (nat_lit 1)) (hnatCast n) _ _ q28 q29 :); have q32 := (Transfer.finish _ _ q30 (fun (q31 : ShelfModel.Sample) => q0 _ (q9 q31)) :);
                   (Transfer.doneBase q8.stage _ q32 :) :); (Transfer.dischargeProof _ _ _ (id (instHFiniteHFin n)) _ (Transfer.tr_fact (IsHFinite (HFin n)) _ q7) q33 :) :);
                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q35 :)
                 exact Transfer.doneClose _ _ q37); clear n; intro n capture); simp; rw [← @Nat.card_eq_fintype_card _ (Fintype.ofFinite _)]; simp) (pos a)

theorem pos_sub_neg :
    sum (fun _ : HFin (pos a) => (1 : G.Integer)) -
    sum (fun _ : HFin (pos (-a)) => (1 : G.Integer)) = a := by
  apply real_inj
  rw [real_sub, real_pos_sum,real_pos_sum]
  unfold pos real; rw [Subring.coe_neg]; generalize (a : ℤˢ) = z
  (suffices q0 : ∀ (x4 : ℤ), @Eq ℝ (@HSub.hSub ℝ ℝ ℝ _ (Nat.cast (Int.toNat x4)) (@Nat.cast ℝ _ (@Int.toNat (@Neg.neg ℤ (@NegZeroClass.toNeg ℤ (@SubNegZeroMonoid.toNegZeroClass ℤ (@SubtractionMonoid.toSubNegZeroMonoid ℤ
     (@AddGroup.toSubtractionMonoid ℤ Int.instCommRing.toAddGroupWithOne.toAddGroup)))) x4)))) (Int.cast x4) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q4 := @instSubHy._proof_1 ℝ Real.instSub (hnatCast (posZ z)) (hnatCast (posZ (-z)))
      have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → ℤ) (q7 : Rep q5 z q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ z _ q6 (@Transfer.Prog.models_empty q5) q7 :);
        have q9 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Int.toNat ρ.2) _ (fixed ℕ) _ q8 (@Transfer.tr_std q5 Type ℕ) :); (Transfer.doneBase q5 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type ℤ) q10 :)
      have q18 := @hnatCast._proof_1 ℝ Real.instNatCast (posZ (-z))
      have q26 := fun (q19 : ShelfModel.Stage) => have q24 := (fun (q20 : ShelfModel.Sample → ℤ) (q21 : Rep q19 (-z) q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (-z) _ q20
        (@Transfer.Prog.models_empty q19) q21 :); have q23 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Int.toNat ρ.2) _ (fixed ℕ) _ q22 (@Transfer.tr_std q19 Type ℕ) :); (Transfer.doneBase q19 _ q23 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type ℤ) q24 :)
      have q27 := @instNegHy._proof_1 ℤ SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toNeg z
      have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 z q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ z _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (posZ z) _ (fun i => Int.toNat (q2 i)) (@Transfer.Prog.models_empty q1) q14 :);
        have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (posZ z)) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (posZ z)) _ (fun i => Nat.cast (Int.toNat (q2 i)))
        (@Transfer.Prog.models_empty q1) q16 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (-z) _ (fun i => -q2 i) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q13) :);
        have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (posZ (-z)) _ (fun i => Int.toNat (-q2 i))
        (@Transfer.Prog.models_empty q1) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (posZ (-z))) _ (fun i => Nat.cast (Int.toNat (-q2 i))) q17 (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q30) :);
        have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast z) _ q13 :); have q33 := (Transfer.tr_eq _ _ _ (hintCast z) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q31) q32 :);
        have q35 := (Transfer.finish _ _ q33 (fun (q34 : ShelfModel.Sample) => q0 (q2 q34)) :); (Transfer.doneBase q1 _ q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q36 :)
      exact Transfer.doneClose _ _ q38); clear z; intro z)
  exact_mod_cast (show (z.toNat : ℤ) - (-z).toNat = z by omega)

end Integer
end OAI.NumberTheory.RankCircuits.NSA.Scale
