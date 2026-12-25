-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.NSA.Scale
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

open Growth Polynomial IntermediateField

/-!
# Residue coefficient field

Represent the residue field at a scale *inside* the hyperreals,
by a maximal moderate subfield. We prove this directly, using
intermediate value in the hyperreals to lift simple roots.
-/

namespace Scale

def IsModField (G : Scale) (K : Subfield ℝˢ) : Prop := ∀ x ∈ K, G.Mod x

@[irreducible] def coefficientChoice (G : Scale) : {K : Subfield ℝˢ //
    (stdRingHom ℝ).fieldRange ≤ K ∧ Maximal G.IsModField K} := by
  apply Classical.indefiniteDescription
  refine zorn_le_nonempty₀ {K | G.IsModField K} ?_ _ ?_
  · intro c h hc K hK
    have : Nonempty c := ⟨⟨K,hK⟩⟩
    refine ⟨⨆ x : c, x.val, ?_, fun x hx => le_iSup (ι:=c) Subtype.val ⟨x,hx⟩⟩
    intro x hx
    obtain ⟨L,hL⟩ := (Subfield.mem_iSup_of_directed hc.directedOn.directed_val).mp hx
    exact h L.2 x hL
  · rintro _ ⟨x,rfl⟩
    exact mod_std _ x

def coefficient (G : Scale) : Subfield ℝˢ := G.coefficientChoice.val

theorem std_mem (G : Scale) (x : ℝ) : std x ∈ G.coefficient :=
  G.coefficientChoice.property.1 ⟨x,rfl⟩

variable {G : Scale} {x y : ℝˢ}

theorem mod_mem (h : x ∈ G.coefficient) : G.Mod x :=
  G.coefficientChoice.property.2.1 x h

theorem nontiny_mem (h : x ∈ G.coefficient) (hx : x ≠ 0) : ¬ G.Tiny x := by
  have := mod_mem (G.coefficient.inv_mem h)
  (set_option backward.isDefEq.respectTransparency false in
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   have q8 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 0 (fun h => x) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => x⁻¹) }) 1 (Tropic.Step.one q6) 9 rfl rfl
   have q9 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q8)
   have q10 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (v G) _ q9) 2
   have q11 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 0 (fun h => x) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => x⁻¹) }) 0 x 9 rfl rfl
   have q12 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 0 (fun h => x) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => x⁻¹) }) 2 (x⁻¹) 9 rfl rfl
   have q13 := @Iff.mp _ (¬Tropic.Good q6 false false x) (Iff.refl (¬x = 0)) hx
   have q14 := Tropic.Mag.ofInv _ _ _ _ q11 _ _ q12 (@Eq.refl (Obj.El (fixed ℝ)) (x⁻¹)) q13
   have q17 := fun (q15 : Tropic.Good q6 false false x⁻¹) => @Iff.mp _ (¬Tropic.Good q6 false false x) (Iff.refl (¬x = 0)) hx (@Iff.mp _ _ (@Tropic.Step.inv_good q6 x _ (@Eq.refl (Obj.El (fixed ℝ)) (x⁻¹)) _ _) q15)
   have q18 := Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q8 this q17 (Tropic.Mag.rootMark q6 (v G))
   have q19 := Tropic.Mag.ofUnit q6 ({ base := 9, env := Tropic.fork q6 0 (fun h => x) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => x⁻¹) }) (v G) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot
     (Nat.pow 9 2))) q14
   have q20 := Tropic.Mag.plus _ _ _ _ q10 _ (Tropic.Mag.plus _ _ _ _ q19 _ q18)
   have q22 := fun (q1 : ¬¬Tiny G x) => have q4 := (fun (q2 : ¬¬Grow (v G) 1 x) => have q3 := (@Iff.mpr _ (¬¬Grow (v G) 1 x) (Iff.refl (¬Tiny G x)) q2 :); (q1 q3 :) :); have q7 := (@Iff.mp _ (¬Tropic.Cmp q6 (v G) (Tropic.Step.one q6) x)
     (Iff.refl (¬Grow (v G) 1 x)) (Classical.byContradiction q4) :); have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 x 9 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 9 rfl rfl) q7 (@Iff.mp _ _ (@Iff.refl _) hx) _ q20
     (@Tropic.checked q6 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q21 :)
   exact Classical.byContradiction q22)

local notation "K" => G.coefficient

private theorem mod_eval (hx : G.Mod x) (p : Polynomial K) : G.Mod (aeval x p) := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact mod_mem a.property
  | add p q h g => rw [map_add]; exact h.add g
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact h.mul hx

/-- Maximality: a denominator almost vanishes. -/
private theorem denominator (hx : G.Mod x) (hn : x ∉ K) :
    ∃ p : Polynomial K, aeval x p ≠ 0 ∧ G.Tiny (aeval x p) := by
  let L := IntermediateField.adjoin K {x}
  have : ¬ G.IsModField L.toSubfield := by
    intro h
    have hl : K ≤ L.toSubfield :=
      fun z hz => L.algebraMap_mem ⟨z,hz⟩
    have hl' := G.coefficientChoice.property.2.2 h hl
    exact hn (hl' (mem_adjoin_simple_self K x))
  unfold IsModField at this
  push Not at this
  obtain ⟨z,hz,h⟩ := this
  obtain ⟨r,s,rfl⟩ := (mem_adjoin_simple_iff K _).mp hz
  have hr := mod_eval hx r
  refine ⟨s,?_⟩
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Subfield.instSubfieldClass (Obj.El (fixed ℝ)) instDivisionRingHy
   have q3 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q2)
   let q4 := DFunLike.coe (aeval x) s
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { «K» := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := DFunLike.coe (aeval x) r
   let q9 := q8 / DFunLike.coe (aeval x) s
   let q10 := Tropic.Step.one q7
   have q11 := @Iff.mp _ (¬Tropic.Cmp q7 (v G) q9 q10) (@Iff.refl _) h
   have q13 := fun (q5 : Tropic.Good q7 false false q8) => have q12 := (Tropic.Step.prod_left q7 q8 (Tropic.Op.inv q7 q4) q9 (Tropic.Op.divRow q7 q8 q4) q5 :); (Tropic.Step.cmp_z _ _ _ _ q11 q12 :)
   have q18 := fun (q15 : Tropic.Good q7 false false q4) => have q16 := (Iff.mpr (@Tropic.Step.inv_good q7 q4 _ rfl _ _) q15 :); have q17 := (Tropic.Step.prod_right _ q8 _ q9 (Tropic.Op.divRow q7 q8 q4) q16 :);
     (Tropic.Step.cmp_z _ _ _ _ q11 q17 :)
   have q19 := @Iff.mpr _ (¬Tropic.Good q7 false false q4) (Iff.refl (¬q4 = 0)) q18
   let q22 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q9) (Tropic.fork q7 2 (fun h => q4) (Tropic.fork q7 3 (fun h => Tropic.Op.inv q7 q4) fun h => q8)) }
   have q25 := Tropic.Mag.negUnit _ _ _ (@Tropic.Mag.ofInv q7 q22 q4 _ (Tropic.spot_intro q7 q22 2 q4 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q22 3 _ 13 rfl rfl) rfl q18)
   have q26 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q22 4 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q22 0 q10 13 rfl rfl) hr q13 (Tropic.Mag.rootMark q7 (v G))
   have q27 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q22 _ _ (@Tropic.Mag.ofMul q7 q22 q8 _ (@Tropic.spot_intro q7 q22 4 q8 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q22 3 _ 13 rfl rfl) q9 _ (@Tropic.spot_intro q7 q22 1 q9 13 rfl rfl)
     (Tropic.Op.divRow q7 q8 q4) (@Tropic.Step.cmp_z q7 _ q9 q10 q11))) _ q26
   have q28 := Tropic.Mag.ofUnit _ _ (v G) _ q25
   have q30 := Tropic.checked q7 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))))) 13 rfl rfl
   have q32 := fun (q1 : ¬(q4 ≠ 0 ∧ Tiny G q4)) => have q21 := (fun (q14 : ¬Tropic.Cmp q7 (v G) q10 q4) => have q20 := (@And.intro _ (Tiny G q4) q19 (@Iff.mpr _ _ (@Iff.refl _) q14) :); (q1 q20 :) :);
     have q23 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q22 0 q10 13 rfl rfl) _ _ (Tropic.spot_intro q7 q22 2 q4 13 rfl rfl) (Classical.byContradiction q21) (Tropic.Step.cmp_link q7 (v G) q8 q10 hr q13) (Tropic.Mag.rootMark q7
     (v G)) :); have q24 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q10 13 rfl rfl))) _ q23 :); have q29 := (Tropic.Mag.plus _ _ _ _ q24 _
     (Tropic.Mag.plus _ _ _ _ q28 _ q27) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q22 0 q10 13 rfl rfl) _ _ (Tropic.spot_intro q7 q22 1 q9 13 rfl rfl) q11 (Tropic.Step.cmp_link q7
     (v G) q8 q10 hr q13) _ q29 q30 :); (Tropic.Mag.finish _ _ q31 :)
   exact Classical.byContradiction q32)

private theorem shift (hx : G.Mod x) {d : ℝˢ} (hd : G.Mod d) (p : Polynomial K) :
    ∃ m, G.Mod m ∧ aeval (x+d) p =
      aeval x p + d * (aeval x (derivative p) + d*m) := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨0, G.mod_zero, by simp⟩
  | add p q h g =>
    obtain ⟨m,hm,e⟩ := h
    obtain ⟨n,hn,f⟩ := g
    refine ⟨m+n,hm.add hn,?_⟩
    simp only [map_add,e,f]
    ring
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc]
    generalize C a * X^n = p at *
    obtain ⟨m,hm,e⟩ := h
    refine ⟨aeval x (derivative p) + (x+d)*m, (mod_eval hx _).add ((hx.add hd).mul hm),?_⟩
    rw [derivative_mul, derivative_X, mul_one]
    simp only [map_add, map_mul, aeval_X,e]
    ring

private theorem eval_internal (p : Polynomial K) :
    ∃ f : ℝˢ ⟶ᵢ ℝˢ, ((Transfer.Prog.readProp ((_ : PUnit.{1}) × (ℝ → ℝ)) (fun ρ => Continuous (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ → ℝ) (Arr (fixed ℝ)
      (fixed ℝ)) Transfer.Prog.empty f)) : Prop) ∧ ∀ x, aeval x p = f x := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    (suffices q0 : ∀ (capture : ℝ), ∃ f, Continuous f ∧ ∀ (x : ℝ), capture = f x from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed ℝ
        have q5 := @Subfield.toAlgebra._proof_1 (Obj.El q4) instFieldHy
        let q10 := Arr q4 q4
        have q25 := @Subfield.instSubfieldClass (Obj.El q4) instDivisionRingHy
        have q26 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q25)
        have q36 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ) :);
          have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) q6 (@Transfer.tr_std q1 Type ℝ) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q34 := (fun
          (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 ((Subsemiring.subtype (Subsemiring.ofClass (coefficient G))).toFun a) q2) => have q30 := (fun (q9 : Obj.El q10) (q11 : Reidx q1) (q12 : ShelfModel.Sample → ℝ → ℝ)
          (q13 : Rep q11.stage q9 q12) => have q24 := (fun (q14 : Obj.El q4) (q15 : Reidx q11.stage) (q16 : ShelfModel.Sample → ℝ) (q17 : Rep q15.stage q14 q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q15.stage) (@Transfer.tr_std q15.stage Type ℝ) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i =>
          ℝ) q18 (@Transfer.tr_std q15.stage Type ℝ) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ q9 _ (fun i => q12 (q15.run i)) q19 (Rep.reidx q13 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) q4 _ q14 _ q16 q20 q17 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q4 q4 q9 q14) _ q21 :); (Transfer.tr_eq _ _ _ (ieval q9 q14) _ _ (@Rep.reidx _ q4 _ _ _
          (@Rep.reidx q1 q4 _ _ q2 q3 q11) q15) q22 :) :); have q27 := (Transfer.tr_all _ _ (fun x => DFunLike.coe (algebraMap (↥(coefficient G)) (Obj.El q4)) a = ieval q9 x) (fun i x => q2 (q11.run i) = q12 i x)
          (@Transfer.tr_std q11.stage Type ℝ) q24 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ → ℝ) q10 _ q9 _ q12 (@Transfer.Prog.models_empty q11.stage) q13 :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          Continuous ρ.2) _ _ q28 :); (Transfer.tr_and _ _ _ _ q29 q27 :) :); have q31 := (Transfer.tr_ex q10 _ (fun f => Transfer.Prog.readProp ((_ : PUnit.{1}) × (ℝ → ℝ)) (fun ρ => Continuous ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          ℝ → ℝ) q10 Transfer.Prog.empty f) ∧ ∀ (x : Obj.El q4), DFunLike.coe (algebraMap (↥(coefficient G)) (Obj.El q4)) a = ieval f x) (fun i f => Continuous f ∧ ∀ (x : ℝ), q2 i = f x) q8 q30 :); have q33 := (Transfer.finish _ _ q31 (fun
          (q32 : ShelfModel.Sample) => q0 (q2 q32)) :); (Transfer.doneBase q1 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q34 :)
        exact Transfer.doneClose _ _ q36); intro capture)
    exact ⟨fun _ => _,continuous_const, fun _ => rfl⟩
  | add p q h g =>
    obtain ⟨f,hf,e⟩ := h
    obtain ⟨k,hk,s⟩ := g
    simp only [map_add,e,s]
    (suffices qqq0 : ∀ (f : ℝ → ℝ), Continuous f → ∀ (k : ℝ → ℝ), Continuous k → ∃ f_1, Continuous f_1 ∧ ∀ (x : ℝ), f x + k x = f_1 x from (by
        set_option backward.isDefEq.respectTransparency false in
        let qq2 := GermKit.U.standard Type
        let qq3 := fixed ℝ
        let qq9 := Arr qq3 qq3
        have qq60 := fun (qq1 : ShelfModel.Stage) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Type) qq2 _ qq3 _ (fun i => ℝ) (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 Type ℝ) :);
          have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type) qq2 _ qq3 _ (fun i => ℝ) qq4 (@Transfer.tr_std qq1 Type ℝ) :); have qq6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq5 :); have qq59 := (fun
          (qq7 : ShelfModel.Sample → ℝ → ℝ) (qq8 : Rep qq1 f qq7) => have qq57 := (fun (qq10 : Reidx qq1) (qq11 : ∀ (i : ShelfModel.Sample), Continuous (qq7 (qq10.run i))) => have qq12 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) qq2 _ qq3 _ (fun i => ℝ) (@Transfer.Prog.models_empty qq10.stage) (@Transfer.tr_std qq10.stage Type ℝ) :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => Type) qq2 _ qq3 _ (fun i => ℝ) qq12
          (@Transfer.tr_std qq10.stage Type ℝ) :); have qq14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq13 :); have qq56 := (fun (qq15 : ShelfModel.Sample → ℝ → ℝ) (qq16 : Rep qq10.stage k qq15) => have qq54 := (fun
          (qq17 : Reidx qq10.stage) (qq18 : ∀ (i : ShelfModel.Sample), Continuous (qq15 (qq17.run i))) => have qq19 := (Transfer.Prog.models_push _ (fun ρ => Type) qq2 _ qq3 _ (fun i => ℝ) (@Transfer.Prog.models_empty qq17.stage)
          (@Transfer.tr_std qq17.stage Type ℝ) :); have qq20 := (Transfer.Prog.models_push _ (fun ρ => Type) qq2 _ qq3 _ (fun i => ℝ) qq19 (@Transfer.tr_std qq17.stage Type ℝ) :); have qq21 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ qq20 :); have qq49 := (fun (qq22 : Obj.El qq9) (qq23 : Reidx qq17.stage) (qq24 : ShelfModel.Sample → ℝ → ℝ) (qq25 : Rep qq23.stage qq22 qq24) => have qq31 := (Rep.reidx (Rep.reidx
          (Rep.reidx qq8 qq10) qq17) qq23 :); have qq45 := (fun (qq26 : Obj.El qq3) (qq27 : Reidx qq23.stage) (qq28 : ShelfModel.Sample → ℝ) (qq29 : Rep qq27.stage qq26 qq28) => have qq30 := (@instAddHy._proof_1 ℝ Real.instAdd
          (ieval f qq26) (ieval k qq26) :); have qq32 := (Transfer.Prog.models_push _ (fun ρ => Type) qq2 _ qq3 _ (fun i => ℝ) (@Transfer.Prog.models_empty qq27.stage) (@Transfer.tr_std qq27.stage Type ℝ) :);
          have qq33 := (Transfer.Prog.models_push _ (fun ρ => Type) qq2 _ qq3 _ (fun i => ℝ) qq32 (@Transfer.tr_std qq27.stage Type ℝ) :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq9 _ f _ (fun i => qq7 (qq10.run
          (qq17.run (qq23.run (qq27.run i))))) qq33 (Rep.reidx qq31 qq27) :); have qq35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq3 _ qq26 _ qq28 qq34 qq29 :); have qq36 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 qq3 qq3 f qq26) _ qq35 :); have qq37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq3 _ (ieval f qq26) _ (fun i => qq7 (qq10.run (qq17.run (qq23.run (qq27.run i)))) (qq28 i))
          (@Transfer.Prog.models_empty qq27.stage) qq36 :); have qq38 := (Rep.reidx (Rep.reidx (Rep.reidx qq16 qq17) qq23) qq27 :); have qq39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq9 _ k _ (fun i => qq15 (qq17.run
          (qq23.run (qq27.run i)))) qq33 qq38 :); have qq40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq3 _ qq26 _ qq28 qq39 qq29 :); have qq41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq3 qq3 k qq26) _ qq40 :);
          have qq42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq3 _ (ieval k qq26) _ (fun i => qq15 (qq17.run (qq23.run (qq27.run i))) (qq28 i)) qq37 qq41 :); have qq43 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 qq3 qq3 qq22 qq26) _ (@Transfer.Prog.models_push _ _ _ qq3 _ qq26 _ qq28 (@Transfer.Prog.models_push _ _ _ qq9 _ qq22 _ _ qq33 (@Rep.reidx _ qq9 _ qq22 qq24 qq25 qq27)) qq29) :); (Transfer.tr_eq _ _ _
          (ieval qq22 qq26) _ _ (Transfer.Prog.rep_read _ _ _ _ _ qq30 _ qq42) qq43 :) :); have qq46 := (Transfer.tr_all _ _ (fun x => ieval f x + ieval k x = ieval qq22 x) (fun i x => qq7 (qq10.run (qq17.run (qq23.run i))) x + qq15
          (qq17.run (qq23.run i)) x = qq24 i x) (@Transfer.tr_std qq23.stage Type ℝ) qq45 :); have qq47 := (Transfer.Prog.models_push _ (fun ρ => ℝ → ℝ) qq9 _ qq22 _ qq24 (@Transfer.Prog.models_empty qq23.stage) qq25 :);
          have qq48 := (Transfer.Prog.tr_readProp _ (fun ρ => Continuous ρ.2) _ _ qq47 :); (Transfer.tr_and _ _ _ _ qq48 qq46 :) :); have qq50 := (Transfer.tr_ex qq9 _ (fun f_1 => Transfer.Prog.readProp ((_ : PUnit.{1}) × (ℝ → ℝ)) (fun ρ =>
          Continuous ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ → ℝ) qq9 Transfer.Prog.empty f_1) ∧ ∀ (x : Obj.El qq3), ieval f x + ieval k x = ieval f_1 x) (fun i f => Continuous f ∧ ∀ (x : ℝ), qq7 (qq10.run (qq17.run i)) x + qq15
          (qq17.run i) x = f x) qq21 qq49 :); have qq52 := (fun (qq51 : ShelfModel.Sample) => qqq0 _ (qq11 (qq17.run qq51)) _ (qq18 qq51) :); (Transfer.doneBase qq17.stage _ (Transfer.finish _ _ qq50 qq52) :) :);
          (Transfer.dischargeProof _ _ _ hk _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq9 _ k _ qq15 (@Transfer.Prog.models_empty qq10.stage) qq16)) qq54 :) :);
          (Transfer.dischargeFixed _ _ qq9 _ _ qq14 qq56 :) :); (Transfer.dischargeProof _ _ _ hf _ (@Transfer.Prog.tr_readProp qq1 _ _ _ _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ qq9 _ f _ qq7
          (@Transfer.Prog.models_empty qq1) qq8)) qq57 :) :); (Transfer.dischargeFixed _ _ qq9 _ _ qq6 qq59 :)
        exact Transfer.doneClose _ _ qq60); clear f hf e k hk s; intro f hf k hk)
    exact ⟨_, hf.add hk, fun _ => rfl⟩
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc]
    generalize C a * X^n = p at *
    obtain ⟨f,hf,e⟩ := h
    simp only [map_mul,aeval_X,e]
    (suffices q0 : ∀ (f : ℝ → ℝ), Continuous f → ∃ f_1, Continuous f_1 ∧ ∀ (x : ℝ), f x * x = f_1 x from (by
        set_option backward.isDefEq.respectTransparency false in
        let q2 := fixed ℝ
        let q8 := Arr q2 q2
        have q43 := fun (q1 : ShelfModel.Stage) => have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q2 _ (fun i => ℝ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ) :);
          have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q2 _ (fun i => ℝ) q3 (@Transfer.tr_std q1 Type ℝ) :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q4 :); have q42 := (fun
          (q6 : ShelfModel.Sample → ℝ → ℝ) (q7 : Rep q1 f q6) => have q40 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), Continuous (q6 (q9.run i))) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q2 _ (fun i => ℝ) (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage Type ℝ) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q2 _ (fun i => ℝ) q11
          (@Transfer.tr_std q9.stage Type ℝ) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q36 := (fun (q14 : Obj.El q8) (q15 : Reidx q9.stage) (q16 : ShelfModel.Sample → ℝ → ℝ)
          (q17 : Rep q15.stage q14 q16) => have q32 := (fun (q18 : Obj.El q2) (q19 : Reidx q15.stage) (q20 : ShelfModel.Sample → ℝ) (q21 : Rep q19.stage q18 q20) => have q22 := (@instMulHy._proof_1 ℝ Real.instMul (ieval f q18) q18 :);
          have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q2 _ (fun i => ℝ) (@Transfer.Prog.models_empty q19.stage) (@Transfer.tr_std q19.stage Type ℝ) :); have q24 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ q2 _ (fun i => ℝ) q23 (@Transfer.tr_std q19.stage Type ℝ) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q8 _ f _ (fun i => q6 (q9.run (q15.run (q19.run i)))) q24
          (Rep.reidx (Rep.reidx (Rep.reidx q7 q9) q15) q19) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q2 _ q18 _ q20 q25 q21 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q2 q2 f q18) _ q26 :);
          have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ (ieval f q18) _ (fun i => q6 (q9.run (q15.run (q19.run i))) (q20 i)) (@Transfer.Prog.models_empty q19.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q2 _ q18 _ q20 q28 q21 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q2 q2 q14 q18) _ (@Transfer.Prog.models_push _ _ _ q2 _ q18 _ q20 (@Transfer.Prog.models_push _ _ _ q8 _ q14 _ _ q24
          (@Rep.reidx _ q8 _ q14 q16 q17 q19)) q21) :); (Transfer.tr_eq _ _ _ (ieval q14 q18) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q29) q30 :) :); have q33 := (Transfer.tr_all _ _ (fun x => ieval f x * x = ieval q14 x) (fun i x => q6
          (q9.run (q15.run i)) x * x = q16 i x) (@Transfer.tr_std q15.stage Type ℝ) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ → ℝ) q8 _ q14 _ q16 (@Transfer.Prog.models_empty q15.stage) q17 :);
          have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => Continuous ρ.2) _ _ q34 :); (Transfer.tr_and _ _ _ _ q35 q33 :) :); have q37 := (Transfer.tr_ex q8 _ (fun f_1 => Transfer.Prog.readProp ((_ : PUnit.{1}) × (ℝ → ℝ)) (fun ρ =>
          Continuous ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ → ℝ) q8 Transfer.Prog.empty f_1) ∧ ∀ (x : Obj.El q2), ieval f x * x = ieval f_1 x) (fun i f => Continuous f ∧ ∀ (x : ℝ), q6 (q9.run i) x * x = f x) q13 q36 :);
          have q39 := (Transfer.finish _ _ q37 (fun (q38 : ShelfModel.Sample) => q0 _ (q10 q38)) :); (Transfer.doneBase q9.stage _ q39 :) :); (Transfer.dischargeProof _ _ _ hf _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q8 _ f _ q6 (@Transfer.Prog.models_empty q1) q7)) q40 :) :); (Transfer.dischargeFixed _ _ q8 _ _ q5 q42 :)
        exact Transfer.doneClose _ _ q43); clear f hf e; intro f hf)
    exact ⟨_,hf.mul continuous_id',fun _ => rfl⟩

private theorem iv (p : Polynomial K) :
    (min (aeval x p) (aeval y p) ≤ 0 ∧ 0 ≤ max (aeval x p) (aeval y p)) →
    ∃ z, (min x y ≤ z ∧ z ≤ max x y) ∧ aeval z p = 0 := by
  obtain ⟨f,h,e⟩ := eval_internal p
  simp only [e]
  (suffices q0 : ∀ (f : ℝ → ℝ), Continuous f → ∀ {x y : ℝ}, min (f x) (f y) ≤ 0 ∧ 0 ≤ max (f x) (f y) → ∃ z, (min x y ≤ z ∧ z ≤ max x y) ∧ f z = 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q2 := fixed ℝ
      have q14 := @instMinHy._proof_1 ℝ Real.instMin (ieval f x) (ieval f y)
      have q27 := @instMaxHy._proof_1 ℝ Real.instMax (ieval f x) (ieval f y)
      have q65 := fun (q1 : ShelfModel.Stage) => have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q2 _ (fun i => ℝ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ) :);
        have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q2 _ (fun i => ℝ) q3 (@Transfer.tr_std q1 Type ℝ) :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q4 :); have q63 := (fun
        (q6 : ShelfModel.Sample → ℝ → ℝ) (q7 : Rep q1 f q6) => have q61 := (fun (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), Continuous (q6 (q8.run i))) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q2 _ (fun i => ℝ) (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std q8.stage Type ℝ) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q2 _ (fun i => ℝ) q15
        (@Transfer.tr_std q8.stage Type ℝ) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q2 q2) _ f _ (fun i => q6 (q8.run i)) q16 (Rep.reidx q7 q8) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q2 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std q8.stage ℝ 0) :); have q59 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q8.stage x q10) => have q18 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q2 _ x _ q10 q17 q11 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q2 q2 f x) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ (ieval f x) _ (fun i => q6 (q8.run i) (q10 i))
        (@Transfer.Prog.models_empty q8.stage) q19 :); have q57 := (fun (q12 : ShelfModel.Sample → ℝ) (q13 : Rep q8.stage y q12) => have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q2 q2 f y) _
        (@Transfer.Prog.models_push _ _ _ q2 _ y _ q12 q17 q13) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ (ieval f y) _ (fun i => q6 (q8.run i) (q12 i)) q20 q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q2 _ (min (ieval f x) (ieval f y)) _ (fun i => min (q6 (q8.run i) (q10 i)) (q6 (q8.run i) (q12 i))) (@Transfer.Prog.models_empty q8.stage) (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q22) :); have q24 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q2 _ 0 _ (fun i => 0) q23 (@Transfer.tr_std q8.stage ℝ 0) :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q24 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ (max (ieval f x)
        (ieval f y)) _ (fun i => max (q6 (q8.run i) (q10 i)) (q6 (q8.run i) (q12 i))) q26 (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q22) :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q28 :); have q51 := (fun
        (q30 : Obj.El q2) (q31 : Reidx q8.stage) (q32 : ShelfModel.Sample → ℝ) (q33 : Rep q31.stage q30 q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ x _ (fun i => q10 (q31.run i))
        (@Transfer.Prog.models_empty q31.stage) (Rep.reidx q11 q31) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ y _ (fun i => q12 (q31.run i)) q34 (Rep.reidx q13 q31) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMinHy._proof_1 ℝ Real.instMin x y) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ (min x y) _ (fun i => min (q10 (q31.run i)) (q12 (q31.run i))) (@Transfer.Prog.models_empty q31.stage) q36 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ q30 _ q32 q37 q33 :); have q39 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ q30 _ q32
        (@Transfer.Prog.models_empty q31.stage) q33 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax x y) _ q35 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ (max x y) _ (fun i => max
        (q10 (q31.run i)) (q12 (q31.run i))) q40 q41 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q2 _ (fun i => ℝ)
        (@Transfer.Prog.models_empty q31.stage) (@Transfer.tr_std q31.stage Type ℝ) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q2 _ (fun i => ℝ) q44 (@Transfer.tr_std q31.stage Type ℝ) :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q2 q2) _ f _ (fun i => q6 (q8.run (q31.run i))) q45 (Rep.reidx (Rep.reidx q7 q8) q31) :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q2 _ q30 _ q32 q46 q33 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q2 q2 f q30) _ q47 :); have q49 := (Transfer.tr_eq _ _ (ieval f q30) _ _ _ q48 (@Transfer.tr_std q31.stage ℝ 0) :);
        (Transfer.tr_and _ _ _ _ (Transfer.tr_and _ _ _ _ q39 q43) q49 :) :); have q52 := (Transfer.tr_ex _ _ (fun z => (min x y ≤ z ∧ z ≤ max x y) ∧ ieval f z = 0) (fun i z => (min (q10 i) (q12 i) ≤ z ∧ z ≤ max (q10 i) (q12 i)) ∧ q6
        (q8.run i) z = 0) (@Transfer.tr_std q8.stage Type ℝ) q51 :); have q53 := (Transfer.tr_arrow _ _ _ _ (Transfer.tr_and _ _ _ _ q25 q29) q52 :); have q55 := (fun (q54 : ShelfModel.Sample) => @q0 _ (q9 q54) (q10 q54) (q12 q54) :);
        (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q53 q55) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q59 :) :);
        (Transfer.dischargeProof _ _ _ h _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ f _ q6 (@Transfer.Prog.models_empty q1) q7)) q61 :) :);
        (Transfer.dischargeFixed _ _ (Arr q2 q2) _ _ q5 q63 :)
      exact Transfer.doneClose _ _ q65); clear x y iv f h e; intro f h x y)
  exact fun hx => intermediate_value_uIcc h.continuousOn hx

set_option maxHeartbeats 4000000 in
private theorem newton (hx : G.Mod x) (p : Polynomial K)
    (hp : G.Tiny (aeval x p)) (hder : ¬ G.Tiny (aeval x (derivative p))) :
    ∃ z, x =ₐ[G.v] z ∧ aeval z p = 0 := by
  let d := - (2 * aeval x p) / aeval x (derivative p)
  have hd : G.Tiny d := by unfold d; (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      have q3 := @Subfield.instSubfieldClass (Obj.El (fixed ℝ)) instDivisionRingHy
                                      have q4 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q3)
                                      let q5 := DFunLike.coe (aeval x) p
                                      let q6 := 2 * q5
                                      let q7 := -q6
                                      let q8 := DFunLike.coe (aeval x) (DFunLike.coe derivative p)
                                      let q9 := q7 / q8
                                      have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q12 : Tropic.Kit := { «K» := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q11 }
                                      have q13 := Tropic.Op.scaleMul q12 2 q5 q6 1 2 rfl (Tropic.Op.castRow q12 2)
                                      let q14 := Tropic.Step.one q12
                                      let q15 := Tropic.Op.inv q12 q8
                                      let q16 := Tropic.Step.zero q12
                                      let q17 : (Tropic.Basis q12) := { base := 15, env := Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q5) fun h => q14) (Tropic.fork q12 2 (fun h => q8) fun h => q15))
                                                                          (Tropic.fork q12 5 (Tropic.fork q12 4 (fun h => q7) fun h => q9) (Tropic.fork q12 6 (fun h => q6) fun h => q16)) }
                                      have q18 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q17 6 q6 15 rfl rfl) _ _ (Tropic.spot_intro q12 q17 0 q5 15 rfl rfl) _ _ q13
                                      have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q17 4 q7 15 rfl rfl) _ _ (Tropic.spot_intro q12 q17 6 q6 15 rfl rfl) _ _ (Tropic.spot_intro q12 q17 7 q16 15 rfl rfl) (Tropic.Op.negRow q12 q6)
                                      have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q19
                                      have q21 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q12 q17 7 q16 15 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q16)
                                      have q29 := @Iff.mp _ (¬Tropic.Cmp q12 (v G) q14 q5) (@Iff.refl _) hp
                                      have q36 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q17 1 q14 15 rfl rfl)
                                      have q39 := fun (q37 : ¬Tropic.Cmp q12 (v G) q14 q8) => @Iff.mp _ (¬¬Grow (v G) 1 q8) (@Iff.refl _) hder (@Iff.mpr _ _ (@Iff.refl _) q37)
                                      have q40 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) (Tropic.Step.cmp_z _ _ _ _ q29)
                                      have q41 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q12 q17 2 q8 15 rfl rfl) _ _ (Tropic.spot_intro q12 q17 3 q15 15 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q15) q40
                                      have q42 := Tropic.Mag.ofUnit _ _ (v G) _ (Tropic.Mag.negUnit _ _ _ q41)
                                      have q44 := Tropic.Mag.ofUnit _ _ (v G) _ q36
                                      have q48 := Tropic.checked q12 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))))) 15 rfl rfl
                                      have q50 := fun (q1 : ¬Tiny G q9) => have q28 := (fun (q27 : ¬Tropic.Cmp q12 (v G) q14 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q32 := (fun (q26 : Tropic.Good q12 false false q7) =>
                                        have q30 := (Tropic.Step.prod_left q12 q7 q15 q9 (Tropic.Op.divRow q12 q7 q8) q26 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q29) q30 :) :);
                                        have q34 := (fun (q10 : ¬Tropic.Cmp q12 (Tropic.Step.two q12) q7 q5) => have q22 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q17 0 q5 15 rfl rfl) q10 :);
                                        have q23 := (Tropic.Lin.times q12 q17 false q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q22 2 :); have q24 := (Tropic.Lin.plus q12 q17 false q7 (Tropic.Pack.spot (Nat.pow 15 7)) q21
                                        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) 2) q23 :); have q25 := (Tropic.Lin.plus q12 q17 false q7 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Lin.ofZero _ _ false q7 _ q20) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7))
                                        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) 2)) q24 :); (Tropic.Lin.finish q12 q17 false q7 false (Tropic.Pack.spot (Nat.pow 15 4))
                                        (@Tropic.spot_intro q12 _ 4 q7 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 6)) 1) (Tropic.Pack.swap
                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 15 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) 2))) q25 0
                                        (@Tropic.checked q12 q17 _ 15 rfl rfl) q32 :) :); have q35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q32 :); have q43 := (Tropic.Mag.plus _ _ _ _ q42 _
                                        (@Tropic.Mag.ofUnit q12 q17 _ _ (@Tropic.Mag.ofMul q12 q17 q7 _ (Tropic.spot_intro q12 q17 4 q7 15 rfl rfl) q15 _ (Tropic.spot_intro q12 q17 3 q15 15 rfl rfl) q9 _
                                        (@Tropic.spot_intro q12 q17 5 q9 15 rfl rfl) (Tropic.Op.divRow q12 q7 q8) (@Tropic.Step.cmp_link q12 _ q14 q9 (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q29)))) :);
                                        have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q17 1 q14 15 rfl rfl) _ _ (Tropic.spot_intro q12 q17 5 q9 15 rfl rfl) (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q29)
                                        (Tropic.Mag.rootMark q12 (v G)) :); have q46 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.plus q12 q17 _ _ (@Tropic.Mag.weak q12 q17 _ _ q14 _ (Tropic.spot_intro q12 q17 1 q14 15 rfl rfl) q8 _
                                        (Tropic.spot_intro q12 q17 2 q8 15 rfl rfl) (Classical.byContradiction q39) (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.rootMark q12 (v G))) _ (@Tropic.Mag.weak q12 q17 _ _ q7 _
                                        (Tropic.spot_intro q12 q17 4 q7 15 rfl rfl) q5 _ (Tropic.spot_intro q12 q17 0 q5 15 rfl rfl) (Classical.byContradiction q34) q32 (@Tropic.Mag.twoMark q12 _))) :); have q47 := (Tropic.Mag.plus _ _ _ _
                                        (Tropic.Mag.plus _ _ _ _ q44 _ q43) _ q46 :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q17 0 q5 15 rfl rfl) _ _
                                        (Tropic.spot_intro q12 q17 1 q14 15 rfl rfl) q29 q35 _ q47 q48 :); (Tropic.Mag.finish _ _ q49 :)
                                      exact Classical.byContradiction q50)
  obtain ⟨m,hm,e⟩ := shift hx hd.mod p
  have hd' : d * aeval x (derivative p) = -(2 * aeval x p) :=
    div_mul_cancel₀ _ (by (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @Subfield.instSubfieldClass (Obj.El (fixed ℝ)) instDivisionRingHy
                           have q3 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q2)
                           let q4 := DFunLike.coe (aeval x) (DFunLike.coe derivative p)
                           have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q7 : Tropic.Kit := { «K» := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                           have q9 := fun (q5 : ¬Tropic.Cmp q7 (v G) (Tropic.Step.one q7) q4) => @Iff.mp _ (¬¬Grow (v G) 1 q4) (@Iff.refl _) hder (@Iff.mpr _ _ (@Iff.refl _) q5)
                           have q10 := @Iff.mp _ (¬Tropic.Cmp q7 (v G) (Tropic.Step.one q7) d) (Iff.refl (¬Grow (v G) 1 d)) hd
                           have q11 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q9) (Tropic.Step.cmp_z _ _ _ _ q10)
                           have q12 := @Iff.mpr _ (¬Tropic.Good q7 false false q4) (Iff.refl (¬q4 = 0)) q11
                           exact Classical.byContradiction (fun (q1 : ¬q4 ≠ 0) => q1 q12)))
  rw [mul_add, hd'] at e
  obtain ⟨z,hz,h⟩ := iv (x:=x) (y:=x+d) p (by (set_option backward.isDefEq.respectTransparency false in
                                               have q2 := @Subfield.instSubfieldClass (Obj.El (fixed ℝ)) instDivisionRingHy
                                               have q3 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q2)
                                               let q4 := DFunLike.coe (aeval x) p
                                               let q5 := DFunLike.coe (aeval (x + d)) p
                                               let q6 := min q4 q5
                                               let q7 := max q4 q5
                                               have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q10 : Tropic.Kit := { «K» := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                               let q11 := DFunLike.coe (aeval x) (DFunLike.coe derivative p)
                                               let q12 := d * m
                                               let q13 := d * q12
                                               let q14 := d * q11
                                               let q15 := Tropic.Op.sub q10 q7 q4
                                               let q16 := Tropic.Op.sub q10 q5 q6
                                               let q17 := Tropic.Op.sub q10 q7 q5
                                               have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                               let q19 : (Tropic.Basis q10) := { base := 37, env := Tropic.fork q10 10 (Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q4) fun h => Tropic.Step.one q10) (Tropic.fork q10 2
                                                                                   (fun h => q11) (Tropic.fork q10 3 (fun h => m) fun h => d))) (Tropic.fork q10 7 (Tropic.fork q10 5 (fun h => q12) (Tropic.fork q10 6 (fun h => q13) fun h =>
                                                                                   q14)) (Tropic.fork q10 8 (fun h => q15) (Tropic.fork q10 9 (fun h => q7) fun h => Tropic.Op.sub q10 q4 q6)))) (Tropic.fork q10 15 (Tropic.fork q10 12
                                                 (Tropic.fork q10 11 (fun h => q6) fun h => q16) (Tropic.fork q10 13 (fun h => q5) (Tropic.fork q10 14 (fun h => q17) fun h => 2 * q4))) (Tropic.fork q10 18 (Tropic.fork q10 16 (fun h =>
                                                 -(2 * q4)) (Tropic.fork q10 17 (fun h => Tropic.Step.zero q10) fun h => -(2 * q4) + q13)) (Tropic.fork q10 19 (fun h => q4 + (-(2 * q4) + q13)) (Tropic.fork q10 20 (fun h =>
                                                 Tropic.Op.sub q10 q5 (q4 + (-(2 * q4) + q13))) fun h => Tropic.Op.sub q10 q14 (-(2 * q4)))))) }
                                               have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q19 8 q15 37 rfl rfl) _ _ (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) _ _ (Tropic.spot_intro q10 q19 9 q7 37 rfl rfl)
                                                 (Tropic.Op.subRow q10 q7 q4)
                                               have q21 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzNeg _ _ _ q20)
                                               have q23 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q10 q19 8 q15 37 rfl rfl) (Tropic.Op.maxX q10 q4 q5)
                                               have q27 := Tropic.spot_intro q10 q19 1 (Tropic.Step.one q10) 37 rfl rfl
                                               have q29 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzNeg q10 q19 _ (@Tropic.Lin.radd q10 q19 _ _ (@Tropic.spot_intro q10 q19 10 _ 37 rfl rfl) q6 _
                                                 (Tropic.spot_intro q10 q19 11 q6 37 rfl rfl) q4 _ (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) (@Tropic.Op.subRow q10 q4 q6)))
                                               have q31 := Tropic.Lin.ofGood _ _ true q6 false _ _ (@Tropic.spot_intro q10 q19 10 _ 37 rfl rfl) (Tropic.Op.minX q10 q4 q5)
                                               let q38 := Tropic.Step.two q10
                                               have q41 := fun (q39 : ¬Tropic.Cmp q10 (v G) (Tropic.Step.one q10) q11) => @Iff.mp _ (¬¬Grow (v G) 1 q11) (@Iff.refl _) hder (@Iff.mpr _ _ (@Iff.refl _) q39)
                                               have q42 := @Iff.mp _ (¬Tropic.Cmp q10 (v G) (Tropic.Step.one q10) d) (Iff.refl (¬Grow (v G) 1 d)) hd
                                               have q43 := Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q10 q19 2 q11 37 rfl rfl) (Classical.byContradiction q41) (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Mag.rootMark q10 (v G))
                                               have q46 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q19 14 q17 37 rfl rfl) _ _ (Tropic.spot_intro q10 q19 13 q5 37 rfl rfl) _ _ (Tropic.spot_intro q10 q19 9 q7 37 rfl rfl)
                                                 (Tropic.Op.subRow q10 q7 q5)
                                               have q47 := Tropic.Lin.rzPlus _ _ _ q46 _ (@Tropic.Lin.rscale q10 q19 _ _ (@Tropic.spot_intro q10 q19 15 _ 37 rfl rfl) q4 _ (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) 1 2
                                                 (@Tropic.Op.scaleMul q10 _ q4 _ 1 2 rfl (@Tropic.Op.castRow q10 2)))
                                               have q48 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ q47
                                               have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q19 _ (@Tropic.Lin.radd q10 q19 _ _ (@Tropic.spot_intro q10 q19 16 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q10 q19 15 _ 37 rfl rfl) _ _
                                                 (@Tropic.spot_intro q10 q19 17 _ 37 rfl rfl) (@Tropic.Op.negRow q10 _))) _ (@Tropic.Lin.radd q10 q19 _ _ (@Tropic.spot_intro q10 q19 16 _ 37 rfl rfl) q13 _
                                                 (@Tropic.spot_intro q10 q19 6 q13 37 rfl rfl) _ _ (@Tropic.spot_intro q10 q19 18 _ 37 rfl rfl) rfl)
                                               have q50 := Tropic.Lin.rzPlus _ _ _ q49 _ (@Tropic.Lin.rzPlus q10 q19 _ (@Tropic.Lin.radd q10 q19 q4 _ (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) _ _
                                                 (@Tropic.spot_intro q10 q19 18 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q10 q19 19 _ 37 rfl rfl) rfl) _ (@Tropic.Lin.radd q10 q19 _ _ (@Tropic.spot_intro q10 q19 20 _ 37 rfl rfl) _ _
                                                 (@Tropic.spot_intro q10 q19 19 _ 37 rfl rfl) q5 _ (Tropic.spot_intro q10 q19 13 q5 37 rfl rfl) (@Tropic.Op.subRow q10 q5 _)))
                                               have q51 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q48 _ q50)
                                               have q52 := Tropic.spot_intro q10 q19 17 (Tropic.Step.zero q10) 37 rfl rfl
                                               have q53 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q10)
                                               have q54 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q52 (Tropic.Step.of_zero _ _ true q53)
                                               have q55 := Tropic.Lin.ofGood _ _ true q4 false _ _ (Tropic.spot_intro q10 q19 8 q15 37 rfl rfl) (Tropic.Op.maxX q10 q4 q5)
                                               have q56 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) q54 (Tropic.Pack.spot (Nat.pow 37 8)) q55
                                               have q60 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q10 q19 _ (@Tropic.Lin.radd q10 q19 q16 _ (@Tropic.spot_intro q10 q19 12 q16 37 rfl rfl) q6 _
                                                 (Tropic.spot_intro q10 q19 11 q6 37 rfl rfl) q5 _ (Tropic.spot_intro q10 q19 13 q5 37 rfl rfl) (@Tropic.Op.subRow q10 q5 q6))) 2
                                               have q61 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q19 _ q46) _ (@Tropic.Lin.rscale q10 q19 _ _ (@Tropic.spot_intro q10 q19 15 _ 37 rfl rfl) q4 _
                                                 (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) 1 2 (@Tropic.Op.scaleMul q10 _ q4 _ 1 2 rfl (@Tropic.Op.castRow q10 2)))
                                               have q62 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q60 _ q20) _ q61
                                               have q63 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q62 _ q50)
                                               have q64 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ q52 (Tropic.Step.of_zero _ _ true q53)
                                               have q65 := Tropic.Lin.ofGood _ _ true q6 false _ _ (Tropic.spot_intro q10 q19 12 q16 37 rfl rfl) (Tropic.Op.minY q10 q4 q5)
                                               have q66 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 12)) q65 2
                                               have q67 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) q64 _ q66
                                               have q73 := Tropic.Lin.ofGood _ _ true q6 false _ _ (Tropic.spot_intro q10 q19 14 q17 37 rfl rfl) (Tropic.Op.maxY q10 q4 q5)
                                               have q76 := Tropic.spot_intro q10 q19 20 (Tropic.Op.sub q10 q5 (q4 + (-(2 * q4) + q13))) 37 rfl rfl
                                               have q77 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q5 _) e)
                                               have q95 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) (Tropic.Step.cmp_z _ _ _ _ q42)
                                               have q99 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q10 q19 _ _ (@Tropic.spot_intro q10 q19 15 _ 37 rfl rfl) q4 _ (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) 1 2
                                                 (@Tropic.Op.scaleMul q10 _ q4 _ 1 2 rfl (@Tropic.Op.castRow q10 2)))
                                               have q100 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q19 _ _ (@Tropic.spot_intro q10 q19 16 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q10 q19 15 _ 37 rfl rfl) _ _ q52
                                                 (@Tropic.Op.negRow q10 _)) _ (@Tropic.Lin.rzNeg q10 q19 _ (@Tropic.Lin.radd q10 q19 _ _ (@Tropic.spot_intro q10 q19 21 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q10 q19 16 _ 37 rfl rfl) q14 _
                                                 (Tropic.spot_intro q10 q19 7 q14 37 rfl rfl) (@Tropic.Op.subRow q10 q14 _)))
                                               have q101 := Tropic.Lin.ofZero _ _ false q14 _ (Tropic.Lin.rzPlus _ _ _ q99 _ q100)
                                               have q102 := Tropic.Lin.ofGood _ _ false q14 false _ _ q52 rfl
                                               have q103 := Tropic.Lin.plus _ _ _ _ _ q101 (Tropic.Pack.spot (Nat.pow 37 17)) q102
                                               have q106 := Tropic.spot_intro q10 q19 21 (Tropic.Op.sub q10 q14 (-(2 * q4))) 37 rfl rfl
                                               have q107 := @Iff.mp _ (Tropic.Good q10 false false (Tropic.Op.sub q10 q14 (-(2 * q4)))) (@Tropic.Op.eqSub q10 q14 _) hd'
                                               have q114 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ q52 (Tropic.Step.of_zero _ _ true q53)
                                               have q121 := Tropic.Lin.ofGood _ _ true q17 false _ _ (Tropic.spot_intro q10 q19 12 q16 37 rfl rfl) (Tropic.Op.minY q10 q4 q5)
                                               have q122 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 12)) q121 2
                                               have q177 := fun (q26 : ¬Tropic.Good q10 true true q6) => have q34 := (fun (q28 : ¬Tropic.Promo q10 true q6 q4) => have q30 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                 (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) q28 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))) q30 (Tropic.Pack.spot (Nat.pow 37 10)) q31 :);
                                                 (Tropic.Lin.finish q10 q19 true q6 true (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.spot_intro q10 q19 11 q6 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 37 0))) (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q32) 0 (@Tropic.checked q10 q19 _ 37 rfl rfl) q26 :) :); have q35 := (Tropic.Step.promo_cmp _ _ _ _
                                                 (Classical.byContradiction q34) :); have q37 := (fun (q36 : Tropic.Good q10 false false q6) => q26 (Tropic.Step.of_zero q10 q6 true q36) :); have q116 := (fun
                                                 (q115 : ¬Tropic.Good q10 true false q6) => q26 (Tropic.Step.sign_cover _ _ q115) :); have q117 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q10 q19 11 q6 37 rfl rfl)
                                                 (Classical.byContradiction q116) :); have q118 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 11)) q117 2 :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 37 17))) q114 _ q118 :); have q120 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q19 _ q17 _ (Tropic.Lin.rzPlus _ _ _ q62 _ q50)) _ q119 :);
                                                 have q140 := (fun (q57 : Tropic.Cmp q10 q38 q4 q17) => have q70 := (fun (q68 : ¬Tropic.Good q10 false false q15) => Tropic.Step.cmp_link _ _ _ _ q57 (Tropic.Step.cmp_link _ q38 _ _ q35 q37)
                                                 (Tropic.Op.maxComp q10 q4 q5 q68) :); have q71 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q70) :); have q72 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _
                                                 (Tropic.spot_intro q10 q19 8 q15 37 rfl rfl) q71 :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8))) q72 (Tropic.Pack.spot (Nat.pow 37 14)) q73 :);
                                                 have q81 := (fun (q59 : ¬Tropic.Promo q10 true q6 q13) => have q75 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q19 6 q13 37 rfl rfl) q59 :);
                                                 have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))) q75 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 20)))
                                                 (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q76 q77) :); have q79 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q63 _ q67) _ (Tropic.Lin.plus _ _ _ _ _ q74 _ q78) :);
                                                 (Tropic.Lin.finish q10 q19 true q6 true (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.spot_intro q10 q19 11 q6 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 37 13))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 37 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.Pack.spot (Nat.pow 37 13))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 37 9))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 0)) 2)))))
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 37 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 37 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 37 19)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 20)) (Tropic.Pack.spot (Nat.pow 37 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13)))))))
                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 12)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.spot (Nat.pow 37 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 37 20)))))) q79 1 (@Tropic.checked q10 q19 _ 37 rfl rfl) q26 :) :); have q82 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q81) :); have q84 := (fun
                                                 (q58 : Tropic.Good q10 false false m) => have q83 := (Tropic.Step.prod_right q10 d q12 q13 rfl (Tropic.Step.prod_right q10 d m q12 rfl q58) :);
                                                 (Tropic.Step.cmp_link _ q38 _ _ q82 q37 q83 :) :); have q85 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q19 3 m 37 rfl rfl) _ _ q27 hm q84 (Tropic.Mag.rootMark q10 (v G)) :);
                                                 have q86 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q43 2) _ q85 :); have q89 := (fun (q87 : Tropic.Good q10 false false q12) => Tropic.Step.cmp_link _ q38 _ _ q82 q37
                                                 (Tropic.Step.prod_right q10 d q12 q13 rfl q87) :); have q90 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q19 4 d 37 rfl rfl) _ _ (Tropic.spot_intro q10 q19 3 m 37 rfl rfl) _ _
                                                 (Tropic.spot_intro q10 q19 5 q12 37 rfl rfl) rfl q89 :); have q91 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ (v G) _ q90) _ (@Tropic.Mag.ofUnit q10 q19 _ _
                                                 (@Tropic.Mag.ofMul q10 q19 d _ (Tropic.spot_intro q10 q19 4 d 37 rfl rfl) q12 _ (Tropic.spot_intro q10 q19 5 q12 37 rfl rfl) q13 _ (Tropic.spot_intro q10 q19 6 q13 37 rfl rfl) rfl
                                                 (@Tropic.Step.cmp_link q10 q38 q6 q13 q82 q37))) :); have q94 := (fun (q92 : Tropic.Good q10 false false d) => Tropic.Step.cmp_link _ q38 _ _ q82 q37
                                                 (Tropic.Step.prod_left q10 d q12 q13 rfl q92) :); have q96 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q19 4 d 37 rfl rfl) _ _ (Tropic.spot_intro q10 q19 2 q11 37 rfl rfl) _ _
                                                 (Tropic.spot_intro q10 q19 7 q14 37 rfl rfl) rfl (Tropic.Step.prod_nz q10 d q11 q14 rfl q94 q95) :); have q97 := (Tropic.Mag.ofUnit _ _ (v G) _ (Tropic.Mag.negUnit _ _ _ q96) :);
                                                 have q110 := (fun (q98 : ¬Tropic.Cmp q10 q38 q14 q4) => have q104 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) q98 :);
                                                 have q105 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))) q104 2 :); have q108 := (Tropic.Lin.plus _ _ _ _ _ q105 (Tropic.Pack.spot (Nat.pow 37 21))
                                                 (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q106 q107) :); (Tropic.Lin.finish q10 q19 false q14 false (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.spot_intro q10 q19 7 q14 37 rfl rfl) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                 (Nat.pow 37 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 37 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 21)) (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 37 7))))))) (Tropic.Pack.spot (Nat.pow 37 17))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))) 2) (Tropic.Pack.spot (Nat.pow 37 21))))
                                                 (Tropic.Lin.plus _ _ _ _ _ q103 _ q108) 0 (@Tropic.checked q10 q19 _ 37 rfl rfl) (Tropic.Step.prod_nz q10 d q11 q14 rfl q94 q95) :) :); have q111 := (Tropic.Mag.weak _ _ _ _ _ _
                                                 (Tropic.spot_intro q10 q19 7 q14 37 rfl rfl) _ _ (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) (Classical.byContradiction q110) (Tropic.Step.prod_nz q10 d q11 q14 rfl q94 q95)
                                                 (Tropic.Mag.twoMark q10 (v G)) :); have q112 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q97 2) _ (Tropic.Mag.times _ _ _ _ q111 2) :);
                                                 have q123 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q10 q19 8 q15 37 rfl rfl) q71 :); have q124 := (Tropic.Lin.plus _ _ _ _ _ q122 (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 37 8))) q123 :); have q131 := (fun (q128 : Tropic.Good q10 true true q17) => have q129 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q10 q4 q5) q128 :);
                                                 (Tropic.Step.cmp_link _ _ _ _ q57 (Tropic.Step.cmp_link _ q38 _ _ q35 q37) q129 :) :); have q133 := (fun (q113 : ¬Tropic.Cmp q10 q38 q17 q13) =>
                                                 have q125 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q19 6 q13 37 rfl rfl) q113 :); have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 37 6))) q125 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 20))) (@Tropic.Lin.ofGood q10 q19 _ q17 _ _ _ q76 q77) :); have q127 := (Tropic.Lin.plus _ _ _ _ _ q120 _
                                                 (Tropic.Lin.plus _ _ _ _ _ q124 _ q126) :); (Tropic.Lin.finish q10 q19 true q17 true (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.spot_intro q10 q19 14 q17 37 rfl rfl) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12))
                                                 (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.spot
                                                 (Nat.pow 37 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 14))
                                                 (Tropic.Pack.spot (Nat.pow 37 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 15)) 1) (Tropic.Pack.swap
                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 0)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16))
                                                 (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot
                                                 (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot
                                                 (Nat.pow 37 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 20)) (Tropic.Pack.spot (Nat.pow 37 19)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 11)) 2)))
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 12)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 20)))))) q127 0 (@Tropic.checked q10 q19 _ 37 rfl rfl) q131 :) :);
                                                 have q134 := (Tropic.Step.cmp_link _ _ _ _ q57 (Tropic.Step.cmp_link _ q38 _ _ q35 q37) :); have q135 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q19 14 q17 37 rfl rfl) _ _
                                                 (Tropic.spot_intro q10 q19 6 q13 37 rfl rfl) (Classical.byContradiction q133) q134 (Tropic.Mag.twoMark q10 (v G)) :); have q136 := (Tropic.Mag.weak _ _ _ _ _ _
                                                 (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) _ _ (Tropic.spot_intro q10 q19 14 q17 37 rfl rfl) q57 (Tropic.Step.cmp_link _ q38 _ _ q35 q37) (Tropic.Mag.twoMark q10 (v G)) :);
                                                 have q137 := (Tropic.Mag.plus _ _ _ _ q112 _ (Tropic.Mag.plus _ _ _ _ q135 _ q136) :); have q138 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q86 _ q91) _ q137 :);
                                                 have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) _ _ q27 (@Iff.mp _ _ (@Iff.refl _) hp) (Tropic.Step.cmp_link _ q38 _ _ q35 q37) _ q138
                                                 (@Tropic.checked q10 q19 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q139 :) :); have q141 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q19 14 q17 37 rfl rfl) q140 :);
                                                 have q146 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q34) :); have q148 := (fun (q45 : ¬Tropic.Promo q10 true q4 q13) => have q142 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                 (Tropic.spot_intro q10 q19 6 q13 37 rfl rfl) q45 :); have q143 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))) q142 (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 37 20))) (@Tropic.Lin.ofGood q10 q19 _ q4 _ _ _ q76 q77) :); have q144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))) q141 _ q143 :);
                                                 have q145 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q51 _ q56) _ q144 :); (Tropic.Lin.finish q10 q19 true q4 true (Tropic.Pack.spot (Nat.pow 37 0))
                                                 (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 37 8)) (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 37 14)) (Tropic.Pack.spot (Nat.pow 37 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 15)) 1)
                                                 (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 0)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16))
                                                 (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0))
                                                 (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 20)) (Tropic.Pack.spot
                                                 (Nat.pow 37 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) (Tropic.Pack.spot (Nat.pow 37 8))))
                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 37 20)))))) q145 1 (@Tropic.checked q10 q19 _ 37 rfl rfl) q146 :) :); have q149 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q148) :); have q152 := (fun
                                                 (q44 : Tropic.Good q10 false false m) => have q150 := (Tropic.Step.prod_right q10 d q12 q13 rfl (Tropic.Step.prod_right q10 d m q12 rfl q44) :); (Tropic.Step.cmp_link _ q38 _ _ q149
                                                 (Tropic.Step.cmp_link _ q38 _ _ q35 q37) q150 :) :); have q153 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q19 3 m 37 rfl rfl) _ _ q27 hm q152 (Tropic.Mag.rootMark q10 (v G)) :);
                                                 have q156 := (fun (q154 : Tropic.Good q10 false false q12) => Tropic.Step.cmp_link _ q38 _ _ q149 (Tropic.Step.cmp_link _ q38 _ _ q35 q37) (Tropic.Step.prod_right q10 d q12 q13 rfl q154) :);
                                                 have q157 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q19 4 d 37 rfl rfl) _ _ (Tropic.spot_intro q10 q19 3 m 37 rfl rfl) _ _ (Tropic.spot_intro q10 q19 5 q12 37 rfl rfl) rfl q156 :);
                                                 have q158 := (Tropic.Mag.ofUnit _ _ (v G) _ q157 :); have q159 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q43 2) _ (Tropic.Mag.plus _ _ _ _ q153 _ q158) :); have q162 := (fun
                                                 (q160 : Tropic.Good q10 false false d) => Tropic.Step.cmp_link _ q38 _ _ q149 (Tropic.Step.cmp_link _ q38 _ _ q35 q37) (Tropic.Step.prod_left q10 d q12 q13 rfl q160) :);
                                                 have q163 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q19 4 d 37 rfl rfl) _ _ (Tropic.spot_intro q10 q19 2 q11 37 rfl rfl) _ _ (Tropic.spot_intro q10 q19 7 q14 37 rfl rfl) rfl
                                                 (Tropic.Step.prod_nz q10 d q11 q14 rfl q162 q95) :); have q164 := (Tropic.Mag.ofUnit _ _ (v G) _ (Tropic.Mag.negUnit _ _ _ q163) :); have q165 := (Tropic.Mag.plus _ _ _ _
                                                 (@Tropic.Mag.ofUnit q10 q19 _ _ (@Tropic.Mag.ofMul q10 q19 d _ (Tropic.spot_intro q10 q19 4 d 37 rfl rfl) q12 _ (Tropic.spot_intro q10 q19 5 q12 37 rfl rfl) q13 _
                                                 (Tropic.spot_intro q10 q19 6 q13 37 rfl rfl) rfl (@Tropic.Step.cmp_link q10 q38 q4 q13 q149 (Tropic.Step.cmp_link _ q38 _ _ q35 q37)))) _ (Tropic.Mag.times _ _ _ _ q164 2) :);
                                                 have q171 := (fun (q166 : ¬Tropic.Cmp q10 q38 q14 q4) => have q167 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) q166 :);
                                                 have q168 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))) q167 2 :); have q169 := (Tropic.Lin.plus _ _ _ _ _ q168 (Tropic.Pack.spot (Nat.pow 37 21))
                                                 (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q106 q107) :); (Tropic.Lin.finish q10 q19 false q14 false (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.spot_intro q10 q19 7 q14 37 rfl rfl) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                 (Nat.pow 37 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 37 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 21)) (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 37 7))))))) (Tropic.Pack.spot (Nat.pow 37 17))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))) 2) (Tropic.Pack.spot (Nat.pow 37 21))))
                                                 (Tropic.Lin.plus _ _ _ _ _ q103 _ q169) 0 (@Tropic.checked q10 q19 _ 37 rfl rfl) (Tropic.Step.prod_nz q10 d q11 q14 rfl q162 q95) :) :); have q172 := (Tropic.Mag.weak _ _ _ _ _ _
                                                 (Tropic.spot_intro q10 q19 7 q14 37 rfl rfl) _ _ (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) (Classical.byContradiction q171) (Tropic.Step.prod_nz q10 d q11 q14 rfl q162 q95)
                                                 (Tropic.Mag.twoMark q10 (v G)) :); have q173 := (Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) _ _ (Tropic.spot_intro q10 q19 6 q13 37 rfl rfl) q149
                                                 (Tropic.Step.cmp_link _ q38 _ _ q35 q37) (Tropic.Mag.twoMark q10 (v G)) :); have q174 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q172 2) _ q173 :);
                                                 have q175 := (Tropic.Mag.plus _ _ _ _ q159 _ (Tropic.Mag.plus _ _ _ _ q165 _ q174) :); have q176 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) _ _ q27
                                                 (@Iff.mp _ _ (@Iff.refl _) hp) (Tropic.Step.cmp_link _ q38 _ _ q35 q37) _ q175 (@Tropic.checked q10 q19 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q176 :)
                                               have q188 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q19 _ _ (@Tropic.spot_intro q10 q19 16 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q10 q19 15 _ 37 rfl rfl) _ _ q52
                                                 (@Tropic.Op.negRow q10 _)) _ (@Tropic.Lin.rzNeg q10 q19 _ (@Tropic.Lin.radd q10 q19 _ _ (@Tropic.spot_intro q10 q19 16 _ 37 rfl rfl) q13 _ (Tropic.spot_intro q10 q19 6 q13 37 rfl rfl) _ _
                                                 (@Tropic.spot_intro q10 q19 18 _ 37 rfl rfl) rfl))
                                               have q189 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q19 _ (@Tropic.Lin.radd q10 q19 q4 _ (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) _ _ (@Tropic.spot_intro q10 q19 18 _ 37 rfl rfl) _ _
                                                 (@Tropic.spot_intro q10 q19 19 _ 37 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q10 q19 _ (@Tropic.Lin.radd q10 q19 _ _ q76 _ _ (@Tropic.spot_intro q10 q19 19 _ 37 rfl rfl) q5 _
                                                 (Tropic.spot_intro q10 q19 13 q5 37 rfl rfl) (@Tropic.Op.subRow q10 q5 _)))
                                               have q190 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q19 _ q20 _ (@Tropic.Lin.rzPlus q10 q19 _ (@Tropic.Lin.rzNeg q10 q19 _ q46) _ q99)) _ (Tropic.Lin.rzPlus _ _ _ q188 _ q189)
                                               have q191 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q52 (Tropic.Step.of_zero _ _ false q53)
                                               have q195 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q19 _ _ (@Tropic.spot_intro q10 q19 10 _ 37 rfl rfl) q6 _ (Tropic.spot_intro q10 q19 11 q6 37 rfl rfl) q4 _
                                                 (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) (@Tropic.Op.subRow q10 q4 q6)) _ (@Tropic.Lin.rzNeg q10 q19 _ (@Tropic.Lin.radd q10 q19 q16 _ (Tropic.spot_intro q10 q19 12 q16 37 rfl rfl) q6 _
                                                 (Tropic.spot_intro q10 q19 11 q6 37 rfl rfl) q5 _ (Tropic.spot_intro q10 q19 13 q5 37 rfl rfl) (@Tropic.Op.subRow q10 q5 q6)))
                                               have q196 := Tropic.Lin.rzPlus _ _ _ q195 _ (@Tropic.Lin.rzPlus q10 q19 _ (@Tropic.Lin.rzTimes q10 q19 _ (@Tropic.Lin.rzNeg q10 q19 _ q46) 2) _ q99)
                                               have q197 := Tropic.Lin.rzPlus _ _ _ q196 _ (Tropic.Lin.rzPlus _ _ _ q188 _ q189)
                                               have q198 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ q52 (Tropic.Step.of_zero _ _ false q53)
                                               have q201 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q19 12 q16 37 rfl rfl) _ _ (Tropic.spot_intro q10 q19 11 q6 37 rfl rfl) _ _ (Tropic.spot_intro q10 q19 13 q5 37 rfl rfl)
                                                 (Tropic.Op.subRow q10 q5 q6)
                                               have q202 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q19 _ (@Tropic.Lin.radd q10 q19 _ _ (@Tropic.spot_intro q10 q19 10 _ 37 rfl rfl) q6 _
                                                 (Tropic.spot_intro q10 q19 11 q6 37 rfl rfl) q4 _ (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) (@Tropic.Op.subRow q10 q4 q6))) _ q201
                                               have q203 := Tropic.Lin.rzPlus _ _ _ q202 _ (@Tropic.Lin.rzPlus q10 q19 _ (Tropic.Lin.rzNeg _ _ _ q20) _ q46)
                                               have q204 := Tropic.Lin.ofGood _ _ true q15 false _ _ (@Tropic.spot_intro q10 q19 10 _ 37 rfl rfl) (Tropic.Op.minX q10 q4 q5)
                                               have q205 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q203) (Tropic.Pack.spot (Nat.pow 37 10)) q204
                                               have q225 := Tropic.Lin.ofGood _ _ true q16 false _ _ (Tropic.spot_intro q10 q19 14 q17 37 rfl rfl) (Tropic.Op.maxY q10 q4 q5)
                                               have q226 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 14)) q225 2
                                               have q228 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q5 _) e)
                                               have q268 := Tropic.Lin.ofGood _ _ true q4 false _ _ (Tropic.spot_intro q10 q19 14 q17 37 rfl rfl) (Tropic.Op.maxY q10 q4 q5)
                                               have q302 := @Iff.mp _ (¬Tropic.Cmp q10 (v G) (Tropic.Step.one q10) q4) (@Iff.refl _) hp
                                               have q303 := Tropic.checked q10 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.spot
                                                 (Nat.pow 37 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4))
                                                 (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 37 4)) (Tropic.Pack.spot (Nat.pow 37 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 37 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 37 0)))))))) 37 rfl rfl
                                               have q305 := fun (q1 : ¬(q6 ≤ 0 ∧ 0 ≤ q7)) => have q179 := (fun (q25 : Tropic.Good q10 true false q7) => have q178 := (@And.intro (q6 ≤ 0) (0 ≤ q7) (Classical.byContradiction q177) q25 :);
                                                 (q1 q178 :) :); have q181 := (fun (q8 : ¬Tropic.Promo q10 false q7 q4) => have q22 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) q8 :);
                                                 have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 0)) q22 (Tropic.Pack.spot (Nat.pow 37 8)) q23 :); (Tropic.Lin.finish q10 q19 true q7 false (Tropic.Pack.spot (Nat.pow 37 9))
                                                 (@Tropic.spot_intro q10 _ 9 q7 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.spot (Nat.pow 37 0)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 8)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q24) 0
                                                 (@Tropic.checked q10 q19 _ 37 rfl rfl) q179 :) :); have q182 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q181) :); have q185 := (fun
                                                 (q183 : Tropic.Good q10 false false q7) => have q184 := (@And.intro (q6 ≤ 0) (0 ≤ q7) (Classical.byContradiction q177) (Tropic.Step.of_zero q10 q7 false q183) :); (q1 q184 :) :);
                                                 have q223 := (Tropic.Lin.ofGood _ _ true q16 true _ _ (Tropic.spot_intro q10 q19 9 q7 37 rfl rfl) (Tropic.Step.sign_cover _ _ q179) :); have q224 := (Tropic.Lin.times _ _ _ _
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))) q223 2 :); have q264 := (fun (q192 : Tropic.Cmp q10 q38 q4 q15) => have q207 := (Tropic.Step.cmp_link _ _ _ _ q192
                                                 (Tropic.Step.cmp_link _ q38 _ _ q182 q185) :); have q208 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q10 q4 q5 q207) :); have q209 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _
                                                 (Tropic.spot_intro q10 q19 14 q17 37 rfl rfl) q208 :); have q214 := (fun (q211 : Tropic.Good q10 true true q15) => have q212 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxX q10 q4 q5) q211 :);
                                                 (Tropic.Step.cmp_link _ _ _ _ q192 (Tropic.Step.cmp_link _ q38 _ _ q182 q185) q212 :) :); have q216 := (fun (q200 : ¬Tropic.Cmp q10 q38 q15 q16) =>
                                                 have q206 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q19 12 q16 37 rfl rfl) q200 :); have q210 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 37 12))) q206 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))) q209 :); (Tropic.Lin.finish q10 q19 true q15 true (Tropic.Pack.spot (Nat.pow 37 8))
                                                 (Tropic.spot_intro q10 q19 8 q15 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 37 10)) (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12))
                                                 (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 37 8)) (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 14))
                                                 (Tropic.Pack.spot (Nat.pow 37 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9)))))) (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 37 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))))) (Tropic.Lin.plus _ _ _ _ _ q205 _ q210) 0 (@Tropic.checked q10 q19 _ 37 rfl rfl) q214 :) :); have q218 := (fun
                                                 (q199 : ¬Tropic.Good q10 false false (Tropic.Op.sub q10 q4 q6)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q216) q207 (Tropic.Op.minComp q10 q4 q5 q199) :);
                                                 have q219 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q218) :); have q220 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q10 q19 10 _ 37 rfl rfl) q219 :);
                                                 have q221 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 17)) q198 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))) q220 :); have q222 := (Tropic.Lin.plus _ _ _ _ _
                                                 (Tropic.Lin.ofZero _ _ true q16 _ q197) _ q221 :); have q234 := (fun (q231 : Tropic.Good q10 true true q16) => have q232 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minY q10 q4 q5) q231 :);
                                                 (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q216) q207 q232 :) :); have q236 := (fun (q194 : ¬Tropic.Promo q10 false q16 q13) => have q227 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                 (Tropic.spot_intro q10 q19 6 q13 37 rfl rfl) q194 :); have q229 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 6)) q227 (Tropic.Pack.spot (Nat.pow 37 20))
                                                 (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q76 q228) :); have q230 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q224 _ q226) _ q229 :); (Tropic.Lin.finish q10 q19 true q16 true
                                                 (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.spot_intro q10 q19 12 q16 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13)))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.Pack.spot (Nat.pow 37 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))))) 2)
                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 0)) 2)))))) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))))
                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18))))))
                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 37 19))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 20)) (Tropic.Pack.spot (Nat.pow 37 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 37 13)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 14)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.Pack.spot
                                                 (Nat.pow 37 20))))) (Tropic.Lin.plus _ _ _ _ _ q222 _ q230) 0 (@Tropic.checked q10 q19 _ 37 rfl rfl) q234 :) :); have q237 := (Tropic.Step.promo_cmp _ _ _ _
                                                 (Classical.byContradiction q236) :); have q238 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q216) q207 :); have q240 := (fun (q193 : Tropic.Good q10 false false m) =>
                                                 have q239 := (Tropic.Step.prod_right q10 d q12 q13 rfl (Tropic.Step.prod_right q10 d m q12 rfl q193) :); (Tropic.Step.cmp_link _ q38 _ _ q237 q238 q239 :) :);
                                                 have q241 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q19 3 m 37 rfl rfl) _ _ q27 hm q240 (Tropic.Mag.rootMark q10 (v G)) :); have q242 := (Tropic.Mag.plus _ _ _ _
                                                 (Tropic.Mag.times _ _ _ _ q43 2) _ q241 :); have q245 := (fun (q243 : Tropic.Good q10 false false q12) => Tropic.Step.cmp_link _ q38 _ _ q237 q238
                                                 (Tropic.Step.prod_right q10 d q12 q13 rfl q243) :); have q246 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q19 4 d 37 rfl rfl) _ _ (Tropic.spot_intro q10 q19 3 m 37 rfl rfl) _ _
                                                 (Tropic.spot_intro q10 q19 5 q12 37 rfl rfl) rfl q245 :); have q247 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ (v G) _ q246) _ (@Tropic.Mag.ofUnit q10 q19 _ _
                                                 (@Tropic.Mag.ofMul q10 q19 d _ (Tropic.spot_intro q10 q19 4 d 37 rfl rfl) q12 _ (Tropic.spot_intro q10 q19 5 q12 37 rfl rfl) q13 _ (Tropic.spot_intro q10 q19 6 q13 37 rfl rfl) rfl
                                                 (@Tropic.Step.cmp_link q10 q38 q16 q13 q237 q238))) :); have q250 := (fun (q248 : Tropic.Good q10 false false d) => Tropic.Step.cmp_link _ q38 _ _ q237 q238
                                                 (Tropic.Step.prod_left q10 d q12 q13 rfl q248) :); have q251 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q19 4 d 37 rfl rfl) _ _ (Tropic.spot_intro q10 q19 2 q11 37 rfl rfl) _ _
                                                 (Tropic.spot_intro q10 q19 7 q14 37 rfl rfl) rfl (Tropic.Step.prod_nz q10 d q11 q14 rfl q250 q95) :); have q252 := (Tropic.Mag.ofUnit _ _ (v G) _ (Tropic.Mag.negUnit _ _ _ q251) :);
                                                 have q258 := (fun (q253 : ¬Tropic.Cmp q10 q38 q14 q4) => have q254 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) q253 :);
                                                 have q255 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))) q254 2 :); have q256 := (Tropic.Lin.plus _ _ _ _ _ q255 (Tropic.Pack.spot (Nat.pow 37 21))
                                                 (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q106 q107) :); (Tropic.Lin.finish q10 q19 false q14 false (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.spot_intro q10 q19 7 q14 37 rfl rfl) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                 (Nat.pow 37 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 37 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 21)) (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 37 7))))))) (Tropic.Pack.spot (Nat.pow 37 17))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))) 2) (Tropic.Pack.spot (Nat.pow 37 21))))
                                                 (Tropic.Lin.plus _ _ _ _ _ q103 _ q256) 0 (@Tropic.checked q10 q19 _ 37 rfl rfl) (Tropic.Step.prod_nz q10 d q11 q14 rfl q250 q95) :) :); have q259 := (Tropic.Mag.weak _ _ _ _ _ _
                                                 (Tropic.spot_intro q10 q19 7 q14 37 rfl rfl) _ _ (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) (Classical.byContradiction q258) (Tropic.Step.prod_nz q10 d q11 q14 rfl q250 q95)
                                                 (Tropic.Mag.twoMark q10 (v G)) :); have q260 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q252 2) _ (Tropic.Mag.times _ _ _ _ q259 2) :); have q261 := (Tropic.Mag.plus _ _ _ _ q260 _
                                                 (@Tropic.Mag.plus q10 q19 _ _ (@Tropic.Mag.weak q10 q19 _ q38 q4 _ (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) q15 _ (Tropic.spot_intro q10 q19 8 q15 37 rfl rfl) q192
                                                 (Tropic.Step.cmp_link _ q38 _ _ q182 q185) (Tropic.Mag.twoMark q10 (v G))) _ (@Tropic.Mag.plus q10 q19 _ _ (@Tropic.Mag.weak q10 q19 _ q38 q15 _
                                                 (Tropic.spot_intro q10 q19 8 q15 37 rfl rfl) q16 _ (Tropic.spot_intro q10 q19 12 q16 37 rfl rfl) (Classical.byContradiction q216) q207 (Tropic.Mag.twoMark q10 (v G))) _
                                                 (@Tropic.Mag.weak q10 q19 _ q38 q16 _ (Tropic.spot_intro q10 q19 12 q16 37 rfl rfl) q13 _ (Tropic.spot_intro q10 q19 6 q13 37 rfl rfl) q237 q238 (Tropic.Mag.twoMark q10 (v G))))) :);
                                                 have q262 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q242 _ q247) _ q261 :); have q263 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) _ _ q27
                                                 (@Iff.mp _ _ (@Iff.refl _) hp) (Tropic.Step.cmp_link _ q38 _ _ q182 q185) _ q262 (@Tropic.checked q10 q19 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q263 :) :);
                                                 have q265 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q19 8 q15 37 rfl rfl) q264 :); have q266 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 17)) q191
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8))) q265 :); have q267 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q190) _ q266 :);
                                                 have q272 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q181) :); have q274 := (fun (q187 : ¬Tropic.Promo q10 false q4 q13) => have q269 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                 (Tropic.spot_intro q10 q19 6 q13 37 rfl rfl) q187 :); have q270 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 6)) q269 (Tropic.Pack.spot (Nat.pow 37 20))
                                                 (@Tropic.Lin.ofGood q10 q19 _ q4 _ _ _ q76 q228) :); have q271 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 14)) q268 _ q270 :); (Tropic.Lin.finish q10 q19 true q4 false
                                                 (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.Pack.spot (Nat.pow 37 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 0)) 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19))))) (Tropic.Pack.swap
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 20)) (Tropic.Pack.spot (Nat.pow 37 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13)))))))) (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 37 6)) (Tropic.Pack.spot (Nat.pow 37 20))))) (Tropic.Lin.plus _ _ _ _ _ q267 _ q271) 1 (@Tropic.checked q10 q19 _ 37 rfl rfl) q272 :) :); have q275 := (Tropic.Step.promo_cmp _ _ _ _
                                                 (Classical.byContradiction q274) :); have q278 := (fun (q186 : Tropic.Good q10 false false m) => have q276 := (Tropic.Step.prod_right q10 d q12 q13 rfl
                                                 (Tropic.Step.prod_right q10 d m q12 rfl q186) :); (Tropic.Step.cmp_link _ q38 _ _ q275 (Tropic.Step.cmp_link _ q38 _ _ q182 q185) q276 :) :); have q279 := (Tropic.Mag.weak _ _ _ _ _ _
                                                 (Tropic.spot_intro q10 q19 3 m 37 rfl rfl) _ _ q27 hm q278 (Tropic.Mag.rootMark q10 (v G)) :); have q282 := (fun (q280 : Tropic.Good q10 false false q12) =>
                                                 Tropic.Step.cmp_link _ q38 _ _ q275 (Tropic.Step.cmp_link _ q38 _ _ q182 q185) (Tropic.Step.prod_right q10 d q12 q13 rfl q280) :); have q283 := (Tropic.Mag.ofMul _ _ _ _
                                                 (Tropic.spot_intro q10 q19 4 d 37 rfl rfl) _ _ (Tropic.spot_intro q10 q19 3 m 37 rfl rfl) _ _ (Tropic.spot_intro q10 q19 5 q12 37 rfl rfl) rfl q282 :); have q284 := (Tropic.Mag.ofUnit _ _
                                                 (v G) _ q283 :); have q285 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q43 2) _ (Tropic.Mag.plus _ _ _ _ q279 _ q284) :); have q288 := (fun (q286 : Tropic.Good q10 false false d) =>
                                                 Tropic.Step.cmp_link _ q38 _ _ q275 (Tropic.Step.cmp_link _ q38 _ _ q182 q185) (Tropic.Step.prod_left q10 d q12 q13 rfl q286) :); have q289 := (Tropic.Mag.ofMul _ _ _ _
                                                 (Tropic.spot_intro q10 q19 4 d 37 rfl rfl) _ _ (Tropic.spot_intro q10 q19 2 q11 37 rfl rfl) _ _ (Tropic.spot_intro q10 q19 7 q14 37 rfl rfl) rfl
                                                 (Tropic.Step.prod_nz q10 d q11 q14 rfl q288 q95) :); have q290 := (Tropic.Mag.ofUnit _ _ (v G) _ (Tropic.Mag.negUnit _ _ _ q289) :); have q291 := (Tropic.Mag.plus _ _ _ _
                                                 (@Tropic.Mag.ofUnit q10 q19 _ _ (@Tropic.Mag.ofMul q10 q19 d _ (Tropic.spot_intro q10 q19 4 d 37 rfl rfl) q12 _ (Tropic.spot_intro q10 q19 5 q12 37 rfl rfl) q13 _
                                                 (Tropic.spot_intro q10 q19 6 q13 37 rfl rfl) rfl (@Tropic.Step.cmp_link q10 q38 q4 q13 q275 (Tropic.Step.cmp_link _ q38 _ _ q182 q185)))) _ (Tropic.Mag.times _ _ _ _ q290 2) :);
                                                 have q297 := (fun (q292 : ¬Tropic.Cmp q10 q38 q14 q4) => have q293 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) q292 :);
                                                 have q294 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))) q293 2 :); have q295 := (Tropic.Lin.plus _ _ _ _ _ q294 (Tropic.Pack.spot (Nat.pow 37 21))
                                                 (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q106 q107) :); (Tropic.Lin.finish q10 q19 false q14 false (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.spot_intro q10 q19 7 q14 37 rfl rfl) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                 (Nat.pow 37 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 37 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 21)) (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 37 7))))))) (Tropic.Pack.spot (Nat.pow 37 17))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))) 2) (Tropic.Pack.spot (Nat.pow 37 21))))
                                                 (Tropic.Lin.plus _ _ _ _ _ q103 _ q295) 0 (@Tropic.checked q10 q19 _ 37 rfl rfl) (Tropic.Step.prod_nz q10 d q11 q14 rfl q288 q95) :) :); have q298 := (Tropic.Mag.weak _ _ _ _ _ _
                                                 (Tropic.spot_intro q10 q19 7 q14 37 rfl rfl) _ _ (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) (Classical.byContradiction q297) (Tropic.Step.prod_nz q10 d q11 q14 rfl q288 q95)
                                                 (Tropic.Mag.twoMark q10 (v G)) :); have q299 := (Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) _ _ (Tropic.spot_intro q10 q19 6 q13 37 rfl rfl) q275
                                                 (Tropic.Step.cmp_link _ q38 _ _ q182 q185) (Tropic.Mag.twoMark q10 (v G)) :); have q300 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q298 2) _ q299 :);
                                                 have q301 := (Tropic.Mag.plus _ _ _ _ q285 _ (Tropic.Mag.plus _ _ _ _ q291 _ q300) :); have q304 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q19 0 q4 37 rfl rfl) _ _ q27 q302
                                                 (Tropic.Step.cmp_link _ q38 _ _ q182 q185) _ q301 q303 :); (Tropic.Mag.finish _ _ q304 :)
                                               exact Classical.byContradiction q305))
  exact ⟨z, by (set_option backward.isDefEq.respectTransparency false in
                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q4 : Tropic.Kit := { «K» := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                let q5 := Tropic.Step.two q4
                let q6 := x + d
                let q7 := max x q6
                let q8 := Tropic.Op.sub q4 z q7
                let q10 := x - z
                let q12 := Tropic.Step.one q4
                have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (v G) q12 d) (Iff.refl (¬Grow (v G) 1 d)) hd
                let q16 := Tropic.Op.sub q4 q7 q6
                let q17 := Tropic.Op.sub q4 q7 x
                let q18 := min x q6
                let q19 := Tropic.Op.sub q4 x q18
                let q20 := Tropic.Op.sub q4 q18 z
                let q21 : (Tropic.Basis q4) := { base := 21, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => d) (Tropic.fork q4 1 (fun h => q8) fun h => q16)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q10) fun h =>
                                                   z) (Tropic.fork q4 5 (fun h => x) fun h => q6))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => q7) (Tropic.fork q4 8 (fun h => q12) fun h => q17)) (Tropic.fork q4 11 (Tropic.fork q4 10
                  (fun h => q19) fun h => q18) (Tropic.fork q4 12 (fun h => q20) fun h => Tropic.Op.sub q4 q6 q18))) }
                have q24 := Tropic.checked q4 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))))) 21 rfl rfl
                have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q21 _ (@Tropic.Lin.radd q4 q21 q10 _ (Tropic.spot_intro q4 q21 3 q10 21 rfl rfl) z _ (@Tropic.spot_intro q4 q21 4 z 21 rfl rfl) x _
                  (@Tropic.spot_intro q4 q21 5 x 21 rfl rfl) (@Tropic.Op.subRow q4 x z)) _ (@Tropic.Lin.radd q4 q21 x _ (@Tropic.spot_intro q4 q21 5 x 21 rfl rfl) d _ (Tropic.spot_intro q4 q21 0 d 21 rfl rfl) q6 _
                  (@Tropic.spot_intro q4 q21 6 q6 21 rfl rfl) rfl)) _ (@Tropic.Lin.rzPlus q4 q21 _ (@Tropic.Lin.radd q4 q21 q16 _ (@Tropic.spot_intro q4 q21 2 q16 21 rfl rfl) q6 _ (@Tropic.spot_intro q4 q21 6 q6 21 rfl rfl) q7 _
                  (@Tropic.spot_intro q4 q21 7 q7 21 rfl rfl) (@Tropic.Op.subRow q4 q7 q6)) _ (@Tropic.Lin.radd q4 q21 q8 _ (@Tropic.spot_intro q4 q21 1 q8 21 rfl rfl) q7 _ (@Tropic.spot_intro q4 q21 7 q7 21 rfl rfl) z _
                  (@Tropic.spot_intro q4 q21 4 z 21 rfl rfl) (@Tropic.Op.subRow q4 z q7)))
                have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q21 9 q17 21 rfl rfl) _ _ (Tropic.spot_intro q4 q21 5 x 21 rfl rfl) _ _ (Tropic.spot_intro q4 q21 7 q7 21 rfl rfl) (Tropic.Op.subRow q4 q7 x)
                have q34 := Tropic.Lin.rzPlus _ _ _ q33 _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 q16 _ (Tropic.spot_intro q4 q21 2 q16 21 rfl rfl) q6 _ (@Tropic.spot_intro q4 q21 6 q6 21 rfl rfl) q7 _
                  (Tropic.spot_intro q4 q21 7 q7 21 rfl rfl) (@Tropic.Op.subRow q4 q7 q6)))
                have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 x _ (@Tropic.spot_intro q4 q21 5 x 21 rfl rfl) d _ (Tropic.spot_intro q4 q21 0 d 21 rfl rfl) q6 _
                  (@Tropic.spot_intro q4 q21 6 q6 21 rfl rfl) rfl)) _ q34
                have q65 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q21 12 q20 21 rfl rfl) _ _ (Tropic.spot_intro q4 q21 4 z 21 rfl rfl) _ _ (Tropic.spot_intro q4 q21 11 q18 21 rfl rfl) (Tropic.Op.subRow q4 q18 z)
                have q66 := Tropic.Lin.rzPlus _ _ _ q65 _ (@Tropic.Lin.rzPlus q4 q21 _ (@Tropic.Lin.radd q4 q21 q16 _ (Tropic.spot_intro q4 q21 2 q16 21 rfl rfl) q6 _ (@Tropic.spot_intro q4 q21 6 q6 21 rfl rfl) q7 _
                  (Tropic.spot_intro q4 q21 7 q7 21 rfl rfl) (@Tropic.Op.subRow q4 q7 q6)) _ (@Tropic.Lin.radd q4 q21 q8 _ (Tropic.spot_intro q4 q21 1 q8 21 rfl rfl) q7 _ (Tropic.spot_intro q4 q21 7 q7 21 rfl rfl) z _
                  (Tropic.spot_intro q4 q21 4 z 21 rfl rfl) (@Tropic.Op.subRow q4 z q7)))
                have q67 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q21 _ (@Tropic.Lin.radd q4 q21 x _ (Tropic.spot_intro q4 q21 5 x 21 rfl rfl) d _ (Tropic.spot_intro q4 q21 0 d 21 rfl rfl) q6 _
                  (@Tropic.spot_intro q4 q21 6 q6 21 rfl rfl) rfl) _ (@Tropic.Lin.radd q4 q21 q19 _ (@Tropic.spot_intro q4 q21 10 q19 21 rfl rfl) q18 _ (@Tropic.spot_intro q4 q21 11 q18 21 rfl rfl) x _
                  (Tropic.spot_intro q4 q21 5 x 21 rfl rfl) (@Tropic.Op.subRow q4 x q18))) _ q66
                have q76 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 q19 _ (Tropic.spot_intro q4 q21 10 q19 21 rfl rfl) q18 _ (Tropic.spot_intro q4 q21 11 q18 21 rfl rfl) x _
                  (Tropic.spot_intro q4 q21 5 x 21 rfl rfl) (@Tropic.Op.subRow q4 x q18))) _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 13 _ 21 rfl rfl) q18 _ (Tropic.spot_intro q4 q21 11 q18 21 rfl rfl) q6 _
                  (@Tropic.spot_intro q4 q21 6 q6 21 rfl rfl) (@Tropic.Op.subRow q4 q6 q18))
                have q77 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 x _ (Tropic.spot_intro q4 q21 5 x 21 rfl rfl) d _ (Tropic.spot_intro q4 q21 0 d 21 rfl rfl) q6 _
                  (@Tropic.spot_intro q4 q21 6 q6 21 rfl rfl) rfl)) _ q76
                have q79 := Tropic.spot_intro q4 q21 13 (Tropic.Op.sub q4 q6 q18) 21 rfl rfl
                have q94 := @Iff.mp _ (Tropic.Good q4 true true q20) (Tropic.Op.leSub q4 q18 z) (And.left hz)
                have q95 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q21 12 q20 21 rfl rfl) q94
                have q121 := Tropic.checked q4 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))))) 21 rfl rfl
                have q123 := fun (q1 : ¬AlmostEq (v G) x z) => have q13 := (fun (q11 : ¬Tropic.Cmp q4 (v G) q12 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q11) :); have q15 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q13)
                  (Tropic.Step.cmp_z _ _ _ _ q14) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 8 q12 21 rfl rfl) _ _ (Tropic.spot_intro q4 q21 3 q10 21 rfl rfl) (Classical.byContradiction q13)
                  (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.rootMark q4 (v G)) :); have q26 := (fun (q9 : Tropic.Cmp q4 q5 q10 d) => have q23 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 3 q10 21 rfl rfl) _ _
                  (Tropic.spot_intro q4 q21 0 d 21 rfl rfl) q9 q15 (Tropic.Mag.twoMark q4 (v G)) :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 d 21 rfl rfl) _ _ (Tropic.spot_intro q4 q21 8 q12 21 rfl rfl) q14
                  (Tropic.Step.cmp_link _ _ _ _ q9 q15) _ (Tropic.Mag.plus _ _ _ _ q22 _ q23) q24 :); (Tropic.Mag.finish _ _ q25 :) :); have q29 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q21 0 d 21 rfl rfl) q26 :);
                  have q30 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q10 _ q28) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q29 :); have q52 := (fun (q31 : Tropic.Cmp q4 q5 q10 q16) => have q39 := (fun
                  (q37 : ¬Tropic.Good q4 false false q17) => Tropic.Step.cmp_link _ _ _ _ q31 q15 (Tropic.Op.maxComp q4 x q6 q37) :); have q40 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q39) :);
                  have q41 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q4 q21 9 q17 21 rfl rfl) q40 :); have q46 := (fun (q44 : Tropic.Good q4 true true q16) => have q45 := (Tropic.Step.sign_zero _ _
                  (Tropic.Op.maxY q4 x q6) q44 :); (Tropic.Step.cmp_link _ _ _ _ q31 q15 q45 :) :); have q48 := (fun (q32 : ¬Tropic.Promo q4 false q16 d) => have q36 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                  (Tropic.spot_intro q4 q21 0 d 21 rfl rfl) q32 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 0)) q36 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q41 :);
                  have q43 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q35) _ q42 :); (Tropic.Lin.finish q4 q21 true q16 true (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q4 q21 2 q16 21 rfl rfl)
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))))
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))) (Tropic.Pack.swap (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 21 9))))) q43 0 (@Tropic.checked q4 q21 _ 21 rfl rfl) q46 :) :); have q49 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48) :); have q50 := (Tropic.Step.cmp_link _ q5 _ _ q49
                  (Tropic.Step.cmp_link _ _ _ _ q31 q15) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 d 21 rfl rfl) _ _ (Tropic.spot_intro q4 q21 3 q10 21 rfl rfl) q26 q50 _ (@Tropic.Mag.plus q4 q21 q5 _
                  (@Tropic.Mag.weak q4 q21 q5 q5 q10 _ (Tropic.spot_intro q4 q21 3 q10 21 rfl rfl) q16 _ (Tropic.spot_intro q4 q21 2 q16 21 rfl rfl) q31 q15 (@Tropic.Mag.rootMark q4 q5)) _ (@Tropic.Mag.weak q4 q21 q5 q5 q16 _
                  (Tropic.spot_intro q4 q21 2 q16 21 rfl rfl) d _ (Tropic.spot_intro q4 q21 0 d 21 rfl rfl) q49 (Tropic.Step.cmp_link _ _ _ _ q31 q15) (@Tropic.Mag.rootMark q4 q5))) (@Tropic.checked q4 q21 _ 21 rfl rfl) :);
                  (Tropic.Mag.finish _ _ q51 :) :); have q53 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q21 2 q16 21 rfl rfl) q52 :); have q57 := (fun (q27 : ¬Tropic.Cmp q4 q5 q10 q8) =>
                  have q54 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q21 1 q8 21 rfl rfl) q27 :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) q53 (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 21 1))) q54 :); (Tropic.Lin.finish q4 q21 false q10 false (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.spot_intro q4 q21 3 q10 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
                  (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))))
                  (Tropic.Lin.plus _ _ _ _ _ q30 _ q55) 0 (@Tropic.checked q4 q21 _ 21 rfl rfl) q15 :) :); have q58 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) q15 :); have q60 := (fun (q2 : Tropic.Cmp q4 q5 q8 d) =>
                  have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 d 21 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 21 rfl rfl) q26 (Tropic.Step.cmp_link _ _ _ _ q2 q58) _ (@Tropic.Mag.plus q4 q21 q5 _
                  (@Tropic.Mag.weak q4 q21 q5 q5 q10 _ (Tropic.spot_intro q4 q21 3 q10 21 rfl rfl) q8 _ (Tropic.spot_intro q4 q21 1 q8 21 rfl rfl) (Classical.byContradiction q57) q15 (@Tropic.Mag.rootMark q4 q5)) _
                  (@Tropic.Mag.weak q4 q21 q5 q5 q8 _ (Tropic.spot_intro q4 q21 1 q8 21 rfl rfl) d _ (Tropic.spot_intro q4 q21 0 d 21 rfl rfl) q2 q58 (@Tropic.Mag.rootMark q4 q5))) (@Tropic.checked q4 q21 _ 21 rfl rfl) :);
                  (Tropic.Mag.finish _ _ q59 :) :); have q71 := (fun (q68 : Tropic.Promo q4 true q8 d) => have q69 := (Tropic.Step.cmp_link _ q5 _ _ (Tropic.Step.promo_cmp _ _ _ _ q68) q58 :); have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _
                  (Tropic.spot_intro q4 q21 0 d 21 rfl rfl) _ _ (Tropic.spot_intro q4 q21 3 q10 21 rfl rfl) q26 q69 _ (@Tropic.Mag.plus q4 q21 q5 _ (@Tropic.Mag.weak q4 q21 q5 q5 q10 _ (Tropic.spot_intro q4 q21 3 q10 21 rfl rfl) q8 _
                  (Tropic.spot_intro q4 q21 1 q8 21 rfl rfl) (Classical.byContradiction q57) q15 (@Tropic.Mag.rootMark q4 q5)) _ (@Tropic.Mag.weak q4 q21 q5 q5 q8 _ (Tropic.spot_intro q4 q21 1 q8 21 rfl rfl) d _
                  (Tropic.spot_intro q4 q21 0 d 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q68) q58 (@Tropic.Mag.rootMark q4 q5))) (@Tropic.checked q4 q21 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q70 :) :);
                  have q72 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 d 21 rfl rfl) q71 :); have q73 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q67) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 21 0))) q72 :); have q92 := (fun (q74 : Tropic.Cmp q4 q5 q8 q19) => have q80 := (Tropic.Op.minComp q4 x q6 (Tropic.Step.cmp_link _ _ _ _ q74 q58) :); have q81 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q79
                  (Tropic.Step.of_zero _ _ true q80) :); have q86 := (fun (q84 : Tropic.Good q4 true true q19) => have q85 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minX q4 x q6) q84 :); (Tropic.Step.cmp_link _ _ _ _ q74 q58 q85 :) :);
                  have q88 := (fun (q75 : ¬Tropic.Promo q4 false q19 d) => have q78 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 d 21 rfl rfl) q75 :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                  (Nat.pow 21 0)) q78 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))) q81 :); have q83 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q77) _ q82 :); (Tropic.Lin.finish q4 q21 true q19 true
                  (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.spot_intro q4 q21 10 q19 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot
                  (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 11)))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))))
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))) q83 0 (@Tropic.checked q4 q21 _ 21 rfl rfl) q86 :) :); have q89 := (Tropic.Step.promo_cmp _ _ _ _
                  (Classical.byContradiction q88) :); have q90 := (Tropic.Step.cmp_link _ q5 _ _ q89 (Tropic.Step.cmp_link _ _ _ _ q74 q58) :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 d 21 rfl rfl) _ _
                  (Tropic.spot_intro q4 q21 1 q8 21 rfl rfl) q60 q90 _ (@Tropic.Mag.plus q4 q21 q5 _ (@Tropic.Mag.weak q4 q21 q5 q5 q8 _ (Tropic.spot_intro q4 q21 1 q8 21 rfl rfl) q19 _ (Tropic.spot_intro q4 q21 10 q19 21 rfl rfl) q74 q58
                  (@Tropic.Mag.rootMark q4 q5)) _ (@Tropic.Mag.weak q4 q21 q5 q5 q19 _ (Tropic.spot_intro q4 q21 10 q19 21 rfl rfl) d _ (Tropic.spot_intro q4 q21 0 d 21 rfl rfl) q89 (Tropic.Step.cmp_link _ _ _ _ q74 q58)
                  (@Tropic.Mag.rootMark q4 q5))) (@Tropic.checked q4 q21 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q91 :) :); have q93 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q21 10 q19 21 rfl rfl) q92 :);
                  have q102 := (fun (q99 : Tropic.Good q4 true false q8) => have q100 := (Tropic.Step.sign_zero _ _ q99 (@Iff.mp _ _ (@Tropic.Op.leSub q4 z q7) (@And.right _ _ hz)) :); (Tropic.Step.cmp_link _ _ _ _
                  (Classical.byContradiction q57) q15 q100 :) :); have q104 := (fun (q64 : ¬Tropic.Cmp q4 q5 q8 q16) => have q96 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q21 2 q16 21 rfl rfl) q64 :);
                  have q97 := (Tropic.Lin.plus q4 q21 true q8 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))) q95 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) q96 :); have q98 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 21 10))) q93 _ q97 :); (Tropic.Lin.finish q4 q21 true q8 false (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.spot_intro q4 q21 1 q8 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12))
                  (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 6)))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 21 2)))))) (Tropic.Lin.plus _ _ _ _ _ q73 _ q98) 0 (@Tropic.checked q4 q21 _ 21 rfl rfl) q102 :) :); have q106 := (fun (q63 : ¬Tropic.Good q4 false false q17) => Tropic.Step.cmp_link _ _ _ _
                  (Classical.byContradiction q104) q58 (Tropic.Op.maxComp q4 x q6 q63) :); have q107 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q106) :); have q108 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _
                  (Tropic.spot_intro q4 q21 9 q17 21 rfl rfl) q107 :); have q114 := (fun (q111 : Tropic.Good q4 true true q16) => have q112 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q4 x q6) q111 :); (Tropic.Step.cmp_link _ _ _ _
                  (Classical.byContradiction q104) q58 q112 :) :); have q116 := (fun (q61 : ¬Tropic.Promo q4 false q16 d) => have q62 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 d 21 rfl rfl) q61 :);
                  have q109 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 0)) q62 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q108 :); have q110 := (Tropic.Lin.plus _ _ _ _ _
                  (Tropic.Lin.ofZero _ _ true q16 _ q35) _ q109 :); (Tropic.Lin.finish q4 q21 true q16 true (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q4 q21 2 q16 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
                  (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))) q110 0
                  (@Tropic.checked q4 q21 _ 21 rfl rfl) q114 :) :); have q117 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q116) :); have q118 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q104) q58 :);
                  have q119 := (Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q21 2 q16 21 rfl rfl) _ _ (Tropic.spot_intro q4 q21 0 d 21 rfl rfl) q117 q118 (Tropic.Mag.rootMark q4 q5) :); have q120 := (Tropic.Mag.weak _ _ _ _ _ _
                  (Tropic.spot_intro q4 q21 1 q8 21 rfl rfl) _ _ (Tropic.spot_intro q4 q21 2 q16 21 rfl rfl) (Classical.byContradiction q104) q58 (Tropic.Mag.rootMark q4 q5) :); have q122 := (Tropic.Mag.forceOut _ _ _ _ _ _
                  (Tropic.spot_intro q4 q21 0 d 21 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q8 21 rfl rfl) q60 (Tropic.Step.cmp_link _ q5 _ _ q117 q118) _ (Tropic.Mag.plus _ _ _ _ q119 _ q120) q121 :); (Tropic.Mag.finish _ _ q122 :)
                exact Classical.byContradiction q123), h⟩

private theorem lift_induct (n : ℕ) :
    ∀ x, G.Mod x → ∀ p : Polynomial K, p.natDegree = n → p ≠ 0 → G.Tiny (aeval x p) →
      ∃ z ∈ K, x =ₐ[G.v] z := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx p pn pne pe
    have pd : p.natDegree ≠ 0 := by
      intro h0
      have eq := eq_C_of_natDegree_eq_zero h0
      rw [eq, aeval_C] at pe
      have hc : (p.coeff 0 : ℝˢ) ≠ 0 := by
        intro h
        have : p.coeff 0 = 0 := Subtype.ext h
        exact pne (eq.trans (by rw [this,map_zero]))
      exact nontiny_mem (p.coeff 0).property hc pe
    subst n
    by_cases hd : G.Tiny (aeval x (derivative p))
    · exact ih _ (natDegree_derivative_lt pd) _ hx _ rfl (derivative_ne_zero.mpr pd) hd
    obtain ⟨z,e,hz⟩ := newton hx p pe hd
    by_cases h : z ∈ K
    · exact ⟨z,h,e⟩
    have zm : G.Mod z := by (set_option backward.isDefEq.respectTransparency false in
                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q3 : Tropic.Kit := { «K» := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                             have q4 := @Iff.mp _ (¬Tropic.Cmp q3 (v G) (Tropic.Step.one q3) (x - z)) (Iff.refl (¬Grow (v G) 1 (x - z))) e
                             let q6 := Tropic.Step.two q3
                             have q7 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => z) (Tropic.fork q3 2 (fun h => x - z) fun h => x) }) 2 (x - z) 7 rfl rfl
                             have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => z) (Tropic.fork q3 2 (fun h => x - z) fun h => x) }) 1 z 7 rfl rfl
                             have q9 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => z) (Tropic.fork q3 2 (fun h => x - z) fun h => x) }) 3 x 7 rfl rfl
                             have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (Tropic.Op.subRow q3 x z)
                             have q11 := Tropic.Lin.ofZero _ _ false z _ (Tropic.Lin.rzNeg _ _ _ q10)
                             have q21 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => z) (Tropic.fork q3 2 (fun h => x - z) fun h => x) }) 0
                               (Tropic.Step.one q3) 7 rfl rfl
                             have q24 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => z) (Tropic.fork q3 2 (fun h => x - z) fun h => x) }) (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                             have q26 := fun (q1 : ¬Mod G z) => have q15 := (fun (q12 : Tropic.Cmp q3 q6 z x) => have q13 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q3 _ _ _ x _ q9 _ _ (@Tropic.spot_intro q3 _ 0 _ 7 rfl rfl) hx
                               (@Tropic.Step.cmp_link q3 q6 z x q12 (@Tropic.Step.cmp_z q3 _ z _ q1)) (@Tropic.Mag.rootMark q3 _)) _ (@Tropic.Mag.weak q3 _ _ q6 z _ q8 x _ q9 q12 (@Tropic.Step.cmp_z q3 _ z _ q1)
                               (@Tropic.Mag.twoMark q3 _)) :); have q14 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 _ 7 rfl rfl) _ _ q8 q1 (Tropic.Step.cmp_z _ _ _ _ q4) _ q13 (@Tropic.checked q3 _ _ 7 rfl rfl) :);
                               (Tropic.Mag.finish _ _ q14 :) :); have q17 := (Tropic.Step.cmp_z q3 (v G) z (Tropic.Step.one q3) q1 :); have q19 := (fun (q5 : ¬Tropic.Cmp q3 q6 z (x - z)) => have q16 := (Tropic.Lin.plus _ _ _ _
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q9 q15) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q7 q5) :);
                               (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q3 _ 1 z 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q11 _ q16) 0 (@Tropic.checked q3 _ _ 7 rfl rfl) q17 :) :); have q20 := (Tropic.Step.cmp_link _ _ _ _
                               (Classical.byContradiction q19) q17 :); have q22 := (Tropic.Mag.strong _ _ (v G) _ _ _ q7 _ _ q21 q4 q20 :); have q23 := (Tropic.Mag.plus _ _ _ _ q22 _ (@Tropic.Mag.weak q3 _ _ q6 z _ q8 _ _ q7
                               (Classical.byContradiction q19) q17 (@Tropic.Mag.twoMark q3 _)) :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q8 q1 (Tropic.Step.cmp_z _ _ _ _ q4) _ q23 q24 :); (Tropic.Mag.finish _ _ q25 :)
                             exact Classical.byContradiction q26)
    obtain ⟨q,qn,qt⟩ := denominator zm h
    have ev : aeval z q = aeval z (q%p) := by
      calc
        _ = aeval z (q%p + p * (q/p)) := by rw [EuclideanDomain.mod_add_div]
        _ = _ := by rw [map_add,map_mul,hz,zero_mul,add_zero]
    rw [ev] at qn qt
    have pn : q%p ≠ 0 := fun h => qn (by rw [h,map_zero])
    obtain ⟨w,hw,ew⟩ := ih _ (natDegree_mod_lt q pd) _ zm _ rfl pn qt
    exact ⟨w,hw,e.trans ew⟩

theorem coefficient_surj (hx : G.Mod x) : ∃ z ∈ K, x =ₐ[G.v] z := by
  by_cases h : x ∈ K
  · exact ⟨x,h,.refl _⟩
  obtain ⟨p,n,t⟩ := denominator hx h
  exact lift_induct _ x hx p rfl (fun h => n (by rw [h,map_zero])) t

end Scale
end OAI.NumberTheory.RankCircuits.NSA
