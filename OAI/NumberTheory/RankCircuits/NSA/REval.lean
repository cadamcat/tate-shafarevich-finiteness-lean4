-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.HMeasure
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

open Growth HMeasure

/-!
# Residue integral

Discrete integral of a legal residue-valued family against an
internal finite-support measure of moderate total mass.
-/

variable {I : Obj.{u}} {J : Obj.{v}} {G : Scale}

class Scale.ModMass (G : Scale) (μ : HMeasure I) : Prop where
  bound : G.Mod (mass μ)

theorem Scale.mod_mass (G : Scale) (μ : HMeasure I) [G.ModMass μ] : G.Mod (mass μ) :=
  ModMass.bound

instance (G : Scale) (P : HDist I) : G.ModMass (HDist.measure P) :=
  ⟨by rw [HDist.mass_eq]; (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                           let q4 := Tropic.Step.one q3
                           let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                           have q7 := fun (q1 : ¬Scale.Mod G 1) => have q6 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 (Tropic.Step.cmp_z q3
                             (Scale.v G) q4 q4 q1) _ (Tropic.Mag.zero q3 q5 (Scale.v G)) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q6 :)
                           exact Classical.byContradiction q7)⟩

instance (G : Scale) (i : I) : G.ModMass (dirac i) :=
  ⟨by rw [mass_dirac]; (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                        let q4 := Tropic.Step.one q3
                        let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                        have q7 := fun (q1 : ¬Scale.Mod G 1) => have q6 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 (Tropic.Step.cmp_z q3
                          (Scale.v G) q4 q4 q1) _ (Tropic.Mag.zero q3 q5 (Scale.v G)) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q6 :)
                        exact Classical.byContradiction q7)⟩

instance (μ : HMeasure I) (ν : HMeasure J) [G.ModMass μ] [G.ModMass ν] :
    G.ModMass (prod μ ν) :=
  ⟨by rw [mass_prod]; exact (G.mod_mass μ).mul (G.mod_mass ν)⟩

instance (μ : HMeasure I) [G.ModMass μ] (k : I → J) : G.ModMass (HMeasure.map μ k) :=
  ⟨by rw [mass_map]; exact G.mod_mass μ⟩

section

variable (μ : HMeasure I) [SlimSupport μ] {f g : I → ℝˢ}


omit [SlimSupport μ] in
private theorem bounds_aux (f : I ⟶ᵢ ℝˢ) :
    (mass μ = 0 ∧ eval μ f = 0) ∨
    (0 < mass μ ∧ ∃ i ∈ supp μ, ∃ j ∈ supp μ,
      mass μ * f i ≤ eval μ f ∧ eval μ f ≤ mass μ * f j) := by
  (suffices q0 : ∀ {I : Type u} (μ : FMeasure I) (f : I → ℝ), FMeasure.mass μ = 0 ∧ μ.eval f = 0 ∨ 0 < FMeasure.mass μ ∧ ∃ i ∈ FMeasure.supp μ, ∃ j ∈ FMeasure.supp μ, FMeasure.mass μ * f i ≤ μ.eval f ∧ μ.eval f ≤ FMeasure.mass μ * f j from
     (by
      set_option backward.isDefEq.respectTransparency false in
      let q8 := fixed ℝ
      let q14 := Arr I q8
      let q16 := mass μ
      have q81 := fun (q1 : ShelfModel.Stage) => have q79 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q77 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run i))) (q6 : Rep q4.stage μ q5) =>
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ q8 _ (fun i => ℝ) q7 (@Transfer.tr_std q4.stage Type ℝ) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q76 := (fun (q11 : Reidx q4.stage)
        (q12 : (i : ShelfModel.Sample) → q2 (q4.run (q11.run i)) → ℝ) (q13 : Rep q11.stage f q12) => have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@mass._proof_1 I μ) _ (@Transfer.Prog.models_push _ _ _ _ _ μ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ (Rep.reidx q3 q4) q11)) (@Rep.reidx _ _ _ μ q5 q6 q11)) :); have q17 := (Transfer.tr_eq _ _ q16 _ _ _ q15
        (@Transfer.tr_std q11.stage ℝ 0) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx
        (Rep.reidx q3 q4) q11) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q5 (q11.run i)) q18 (Rep.reidx q6 q11) :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ℝ) q14 _ f _ q12 q19 q13 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 I μ f) _ q20 :); have q22 := (Transfer.tr_eq _ _ (eval μ f) _ _ _ q21 (@Transfer.tr_std q11.stage ℝ 0) :); have q66 := (fun
        (q23 : Obj.El I) (q24 : Reidx q11.stage) (q25 : (i : ShelfModel.Sample) → q2 (q4.run (q11.run (q24.run i)))) (q26 : Rep q24.stage q23 q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
        (Type u)) _ I _ (fun i => q2 (q4.run (q11.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q24) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 I μ) _
        (@Transfer.Prog.models_push _ _ _ _ _ μ _ _ q27 (@Rep.reidx _ _ _ μ _ (Rep.reidx q6 q11) q24)) :); have q29 := (@Transfer.Prog.models_push q24.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (supp μ) (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q24.run i)))⟩) (fun i => FMeasure.supp (q5 (q11.run (q24.run i)))) q27 q28 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q23 _ q25 q29 q26 :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q30 :); have q42 := (@instMulHy._proof_1 ℝ Real.instMul q16 (ieval f q23) :);
        have q64 := (fun (q32 : Obj.El I) (q33 : Reidx q24.stage) (q34 : (i : ShelfModel.Sample) → q2 (q4.run (q11.run (q24.run (q33.run i))))) (q35 : Rep q33.stage q32 q34) => have q36 := (Transfer.Prog.rep_read _ _ _ _ _
        (@supp._proof_1 I μ) _ (@Transfer.Prog.models_push _ _ _ _ _ μ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q24) q33))
        (@Rep.reidx _ _ _ μ _ (@Rep.reidx _ _ _ μ _ (Rep.reidx q6 q11) q24) q33)) :); have q37 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q24) q33 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type u)
        (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q11.run (q24.run (q33.run i))))) (@Transfer.Prog.models_empty q33.stage) q37 :); have q39 := (@Transfer.Prog.models_push q33.stage ((_ : PUnit.{1}) × Type u) (fun ρ =>
        Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (supp μ) (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q24.run (q33.run i))))⟩) (fun i => FMeasure.supp (q5
        (q11.run (q24.run (q33.run i))))) q38 q36 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q32 _ q34 q39 q35 :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q40 :);
        have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@mass._proof_1 I μ) _ (@Transfer.Prog.models_push _ _ _ _ _ μ _ _ q38 (@Rep.reidx _ _ _ μ _ (@Rep.reidx _ _ _ μ _ (Rep.reidx q6 q11) q24) q33)) :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ q16 _ (fun i => FMeasure.mass (q5 (q11.run (q24.run (q33.run i))))) (@Transfer.Prog.models_empty q33.stage) q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q8 _ (fun i => ℝ) q38 (@Transfer.tr_std q33.stage Type ℝ) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ f _ (fun i => q12 (q24.run (q33.run i))) q45 (Rep.reidx
        (Rep.reidx q13 q24) q33) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q23 _ (fun i => q25 (q33.run i)) q46 (Rep.reidx q26 q33) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I q8 f q23) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (ieval f q23) _ (fun i => q12 (q24.run (q33.run i)) (q25 (q33.run i))) q44 q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q8 _ (q16 * ieval f q23) _ (fun i => FMeasure.mass (q5 (q11.run (q24.run (q33.run i)))) * q12 (q24.run (q33.run i)) (q25 (q33.run i))) (@Transfer.Prog.models_empty q33.stage) (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q49) :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q5 (q11.run (q24.run (q33.run i)))) q38 (@Rep.reidx _ _ _ μ _ (@Rep.reidx _ _ _ μ _ (Rep.reidx q6 q11) q24) q33) :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q14 _ f _ (fun i => q12 (q24.run (q33.run i))) q51 (Rep.reidx (Rep.reidx q13 q24) q33) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 I μ f) _ q52 :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (eval μ f) _ (fun i => (q5 (q11.run (q24.run (q33.run i)))).eval (q12 (q24.run (q33.run i)))) q50 q53 :); have q55 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q54 :); have q56 := (@instMulHy._proof_1 ℝ Real.instMul q16 (ieval f q32) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q32 _ q34 q46 q35 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I q8 f q32) _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (ieval f q32) _ (fun i => q12 (q24.run (q33.run i)) (q34 i)) q44 q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _
        (eval μ f) _ (fun i => (q5 (q11.run (q24.run (q33.run i)))).eval (q12 (q24.run (q33.run i)))) (@Transfer.Prog.models_empty q33.stage) q53 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (q16 * ieval f q32) _ (fun i =>
        FMeasure.mass (q5 (q11.run (q24.run (q33.run i)))) * q12 (q24.run (q33.run i)) (q34 i)) q60 (Transfer.Prog.rep_read _ _ _ _ _ q56 _ q59) :); have q62 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q61 :);
        (Transfer.tr_and _ _ _ _ q41 (Transfer.tr_and _ _ _ _ q55 q62) :) :); have q65 := (@Transfer.tr_ex q24.stage I (fun i => q2 (q4.run (q11.run (q24.run i)))) (fun j =>
        j ∈ supp μ ∧ q16 * ieval f q23 ≤ eval μ f ∧ eval μ f ≤ q16 * ieval f j) (fun i j => j ∈ FMeasure.supp (q5 (q11.run (q24.run i))) ∧ FMeasure.mass (q5 (q11.run (q24.run i))) * q12 (q24.run i) (q25 i) ≤ (q5 (q11.run (q24.run i))).eval
        (q12 (q24.run i)) ∧ (q5 (q11.run (q24.run i))).eval (q12 (q24.run i)) ≤ FMeasure.mass (q5 (q11.run (q24.run i))) * q12 (q24.run i) j) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q24) q64 :); (Transfer.tr_and _ _ _ _ q31 q65 :) :);
        have q67 := (@Transfer.tr_ex q11.stage I (fun i => q2 (q4.run (q11.run i))) (fun i => i ∈ supp μ ∧ ∃ j ∈ supp μ, q16 * ieval f i ≤ eval μ f ∧ eval μ f ≤ q16 * ieval f j) (fun i i_1 => i_1 ∈ FMeasure.supp (q5
        (q11.run i)) ∧ ∃ j ∈ FMeasure.supp (q5 (q11.run i)), FMeasure.mass (q5 (q11.run i)) * q12 i i_1 ≤ (q5 (q11.run i)).eval (q12 i) ∧ (q5 (q11.run i)).eval (q12 i) ≤ FMeasure.mass (q5 (q11.run i)) * q12 i j) (Rep.reidx
        (Rep.reidx q3 q4) q11) q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std q11.stage ℝ 0) :); have q69 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q8 _ q16 _ (fun i => FMeasure.mass (q5 (q11.run i))) q68 q15 :); have q70 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q69 :); have q71 := (Transfer.tr_or _ _ _ _ (Transfer.tr_and _ _ _ _ q17 q22)
        (Transfer.tr_and _ _ _ _ q70 q67) :); have q74 := (fun (q72 : ShelfModel.Sample) => @q0 (q2 (q4.run (q11.run q72))) (q5 (q11.run q72)) (q12 q72) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q71 q74) :) :);
        (Transfer.discharge _ _ q14 _ _ q10 q76 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q77 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q79 :)
      exact Transfer.doneClose _ _ q81); clear I μ bounds_aux f; intro I μ f)
  rcases μ.mass_nonneg.eq_or_lt with e | e
  · left
    refine ⟨e.symm,?_⟩
    have h : μ.supp = ∅ := Finset.not_nonempty_iff_eq_empty.mp (by rw [μ.supp_nonempty_iff,← e]; simp)
    simp [μ.eval_eq,h]
  · right
    have h := μ.supp_nonempty_iff.mpr e
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image _ f h
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image _ f h
    refine ⟨e,i,hi,j,hj,?_,?_⟩
    · rw [← μ.eval_const]
      exact μ.mono_on hmin
    · rw [← μ.eval_const]
      exact μ.mono_on hmax

theorem heval_bounds (hf : Legal f) :
    (mass μ = 0 ∧ heval μ f = 0) ∨
    (0 < mass μ ∧ ∃ i ∈ supp μ, ∃ j ∈ supp μ,
      mass μ * f i ≤ heval μ f ∧ heval μ f ≤ mass μ * f j) := by
  obtain ⟨a,ha⟩ := hf.on_supp μ
  rw [heval_eq_eval _ _ ha]
  rcases bounds_aux μ a with h | ⟨p,i,hi,j,hj,k⟩
  · exact Or.inl h
  · right
    exact ⟨p,i,hi,j,hj,by rwa [← ha i hi, ← ha j hj]⟩

theorem heval_mod [G.ModMass μ] (hf : Legal f) (h : ∀ i ∈ supp μ, G.Mod (f i)) :
    G.Mod (heval μ f) := by
  rcases heval_bounds μ hf with h₀ | ⟨_,i,hi,j,hj,hb⟩
  · (set_option backward.isDefEq.respectTransparency false in
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     have q5 := fun (q2 : ¬Tropic.Cmp q4 (Scale.v G) (heval μ f) (Tropic.Step.one q4)) => Tropic.Step.cmp_z _ _ _ _ q2 (And.right h₀)
     have q6 := fun (q1 : ¬Scale.Mod G (heval μ f)) => q1 (Classical.byContradiction q5)
     exact Classical.byContradiction q6)
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 := heval μ f
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Step.two q5
     let q7 := mass μ
     let q8 := q7 * f j
     let q10 := Tropic.Step.one q5
     have q12 := fun (q9 : Tropic.Good q5 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q9)
     let q13 := Tropic.Op.sub q5 q2 q8
     let q14 := q7 * f i
     let q15 := Tropic.Op.sub q5 q14 q2
     let q16 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q2) (Tropic.fork q5 2 (fun h => q13) fun h => q10)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q7)
       fun h => f j) (Tropic.fork q5 6 (fun h => q15) (Tropic.fork q5 7 (fun h => q14) fun h => f i))) }
     have q17 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q16 3 q10 15 rfl rfl)
     have q18 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q17)
     have q33 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))))) 15 rfl rfl
     have q37 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzPlus q5 q16 _ (@Tropic.Lin.radd q5 q16 q15 _ (@Tropic.spot_intro q5 q16 6 q15 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q16 1 q2 15 rfl rfl) q14 _
       (@Tropic.spot_intro q5 q16 7 q14 15 rfl rfl) (@Tropic.Op.subRow q5 q14 q2)) _ (@Tropic.Lin.radd q5 q16 q13 _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) q8 _ (Tropic.spot_intro q5 q16 0 q8 15 rfl rfl) q2 _
       (Tropic.spot_intro q5 q16 1 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 q8)))
     have q44 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 15 rfl rfl) (Tropic.Op.subRow q5 q2 q8)
     have q62 := @Iff.mp _ (Tropic.Good q5 true true q15) (Tropic.Op.leSub q5 q14 q2) (And.left hb)
     have q63 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q5 q16 6 q15 15 rfl rfl) q62
     have q75 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
     have q77 := fun (q1 : ¬Scale.Mod G q2) => have q35 := (fun (q3 : Tropic.Cmp q5 q6 q2 q8) => have q21 := (fun (q19 : Tropic.Good q5 false false q7) => Tropic.Step.cmp_link _ _ _ _ q3 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q10 q1)
       (Tropic.Step.prod_left q5 q7 (f j) q8 rfl q19) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 4 q7 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q10 15 rfl rfl) (@Scale.mod_mass _ _ _ qi1) q21
       (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q25 := (fun (q23 : Tropic.Good q5 false false (f j)) => Tropic.Step.cmp_link _ _ _ _ q3 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q10 q1) (Tropic.Step.prod_right q5 q7 (f j) q8 rfl q23) :);
       have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 5 (f j) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q10 15 rfl rfl) (h _ hj) q25 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q16 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 q8 15 rfl rfl) q3 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q10 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q28 := (Tropic.Step.cmp_link _ _ _ _ q3
       (Tropic.Step.cmp_z q5 (Scale.v G) q2 q10 q1) :); have q29 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q16 4 q7 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 5 (f j) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 q8 15 rfl rfl)
       (@Eq.refl (Obj.El (fixed ℝ)) q8) q28 :); have q30 := (Tropic.Mag.ofUnit q5 q16 (Scale.v G) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 0)))) q29 :); have q31 := (Tropic.Mag.plus _ _ _ _ q26 _ (Tropic.Mag.plus _ _ _ _ q30 _ q27) :); have q32 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q18 _ q22) _ q31 :);
       have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q10 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 15 rfl rfl) q1 q12 _ q32 q33 :); (Tropic.Mag.finish _ _ q34 :) :);
       have q41 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q16 0 q8 15 rfl rfl) q35 :); have q47 := (fun (q40 : ¬Tropic.Cmp q5 q6 q2 q13) => have q42 := (Tropic.Lin.ofSmall q5 q16 false q2 true q13 (Tropic.Pack.spot
       (Nat.pow 15 2)) (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) q40 :); have q43 := (Tropic.Lin.plus q5 q16 false q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q41 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q42 :);
       have q45 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q44) _ q43 :); (Tropic.Lin.finish _ _ _ _ true _ (Tropic.spot_intro q5 q16 1 q2 15 rfl rfl) _ q45 0 (@Tropic.checked q5 q16 _ 15 rfl rfl) (Tropic.Step.cmp_z q5
       (Scale.v G) q2 q10 q1) :) :); have q48 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q10 q1) :); have q59 := (fun (q38 : Tropic.Promo q5 false q13 q14) => have q50 := (fun
       (q39 : Tropic.Good q5 false false q7) => Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q38) q48 (Tropic.Step.prod_left q5 q7 (f i) q14 rfl q39) :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q16 4 q7 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q10 15 rfl rfl) (@Scale.mod_mass _ _ _ qi1) q50 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q54 := (fun (q52 : Tropic.Good q5 false false (f i)) =>
       Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q38) q48 (Tropic.Step.prod_right q5 q7 (f i) q14 rfl q52) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 8 (f i) 15 rfl rfl) _ _
       (Tropic.spot_intro q5 q16 3 q10 15 rfl rfl) (h _ hi) q54 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q56 := (Tropic.Mag.plus _ _ _ _ q18 _ (Tropic.Mag.plus _ _ _ _ q51 _ q55) :); have q57 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q5 q16 _ _ (@Tropic.Mag.ofMul q5 q16 q7 _ (Tropic.spot_intro q5 q16 4 q7 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 8 (f i) 15 rfl rfl) q14 _ (Tropic.spot_intro q5 q16 7 q14 15 rfl rfl) rfl
       (@Tropic.Step.cmp_link q5 q6 q13 q14 (Tropic.Step.promo_cmp _ _ _ _ q38) q48))) _ (@Tropic.Mag.plus q5 q16 _ _ (@Tropic.Mag.weak q5 q16 _ q6 q2 _ (Tropic.spot_intro q5 q16 1 q2 15 rfl rfl) q13 _
       (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) (Classical.byContradiction q47) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q10 q1) (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q16 _ q6 q13 _
       (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) q14 _ (Tropic.spot_intro q5 q16 7 q14 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q38) q48 (Tropic.Mag.twoMark q5 (Scale.v G)))) :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q5 q16 3 q10 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 15 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q56 _ q57) (@Tropic.checked q5 q16 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :) :);
       have q60 := (Tropic.Lin.ofNotPromo q5 q16 q13 false q14 (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro q5 q16 7 q14 15 rfl rfl) q59 :); have q61 := (Tropic.Lin.plus _ _ _ _ _ q37 (Tropic.Pack.spot (Nat.pow 15 7)) q60 :);
       have q69 := (fun (q66 : Tropic.Good q5 true false q13) => have q67 := (Tropic.Step.sign_zero _ _ q66 (@Iff.mp _ _ (@Tropic.Op.leSub q5 q2 q8) (@And.right _ _ hb)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47)
       (Tropic.Step.cmp_z q5 (Scale.v G) q2 q10 q1) q67 :) :); have q71 := (fun (q36 : ¬Tropic.Promo q5 true q13 q8) => have q64 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q8 15 rfl rfl) q36 :);
       have q65 := (Tropic.Lin.plus q5 q16 true q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q63 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q64 :); (Tropic.Lin.finish q5 q16 true q13 false (Tropic.Pack.spot
       (Nat.pow 15 2)) (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 1)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.spot
       (Nat.pow 15 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q65) 0 (@Tropic.checked q5 q16 _ 15 rfl rfl) q69 :) :);
       have q72 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q71) :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl)
       (Classical.byContradiction q47) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q10 q1) (Tropic.Mag.rootMark q5 q6) :); have q74 := (Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) _ _
       (Tropic.spot_intro q5 q16 0 q8 15 rfl rfl) q72 q48 (Tropic.Mag.rootMark q5 q6) :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 15 rfl rfl) q35
       (Tropic.Step.cmp_link _ q6 _ _ q72 q48) _ (Tropic.Mag.plus _ _ _ _ q73 _ q74) q75 :); (Tropic.Mag.finish _ _ q76 :)
     exact Classical.byContradiction q77)


theorem heval_ale {s : ℝˢ} (hm : mass μ ≼ₐ[s] 1)
    (hf : Legal f) (hg : Legal g) (h : ∀ i ∈ supp μ, f i ≤ₐ[s] g i) :
    heval μ f ≤ₐ[s] heval μ g := by
  have b := heval_bounds μ (f:=fun i => f i - g i) (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ)
    (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (hf J) ‹Plot x›)) (Plot.app (hg J) ‹Plot x›)))
  rw [heval_sub μ hf hg] at b
  rcases b with h₀ | ⟨p,_,_,j,hj,_,hb⟩
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
     let q4 := heval μ f - heval μ g
     let q5 := max q4 0
     let q6 := Tropic.Step.zero q3
     let q7 := Tropic.Op.sub q3 q5 q6
     let q8 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q5 q4) fun h => q4) (Tropic.fork q3 2 (fun h => q5) (Tropic.fork q3 3 (fun h => q7) fun h => q6)) }
     have q9 := Tropic.spot_intro q3 q8 0 (Tropic.Op.sub q3 q5 q4) 11 rfl rfl
     have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q3 q8 1 q4 11 rfl rfl) _ _ (Tropic.spot_intro q3 q8 2 q5 11 rfl rfl) (Tropic.Op.subRow q3 q5 q4)
     have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 3 q7 11 rfl rfl) _ _ (Tropic.spot_intro q3 q8 4 q6 11 rfl rfl) _ _ (Tropic.spot_intro q3 q8 2 q5 11 rfl rfl) (Tropic.Op.subRow q3 q5 q6)
     have q12 := Tropic.Lin.rzPlus _ _ _ q10 _ (Tropic.Lin.rzNeg _ _ _ q11)
     have q13 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q6)
     have q14 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q3 q8 4 q6 11 rfl rfl) q13
     have q15 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q12) (Tropic.Pack.spot (Nat.pow 11 4)) q14
     have q16 := Tropic.Step.of_zero q3 q4 true (@And.right _ _ h₀)
     have q17 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q3 q8 1 q4 11 rfl rfl) q16
     let q21 := Tropic.Step.one q3
     have q25 := fun (q23 : Tropic.Good q3 false false q21) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q23)
     have q27 := Tropic.Lin.ofGood _ _ false q5 false _ _ (Tropic.spot_intro q3 q8 4 q6 11 rfl rfl) rfl
     have q31 := Tropic.checked q3 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1))) 11 rfl rfl
     have q43 := fun (q1 : ¬AlmostLE s (heval μ f) (heval μ g)) => have q22 := (fun (q20 : ¬Tropic.Cmp q3 s q21 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q20) :); have q26 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) q25 :);
       have q33 := (fun (q19 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q5 q7) => have q28 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q8 3 q7 11 rfl rfl) q19 :); have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 11 4)) q27 (Tropic.Pack.spot (Nat.pow 11 3)) q28 :); have q30 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q8 _ q5 _ (Tropic.Lin.rzNeg _ _ _ q11)) _ q29 :); (Tropic.Lin.finish q3 q8 false q5 false (Tropic.Pack.spot
       (Nat.pow 11 2)) (Tropic.spot_intro q3 q8 2 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) q30 0 q31 q26 :) :); have q35 := (fun (q18 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q5 q4)) =>
       Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q26 (Tropic.Op.maxComp q3 q4 q6 q18) :); have q36 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q35) :); have q37 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 q36) :); have q41 := (fun (q38 : Tropic.Good q3 true true q7) =>
       have q39 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxY q3 q4 q6) q38 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q26 q39 :) :);
       (Tropic.Lin.finish q3 q8 true q7 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))
          (Tropic.Lin.plus _ _ _ _ _ q15 _ q37) 0 (@Tropic.checked q3 q8 _ 11 rfl rfl) q41 :)
     exact Classical.byContradiction q43)
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
     let q4 := Tropic.Step.one q3
     have q5 := @Iff.mp _ (¬Tropic.Cmp q3 s q4 (max (f j - g j) 0)) (@Iff.refl _) (h _ hj)
     let q7 := f j - g j
     let q8 := heval μ f - heval μ g
     let q9 := max q8 0
     let q10 := mass μ
     let q11 := q10 * q7
     let q12 := Tropic.Step.zero q3
     let q13 := Tropic.Op.sub q3 q9 q12
     let q14 : (Tropic.Basis q3) := { base := 17, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => max (f j - g j) 0) (Tropic.fork q3 1 (fun h => q4) fun h => q9)) (Tropic.fork q3 3 (fun h => q10) (Tropic.fork q3 4
                                        (fun h => q7) fun h => q11))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => q13) (Tropic.fork q3 7 (fun h => Tropic.Op.sub q3 (max (f j - g j) 0) q7) fun h => Tropic.Op.sub q3 q9 q8))
       (Tropic.fork q3 9 (fun h => q8) (Tropic.fork q3 10 (fun h => q12) fun h => Tropic.Op.sub q3 q8 q11))) }
     have q15 := Tropic.spot_intro q3 q14 7 (Tropic.Op.sub q3 (max (f j - g j) 0) q7) 17 rfl rfl
     have q16 := Tropic.spot_intro q3 q14 0 (max (f j - g j) 0) 17 rfl rfl
     have q17 := Tropic.Lin.radd _ _ _ _ q15 _ _ (Tropic.spot_intro q3 q14 4 q7 17 rfl rfl) _ _ q16 (Tropic.Op.subRow q3 (max (f j - g j) 0) q7)
     have q18 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzNeg _ _ _ q17)
     have q19 := Tropic.Lin.ofGood _ _ true q7 false _ _ q15 (Tropic.Op.maxX q3 q7 q12)
     have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q14 _ (@Tropic.Lin.radd q3 q14 q13 _ (Tropic.spot_intro q3 q14 6 q13 17 rfl rfl) q12 _ (@Tropic.spot_intro q3 q14 10 q12 17 rfl rfl) q9 _
       (@Tropic.spot_intro q3 q14 2 q9 17 rfl rfl) (@Tropic.Op.subRow q3 q9 q12))) _ (@Tropic.Lin.radd q3 q14 _ _ (@Tropic.spot_intro q3 q14 11 _ 17 rfl rfl) q11 _ (@Tropic.spot_intro q3 q14 5 q11 17 rfl rfl) q8 _
       (@Tropic.spot_intro q3 q14 9 q8 17 rfl rfl) (@Tropic.Op.subRow q3 q8 q11))
     have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q14 _ _ (@Tropic.spot_intro q3 q14 8 _ 17 rfl rfl) q8 _ (@Tropic.spot_intro q3 q14 9 q8 17 rfl rfl) q9 _ (@Tropic.spot_intro q3 q14 2 q9 17 rfl rfl)
       (@Tropic.Op.subRow q3 q9 q8)) _ q23
     have q25 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q12)
     have q26 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q3 q14 10 q12 17 rfl rfl) q25
     have q27 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q24) (Tropic.Pack.spot (Nat.pow 17 10)) q26
     let q30 := Tropic.Step.two q3
     have q31 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q3 q14 _ (@Tropic.Lin.radd q3 q14 q13 _ (Tropic.spot_intro q3 q14 6 q13 17 rfl rfl) q12 _ (Tropic.spot_intro q3 q14 10 q12 17 rfl rfl) q9 _
       (Tropic.spot_intro q3 q14 2 q9 17 rfl rfl) (@Tropic.Op.subRow q3 q9 q12)))
     have q32 := Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q3 q14 10 q12 17 rfl rfl) rfl
     have q45 := Tropic.spot_intro q3 q14 11 (Tropic.Op.sub q3 q8 q11) 17 rfl rfl
     have q46 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 q8 q11)) (Tropic.Op.leSub q3 q8 q11) hb
     have q57 := fun (q55 : ¬Tropic.Good q3 true false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q3 true true q10) (Tropic.Op.ltNot q3 q12 q10) p (Tropic.Step.sign_cover _ _ q55)
     have q69 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q14 1 q4 17 rfl rfl)
     have q70 := Tropic.Mag.ofUnit _ _ s _ (Tropic.Mag.negUnit _ _ _ q69)
     have q75 := fun (q73 : Tropic.Good q3 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q3 true true q10) (Tropic.Op.ltNot q3 q12 q10) p (Tropic.Step.of_zero q3 q10 true q73)
     have q76 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q14 3 q10 17 rfl rfl) _ _ (Tropic.spot_intro q3 q14 1 q4 17 rfl rfl) hm q75 (Tropic.Mag.rootMark q3 s)
     have q80 := Tropic.checked q3 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 17 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot
       (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))))) 17 rfl rfl
     have q82 := fun (q1 : ¬AlmostLE s (heval μ f) (heval μ g)) => have q36 := (fun (q35 : ¬Tropic.Cmp q3 s q4 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q35) :); have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36)
       (Tropic.Step.cmp_z _ _ _ _ q5) :); have q39 := (fun (q29 : ¬Tropic.Cmp q3 q30 q9 q13) => have q33 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q14 6 q13 17 rfl rfl) q29 :); have q34 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 17 10)) q32 (Tropic.Pack.spot (Nat.pow 17 6)) q33 :); (Tropic.Lin.finish q3 q14 false q9 false (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.spot_intro q3 q14 2 q9 17 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10))
       (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q34) 0 (@Tropic.checked q3 q14 _ 17 rfl rfl) q37 :) :); have q41 := (fun (q28 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q9 q8)) =>
       Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q37 (Tropic.Op.maxComp q3 q8 q12 q28) :); have q42 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q41) :); have q43 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _
       (@Tropic.spot_intro q3 q14 8 _ 17 rfl rfl) q42 :); have q52 := (fun (q49 : Tropic.Good q3 true true q13) => have q50 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxY q3 q8 q12) q49 :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q39) q37 q50 :) :); have q54 := (fun (q22 : ¬Tropic.Promo q3 true q13 q11) => have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q14 5 q11 17 rfl rfl) q22 :);
       have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q45 q46) :); have q48 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) q43 _ q47 :); (Tropic.Lin.finish q3 q14 true q13 true (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.spot_intro q3 q14 6 q13 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.spot
       (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9)))))) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11)))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q48) 0 (@Tropic.checked q3 q14 _ 17 rfl rfl) q52 :) :); have q60 := (fun (q21 : Tropic.Good q3 true true q7) =>
       have q58 := (Tropic.Step.prod_sign q3 q10 q7 q11 rfl false true (Classical.byContradiction q57) q21 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q54) q58 :) :); have q62 := (fun (q6 : ¬Tropic.Promo q3 true q7 (max
       (f j - g j) 0)) => have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q16 q6) (Tropic.Pack.spot (Nat.pow 17 7)) q19 :); (Tropic.Lin.finish q3 q14 true q7 true
       (Tropic.Pack.spot (Nat.pow 17 4)) (@Tropic.spot_intro q3 _ 4 q7 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 4)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q20) 0
       (@Tropic.checked q3 q14 _ 17 rfl rfl) q60 :) :); have q63 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q62) :); have q65 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q54) :);
       have q66 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q37 :); have q68 := (fun (q64 : Tropic.Good q3 false false q7) => Tropic.Step.cmp_link _ q30 _ _ q65 q66 (Tropic.Step.prod_right q3 q10 q7 q11 rfl q64) :);
       have q71 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q14 1 q4 17 rfl rfl) _ _ (Tropic.spot_intro q3 q14 2 q9 17 rfl rfl) (Classical.byContradiction q36) (Tropic.Step.cmp_z _ _ _ _ q5) (Tropic.Mag.rootMark q3 s) :);
       have q72 := (Tropic.Mag.plus _ _ _ _ q71 _ (@Tropic.Mag.ofUnit q3 q14 s _ (@Tropic.Mag.ofMul q3 q14 q10 _ (@Tropic.spot_intro q3 q14 3 q10 17 rfl rfl) q7 _ (Tropic.spot_intro q3 q14 4 q7 17 rfl rfl) q11 _
       (Tropic.spot_intro q3 q14 5 q11 17 rfl rfl) rfl (@Tropic.Step.cmp_link q3 q30 q13 q11 q65 q66))) :); have q77 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q14 2 q9 17 rfl rfl) _ _ (Tropic.spot_intro q3 q14 6 q13 17 rfl rfl)
       (Classical.byContradiction q39) q37 (Tropic.Mag.twoMark q3 s) :); have q78 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q76 _ q77) _ (@Tropic.Mag.plus q3 q14 s _ (@Tropic.Mag.weak q3 q14 s q30 q13 _
       (Tropic.spot_intro q3 q14 6 q13 17 rfl rfl) q11 _ (Tropic.spot_intro q3 q14 5 q11 17 rfl rfl) q65 q66 (Tropic.Mag.twoMark q3 s)) _ (@Tropic.Mag.weak q3 q14 s q30 q7 _ (Tropic.spot_intro q3 q14 4 q7 17 rfl rfl) _ _ q16 q63 q68
       (Tropic.Mag.twoMark q3 s))) :); have q79 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q70 _ q72) _ q78 :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (Tropic.spot_intro q3 q14 1 q4 17 rfl rfl) q5
       (Tropic.Step.cmp_link _ q30 _ _ q63 q68) _ q79 q80 :); (Tropic.Mag.finish _ _ q81 :)
     exact Classical.byContradiction q82)

theorem heval_aeq {s : ℝˢ} (hm : mass μ ≼ₐ[s] 1)
    (hf : Legal f) (hg : Legal g) (h : ∀ i ∈ supp μ, f i =ₐ[s] g i) :
    heval μ f =ₐ[s] heval μ g := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.one q7
   let q12 := Tropic.Step.zero q7
   have q19 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q12)
   let q25 := Tropic.Step.two q7
   have q53 : (∀ q2 ∈ supp μ, AlmostLE s (f q2) (g q2)) := fun (q2 : Obj.El I) (q3 : q2 ∈ supp μ) => let q5 := (f q2 - g q2 :); have q9 := (@Iff.mp _ (¬Tropic.Cmp q7 s q8 q5) (Iff.refl (¬Grow s 1 q5)) (h _ q3) :); let q11 := (max q5 0 :);
     let q13 := (Tropic.Op.sub q7 q11 q12 :); let q14 : (Tropic.Basis q7) := (({ base := 11, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q5) (Tropic.fork q7 1 (fun h => q8) fun h => q11)) (Tropic.fork q7 3 (fun h => q13)
     (Tropic.fork q7 4 (fun h => Tropic.Op.sub q7 q11 q5) fun h => q12)) } : (Tropic.Basis q7)) :); have q15 := (Tropic.spot_intro q7 q14 4 (Tropic.Op.sub q7 q11 q5) 11 rfl rfl :); have q16 := (Tropic.Lin.radd _ _ _ _ q15 _ _
     (Tropic.spot_intro q7 q14 0 q5 11 rfl rfl) _ _ (Tropic.spot_intro q7 q14 2 q11 11 rfl rfl) (Tropic.Op.subRow q7 q11 q5) :); have q17 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q14 3 q13 11 rfl rfl) _ _
     (Tropic.spot_intro q7 q14 5 q12 11 rfl rfl) _ _ (Tropic.spot_intro q7 q14 2 q11 11 rfl rfl) (Tropic.Op.subRow q7 q11 q12) :); have q18 := (Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzNeg _ _ _ q17) :);
     have q20 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q7 q14 5 q12 11 rfl rfl) q19 :); have q21 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q18) (Tropic.Pack.spot (Nat.pow 11 5)) q20 :);
     have q29 := (Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q7 q14 5 q12 11 rfl rfl) rfl :); have q33 := (Tropic.checked q7 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1))) 11 rfl rfl :); have q50 := (Tropic.checked q7 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl :); have q52 := (fun (q4 : ¬AlmostLE s (f q2) (g q2)) => have q27 := (fun
     (q26 : ¬Tropic.Cmp q7 s q8 q11) => q4 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q28 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q9) :); have q35 := (fun
     (q24 : ¬Tropic.Cmp q7 q25 q11 q13) => have q30 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q14 3 q13 11 rfl rfl) q24 :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 5)) q29
     (Tropic.Pack.spot (Nat.pow 11 3)) q30 :); have q32 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q14 _ q11 _ (Tropic.Lin.rzNeg _ _ _ q17)) _ q31 :); (Tropic.Lin.finish q7 q14 false q11 false (Tropic.Pack.spot (Nat.pow 11 2))
     (Tropic.spot_intro q7 q14 2 q11 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3)))) q32 0 q33 q28 :) :); have q37 := (fun (q23 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q11 q5)) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q28 (Tropic.Op.maxComp q7 q5 q12 q23) :); have q38 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q37) :); have q43 := (fun
     (q40 : Tropic.Good q7 true true q13) => have q41 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxY q7 q5 q12) q40 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q28 q41 :) :); have q45 := (fun
     (q10 : ¬Tropic.Promo q7 true q13 q5) => have q22 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q14 0 q5 11 rfl rfl) q10 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q22
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q15 q38) :); (Tropic.Lin.finish q7 q14 true q13 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q7 _ 3 q13 11 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q39) 0 (@Tropic.checked q7 q14 _ 11 rfl rfl) q43 :) :); have q46 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q45) :); have q47 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q28 :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q14 1 q8 11 rfl rfl) _ _
     (Tropic.spot_intro q7 q14 2 q11 11 rfl rfl) (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.rootMark q7 s) :); have q49 := (Tropic.Mag.plus _ _ _ _ q48 _ (@Tropic.Mag.plus q7 q14 s _
     (@Tropic.Mag.weak q7 q14 s q25 q11 _ (Tropic.spot_intro q7 q14 2 q11 11 rfl rfl) q13 _ (Tropic.spot_intro q7 q14 3 q13 11 rfl rfl) (Classical.byContradiction q35) q28 (@Tropic.Mag.twoMark q7 s)) _ (@Tropic.Mag.weak q7 q14 s q25 q13 _
     (Tropic.spot_intro q7 q14 3 q13 11 rfl rfl) q5 _ (Tropic.spot_intro q7 q14 0 q5 11 rfl rfl) q46 q47 (@Tropic.Mag.twoMark q7 s))) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q14 0 q5 11 rfl rfl) _ _
     (Tropic.spot_intro q7 q14 1 q8 11 rfl rfl) q9 (Tropic.Step.cmp_link _ q25 _ _ q46 q47) _ q49 q50 :); (Tropic.Mag.finish _ _ q51 :) :); (Classical.byContradiction q52 :)
   let q54 := heval μ f - heval μ g
   let q55 := max q54 0
   have q56 := @Iff.mp _ (¬Tropic.Cmp q7 s q8 q55) (@Iff.refl _) (@heval_ale _ _ qi1 _ _ _ hm hf hg q53)
   let q58 := heval μ g - heval μ f
   let q59 := max q58 0
   let q60 := Tropic.Op.sub q7 q59 q58
   let q61 : (Tropic.Basis q7) := { base := 21, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q55) fun h => q8) (Tropic.fork q7 2 (fun h => q54) (Tropic.fork q7 3 (fun h => q60) fun h => heval μ g)))
                                      (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => heval μ f) (Tropic.fork q7 6 (fun h => Tropic.Op.sub q7 q55 q54) fun h => q58)) (Tropic.fork q7 8 (fun h => q59) (Tropic.fork q7 9 (fun h =>
     Tropic.Op.sub q7 q59 q12) fun h => q12))) }
   have q62 := Tropic.spot_intro q7 q61 4 (heval μ g) 21 rfl rfl
   have q63 := Tropic.spot_intro q7 q61 5 (heval μ f) 21 rfl rfl
   have q64 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q61 2 q54 21 rfl rfl) _ _ q62 _ _ q63 (Tropic.Op.subRow q7 (heval μ f) (heval μ g))
   have q65 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q61 _ _ (@Tropic.spot_intro q7 q61 6 _ 21 rfl rfl) q54 _ (Tropic.spot_intro q7 q61 2 q54 21 rfl rfl) q55 _ (@Tropic.spot_intro q7 q61 0 q55 21 rfl rfl)
     (@Tropic.Op.subRow q7 q55 q54))
   have q66 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q61 7 q58 21 rfl rfl) _ _ q63 _ _ q62 (Tropic.Op.subRow q7 (heval μ g) (heval μ f))
   have q67 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q61 _ (@Tropic.Lin.radd q7 q61 q60 _ (@Tropic.spot_intro q7 q61 3 q60 21 rfl rfl) q58 _ (Tropic.spot_intro q7 q61 7 q58 21 rfl rfl) q59 _
     (@Tropic.spot_intro q7 q61 8 q59 21 rfl rfl) (@Tropic.Op.subRow q7 q59 q58))) _ (@Tropic.Lin.radd q7 q61 _ _ (@Tropic.spot_intro q7 q61 9 _ 21 rfl rfl) q12 _ (@Tropic.spot_intro q7 q61 10 q12 21 (@Eq.refl (Obj.El
     (fixed ℝ)) q12) rfl) q59 _ (@Tropic.spot_intro q7 q61 8 q59 21 rfl rfl) (@Tropic.Op.subRow q7 q59 q12))
   have q68 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q64 _ q65) _ (Tropic.Lin.rzPlus _ _ _ q66 _ q67)
   have q69 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q12)
   have q70 := Tropic.Lin.ofGood _ _ _ q60 _ _ _ (Tropic.spot_intro q7 q61 10 q12 21 rfl rfl) q69
   have q71 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q60 _ q68) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) q70
   have q74 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q61 _ q64) _ (@Tropic.Lin.rzPlus q7 q61 _ (@Tropic.Lin.rzNeg q7 q61 _ q66) _ (@Tropic.Lin.radd q7 q61 q60 _ (@Tropic.spot_intro q7 q61 3 q60 21 rfl rfl) q58 _
     (Tropic.spot_intro q7 q61 7 q58 21 rfl rfl) q59 _ (@Tropic.spot_intro q7 q61 8 q59 21 rfl rfl) (@Tropic.Op.subRow q7 q59 q58)))
   have q122 : (∀ q76 ∈ supp μ, AlmostLE s (g q76) (f q76)) := fun (q76 : Obj.El I) (q77 : q76 ∈ supp μ) => have q79 := (@Iff.mp _ (¬Tropic.Cmp q7 s q8 (f q76 - g q76)) (Iff.refl (¬Grow s 1 (f q76 - g q76))) (h _ q77) :); let q81 := (max
     (g q76 - f q76) 0 :); let q82 := (Tropic.Op.sub q7 q81 q12 :); let q83 : (Tropic.Basis q7) := (({ base := 17, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => f q76 - g q76) fun h => q8) (Tropic.fork q7 2 (fun h =>
                                                                                                         q81) fun h => q82)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => g q76 - f q76) fun h => f q76) (Tropic.fork q7 6 (fun h => g q76)
     (Tropic.fork q7 7 (fun h => Tropic.Op.sub q7 q81 (g q76 - f q76)) fun h => q12))) } : (Tropic.Basis q7)) :); have q84 := (Tropic.spot_intro q7 q83 4 (g q76 - f q76) 17 rfl rfl :); have q85 := (Tropic.Lin.radd _ _ _ _ q84 _ _
     (Tropic.spot_intro q7 q83 5 (f q76) 17 rfl rfl) _ _ (Tropic.spot_intro q7 q83 6 (g q76) 17 rfl rfl) (Tropic.Op.subRow q7 (g q76) (f q76)) :); have q86 := (Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q83 7 _ 17 rfl rfl) _ _ q84 _ _
     (Tropic.spot_intro q7 q83 2 q81 17 rfl rfl) (Tropic.Op.subRow q7 q81 (g q76 - f q76)) :); have q87 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q85) _ q86 :); have q88 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q83 _
     (@Tropic.Lin.radd q7 q83 q82 _ (@Tropic.spot_intro q7 q83 3 q82 17 rfl rfl) q12 _ (@Tropic.spot_intro q7 q83 8 q12 17 (@Eq.refl (Obj.El (fixed ℝ)) q12) rfl) q81 _ (Tropic.spot_intro q7 q83 2 q81 17 rfl rfl)
     (@Tropic.Op.subRow q7 q81 q12))) _ (@Tropic.Lin.rzNeg q7 q83 _ (@Tropic.Lin.radd q7 q83 _ _ (@Tropic.spot_intro q7 q83 0 _ 17 rfl rfl) _ _ (Tropic.spot_intro q7 q83 6 (g q76) 17 rfl rfl) _ _ (Tropic.spot_intro q7 q83 5
     (f q76) 17 rfl rfl) (@Tropic.Op.subRow q7 _ _))) :); have q89 := (Tropic.Lin.ofZero _ _ true q82 _ (Tropic.Lin.rzPlus _ _ _ q87 _ q88) :); have q90 := (Tropic.Lin.ofGood _ _ _ q82 _ _ _
     (Tropic.spot_intro q7 q83 8 q12 17 rfl rfl) q19 :); have q91 := (Tropic.Lin.plus _ _ _ _ _ q89 (Tropic.Pack.spot (Nat.pow 17 8)) q90 :); have q94 := (Tropic.Lin.ofZero _ _ false q81 _ (@Tropic.Lin.rzNeg q7 q83 _
     (@Tropic.Lin.radd q7 q83 q82 _ (@Tropic.spot_intro q7 q83 3 q82 17 rfl rfl) q12 _ (Tropic.spot_intro q7 q83 8 q12 17 rfl rfl) q81 _ (Tropic.spot_intro q7 q83 2 q81 17 rfl rfl) (@Tropic.Op.subRow q7 q81 q12))) :);
     have q95 := (Tropic.Lin.ofGood _ _ false q81 false _ _ (Tropic.spot_intro q7 q83 8 q12 17 rfl rfl) rfl :); have q107 := (Tropic.spot_intro q7 q83 0 (f q76 - g q76) 17 rfl rfl :); have q119 := (Tropic.checked q7 q83 (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 3))))))) 17 rfl rfl :); have q121 := (fun (q78 : ¬AlmostLE s (g q76) (f q76)) => have q99 := (fun (q98 : ¬Tropic.Cmp q7 s q8 q81) => q78 (@Iff.mpr _ _ (@Iff.refl _) q98) :); have q100 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q99) (Tropic.Step.cmp_z _ _ _ _ q79) :); have q102 := (fun (q93 : ¬Tropic.Cmp q7 q25 q81 q82) => have q96 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q83 3 q82 17 rfl rfl) q93 :);
     have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 8)) q95 (Tropic.Pack.spot (Nat.pow 17 3)) q96 :); (Tropic.Lin.finish q7 q83 false q81 false (Tropic.Pack.spot (Nat.pow 17 2))
     (Tropic.spot_intro q7 q83 2 q81 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Lin.plus _ _ _ _ _ q94 _ q97) 0 (@Tropic.checked q7 q83 _ 17 rfl rfl) q100 :) :); have q104 := (fun
     (q92 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q81 (g q76 - f q76))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q102) q100 (Tropic.Op.maxComp q7 (g q76 - f q76) q12 q92) :);
     have q105 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q104) :); have q106 := (Tropic.Lin.ofGood _ _ _ q82 _ _ _ (@Tropic.spot_intro q7 q83 7 _ 17 rfl rfl) q105 :); have q112 := (fun
     (q109 : Tropic.Good q7 true true q82) => have q110 := (Tropic.Step.sign_zero _ q82 (Tropic.Op.maxY q7 (g q76 - f q76) q12) q109 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q102) q100 q110 :) :); have q114 := (fun
     (q80 : ¬Tropic.Promo q7 false q82 (f q76 - g q76)) => have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q106 (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q107 q80) :);
     (Tropic.Lin.finish q7 q83 true q82 true (Tropic.Pack.spot (Nat.pow 17 3)) (@Tropic.spot_intro q7 _ 3 q82 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot
     (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))))) (Tropic.Pack.spot
     (Nat.pow 17 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Lin.plus _ _ _ _ _ q91 _ q108) 0 (@Tropic.checked q7 q83 _ 17 rfl rfl) q112 :) :);
     have q115 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q114) :); have q116 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q102) q100 :); have q117 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q83 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q7 q83 2 q81 17 rfl rfl) (Classical.byContradiction q99) (Tropic.Step.cmp_z _ _ _ _ q79) (Tropic.Mag.rootMark q7 s) :); have q118 := (Tropic.Mag.plus _ _ _ _ q117 _
     (@Tropic.Mag.plus q7 q83 s _ (@Tropic.Mag.weak q7 q83 s q25 q81 _ (Tropic.spot_intro q7 q83 2 q81 17 rfl rfl) q82 _ (Tropic.spot_intro q7 q83 3 q82 17 rfl rfl) (Classical.byContradiction q102) q100 (@Tropic.Mag.twoMark q7 s)) _
     (@Tropic.Mag.weak q7 q83 s q25 q82 _ (Tropic.spot_intro q7 q83 3 q82 17 rfl rfl) _ _ q107 q115 q116 (@Tropic.Mag.twoMark q7 s))) :); have q120 := (Tropic.Mag.forceOut _ _ _ _ _ _ q107 _ _ (Tropic.spot_intro q7 q83 1 q8 17 rfl rfl) q79
     (Tropic.Step.cmp_link _ q25 _ _ q115 q116) _ q118 q119 :); (Tropic.Mag.finish _ _ q120 :) :); (Classical.byContradiction q121 :)
   have q123 := @Iff.mp _ (¬Tropic.Cmp q7 s q8 q59) (@Iff.refl _) (@heval_ale _ _ qi1 _ _ _ hm hg hf q122)
   have q138 := Tropic.Lin.ofGood _ _ true q60 false _ _ (@Tropic.spot_intro q7 q61 6 _ 21 rfl rfl) (Tropic.Op.maxX q7 q54 q12)
   have q150 := Tropic.checked q7 q61 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))) 21 rfl rfl
   have q152 := fun (q1 : ¬AlmostEq s (heval μ f) (heval μ g)) => have q125 := (fun (q124 : ¬Tropic.Cmp q7 s q8 q54) => q1 (@Iff.mpr _ _ (@Iff.refl _) q124) :); have q126 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q125)
     (Tropic.Step.cmp_z _ _ _ _ q123) :); have q128 := (fun (q75 : Tropic.Cmp q7 q25 q54 q59) => have q127 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q61 8 q59 21 rfl rfl) _ _ (Tropic.spot_intro q7 q61 1 q8 21 rfl rfl) q123
     (Tropic.Step.cmp_link _ _ _ _ q75 q126) _ (@Tropic.Mag.plus q7 q61 s _ (@Tropic.Mag.weak q7 q61 s s q8 _ (Tropic.spot_intro q7 q61 1 q8 21 rfl rfl) q54 _ (Tropic.spot_intro q7 q61 2 q54 21 rfl rfl) (Classical.byContradiction q125)
     (Tropic.Step.cmp_z _ _ _ _ q123) (Tropic.Mag.rootMark q7 s)) _ (@Tropic.Mag.weak q7 q61 s q25 q54 _ (Tropic.spot_intro q7 q61 2 q54 21 rfl rfl) q59 _ (Tropic.spot_intro q7 q61 8 q59 21 rfl rfl) q75 q126 (@Tropic.Mag.twoMark q7 s)))
     (@Tropic.checked q7 q61 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q127 :) :); have q129 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q61 8 q59 21 rfl rfl) q128 :); have q134 := (fun
     (q73 : ¬Tropic.Cmp q7 q25 q54 q60) => have q130 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q61 3 q60 21 rfl rfl) q73 :); have q131 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 8)) q129
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q130 :); have q132 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q54 _ q74) _ q131 :); (Tropic.Lin.finish q7 q61 false q54 true (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.spot_intro q7 q61 2 q54 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 3))))) q132 0 (@Tropic.checked q7 q61 _ 21 rfl rfl) q126 :) :); have q135 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q134) q126 :); have q136 := (Tropic.Step.of_zero _
     (Tropic.Op.sub q7 q59 q12) true (Tropic.Op.maxComp q7 q58 q12 q135) :); have q137 := (Tropic.Lin.ofGood _ _ _ q60 _ _ _ (@Tropic.spot_intro q7 q61 9 _ 21 rfl rfl) q136 :); have q139 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 21 6)) q138 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q137 :); have q144 := (fun (q141 : Tropic.Good q7 true true q60) => have q142 := (Tropic.Step.sign_zero _ q60 (Tropic.Op.maxX q7 q58 q12) q141 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q134) q126 q142 :) :); have q146 := (fun (q57 : ¬Tropic.Promo q7 true q60 q55) => have q72 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q7 q61 0 q55 21 rfl rfl) q57 :); have q140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q72 _ q139 :); (Tropic.Lin.finish q7 q61 true q60 true (Tropic.Pack.spot (Nat.pow 21 3))
     (@Tropic.spot_intro q7 _ 3 q60 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot
     (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))))) (Tropic.Lin.plus _ _ _ _ _ q71 _ q140) 0 (@Tropic.checked q7 q61 _ 21 rfl rfl) q144 :) :); have q147 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q146) :); have q148 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q61 1 q8 21 rfl rfl) _ _ (Tropic.spot_intro q7 q61 2 q54 21 rfl rfl) (Classical.byContradiction q125) (Tropic.Step.cmp_z _ _ _ _ q123)
     (Tropic.Mag.rootMark q7 s) :); have q149 := (Tropic.Mag.plus _ _ _ _ q148 _ (@Tropic.Mag.plus q7 q61 s _ (@Tropic.Mag.weak q7 q61 s q25 q54 _ (Tropic.spot_intro q7 q61 2 q54 21 rfl rfl) q60 _ (Tropic.spot_intro q7 q61 3 q60 21 rfl rfl)
     (Classical.byContradiction q134) q126 (@Tropic.Mag.twoMark q7 s)) _ (@Tropic.Mag.weak q7 q61 s q25 q60 _ (Tropic.spot_intro q7 q61 3 q60 21 rfl rfl) q55 _ (Tropic.spot_intro q7 q61 0 q55 21 rfl rfl) q147 q135
     (@Tropic.Mag.twoMark q7 s))) :); have q151 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q61 0 q55 21 rfl rfl) _ _ (Tropic.spot_intro q7 q61 1 q8 21 rfl rfl) q56 (Tropic.Step.cmp_link _ q25 _ _ q147 q135) _ q149 q150 :);
     (Tropic.Mag.finish _ _ q151 :)
   exact Classical.byContradiction q152)

end


/--
Residue-valued integral. Meant for legal integrands, or more generally
integrands approximable on the support by an internal family.
-/
def reval (μ : HMeasure I) [G.ModMass μ] (f : I → G.R) : G.R := by
  classical
  exact if h : ∃ g : I → ℝˢ, Legal g ∧ ∀ i ∈ supp μ, g i =ₐ[G.v] (f i).val
    then G.res (heval μ h.choose) else 0

abbrev rexpect (P : HDist I) (f : I → G.R) : G.R :=
  reval (HDist.measure P) f

section

variable (μ : HMeasure I) [SlimSupport μ] [G.ModMass μ]

theorem reval_approx_on {f : I → G.R} {g : I → ℝˢ} (hg : Legal g)
    (h : ∀ i ∈ supp μ, g i =ₐ[G.v] (f i).val) :
    heval μ g =ₐ[G.v] (reval μ f).val := by
  have e := Exists.intro g (And.intro hg h) (p:=fun g : I → ℝˢ =>
    Legal g ∧ ∀ i ∈ supp μ, g i =ₐ[G.v] (f i).val)
  rw [reval, dif_pos e]
  have t := heval_aeq μ (G.mod_mass μ) hg e.choose_spec.1
    (fun i hi => by (set_option backward.isDefEq.respectTransparency false in
                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                     let q5 := Tropic.Step.two q4
                     let q6 := g i - Exists.choose e i
                     let q7 := Exists.choose e i - Scale.R.val (f i)
                     let q8 := Tropic.Step.one q4
                     let q9 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q8) fun h => q6)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Exists.choose e i) fun h =>
                       g i) (Tropic.fork q4 5 (fun h => g i - Scale.R.val (f i)) fun h => Scale.R.val (f i))) }
                     have q10 := Tropic.spot_intro q4 q9 5 (g i - Scale.R.val (f i)) 13 rfl rfl
                     have q11 := Tropic.spot_intro q4 q9 6 (Scale.R.val (f i)) 13 rfl rfl
                     have q12 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ (Tropic.spot_intro q4 q9 4 (g i) 13 rfl rfl) (Tropic.Op.subRow q4 (g i) (Scale.R.val (f i)))
                     have q13 := Tropic.spot_intro q4 q9 3 (Exists.choose e i) 13 rfl rfl
                     have q14 := Tropic.Op.subRow q4 (Exists.choose e i) (Scale.R.val (f i))
                     have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q9 0 q7 13 rfl rfl) _ _ q11 _ _ q13 q14
                     have q16 := Tropic.Lin.rzPlus _ _ _ q12 _ (Tropic.Lin.rzNeg _ _ _ q15)
                     have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ q6 _ (@Tropic.spot_intro q4 _ 2 q6 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 13 rfl rfl) _ _
                       (@Tropic.spot_intro q4 _ 4 _ 13 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ q16
                     have q19 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q8 (g i - Scale.R.val (f i))) (@Iff.refl _) (h _ hi)
                     have q22 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q8 q7) (@Iff.refl _) (@And.right _ _ (@Exists.choose_spec _ _ e) i hi)
                     have q34 := Tropic.checked q4 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
                     have q36 := fun (q1 : ¬AlmostEq (Scale.v G) (g i) (Exists.choose e i)) => have q21 := (fun (q20 : ¬Tropic.Cmp q4 (Scale.v G) q8 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q20) :); have q23 := (Tropic.Step.cmp_link _ _ _ _
                       (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q22) :); have q25 := (fun (q18 : Tropic.Cmp q4 q5 q6 (g i - Scale.R.val (f i))) => have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _
                       (Tropic.spot_intro q4 q9 1 q8 13 rfl rfl) q19 (Tropic.Step.cmp_link _ _ _ _ q18 q23) _ (@Tropic.Mag.plus q4 q9 _ _ (@Tropic.Mag.weak q4 q9 _ _ q8 _ (Tropic.spot_intro q4 q9 1 q8 13 rfl rfl) q6 _
                       (@Tropic.spot_intro q4 q9 2 q6 13 rfl rfl) (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q22) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 q9 _ q5 q6 _
                       (@Tropic.spot_intro q4 q9 2 q6 13 rfl rfl) _ _ q10 q18 q23 (@Tropic.Mag.twoMark q4 _))) (@Tropic.checked q4 q9 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q24 :) :); have q30 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 q7) =>
                       have q26 := (Tropic.Lin.ofSmall q4 q9 false q6 false q7 (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q4 q9 0 q7 13 rfl rfl) q2 :); have q27 := (Tropic.Lin.plus q4 q9 false q6 (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q10 q25) (Tropic.Pack.spot (Nat.pow 13 0)) q26 :); have q28 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q6 _ q17) _ q27 :);
                       (Tropic.Lin.finish q4 q9 false q6 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q4 _ 2 q6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
                       (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 6)))
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 0)))) q28 0 (@Tropic.checked q4 q9 _ 13 rfl rfl) q23 :) :);
                       have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q23 :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q9 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 2 q6 13 rfl rfl)
                       (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q22) (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q9 2 q6 13 rfl rfl) _ _
                       (Tropic.spot_intro q4 q9 0 q7 13 rfl rfl) (Classical.byContradiction q30) q23 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q9 0 q7 13 rfl rfl) _ _
                       (Tropic.spot_intro q4 q9 1 q8 13 rfl rfl) q22 q31 _ (Tropic.Mag.plus _ _ _ _ q32 _ q33) q34 :); (Tropic.Mag.finish _ _ q35 :)
                     exact Classical.byContradiction q36))
  have b := heval_mod μ (G:=G) hg (fun i hi => by (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                   let q4 := Tropic.Step.one q3
                                                   have q5 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) q4 (g i - Scale.R.val (f i))) (@Iff.refl _) (h _ hi)
                                                   let q7 := Tropic.Step.two q3
                                                   have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => g i) (Tropic.fork q3 2 (fun h => g i - Scale.R.val (f i)) fun h => Scale.R.val
                                                     (f i)) }) 2 (g i - Scale.R.val (f i)) 7 rfl rfl
                                                   have q9 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => g i) (Tropic.fork q3 2 (fun h => g i - Scale.R.val (f i)) fun h => Scale.R.val
                                                     (f i)) }) 3 (Scale.R.val (f i)) 7 rfl rfl
                                                   have q10 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => g i) (Tropic.fork q3 2 (fun h => g i - Scale.R.val (f i)) fun h =>
                                                     Scale.R.val (f i)) }) 1 (g i) 7 rfl rfl
                                                   have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Op.subRow q3 (g i) (Scale.R.val (f i)))
                                                   have q12 := Tropic.Lin.ofZero _ _ false (g i) _ (Tropic.Lin.rzNeg _ _ _ q11)
                                                   have q21 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => g i) (Tropic.fork q3 2 (fun h => g i - Scale.R.val (f i)) fun h =>
                                                     Scale.R.val (f i)) }) 0 q4 7 rfl rfl
                                                   have q24 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => g i) (Tropic.fork q3 2 (fun h => g i - Scale.R.val (f i)) fun h => Scale.R.val
                                                     (f i)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                   have q26 := fun (q1 : ¬Scale.Mod G (g i)) => have q16 := (fun (q13 : Tropic.Cmp q3 q7 (g i) (Scale.R.val (f i))) => have q14 := (Tropic.Mag.plus _ _ _ _
                                                     (@Tropic.Mag.weak q3 _ _ _ _ _ q9 q4 _ (@Tropic.spot_intro q3 _ 0 q4 7 rfl rfl) (@Scale.R.mod G _) (@Tropic.Step.cmp_link q3 q7 _ _ q13 (@Tropic.Step.cmp_z q3 _ _ q4 q1))
                                                     (@Tropic.Mag.rootMark q3 _)) _ (@Tropic.Mag.weak q3 _ _ q7 _ _ q10 _ _ q9 q13 (@Tropic.Step.cmp_z q3 _ _ q4 q1) (@Tropic.Mag.twoMark q3 _)) :);
                                                     have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q4 7 rfl rfl) _ _ q10 q1 (Tropic.Step.cmp_z _ _ _ _ q5) _ q14 (@Tropic.checked q3 _ _ 7 rfl rfl) :);
                                                     (Tropic.Mag.finish _ _ q15 :) :); have q19 := (fun (q6 : ¬Tropic.Cmp q3 q7 (g i) (g i - Scale.R.val (f i))) => have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3))
                                                     (Tropic.Lin.ofSmall _ _ false _ false _ _ q9 q16) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q8 q6) :); (Tropic.Lin.finish _ _ _ _ false _
                                                     (@Tropic.spot_intro q3 _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q12 _ q17) 0 (@Tropic.checked q3 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q3 (Scale.v G) (g i) q4 q1) :) :);
                                                     have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) (Tropic.Step.cmp_z q3 (Scale.v G) (g i) q4 q1) :); have q22 := (Tropic.Mag.strong _ _
                                                     (Scale.v G) _ _ _ q8 _ _ q21 q5 q20 :); have q23 := (Tropic.Mag.plus _ _ _ _ q22 _ (@Tropic.Mag.weak q3 _ _ q7 _ _ q10 _ _ q8 (Classical.byContradiction q19) (Tropic.Step.cmp_z q3
                                                     (Scale.v G) (g i) q4 q1) (@Tropic.Mag.twoMark q3 _)) :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q10 q1 (Tropic.Step.cmp_z _ _ _ _ q5) _ q23 q24 :);
                                                     (Tropic.Mag.finish _ _ q25 :)
                                                   exact Classical.byContradiction q26))
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := heval μ (Exists.choose e)
   let q3 := Scale.R.val (Scale.res G q2)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   let q9 := Tropic.Step.two q6
   let q10 := q2 - q3
   let q11 := heval μ g - q3
   let q12 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q10) (Tropic.fork q6 1 (fun h => q7) fun h => q11)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q2) fun h => heval μ g) (Tropic.fork q6 5
     (fun h => heval μ g - q2) fun h => q3)) }
   have q13 := Tropic.spot_intro q6 q12 5 (heval μ g - q2) 13 rfl rfl
   have q14 := Tropic.spot_intro q6 q12 4 (heval μ g) 13 rfl rfl
   have q15 := Tropic.Lin.radd _ _ _ _ q13 _ _ (Tropic.spot_intro q6 q12 3 q2 13 rfl rfl) _ _ q14 (Tropic.Op.subRow q6 (heval μ g) q2)
   have q16 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q15)
   have q18 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 (heval μ g - q2)) (@Iff.refl _) t
   have q30 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))) 13 rfl rfl
   have q32 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q2 q7) => have q23 := (fun (q17 : Tropic.Cmp q6 q9 q2 (heval μ g)) => have q19 := (Tropic.Step.cmp_link _ _ _ _ q17 (Tropic.Step.cmp_z _ _ _ _ q4) :);
     have q20 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ (Tropic.spot_intro q6 q12 1 q7 13 rfl rfl) b q19 (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 3 q2 13 rfl rfl) _ _ q14 q17
     (Tropic.Step.cmp_z _ _ _ _ q4) (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q12 1 q7 13 rfl rfl) _ _ (Tropic.spot_intro q6 q12 3 q2 13 rfl rfl) q4
     (Tropic.Step.cmp_z _ _ _ _ q18) _ (Tropic.Mag.plus _ _ _ _ q20 _ q21) (@Tropic.checked q6 q12 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q22 :) :); have q26 := (fun (q8 : ¬Tropic.Cmp q6 q9 q2 (heval μ g - q2)) =>
     have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q14 q23) (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q8) :);
     (Tropic.Lin.finish q6 q12 false q2 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro q6 _ 3 q2 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
     (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.spot (Nat.pow 13 5))))
     (Tropic.Lin.plus _ _ _ _ _ q16 _ q24) 0 (@Tropic.checked q6 q12 _ 13 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q4) :) :); have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q4) :);
     have q28 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q12 1 q7 13 rfl rfl) _ _ (Tropic.spot_intro q6 q12 3 q2 13 rfl rfl) q4 (Tropic.Step.cmp_z _ _ _ _ q18) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q12 3 q2 13 rfl rfl) _ _ q13 (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q4) (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _
     (Tropic.spot_intro q6 q12 1 q7 13 rfl rfl) q18 q27 _ (Tropic.Mag.plus _ _ _ _ q28 _ q29) q30 :); (Tropic.Mag.finish _ _ q31 :)
   have q33 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q32)
   have q34 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q10) (@Iff.refl _) q33
   have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 2 q11 13 rfl rfl) _ _ (Tropic.spot_intro q6 q12 6 q3 13 rfl rfl) _ _ q14 (Tropic.Op.subRow q6 (heval μ g) q3)
   have q37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ (@Tropic.Lin.rzNeg q6 q12 _ (@Tropic.Lin.radd q6 q12 q10 _ (@Tropic.spot_intro q6 q12 0 q10 13 rfl rfl) q3 _ (Tropic.spot_intro q6 q12 6 q3 13 rfl rfl) q2 _
     (Tropic.spot_intro q6 q12 3 q2 13 rfl rfl) (@Tropic.Op.subRow q6 q2 q3)))
   have q38 := Tropic.Lin.ofZero _ _ false q11 _ (Tropic.Lin.rzPlus _ _ _ q36 _ q37)
   have q51 := fun (q1 : ¬AlmostEq (Scale.v G) (heval μ g) q3) => have q41 := (fun (q40 : ¬Tropic.Cmp q6 (Scale.v G) q7 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q40) :); have q42 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q41) (Tropic.Step.cmp_z _ _ _ _ q18) :); have q44 := (fun (q39 : Tropic.Cmp q6 q9 q11 (heval μ g - q2)) => have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (Tropic.spot_intro q6 q12 1 q7 13 rfl rfl) q18
     (Tropic.Step.cmp_link _ _ _ _ q39 q42) _ (@Tropic.Mag.plus q6 q12 _ _ (@Tropic.Mag.weak q6 q12 _ _ q7 _ (Tropic.spot_intro q6 q12 1 q7 13 rfl rfl) q11 _ (Tropic.spot_intro q6 q12 2 q11 13 rfl rfl) (Classical.byContradiction q41)
     (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.rootMark q6 (Scale.v G))) _ (@Tropic.Mag.weak q6 q12 _ q9 q11 _ (Tropic.spot_intro q6 q12 2 q11 13 rfl rfl) _ _ q13 q39 q42 (Tropic.Mag.twoMark q6 (Scale.v G))))
     (@Tropic.checked q6 q12 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q43 :) :); have q48 := (fun (q35 : ¬Tropic.Cmp q6 q9 q11 q10) => have q45 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q12 0 q10 13 rfl rfl) q35 :);
     have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q44) (Tropic.Pack.spot (Nat.pow 13 0)) q45 :); (Tropic.Lin.finish q6 q12 false q11 false (Tropic.Pack.spot
     (Nat.pow 13 2)) (Tropic.spot_intro q6 q12 2 q11 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
     (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q46) 0 (@Tropic.checked q6 q12 _ 13 rfl rfl) q42 :) :); have q49 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q42 :);
     have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) q34 q49 _ (@Tropic.Mag.plus q6 q12 _ _ (@Tropic.Mag.weak q6 q12 _ _ q7 _
     (Tropic.spot_intro q6 q12 1 q7 13 rfl rfl) q11 _ (Tropic.spot_intro q6 q12 2 q11 13 rfl rfl) (Classical.byContradiction q41) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.rootMark q6 (Scale.v G))) _ (@Tropic.Mag.weak q6 q12 _ q9 q11 _
     (Tropic.spot_intro q6 q12 2 q11 13 rfl rfl) q10 _ (Tropic.spot_intro q6 q12 0 q10 13 rfl rfl) (Classical.byContradiction q48) q42 (Tropic.Mag.twoMark q6 (Scale.v G)))) (@Tropic.checked q6 q12 _ 13 rfl rfl) :);
     (Tropic.Mag.finish _ _ q50 :)
   exact Classical.byContradiction q51)


theorem reval_approx {f : I → G.R} {g : I → ℝˢ} (hg : Legal g)
    (h : ∀ i, g i =ₐ[G.v] (f i).val) :
    heval μ g =ₐ[G.v] (reval μ f).val :=
  reval_approx_on μ hg fun i _ => h i

theorem reval_res_on {g : I → ℝˢ} (hg : Legal g) (hm : ∀ i ∈ supp μ, G.Mod (g i)) :
    reval μ (fun i => G.res (g i)) = G.res (heval μ g) :=
  (Scale.res_eq (reval_approx_on μ hg (fun i hi => Scale.res_approx (hm i hi)))).symm

theorem reval_res {g : I → ℝˢ} (hg : Legal g) (hm : ∀ i, G.Mod (g i)) :
    reval μ (fun i => G.res (g i)) = G.res (heval μ g) :=
  reval_res_on μ hg (fun i _ => hm i)

end


theorem plot_reval {P : Probe} {K : P → Obj} {μ : ∀ i, HMeasure (K i)}
    [∀ i, SlimSupport (μ i)] {f : ∀ i, K i → G.R} {mass : ∀ i, G.ModMass (μ i)}
    (lK : Plot K) (lμ : Plot μ) (lf : Plot f) :
    Plot (fun i => reval (μ i) (f i)) := by
  have : ∀ i, Testable (SupportObj (μ i)) := fun _ => SlimSupport.test
  obtain ⟨g,hg,h⟩ := Legal.approxRes2 (f := fun i (x : SupportObj (μ i)) => f i (ival x))
    (by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.asLegal lf J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Transfer.Prog.plot_read
      ((ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (Transfer.Prog.plot_push
      ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type u_1) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal lK J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
      (legal_ieval_const r J_1) (plot_id J_1))))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ i => i ∈ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type u_1) (fun ρ =>
      Finset ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type u_1) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal lK J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))
      (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type u_1) × FMeasure ρ.2) (fun ρ => Finset ρ.1.2) (fun ρ => FMeasure.supp ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type u_1) (fun ρ => FMeasure ρ.2)
      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type u_1) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal lK J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app
      (Plot.asLegal lμ J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))))) ‹Plot x_1›)))
      (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_readType ((ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop)
      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type u_1) (legal_auto Transfer.Prog.empty J) (Plot.app (Plot.asLegal lK J) ‹Plot x›)) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ρ.1.2 → Prop)
      (fun ρ i => i ∈ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type u_1) (legal_auto Transfer.Prog.empty J) (Plot.app (Plot.asLegal lK J) ‹Plot x›))
      (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type u_1) × FMeasure ρ.2) (fun ρ => Finset ρ.1.2) (fun ρ => FMeasure.supp ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type u_1) (fun ρ => FMeasure ρ.2)
      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type u_1) (legal_auto Transfer.Prog.empty J) (Plot.app (Plot.asLegal lK J) ‹Plot x›)) (Plot.app (Plot.asLegal lμ J) ‹Plot x›)))))))
  apply plot_iff_legal.mpr (legal_of_approx (fun i => heval (μ i) (pad (μ i) (g i))) (by exact fun I => @plot_fun.{4, 0, 4, 1} I (fun i => Obj.El.{3} ↑P) (fun i x => Obj.El.{0} (fixed.{0} Real)) (internalSpace.{4} Dyn.{3})
                                                                                           (internalSpace.{1} Dyn.{0}) (fun i => instLawElInternalSpaceDyn.{3} ↑P) (fun i x => instLawElInternalSpaceDyn.{0} (fixed.{0} Real)) (fun i i_1 =>
                                                                                           @heval.{u_1} (K i_1) (μ i_1) (@ieval.{u_1, 0} (K i_1) (fixed.{0} Real) (@pad.{u_1} (K i_1) (μ i_1) (g i_1)))) fun J r x a => @plot_heval.{u_1} J
                                                                                           (fun i => K (x i)) (fun i => μ (x i)) (fun i => ‹∀ (i : Obj.El.{3} ↑P), @SlimSupport.{u_1} (K i) (μ i)› (x i)) (fun i => @ieval.{u_1, 0} (K (x i))
                                                                                           (fixed.{0} Real) (@pad.{u_1} (K (x i)) (μ (x i)) (g (x i)))) (@Plot.app.{4, u_1 + 1, 4, u_1 + 2} J (fun i => Obj.El.{3} ↑P) (fun i x => Obj.{u_1})
                                                                                           (internalSpace.{4} Dyn.{3}) (internalSpace.{u_1 + 2} Dyn.{u_1 + 1}) (fun i => instLawElInternalSpaceDyn.{3} ↑P) (fun i x =>
                                                                                           instLawElInternalSpaceDyn.{u_1 + 1} (@GermKit.U.standard.{u_1 + 2} (Type (u_1 + 1)) (Type u_1))) (fun x => K) (@Plot.asLegal.{u_1 + 1, u_1 + 2} P
                                                                                           (fun i => Obj.{u_1}) (internalSpace.{u_1 + 2} Dyn.{u_1 + 1}) (fun i => instLawElInternalSpaceDyn.{u_1 + 1} (@GermKit.U.standard.{u_1 + 2} (Type
                                                                                           (u_1 + 1)) (Type u_1))) K lK J) (fun i => x i) ‹@Plot.{4, 4} J (fun i => Obj.El.{3} ↑P) (internalSpace.{4} Dyn.{3}) (fun i =>
                                                                                           instLawElInternalSpaceDyn.{3} ↑P) x›) (@Plot.app.{4, u_1, 4, u_1 + 1} J (fun i => Obj.El.{3} ↑P) (fun i x => Obj.El.{u_1} (HMeasure.{u_1} (K x)))
                                                                                           (internalSpace.{4} Dyn.{3}) (internalSpace.{u_1 + 1} Dyn.{u_1}) (fun i => instLawElInternalSpaceDyn.{3} ↑P) (fun i x =>
                                                                                           instLawElInternalSpaceDyn.{u_1} (HMeasure.{u_1} (K x))) (fun x => μ) (@Plot.asLegal.{u_1, u_1 + 1} P (fun i => Obj.El.{u_1} (HMeasure.{u_1} (K i)))
                                                                                           (internalSpace.{u_1 + 1} Dyn.{u_1}) (fun i => instLawElInternalSpaceDyn.{u_1} (HMeasure.{u_1} (K i))) μ lμ J) (fun i => x i) ‹@Plot.{4, 4} J
                                                                                           (fun i => Obj.El.{3} ↑P) (internalSpace.{4} Dyn.{3}) (fun i => instLawElInternalSpaceDyn.{3} ↑P) x›) (@Plot.app.{u_1 + 1, u_1, u_1 + 1, u_1 + 1} J
    (fun i => Obj.El.{u_1} (Arr.{u_1, 0} (K (x i)) (fixed.{0} Real))) (fun i x_1 => Obj.El.{u_1} (K (x i)) → Obj.El.{0} (fixed.{0} Real)) (internalSpace.{u_1 + 1} Dyn.{u_1}) (Space.hom.{u_1 + 1, 1} (internalSpace.{u_1 + 1} Dyn.{u_1})
    (internalSpace.{1} Dyn.{0})) (fun i => instLawElInternalSpaceDyn.{u_1} (Arr.{u_1, 0} (K (x i)) (fixed.{0} Real))) (fun i x_1 => @instLawForallHom.{u_1 + 1, 0, u_1 + 1, 1} (Obj.El.{u_1} (K (x i))) (fun x => Obj.El.{0} (fixed.{0} Real))
    (internalSpace.{u_1 + 1} Dyn.{u_1}) (internalSpace.{1} Dyn.{0}) (instLawElInternalSpaceDyn.{u_1} (K (x i))) fun x => instLawElInternalSpaceDyn.{0} (fixed.{0} Real)) (fun i => @ieval.{u_1, 0} (K (x i)) (fixed.{0} Real))
    (@Plot.app.{2, u_1, 2, u_1 + 1} J (fun i => Obj.{0}) (fun i x_1 => Obj.El.{u_1} (Arr.{u_1, 0} (K (x i)) x_1) → Obj.El.{u_1} (K (x i)) → Obj.El.{0} x_1) (internalSpace.{2} Dyn.{1})
    (Space.hom.{u_1 + 1, u_1 + 1} (internalSpace.{u_1 + 1} Dyn.{u_1}) (Space.hom.{u_1 + 1, 1} (internalSpace.{u_1 + 1} Dyn.{u_1}) (internalSpace.{1} Dyn.{0}))) (fun i => instLawElInternalSpaceDyn.{1} (@GermKit.U.standard.{2} (Type 1) Type))
    (fun i x_1 => @instLawForallHom.{u_1 + 1, u_1, u_1 + 1, u_1 + 1} (Obj.El.{u_1} (Arr.{u_1, 0} (K (x i)) x_1)) (fun f => Obj.El.{u_1} (K (x i)) → Obj.El.{0} x_1) (internalSpace.{u_1 + 1} Dyn.{u_1})
    (Space.hom.{u_1 + 1, 1} (internalSpace.{u_1 + 1} Dyn.{u_1}) (internalSpace.{1} Dyn.{0})) (instLawElInternalSpaceDyn.{u_1} (Arr.{u_1, 0} (K (x i)) x_1)) fun x_2 => (fun i x_3 => @instLawForallHom.{u_1 + 1, 0, u_1 + 1, 1} (Obj.El.{u_1} (K
    (x i))) (fun x => Obj.El.{0} x_3) (internalSpace.{u_1 + 1} Dyn.{u_1}) (internalSpace.{1} Dyn.{0}) ((fun i => instLawElInternalSpaceDyn.{u_1} (K (x i))) i) fun x => instLawElInternalSpaceDyn.{0} x_3) i x_1) (fun i B => @ieval.{u_1, 0} (K
    (x i)) B) (@Plot.app.{u_1 + 2, max 1 u_1, u_1 + 2, max 2 (u_1 + 1)} J (fun i => Obj.{u_1}) (fun i x => (B : Obj.{0}) → Obj.El.{u_1} (Arr.{u_1, 0} x B) → Obj.El.{u_1} x → Obj.El.{0} B) (internalSpace.{u_1 + 2} Dyn.{u_1 + 1})
    (Space.hom.{2, u_1 + 1} (internalSpace.{2} Dyn.{1}) (Space.hom.{u_1 + 1, u_1 + 1} (internalSpace.{u_1 + 1} Dyn.{u_1}) (Space.hom.{u_1 + 1, 1} (internalSpace.{u_1 + 1} Dyn.{u_1}) (internalSpace.{1} Dyn.{0})))) (fun i =>
    instLawElInternalSpaceDyn.{u_1 + 1} (@GermKit.U.standard.{u_1 + 2} (Type (u_1 + 1)) (Type u_1))) (fun i x => @instLawForallHom.{2, u_1, 2, u_1 + 1} Obj.{0} (fun B => Obj.El.{u_1} (Arr.{u_1, 0} x B) → Obj.El.{u_1} x → Obj.El.{0} B)
    (internalSpace.{2} Dyn.{1}) (Space.hom.{u_1 + 1, u_1 + 1} (internalSpace.{u_1 + 1} Dyn.{u_1}) (Space.hom.{u_1 + 1, 1} (internalSpace.{u_1 + 1} Dyn.{u_1}) (internalSpace.{1} Dyn.{0})))
    (instLawElInternalSpaceDyn.{1} (@GermKit.U.standard.{2} (Type 1) Type)) fun x_1 => @instLawForallHom.{u_1 + 1, u_1, u_1 + 1, u_1 + 1} (Obj.El.{u_1} (Arr.{u_1, 0} x x_1)) (fun f => Obj.El.{u_1} x → Obj.El.{0} x_1)
    (internalSpace.{u_1 + 1} Dyn.{u_1}) (Space.hom.{u_1 + 1, 1} (internalSpace.{u_1 + 1} Dyn.{u_1}) (internalSpace.{1} Dyn.{0})) (instLawElInternalSpaceDyn.{u_1} (Arr.{u_1, 0} x x_1)) fun x_2 => (fun x x_3 =>
    @instLawForallHom.{u_1 + 1, 0, u_1 + 1, 1} (Obj.El.{u_1} x) (fun x => Obj.El.{0} x_3) (internalSpace.{u_1 + 1} Dyn.{u_1}) (internalSpace.{1} Dyn.{0}) (instLawElInternalSpaceDyn.{u_1} x) fun x => instLawElInternalSpaceDyn.{0} x_3) x x_1)
    (fun x A B => @ieval.{u_1, 0} A B) (legal_ieval.{u_1, 0} J) (fun i => K (x i)) (@Plot.app.{4, u_1 + 1, 4, u_1 + 2} J (fun i => Obj.El.{3} ↑P) (fun i x => Obj.{u_1}) (internalSpace.{4} Dyn.{3}) (internalSpace.{u_1 + 2} Dyn.{u_1 + 1})
    (fun i => instLawElInternalSpaceDyn.{3} ↑P) (fun i x => instLawElInternalSpaceDyn.{u_1 + 1} (@GermKit.U.standard.{u_1 + 2} (Type (u_1 + 1)) (Type u_1))) (fun x => K) (@Plot.asLegal.{u_1 + 1, u_1 + 2} P (fun i => Obj.{u_1})
    (internalSpace.{u_1 + 2} Dyn.{u_1 + 1}) (fun i => instLawElInternalSpaceDyn.{u_1 + 1} (@GermKit.U.standard.{u_1 + 2} (Type (u_1 + 1)) (Type u_1))) K lK J) (fun i => x i) ‹@Plot.{4, 4} J (fun i => Obj.El.{3} ↑P)
    (internalSpace.{4} Dyn.{3}) (fun i => instLawElInternalSpaceDyn.{3} ↑P) x›)) (fun i => fixed.{0} Real) (@legal_auto.{2, 2} (Obj.El.{1} (@GermKit.U.standard.{2} (Type 1) Type)) (internalSpace.{2} Dyn.{1})
    (instLawElInternalSpaceDyn.{1} (@GermKit.U.standard.{2} (Type 1) Type)) (instAllLegalEl.{1} (@GermKit.U.standard.{2} (Type 1) Type)) (fixed.{0} Real) J)) (fun i => @pad.{u_1} (K (x i)) (μ (x i)) (g (x i)))
    (@Transfer.Prog.plot_read.{u_1 + 1, u_1} J (@Sigma.{u_1 + 1, u_1} (@Sigma.{u_1 + 1, u_1} (@Sigma.{0, u_1 + 1} PUnit.{1} fun ρ => Type u_1) fun ρ => FMeasure.{u_1} ρ.2) fun ρ => ↥(@FMeasure.supp.{u_1} ρ.1.2 ρ.2) → Real) (fun ρ =>
    ρ.1.1.2 → Real) (fun ρ i => @dite.{1} Real (@Membership.mem.{u_1, u_1} ρ.1.1.2 (Finset.{u_1} ρ.1.1.2) (@SetLike.instMembership.{u_1, u_1} (Finset.{u_1} ρ.1.1.2) ρ.1.1.2 (@Finset.instSetLike.{u_1} ρ.1.1.2))
    (@FMeasure.supp.{u_1} ρ.1.1.2 ρ.1.2) i) (@Finset.decidableMem.{u_1} ρ.1.1.2 (fun a b => Classical.propDecidable (@Eq.{u_1 + 1} ρ.1.1.2 a b)) i (@FMeasure.supp.{u_1} ρ.1.1.2 ρ.1.2)) (fun h => ρ.2 (@Subtype.mk.{u_1 + 1} ρ.1.1.2 (fun i =>
    @Membership.mem.{u_1, u_1} ρ.1.1.2 (Finset.{u_1} ρ.1.1.2) (@SetLike.instMembership.{u_1, u_1} (Finset.{u_1} ρ.1.1.2) ρ.1.1.2 (@Finset.instSetLike.{u_1} ρ.1.1.2)) (@FMeasure.supp.{u_1} ρ.1.1.2 ρ.1.2) i) i h)) fun h =>
    @OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (fun i => Transfer.Prog.push.{u_1 + 1, u_1} (@Sigma.{u_1 + 1, u_1} (@Sigma.{0, u_1 + 1} PUnit.{1} fun ρ => Type u_1) fun ρ => FMeasure.{u_1} ρ.2) (fun ρ =>
    ↥(@FMeasure.supp.{u_1} ρ.1.2 ρ.2) → Real) (Arr.{u_1, 0} (@SupportObj.{u_1} (K (x i)) (μ (x i))) (fixed.{0} Real)) (Transfer.Prog.push.{u_1 + 1, u_1} (@Sigma.{0, u_1 + 1} PUnit.{1} fun ρ => Type u_1) (fun ρ => FMeasure.{u_1} ρ.2)
    (HMeasure.{u_1} (K (x i))) (Transfer.Prog.push.{0, u_1 + 1} PUnit.{1} (fun ρ => Type u_1) (@GermKit.U.standard.{u_1 + 2} (Type (u_1 + 1)) (Type u_1)) Transfer.Prog.empty (K (x i))) (μ (x i))) (g (x i))) (fun i => Arr.{u_1, 0} (K (x i))
    (fixed.{0} Real)) (fun i => @pad._proof_1.{u_1} (K (x i)) (μ (x i)) (g (x i))) (@Transfer.Prog.plot_push.{u_1 + 1, u_1} J (@Sigma.{u_1 + 1, u_1} (@Sigma.{0, u_1 + 1} PUnit.{1} fun ρ => Type u_1) fun ρ => FMeasure.{u_1} ρ.2) (fun ρ =>
    ↥(@FMeasure.supp.{u_1} ρ.1.2 ρ.2) → Real) (fun i => Arr.{u_1, 0} (@SupportObj.{u_1} (K (x i)) (μ (x i))) (fixed.{0} Real)) (fun i => Transfer.Prog.push.{u_1 + 1, u_1} (@Sigma.{0, u_1 + 1} PUnit.{1} fun ρ => Type u_1) (fun ρ =>
    FMeasure.{u_1} ρ.2) (HMeasure.{u_1} (K (x i))) (Transfer.Prog.push.{0, u_1 + 1} PUnit.{1} (fun ρ => Type u_1) (@GermKit.U.standard.{u_1 + 2} (Type (u_1 + 1)) (Type u_1)) Transfer.Prog.empty (K (x i))) (μ (x i))) (fun i => g (x i))
    (@Transfer.Prog.plot_push.{u_1 + 1, u_1} J (@Sigma.{0, u_1 + 1} PUnit.{1} fun ρ => Type u_1) (fun ρ => FMeasure.{u_1} ρ.2) (fun i => HMeasure.{u_1} (K (x i))) (fun i => Transfer.Prog.push.{0, u_1 + 1} PUnit.{1} (fun ρ => Type u_1)
    (@GermKit.U.standard.{u_1 + 2} (Type (u_1 + 1)) (Type u_1)) Transfer.Prog.empty (K (x i))) (fun i => μ (x i)) (@Transfer.Prog.plot_push.{0, u_1 + 1} J PUnit.{1} (fun ρ => Type u_1) (fun i => @GermKit.U.standard.{u_1 + 2} (Type
    (u_1 + 1)) (Type u_1)) (fun i => Transfer.Prog.empty) (fun i => K (x i)) (@legal_auto.{1, 1} (Obj.El.{0} (fixed.{0} (Option.{0} Unit))) (internalSpace.{1} Dyn.{0}) (instLawElInternalSpaceDyn.{0} (fixed.{0} (Option.{0} Unit)))
    (instAllLegalEl.{0} (fixed.{0} (Option.{0} Unit))) Transfer.Prog.empty J) (@Plot.app.{4, u_1 + 1, 4, u_1 + 2} J (fun i => Obj.El.{3} ↑P) (fun i x => Obj.{u_1}) (internalSpace.{4} Dyn.{3}) (internalSpace.{u_1 + 2} Dyn.{u_1 + 1})
    (fun i => instLawElInternalSpaceDyn.{3} ↑P) (fun i x => instLawElInternalSpaceDyn.{u_1 + 1} (@GermKit.U.standard.{u_1 + 2} (Type (u_1 + 1)) (Type u_1))) (fun x => K) (@Plot.asLegal.{u_1 + 1, u_1 + 2} P (fun i => Obj.{u_1})
    (internalSpace.{u_1 + 2} Dyn.{u_1 + 1}) (fun i => instLawElInternalSpaceDyn.{u_1 + 1} (@GermKit.U.standard.{u_1 + 2} (Type (u_1 + 1)) (Type u_1))) K lK J) (fun i => x i) ‹@Plot.{4, 4} J (fun i => Obj.El.{3} ↑P)
    (internalSpace.{4} Dyn.{3}) (fun i => instLawElInternalSpaceDyn.{3} ↑P) x›)) (@Plot.app.{4, u_1, 4, u_1 + 1} J (fun i => Obj.El.{3} ↑P) (fun i x => Obj.El.{u_1} (HMeasure.{u_1} (K x))) (internalSpace.{4} Dyn.{3})
    (internalSpace.{u_1 + 1} Dyn.{u_1}) (fun i => instLawElInternalSpaceDyn.{3} ↑P) (fun i x => instLawElInternalSpaceDyn.{u_1} (HMeasure.{u_1} (K x))) (fun x => μ) (@Plot.asLegal.{u_1, u_1 + 1} P (fun i =>
    Obj.El.{u_1} (HMeasure.{u_1} (K i))) (internalSpace.{u_1 + 1} Dyn.{u_1}) (fun i => instLawElInternalSpaceDyn.{u_1} (HMeasure.{u_1} (K i))) μ lμ J) (fun i => x i) ‹@Plot.{4, 4} J (fun i => Obj.El.{3} ↑P) (internalSpace.{4} Dyn.{3})
    (fun i => instLawElInternalSpaceDyn.{3} ↑P) x›)) (@Plot.app.{4, u_1, 4, u_1 + 1} J (fun i => Obj.El.{3} ↑P) (fun i x => Obj.El.{u_1} (Arr.{u_1, 0} (@SupportObj.{u_1} (K x) (μ x)) (fixed.{0} Real))) (internalSpace.{4} Dyn.{3})
    (internalSpace.{u_1 + 1} Dyn.{u_1}) (fun i => instLawElInternalSpaceDyn.{3} ↑P) (fun i x => instLawElInternalSpaceDyn.{u_1} (Arr.{u_1, 0} (@SupportObj.{u_1} (K x) (μ x)) (fixed.{0} Real))) (fun x => g) (hg J) (fun i =>
    x i) ‹@Plot.{4, 4} J (fun i => Obj.El.{3} ↑P) (internalSpace.{4} Dyn.{3}) (fun i => instLawElInternalSpaceDyn.{3} ↑P) x›))))) ?_)
  intro i
  apply reval_approx_on (μ i) (by exact fun I => legal_ieval_const (pad (μ i) (g i)) I)
  intro x hx
  have e := HFinset.mem_pred.mpr hx
  rw [pad_apply _ _ _ e]
  simpa only [ival_isub] using h i (isub x e)

theorem Legal.approxRes_on (μ : HMeasure I) [SlimSupport μ] {f : I → G.R} (hf : Legal f) :
    ∃ g : I ⟶ᵢ ℝˢ, ∀ x ∈ supp μ, g x =ₐ[G.v] (f x).val := by
  have : Testable (SupportObj μ) := SlimSupport.test
  obtain ⟨g,h⟩ := Legal.approxRes (f := fun x : SupportObj μ => f (ival x)) (by exact fun I_1 => plot_fun fun J r x a => Plot.app (hf J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ =>
    ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Prop) (IPred I)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (HFinset.pred (supp μ))) J) ‹Plot x›)))
  refine ⟨pad μ g, fun x hx => ?_⟩
  have e := HFinset.mem_pred.mpr hx
  rw [pad_apply _ _ _ e]
  simpa only [ival_isub] using h (isub x e)

section

variable (μ : HMeasure I) [SlimSupport μ] [G.ModMass μ] {f g : I → G.R}

theorem reval_mono_on (hf : Legal f) (hg : Legal g) (h : ∀ i ∈ supp μ, f i ≤ g i) :
    reval μ f ≤ reval μ g := by
  obtain ⟨a,ha⟩ := hf.approxRes_on μ
  obtain ⟨b,hb⟩ := hg.approxRes_on μ
  have s := reval_approx_on μ (by exact fun I_1 => legal_ieval_const a I_1) ha
  have t := reval_approx_on μ (by exact fun I_1 => legal_ieval_const b I_1) hb
  have u := heval_ale μ (f:=a) (g:=b) (G.mod_mass μ) (by exact fun I_1 => legal_ieval_const a I_1) (by exact fun I_1 => legal_ieval_const b I_1)
    (fun i hi => by (set_option backward.isDefEq.respectTransparency false in
                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                     let q4 := Tropic.Step.one q3
                     have q5 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) q4 (ieval b i - Scale.R.val (g i))) (@Iff.refl _) (hb _ hi)
                     let q7 := ieval a i - ieval b i
                     let q8 := max q7 0
                     let q9 := Tropic.Step.zero q3
                     let q10 := Tropic.Op.sub q3 q8 q9
                     let q11 : (Tropic.Basis q3) := { base := 25, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => ieval b i - Scale.R.val (g i)) (Tropic.fork q3 1 (fun h => q4) fun h => q8)) (Tropic.fork q3 3 (fun h =>
                                                        q10) (Tropic.fork q3 4 (fun h => q7) fun h => ieval b i))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => ieval a i) (Tropic.fork q3 7 (fun h => Tropic.Op.sub q3 q8 q7) fun h => q9))
                       (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => Tropic.Op.sub q3 (Scale.R.val (f i)) (Scale.R.val (g i))) fun h => Scale.R.val (g i)) (Tropic.fork q3 11 (fun h => Scale.R.val (f i)) fun h => ieval a i - Scale.R.val
                       (f i)))) }
                     have q12 := Tropic.spot_intro q3 q11 7 (Tropic.Op.sub q3 q8 q7) 25 rfl rfl
                     have q13 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q3 q11 4 q7 25 rfl rfl) _ _ (Tropic.spot_intro q3 q11 2 q8 25 rfl rfl) (Tropic.Op.subRow q3 q8 q7)
                     have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q11 3 q10 25 rfl rfl) _ _ (Tropic.spot_intro q3 q11 8 q9 25 rfl rfl) _ _ (Tropic.spot_intro q3 q11 2 q8 25 rfl rfl) (Tropic.Op.subRow q3 q8 q9)
                     have q15 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.rzNeg _ _ _ q14)
                     have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ q7 _ (@Tropic.spot_intro q3 _ 4 q7 25 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 5 _ 25 rfl rfl) _ _
                       (@Tropic.spot_intro q3 _ 6 _ 25 rfl rfl) (@Tropic.Op.subRow q3 _ _))) _ q15
                     have q17 := Tropic.spot_intro q3 q11 9 (Tropic.Op.sub q3 (Scale.R.val (f i)) (Scale.R.val (g i))) 25 rfl rfl
                     have q18 := Tropic.spot_intro q3 q11 10 (Scale.R.val (g i)) 25 rfl rfl
                     have q19 := Tropic.spot_intro q3 q11 11 (Scale.R.val (f i)) 25 rfl rfl
                     have q20 := Tropic.Op.subRow q3 (Scale.R.val (f i)) (Scale.R.val (g i))
                     have q21 := Tropic.spot_intro q3 q11 12 (ieval a i - Scale.R.val (f i)) 25 rfl rfl
                     have q22 := Tropic.spot_intro q3 q11 6 (ieval a i) 25 rfl rfl
                     have q23 := Tropic.Op.subRow q3 (ieval a i) (Scale.R.val (f i))
                     have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q21 _ _ q19 _ _ q22 q23) _ (@Tropic.Lin.rzNeg q3 q11 _ (@Tropic.Lin.radd q3 q11 _ _ (@Tropic.spot_intro q3 q11 0 _ 25 rfl rfl) _ _ q18 _ _
                       (@Tropic.spot_intro q3 q11 5 _ 25 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
                     have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ q19 q20) _ q24
                     have q26 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q25)
                     have q27 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q9)
                     have q28 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q3 q11 8 q9 25 rfl rfl) q27
                     let q31 := Tropic.Step.two q3
                     have q35 := Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q3 q11 8 q9 25 rfl rfl) rfl
                     have q39 := Tropic.checked q3 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 2)) 1))) 25 rfl rfl
                     have q46 := Tropic.Op.leSub q3 (Scale.R.val (f i)) (Scale.R.val (g i))
                     have q47 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (Scale.R.val (f i)) (Scale.R.val (g i)))) q46 (Iff.mp (@RTrop.le G (f i) (g i)) (h _ hi))
                     have q49 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) q4 (ieval a i - Scale.R.val (f i))) (@Iff.refl _) (ha _ hi)
                     have q56 := Tropic.spot_intro q3 q11 0 (ieval b i - Scale.R.val (g i)) 25 rfl rfl
                     have q68 := Tropic.checked q3 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 25 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))))) 25 rfl rfl
                     have q70 := fun (q1 : ¬AlmostLE (Scale.v G) (ieval a i) (ieval b i)) => have q33 := (fun (q32 : ¬Tropic.Cmp q3 (Scale.v G) q4 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q32) :); have q34 := (Tropic.Step.cmp_link _ _ _ _
                       (Classical.byContradiction q33) (Tropic.Step.cmp_z _ _ _ _ q5) :); have q41 := (fun (q30 : ¬Tropic.Cmp q3 q31 q8 q10) => have q36 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                       (Tropic.spot_intro q3 q11 3 q10 25 rfl rfl) q30 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q35 (Tropic.Pack.spot (Nat.pow 25 3)) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _
                       (@Tropic.Lin.ofZero q3 q11 _ q8 _ (Tropic.Lin.rzNeg _ _ _ q14)) _ q37 :); (Tropic.Lin.finish q3 q11 false q8 false (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q3 q11 2 q8 25 rfl rfl) (Tropic.Pack.plus
                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 3)))) q38 0 q39 q34 :) :); have q43 := (fun (q29 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q8 q7)) => Tropic.Step.cmp_link _ _ _ _
                       (Classical.byContradiction q41) q34 (Tropic.Op.maxComp q3 q7 q9 q29) :); have q44 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q43) :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                       (Nat.pow 25 8)) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q12 q44) :); have q50 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q34 :);
                       have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q11 1 q4 25 rfl rfl) _ _ (Tropic.spot_intro q3 q11 2 q8 25 rfl rfl) (Classical.byContradiction q33) (Tropic.Step.cmp_z _ _ _ _ q5) (Tropic.Mag.rootMark q3
                       (Scale.v G)) :); have q55 := (fun (q48 : Tropic.Promo q3 true q10 (ieval a i - Scale.R.val (f i))) => have q51 := (Tropic.Step.cmp_link _ q31 _ _ (Tropic.Step.promo_cmp _ _ _ _ q48) q50 :);
                       have q53 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.plus q3 q11 _ _ (@Tropic.Mag.weak q3 q11 _ q31 q8 _ (Tropic.spot_intro q3 q11 2 q8 25 rfl rfl) q10 _ (Tropic.spot_intro q3 q11 3 q10 25 rfl rfl)
                       (Classical.byContradiction q41) q34 (@Tropic.Mag.twoMark q3 _)) _ (@Tropic.Mag.weak q3 q11 _ q31 q10 _ (Tropic.spot_intro q3 q11 3 q10 25 rfl rfl) _ _ q21 (Tropic.Step.promo_cmp _ _ _ _ q48) q50
                       (@Tropic.Mag.twoMark q3 _))) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q3 q11 1 q4 25 rfl rfl) q49 q51 _ q53 (@Tropic.checked q3 q11 _ 25 rfl rfl) :);
                       (Tropic.Mag.finish _ _ q54 :) :); have q63 := (fun (q60 : Tropic.Good q3 true true q10) => have q61 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q3 q7 q9) q60 :); (Tropic.Step.cmp_link _ _ _ _
                       (Classical.byContradiction q41) q34 q61 :) :); have q65 := (fun (q6 : ¬Tropic.Promo q3 false q10 (ieval b i - Scale.R.val (g i))) => have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 25 12))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q21 q55) (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q56 q6) :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 25 9))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q17 q47) _ q57 :); have q59 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q26 _ q45) _ q58 :); (Tropic.Lin.finish q3 q11 true q10 true (Tropic.Pack.spot
                       (Nat.pow 25 3)) (@Tropic.spot_intro q3 _ 3 q10 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot
                       (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 25 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))
                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.swap (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.spot
                       (Nat.pow 25 0))))) q59 0 (@Tropic.checked q3 q11 _ 25 rfl rfl) q63 :) :); have q66 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q65) :); have q67 := (Tropic.Mag.plus _ _ _ _ q52 _
                       (@Tropic.Mag.plus q3 q11 _ _ (@Tropic.Mag.weak q3 q11 _ q31 q8 _ (Tropic.spot_intro q3 q11 2 q8 25 rfl rfl) q10 _ (Tropic.spot_intro q3 q11 3 q10 25 rfl rfl) (Classical.byContradiction q41) q34
                       (@Tropic.Mag.twoMark q3 _)) _ (@Tropic.Mag.weak q3 q11 _ q31 q10 _ (Tropic.spot_intro q3 q11 3 q10 25 rfl rfl) _ _ q56 q66 q50 (@Tropic.Mag.twoMark q3 _))) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ q56 _ _
                       (Tropic.spot_intro q3 q11 1 q4 25 rfl rfl) q5 (Tropic.Step.cmp_link _ q31 _ _ q66 q50) _ q67 q68 :); (Tropic.Mag.finish _ _ q69 :)
                     exact Classical.byContradiction q70))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Scale.R.val (reval μ f)
   let q6 := Scale.R.val (reval μ g)
   let q7 := Tropic.Op.sub q4 q5 q6
   let q8 := heval μ (ieval a)
   let q9 := heval μ (ieval b)
   let q10 := q8 - q9
   let q11 := max q10 0
   let q12 := Tropic.Step.one q4
   let q13 := q8 - q5
   let q14 : (Tropic.Basis q4) := { base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q11) fun h => q12) (Tropic.fork q4 2 (fun h => q7) (Tropic.fork q4 3 (fun h => q6) fun h => q5))) (Tropic.fork q4 7
     (Tropic.fork q4 5 (fun h => q13) (Tropic.fork q4 6 (fun h => q8) fun h => q9 - q6)) (Tropic.fork q4 8 (fun h => q9) (Tropic.fork q4 9 (fun h => q10) fun h => Tropic.Op.sub q4 q11 q10))) }
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 2 q7 21 rfl rfl) _ _ (Tropic.spot_intro q4 q14 3 q6 21 rfl rfl) _ _ (Tropic.spot_intro q4 q14 4 q5 21 rfl rfl) (Tropic.Op.subRow q4 q5 q6)
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 5 q13 21 rfl rfl) _ _ (Tropic.spot_intro q4 q14 4 q5 21 rfl rfl) _ _ (Tropic.spot_intro q4 q14 6 q8 21 rfl rfl) (Tropic.Op.subRow q4 q8 q5)
   have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ (Tropic.Lin.rzNeg _ _ _ q16)
   have q18 := Tropic.Lin.radd q4 q14 q10 (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.spot_intro q4 q14 9 q10 21 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.spot_intro q4 q14 8 q9 21 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 21 6))
     (Tropic.spot_intro q4 q14 6 q8 21 rfl rfl) (Tropic.Op.subRow q4 q8 q9)
   have q19 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 10 _ 21 rfl rfl) q10 _ (Tropic.spot_intro q4 q14 9 q10 21 rfl rfl) q11 _ (@Tropic.spot_intro q4 q14 0 q11 21 rfl rfl)
     (@Tropic.Op.subRow q4 q11 q10))
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 7 _ 21 rfl rfl) q6 _ (Tropic.spot_intro q4 q14 3 q6 21 rfl rfl) q9 _ (@Tropic.spot_intro q4 q14 8 q9 21 rfl rfl) (@Tropic.Op.subRow q4 q9 q6)) _
     (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
   have q21 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q20)
   let q27 := Tropic.Step.two q4
   have q38 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q12 q11) (@Iff.refl _) u
   have q41 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q12 q13) (@Iff.refl _) s
   have q42 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) 21 rfl rfl
   have q52 := Tropic.spot_intro q4 q14 10 (Tropic.Op.sub q4 q11 q10) 21 rfl rfl
   have q53 := Tropic.Lin.ofGood _ _ true q7 false _ _ q52 (Tropic.Op.maxX q4 q10 (Tropic.Step.zero q4))
   have q63 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) 21 rfl rfl
   have q65 := fun (q1 : ¬reval μ f ≤ reval μ g) => have q26 := (fun (q23 : Tropic.Good q4 false false q7) => have q24 := (@Iff.mpr _ (Tropic.Good q4 true true q7) (Tropic.Op.leSub q4 q5 q6) (Tropic.Step.of_zero _ _ true q23) :);
     have q25 := (Iff.mpr (@RTrop.le G (reval μ f) (reval μ g)) q24 :); (q1 q25 :) :); have q34 := (fun (q30 : q5 = q6) => have q31 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q5 q6) q30) :); have q32 := (@Iff.mpr _
     (Tropic.Good q4 true true q7) (Tropic.Op.leSub q4 q5 q6) q31 :); have q33 := (Iff.mpr (@RTrop.le G (reval μ f) (reval μ g)) q32 :); (q1 q33 :) :); have q35 := (Tropic.Op.impApp _ _ (@Scale.R.gap G (reval μ f) (reval μ g)) (Iff.mpr
     (Iff.refl (¬q5 = q6)) q34) :); have q37 := (fun (q29 : ¬Tropic.Cmp q4 (Scale.v G) q12 q7) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q5 - q6)) (@Iff.refl _) q35 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q14 1 q12 21 rfl rfl) _ _ (Tropic.spot_intro q4 q14 2 q7 21 rfl rfl) (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q44 := (fun
     (q22 : Tropic.Promo q4 false q7 q13) => have q28 := (Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.promo_cmp _ _ _ _ q22) q26 :); have q40 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q4 q14 2 q7 21 rfl rfl) _ _
     (Tropic.spot_intro q4 q14 5 q13 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q22) q26 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 5 q13 21 rfl rfl) _ _
     (Tropic.spot_intro q4 q14 1 q12 21 rfl rfl) q41 q28 _ (Tropic.Mag.plus _ _ _ _ q39 _ q40) q42 :); (Tropic.Mag.finish _ _ q43 :) :); have q45 := (Tropic.Lin.ofNotPromo q4 q14 q7 false q13 (Tropic.Pack.spot (Nat.pow 21 5))
     (Tropic.spot_intro q4 q14 5 q13 21 rfl rfl) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ _ q21 (Tropic.Pack.spot (Nat.pow 21 5)) q45 :); have q49 := (fun (q47 : Tropic.Promo q4 true q7 (q9 - q6)) =>
     have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 q14 7 _ 21 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q12 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) t) (@Tropic.Step.cmp_link q4 q27 q7 _
     (@Tropic.Step.promo_cmp q4 q7 _ _ q47) q26) _ (@Tropic.Mag.plus q4 q14 _ _ q39 _ (@Tropic.Mag.weak q4 q14 _ q27 q7 _ (Tropic.spot_intro q4 q14 2 q7 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q14 7 _ 21 rfl rfl)
     (@Tropic.Step.promo_cmp q4 q7 _ _ q47) q26 (Tropic.Mag.twoMark q4 (Scale.v G)))) (@Tropic.checked q4 q14 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q48 :) :); have q50 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q14 7
     (q9 - q6) 21 rfl rfl) q49 :); have q58 := (fun (q56 : Tropic.Good q4 true true q7) => have q57 := (Iff.mpr (@RTrop.le G (reval μ f) (reval μ g)) (@Iff.mpr _ _ (Tropic.Op.leSub q4 q5 q6) q56) :); (q1 q57 :) :); have q60 := (fun
     (q2 : ¬Tropic.Promo q4 true q7 q11) => have q51 := (Tropic.Lin.ofNotPromo q4 q14 q7 true q11 (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.spot_intro q4 q14 0 q11 21 rfl rfl) q2 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 0))) q51 (Tropic.Pack.spot (Nat.pow 21 10)) q53 :); have q55 := (Tropic.Lin.plus q4 q14 true q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) q50 (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.spot (Nat.pow 21 10))) q54 :); (Tropic.Lin.finish q4 q14 true q7 true (Tropic.Pack.spot (Nat.pow 21 2)) (@Tropic.spot_intro q4 _ 2 q7 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))))))))
     (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.spot (Nat.pow 21 10)))))
     (Tropic.Lin.plus _ _ _ _ _ q46 _ q55) 0 (@Tropic.checked q4 q14 _ 21 rfl rfl) q58 :) :); have q61 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q60) :); have q62 := (Tropic.Mag.weak _ _ _ q27 _ _
     (Tropic.spot_intro q4 q14 2 q7 21 rfl rfl) _ _ (Tropic.spot_intro q4 q14 0 q11 21 rfl rfl) q61 q26 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 0 q11 21 rfl rfl) _ _
     (Tropic.spot_intro q4 q14 1 q12 21 rfl rfl) q38 (Tropic.Step.cmp_link _ q27 _ _ q61 q26) _ (Tropic.Mag.plus _ _ _ _ q39 _ q62) q63 :); (Tropic.Mag.finish _ _ q64 :)
   exact Classical.byContradiction q65)


theorem reval_mono (hf : Legal f) (hg : Legal g) (h : ∀ i, f i ≤ g i) :
    reval μ f ≤ reval μ g := reval_mono_on μ hf hg fun i _ => h i

theorem reval_congr (hf : Legal f) (hg : Legal g) (h : ∀ i ∈ supp μ, f i = g i) :
    reval μ f = reval μ g :=
  (reval_mono_on μ hf hg fun i hi => (h i hi).le).antisymm
    (reval_mono_on μ hg hf fun i hi => (h i hi).ge)

theorem reval_const (c : G.R) : reval μ (fun _ => c) = G.res (mass μ) * c := by
  simpa only [Scale.res_val, heval_const, Scale.res_mul (G.mod_mass μ) c.mod] using
    reval_res μ (g:=fun _ => c.val) (by exact fun I_1 => @plot_fun.{u + 1, 0, u + 1, 1} I_1 (fun i => Obj.El.{u} I) (fun i x => Obj.El.{0} (fixed.{0} Real)) (internalSpace.{u + 1} Dyn.{u}) (internalSpace.{1} Dyn.{0}) (fun i =>
                                          instLawElInternalSpaceDyn.{u} I) (fun i x => instLawElInternalSpaceDyn.{0} (fixed.{0} Real)) (fun i x => @Scale.R.val G c) fun J r x a => @legal_auto.{1, 1} (Obj.El.{0} (fixed.{0} Real))
                                          (internalSpace.{1} Dyn.{0}) (instLawElInternalSpaceDyn.{0} (fixed.{0} Real)) (instAllLegalEl.{0} (fixed.{0} Real)) (@Scale.R.val G c) J) (fun _ => c.mod)

@[simp] theorem reval_zero : reval μ (fun _ => (0:G.R)) = 0 := by rw [reval_const,mul_zero]

@[simp] theorem reval_one : reval μ (fun _ => (1:G.R)) = G.res (mass μ) := by
  rw [reval_const,mul_one]

@[simp] theorem rexpect_const (P : HDist I) [SlimSupport (HDist.measure P)] (c : G.R) :
    rexpect P (fun _ => c) = c := by
  rw [rexpect, reval_const, HDist.mass_eq, Scale.res_one, one_mul]


theorem reval_add (hf : Legal f) (hg : Legal g) :
    reval μ (fun i => f i + g i) = reval μ f + reval μ g := by
  obtain ⟨a,ha⟩ := hf.approxRes_on μ
  obtain ⟨b,hb⟩ := hg.approxRes_on μ
  have t := reval_approx_on μ (f:=fun i => f i + g i) (g:=fun i => a i + b i)
    (by exact fun I_1 => plot_fun fun J r x a_1 => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (legal_ieval_const a J) ‹Plot x›)) (Plot.app (legal_ieval_const b J) ‹Plot x›))) (
                fun i hi => by (set_option backward.isDefEq.respectTransparency false in
                                let q2 := ieval a i + ieval b i
                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                let q5 := Tropic.Step.one q4
                                let q6 := ieval b i - Scale.R.val (g i)
                                have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 q6) (@Iff.refl _) (hb _ hi)
                                let q9 := Tropic.Step.two q4
                                let q10 := q2 - Scale.R.val (f i + g i)
                                let q11 := ieval a i - Scale.R.val (f i)
                                let q12 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => q10) (Tropic.fork q4 3 (fun h => ieval a i)
                                                                   fun h => ieval b i))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q2) fun h => Scale.R.val (f i)) (Tropic.fork q4 7 (fun h => Scale.R.val (g i)) (Tropic.fork q4 8
                                  (fun h => Scale.R.val (f i) + Scale.R.val (g i)) fun h => q11))) }
                                have q13 := Tropic.spot_intro q4 q12 3 (ieval a i) 19 rfl rfl
                                have q14 := Tropic.spot_intro q4 q12 4 (ieval b i) 19 rfl rfl
                                have q15 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ (Tropic.spot_intro q4 q12 5 q2 19 rfl rfl) (@Eq.refl (Hy ℝ) q2)
                                have q16 := Tropic.spot_intro q4 q12 6 (Scale.R.val (f i)) 19 rfl rfl
                                have q17 := Tropic.spot_intro q4 q12 7 (Scale.R.val (g i)) 19 rfl rfl
                                have q18 := Tropic.spot_intro q4 q12 8 (Scale.R.val (f i) + Scale.R.val (g i)) 19 rfl rfl
                                have q19 := @Eq.refl (Hy ℝ) (Scale.R.val (f i) + Scale.R.val (g i))
                                have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q18 q19)
                                have q21 := Tropic.Op.subRow q4 q2 (Scale.R.val (f i) + Scale.R.val (g i))
                                have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 2 q10 19 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro q4 q12 5 q2 19 rfl rfl) q21
                                have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 q11 _ (@Tropic.spot_intro q4 q12 9 q11 19 rfl rfl) _ _ q16 _ _ q13 (@Tropic.Op.subRow q4 _ _))) _
                                  (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 q6 _ (@Tropic.spot_intro q4 q12 0 q6 19 rfl rfl) _ _ q17 _ _ q14 (@Tropic.Op.subRow q4 _ _)))
                                have q24 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q23)
                                have q26 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 q11) (@Iff.refl _) (ha _ hi)
                                have q32 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
                                have q43 := fun (q1 : ¬AlmostEq (Scale.v G) q2 (Scale.R.val (f i + g i))) => have q28 := (fun (q27 : ¬Tropic.Cmp q4 (Scale.v G) q5 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :);
                                  have q29 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q7) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 q5 19 rfl rfl) _ _
                                  (Tropic.spot_intro q4 q12 2 q10 19 rfl rfl) (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q34 := (fun (q25 : Tropic.Cmp q4 q9 q10 q11) =>
                                  have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 2 q10 19 rfl rfl) _ _ (Tropic.spot_intro q4 q12 9 q11 19 rfl rfl) q25 q29 (Tropic.Mag.twoMark q4 (Scale.v G)) :);
                                  have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 9 q11 19 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q5 19 rfl rfl) q26 (Tropic.Step.cmp_link _ _ _ _ q25 q29) _
                                  (Tropic.Mag.plus _ _ _ _ q30 _ q31) q32 :); (Tropic.Mag.finish _ _ q33 :) :); have q35 := (Tropic.Lin.ofSmall q4 q12 false q10 false q11 (Tropic.Pack.spot (Nat.pow 19 9))
                                  (Tropic.spot_intro q4 q12 9 q11 19 rfl rfl) q34 :); have q40 := (fun (q8 : ¬Tropic.Cmp q4 q9 q10 q6) => have q36 := (Tropic.Lin.ofSmall q4 q12 false q10 false q6 (Tropic.Pack.spot (Nat.pow 19 0))
                                  (Tropic.spot_intro q4 q12 0 q6 19 rfl rfl) q8 :); have q37 := (Tropic.Lin.plus q4 q12 false q10 (Tropic.Pack.spot (Nat.pow 19 9)) q35 (Tropic.Pack.spot (Nat.pow 19 0)) q36 :);
                                  have q38 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q10 _ q24) _ q37 :); (Tropic.Lin.finish q4 q12 false q10 false (Tropic.Pack.spot (Nat.pow 19 2))
                                  (@Tropic.spot_intro q4 _ 2 q10 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot
                                  (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 19 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))))))
                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 0)))) q38 0 (@Tropic.checked q4 q12 _ 19 rfl rfl) q29 :) :); have q41 := (Tropic.Step.cmp_link _ _ _ _
                                  (Classical.byContradiction q40) q29 :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) q7 q41 _
                                  (@Tropic.Mag.plus q4 q12 _ _ q30 _ (@Tropic.Mag.weak q4 q12 _ q9 q10 _ (Tropic.spot_intro q4 q12 2 q10 19 rfl rfl) q6 _ (Tropic.spot_intro q4 q12 0 q6 19 rfl rfl) (Classical.byContradiction q40) q29
                                  (Tropic.Mag.twoMark q4 (Scale.v G)))) (@Tropic.checked q4 q12 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q42 :)
                                exact Classical.byContradiction q43))
  rw [heval_add μ (by exact fun I_1 => legal_ieval_const a I_1) (by exact fun I_1 => legal_ieval_const b I_1)] at t
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := reval μ fun i => f i + g i
   let q3 := reval μ f + reval μ g
   have q5 := fun (q4 : Probe) => @legal_ieval_const I (fixed ℝ) b q4
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.one q7
   let q9 := heval μ (ieval b) - Scale.R.val (reval μ g)
   have q10 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q9) (@Iff.refl _) (@reval_approx_on _ _ _ qi1 qi2 _ _ q5 hb)
   let q12 := Tropic.Step.two q7
   let q13 := Scale.R.val q2
   let q14 := Scale.R.val (reval μ f) + Scale.R.val (reval μ g)
   let q15 := Tropic.Op.sub q7 q13 q14
   let q16 := heval μ (ieval a) + heval μ (ieval b)
   let q17 := q16 - q13
   let q18 := heval μ (ieval a) - Scale.R.val (reval μ f)
   let q19 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q8) fun h => q15)) (Tropic.fork q7 3 (fun h => Scale.R.val (reval μ f)) (Tropic.fork q7 4
                                      (fun h => Scale.R.val (reval μ g)) fun h => q14))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q13) (Tropic.fork q7 7 (fun h => heval μ (ieval a)) fun h => heval μ (ieval b))) (Tropic.fork q7 9
     (fun h => q16) (Tropic.fork q7 10 (fun h => q17) fun h => q18))) }
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q19 2 q15 23 rfl rfl) _ _ (Tropic.spot_intro q7 q19 5 q14 23 rfl rfl) _ _ (Tropic.spot_intro q7 q19 6 q13 23 rfl rfl) (Tropic.Op.subRow q7 q13 q14)
   have q21 := Tropic.spot_intro q7 q19 7 (heval μ (ieval a)) 23 rfl rfl
   have q22 := Tropic.spot_intro q7 q19 8 (heval μ (ieval b)) 23 rfl rfl
   have q23 := Tropic.Lin.radd _ _ _ _ q21 _ _ q22 _ _ (Tropic.spot_intro q7 q19 9 q16 23 rfl rfl) (@Eq.refl (Hy ℝ) q16)
   have q24 := Tropic.Lin.rzNeg q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) q23
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 3 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 4 _ 23 rfl rfl) q14 _ (@Tropic.spot_intro q7 _ 5 q14 23 rfl rfl) rfl) _
     (Tropic.Lin.rzPlus _ _ _ q20 _ q24)
   have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q19 10 q17 23 rfl rfl) _ _ (Tropic.spot_intro q7 q19 6 q13 23 rfl rfl) _ _ (Tropic.spot_intro q7 q19 9 q16 23 rfl rfl) (Tropic.Op.subRow q7 q16 q13)
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q18 _ (@Tropic.spot_intro q7 q19 11 q18 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 3 _ 23 rfl rfl) _ _ q21 (@Tropic.Op.subRow q7 _ _))) _
     (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q9 _ (@Tropic.spot_intro q7 q19 0 q9 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 4 _ 23 rfl rfl) _ _ q22 (@Tropic.Op.subRow q7 _ _)))
   have q28 := Tropic.Lin.rzPlus _ _ _ q25 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q27)
   have q41 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q17) (@Iff.refl _) t
   have q42 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
   have q49 := fun (q48 : Probe) => @legal_ieval_const I (fixed ℝ) a q48
   have q50 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q18) (@Iff.refl _) (@reval_approx_on _ _ _ qi1 qi2 _ _ q49 ha)
   have q60 := fun (q1 : ¬q2 = q3) => have q32 := (fun (q30 : Tropic.Good q7 false false q15) => q1 (@Iff.mpr _ _ (@RTrop.eq G q2 q3) (@Iff.mpr _ _ (@Tropic.Op.eqSub q7 q13 q14) q30)) :); have q35 := (fun (q34 : q13 = Scale.R.val q3) => q1
     (@Iff.mpr _ _ (@RTrop.eq G q2 q3) q34) :); have q36 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q2 q3) (Iff.mpr (@Iff.refl _) q35) :); have q38 := (fun (q33 : ¬Tropic.Cmp q7 (Scale.v G) q8 q15) => @Iff.mp _ (¬¬Grow (Scale.v G) 1
     (q13 - Scale.R.val q3)) (@Iff.refl _) q36 (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q8 23 rfl rfl) _ _ (Tropic.spot_intro q7 q19 2 q15 23 rfl rfl)
     (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q44 := (fun (q29 : Tropic.Cmp q7 q12 q15 q17) => have q40 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q19 2 q15 23 rfl rfl) _ _ (Tropic.spot_intro q7 q19 10 q17 23 rfl rfl) q29 q32 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 10 q17 23 rfl rfl) _ _
     (Tropic.spot_intro q7 q19 1 q8 23 rfl rfl) q41 (Tropic.Step.cmp_link _ _ _ _ q29 q32) _ (Tropic.Mag.plus _ _ _ _ q39 _ q40) q42 :); (Tropic.Mag.finish _ _ q43 :) :); have q45 := (Tropic.Lin.ofSmall q7 q19 false q15 true q17
     (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q7 q19 10 q17 23 rfl rfl) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q15 _ q28) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q45 :);
     have q52 := (fun (q47 : Tropic.Cmp q7 q12 q15 q18) => have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 11 q18 23 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q8 23 rfl rfl) q50 (Tropic.Step.cmp_link _ _ _ _ q47 q32) _
     (@Tropic.Mag.plus q7 q19 _ _ q39 _ (@Tropic.Mag.weak q7 q19 _ q12 q15 _ (Tropic.spot_intro q7 q19 2 q15 23 rfl rfl) q18 _ (Tropic.spot_intro q7 q19 11 q18 23 rfl rfl) q47 q32 (Tropic.Mag.twoMark q7 (Scale.v G))))
     (@Tropic.checked q7 q19 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q51 :) :); have q53 := (Tropic.Lin.ofSmall q7 q19 false q15 false q18 (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.spot_intro q7 q19 11 q18 23 rfl rfl) q52 :);
     have q57 := (fun (q11 : ¬Tropic.Cmp q7 q12 q15 q9) => have q54 := (Tropic.Lin.ofSmall q7 q19 false q15 false q9 (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.spot_intro q7 q19 0 q9 23 rfl rfl) q11 :);
     have q55 := (Tropic.Lin.plus q7 q19 false q15 (Tropic.Pack.spot (Nat.pow 23 11)) q53 (Tropic.Pack.spot (Nat.pow 23 0)) q54 :); (Tropic.Lin.finish q7 q19 false q15 false (Tropic.Pack.spot (Nat.pow 23 2))
     (@Tropic.spot_intro q7 _ 2 q15 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11))
     (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 8)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q55) 0
     (@Tropic.checked q7 q19 _ 23 rfl rfl) q32 :) :); have q58 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) q32 :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _
     (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) q10 q58 _ (@Tropic.Mag.plus q7 q19 _ _ q39 _ (@Tropic.Mag.weak q7 q19 _ q12 q15 _ (Tropic.spot_intro q7 q19 2 q15 23 rfl rfl) q9 _ (Tropic.spot_intro q7 q19 0 q9 23 rfl rfl)
     (Classical.byContradiction q57) q32 (Tropic.Mag.twoMark q7 (Scale.v G)))) (@Tropic.checked q7 q19 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :)
   exact Classical.byContradiction q60)

theorem reval_sub (hf : Legal f) (hg : Legal g) :
    reval μ (fun i => f i - g i) = reval μ f - reval μ g := by
  rw [eq_sub_iff_add_eq, ← reval_add μ (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (hf J) ‹Plot x›)) (Plot.app (hg J) ‹Plot x›)) hg]
  simp


private theorem mulval {x y : G.R} {a b : ℝˢ}
    (h : a =ₐ[G.v] x.val) (k : b =ₐ[G.v] y.val) :
    a*b =ₐ[G.v] (x*y).val := by
  rw [Scale.R.val_mul]
  exact (h.symm.mul k.symm x.mod y.mod).symm

private theorem sqval {x : G.R} {a : ℝˢ}
    (h : a =ₐ[G.v] x.val) :
    a^2 =ₐ[G.v] (x^2).val := by
  rw [pow_two,pow_two]
  exact mulval h h

theorem reval_mul (c : G.R) (hf : Legal f) :
    reval μ (fun i => c * f i) = c * reval μ f := by
  obtain ⟨a,ha⟩ := hf.approxRes_on μ
  have t := reval_approx_on μ (f:=fun i => c * f i) (g:=fun i => c.val * a i)
    (by exact fun I_1 => plot_fun fun J r x a_1 => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto
      (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty ↑c) J) (Plot.app (legal_ieval_const a J) ‹Plot x›))) (fun i hi => mulval (.refl _) (ha i hi))
  rw [heval_mul μ _ (by exact fun I_1 => legal_ieval_const a I_1)] at t
  have a := mulval (x:=c) (.refl _) (reval_approx_on μ (by exact fun I_1 => legal_ieval_const a I_1) ha)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := reval μ fun i => c * f i
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.two q5
   let q7 := Scale.R.val q2
   let q8 := Tropic.Op.sub q5 q7 (Scale.R.val c * Scale.R.val (reval μ f))
   let q9 := Scale.R.val c * heval μ (ieval qi2)
   let q10 := Scale.R.val (c * reval μ f)
   let q11 := q9 - q10
   let q12 := Tropic.Step.one q5
   let q13 := q9 - q7
   let q14 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q11) (Tropic.fork q5 1 (fun h => q12) fun h => q8)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => Scale.R.val c * Scale.R.val (reval μ f))
     fun h => q7) (Tropic.fork q5 5 (fun h => q13) fun h => q9)) }
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 5 q13 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 6 q9 13 rfl rfl) (Tropic.Op.subRow q5 q9 q7)
   have q16 := Tropic.spot_intro q5 q14 3 (Scale.R.val c * Scale.R.val (reval μ f)) 13 rfl rfl
   have q17 := Tropic.Op.subRow q5 q9 (Scale.R.val c * Scale.R.val (reval μ f))
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 0 q11 13 rfl rfl) _ _ q16 _ _ (Tropic.spot_intro q5 q14 6 q9 13 rfl rfl) q17
   have q19 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q18)
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ q8 _ (@Tropic.spot_intro q5 _ 2 q8 13 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 3 _ 13 rfl rfl) q7 _ (@Tropic.spot_intro q5 _ 4 q7 13 rfl rfl) (@Tropic.Op.subRow q5 q7 _)) _ q19
   have q31 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q12 q11) (@Iff.refl _) a
   have q44 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
   have q46 := fun (q1 : ¬q2 = c * reval μ f) => have q24 := (fun (q22 : Tropic.Good q5 false false q8) => q1 (@Iff.mpr _ _ (@RTrop.eq G q2 _) (@Iff.mpr _ _ (@Tropic.Op.eqSub q5 q7 _) q22)) :); have q27 := (fun (q26 : q7 = q10) => q1
     (@Iff.mpr _ _ (@RTrop.eq G q2 _) q26) :); have q28 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q2 (c * reval μ f)) (Iff.mpr (@Iff.refl _) q27) :); have q30 := (fun (q25 : ¬Tropic.Cmp q5 (Scale.v G) q12 q8) => @Iff.mp _ (¬¬Grow
     (Scale.v G) 1 (q7 - q10)) (@Iff.refl _) q28 (@Iff.mpr _ _ (@Iff.refl _) q25) :); have q32 := (Tropic.Mag.weak q5 q14 (Scale.v G) (Scale.v G) q12 (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q5 q14 1 q12 13 rfl rfl) q8
     (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q5 q14 2 q8 13 rfl rfl) (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q35 := (fun (q21 : Tropic.Cmp q5 q6 q8 q13) =>
     have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 2 q8 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 5 q13 13 rfl rfl) q21 q24 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q14 5 q13 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q12 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) t) (Tropic.Step.cmp_link _ _ _ _ q21 q24) _ (Tropic.Mag.plus _ _ _ _ q32 _ q33)
     (@Tropic.checked q5 q14 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q34 :) :); have q36 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q14 5 q13 13 rfl rfl) q35 :); have q41 := (fun (q3 : ¬Tropic.Cmp q5 q6 q8 q11) =>
     have q37 := (Tropic.Lin.ofSmall q5 q14 false q8 false q11 (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q5 q14 0 q11 13 rfl rfl) q3 :); have q38 := (Tropic.Lin.plus q5 q14 false q8 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 5))) q36 (Tropic.Pack.spot (Nat.pow 13 0)) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q20) _ q38 :); (Tropic.Lin.finish q5 q14 false q8 false (Tropic.Pack.spot (Nat.pow 13 2))
     (@Tropic.spot_intro q5 _ 2 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot
     (Nat.pow 13 0)))) q39 0 (@Tropic.checked q5 q14 _ 13 rfl rfl) q24 :) :); have q42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q24 :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q14 2 q8 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 q11 13 rfl rfl) (Classical.byContradiction q41) q24 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q14 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q12 13 rfl rfl) q31 q42 _ (Tropic.Mag.plus _ _ _ _ q32 _ q43) q44 :); (Tropic.Mag.finish _ _ q45 :)
   exact Classical.byContradiction q46)


theorem reval_nonneg (hf : Legal f) (h : ∀ i, 0 ≤ f i) : 0 ≤ reval μ f := by
  rw [← reval_zero μ]
  exact reval_mono μ (by exact fun I_1 => plot_fun fun J r x a => legal_auto 0 J) hf h

theorem reval_cs (hf : Legal f) (hg : Legal g) :
    reval μ (fun i => f i * g i) ^ 2 ≤
      reval μ (fun i => f i ^ 2) * reval μ (fun i => g i ^ 2) := by
  obtain ⟨a,ha⟩ := hf.approxRes_on μ
  obtain ⟨b,hb⟩ := hg.approxRes_on μ
  have ma := reval_approx_on μ (f:=fun i => f i ^ 2) (g:=fun i => a i ^ 2) (by exact fun I_1 => plot_fun fun J r x a_1 => Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2 ^ 2)
                                                                                 (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (legal_ieval_const a J) ‹Plot x›)))
    (fun i hi => sqval (ha i hi))
  have mb := reval_approx_on μ (f:=fun i => g i ^ 2) (g:=fun i => b i ^ 2) (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2 ^ 2)
                                                                                 (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (legal_ieval_const b J) ‹Plot x›)))
    (fun i hi => sqval (hb i hi))
  have m := reval_approx_on μ (f:=fun i => f i * g i) (g:=fun i => a i * b i) (by exact fun I_1 => plot_fun fun J r x a_1 => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2)
                                                                                    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app
    (legal_ieval_const a J) ‹Plot x›)) (Plot.app (legal_ieval_const b J) ‹Plot x›)))
    (fun i hi => mulval (ha i hi) (hb i hi))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := (reval μ fun i => f i * g i) ^ 2
   let q3 := (reval μ fun i => f i ^ 2) * reval μ fun i => g i ^ 2
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Scale.R.val (reval μ fun i => f i * g i) ^ 2
   let q8 := Scale.R.val (reval μ fun i => f i ^ 2) * Scale.R.val (reval μ fun i => g i ^ 2)
   let q9 := Tropic.Op.sub q6 q7 q8
   let q10 := (heval μ fun i => ieval a i * ieval b i) ^ 2
   let q11 := Scale.R.val q2
   let q12 := q10 - q11
   let q13 := Tropic.Step.one q6
   let q14 := (heval μ fun i => ieval a i ^ 2) * heval μ fun i => ieval b i ^ 2
   let q15 := Scale.R.val q3
   let q16 := q14 - q15
   let q17 := Tropic.Op.sub q6 q10 q14
   let q18 : (Tropic.Basis q6) := { base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q12) fun h => q13) (Tropic.fork q6 2 (fun h => q9) fun h => q8)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q7)
     fun h => q16) (Tropic.fork q6 6 (fun h => q14) (Tropic.fork q6 7 (fun h => q10) fun h => q17))) }
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q18 2 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q18 3 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q18 4 q7 17 rfl rfl) (Tropic.Op.subRow q6 q7 q8)
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q18 5 q16 17 rfl rfl) _ _ (Tropic.spot_intro q6 q18 3 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q18 6 q14 17 rfl rfl) (Tropic.Op.subRow q6 q14 q8)
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q20
   have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q18 8 q17 17 rfl rfl) _ _ (Tropic.spot_intro q6 q18 6 q14 17 rfl rfl) _ _ (Tropic.spot_intro q6 q18 7 q10 17 rfl rfl) (Tropic.Op.subRow q6 q10 q14)
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 q12 _ (@Tropic.spot_intro q6 q18 0 q12 17 rfl rfl) q7 _ (Tropic.spot_intro q6 q18 4 q7 17 rfl rfl) q10 _
     (@Tropic.spot_intro q6 q18 7 q10 17 rfl rfl) (@Tropic.Op.subRow q6 q10 q7))) _ q22
   have q24 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q23)
   let q29 := Tropic.Step.two q6
   have q39 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q13 q12) (@Iff.refl _) (@sqval G _ _ m)
   have q42 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q13 q16) (@Iff.refl _) (@mulval G _ _ _ _ ma mb)
   have q43 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
   have q50 := fun (q49 : Probe) => @legal_ieval_const I (fixed ℝ) a q49
   have q52 := fun (q51 : Probe) => @legal_ieval_const I (fixed ℝ) b q51
   have q53 := @Iff.mp _ (Tropic.Good q6 true true q17) (Tropic.Op.leSub q6 q10 q14) (@heval_cs _ _ qi1 _ _ q50 q52)
   have q54 := Tropic.Lin.ofGood q6 q18 true q9 true q17 (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.spot_intro q6 q18 8 q17 17 rfl rfl) q53
   have q63 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
   have q65 := fun (q1 : ¬q2 ≤ q3) => have q28 := (fun (q26 : Tropic.Good q6 false false q9) => have q27 := (@Iff.mpr (q11 ≤ q15) (Tropic.Good q6 true true q9) (Tropic.Op.leSub q6 q7 q8) (Tropic.Step.of_zero _ _ true q26) :); (q1 (Iff.mpr
     (@RTrop.le G q2 q3) q27) :) :); have q35 := (fun (q32 : q11 = q15) => have q33 := (@Iff.mp (q11 = q15) (Tropic.Good q6 false false q9) (Tropic.Op.eqSub q6 q7 q8) q32 :); have q34 := (@Iff.mpr (q11 ≤ q15) (Tropic.Good q6 true true q9)
     (Tropic.Op.leSub q6 q7 q8) (Tropic.Step.of_zero _ _ true q33) :); (q1 (Iff.mpr (@RTrop.le G q2 q3) q34) :) :); have q36 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q2 q3) (Iff.mpr (@Iff.refl _) q35) :); have q38 := (fun
     (q31 : ¬Tropic.Cmp q6 (Scale.v G) q13 q9) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q11 - q15)) (@Iff.refl _) q36 (@Iff.mpr _ _ (@Iff.refl _) q31) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q13 17 rfl rfl) _ _
     (Tropic.spot_intro q6 q18 2 q9 17 rfl rfl) (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q45 := (fun (q25 : Tropic.Promo q6 true q9 q16) =>
     have q30 := (Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.promo_cmp _ _ _ _ q25) q28 :); have q41 := (Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q6 q18 2 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q18 5 q16 17 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q25) q28 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 5 q16 17 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q13 17 rfl rfl) q42 q30 _
     (Tropic.Mag.plus _ _ _ _ q40 _ q41) q43 :); (Tropic.Mag.finish _ _ q44 :) :); have q46 := (Tropic.Lin.ofNotPromo q6 q18 q9 true q16 (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q6 q18 5 q16 17 rfl rfl) q45 :);
     have q47 := (Tropic.Lin.plus _ _ _ _ _ q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q46 :); have q58 := (fun (q56 : Tropic.Good q6 true true q9) => q1 (@Iff.mpr _ _ (@RTrop.le G q2 q3) (@Iff.mpr _ _
     (Tropic.Op.leSub q6 q7 q8) q56)) :); have q60 := (fun (q4 : ¬Tropic.Promo q6 false q9 q12) => have q48 := (Tropic.Lin.ofNotPromo q6 q18 q9 false q12 (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro q6 q18 0 q12 17 rfl rfl) q4 :);
     have q55 := (Tropic.Lin.plus q6 q18 true q9 (Tropic.Pack.spot (Nat.pow 17 0)) q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) q54 :); (Tropic.Lin.finish q6 q18 true q9 true (Tropic.Pack.spot (Nat.pow 17 2))
     (@Tropic.spot_intro q6 _ 2 q9 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot
     (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q55) 0 (@Tropic.checked q6 q18 _ 17 rfl rfl) q58 :) :); have q61 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q60) :);
     have q62 := (Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q6 q18 2 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q18 0 q12 17 rfl rfl) q61 q28 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q18 0 q12 17 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q13 17 rfl rfl) q39 (Tropic.Step.cmp_link _ q29 _ _ q61 q28) _ (Tropic.Mag.plus _ _ _ _ q40 _ q62) q63 :); (Tropic.Mag.finish _ _ q64 :)
   exact Classical.byContradiction q65)

end


section

variable [Testable I] [Testable J] (μ : HMeasure I) [G.ModMass μ]

theorem reval_dirac (i : I) {f : I → G.R} (hf : Legal f) :
    reval (dirac i) f = f i := by
  obtain ⟨a,h,rfl⟩ := hf.liftRes
  rw [reval_res _ (by exact fun I_1 => legal_ieval_const a I_1) h, heval_dirac _ (by exact fun I_1 => legal_ieval_const a I_1)]

theorem reval_map {g : I → J} {f : J → G.R} (hg : Legal g) (hf : Legal f) :
    reval (HMeasure.map μ g) f = reval μ (fun i => f (g i)) := by
  obtain ⟨a,h,rfl⟩ := hf.liftRes
  rw [reval_res _ (by exact fun I => legal_ieval_const a I) h, heval_map μ hg (by exact fun I => legal_ieval_const a I),
    reval_res _ (by exact fun I_1 => plot_fun fun J_1 r x a_1 => Plot.app (legal_ieval_const a J_1) (Plot.app (hg J_1) ‹Plot x›)) (fun i => h (g i))]

omit [Testable J] in
theorem modMass_bind {ν : I → HMeasure J} [∀ i, G.ModMass (ν i)] (hν : Legal ν) :
    G.ModMass (bind μ ν) := by
  obtain ⟨ν,rfl⟩ := hν.internal
  constructor
  have e : mass (bind μ ν) = heval μ (fun i => mass (ν i)) := by (suffices q0 : ∀ {J : Type v} {I : Type u} (μ : FMeasure I) (ν : I → FMeasure J), FMeasure.mass (FMeasure.bind μ fun x => ν x) = μ.eval fun i => FMeasure.mass (ν i) from (by
                                                                     set_option backward.isDefEq.respectTransparency false in
                                                                     let q4 := GermKit.U.standard (Type v)
                                                                     let q11 := HMeasure J
                                                                     let q17 := Arr I q11
                                                                     let q37 := opackOn (HFinset.pred (supp μ)) fun i => mass (ieval ν i)
                                                                     have q67 := fun (q1 : ShelfModel.Stage) => have q65 := (fun (q2 : ShelfModel.Sample → Type v) (q3 : Rep q1 J q2) => have q63 := (fun (q5 : ShelfModel.Sample → Type u)
                                                                       (q6 : Rep q1 I q5) => have q61 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → FMeasure (q5 (q7.run i))) (q9 : Rep q7.stage μ q8) =>
                                                                       have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q5 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
                                                                       (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ q11 _ (fun i => FMeasure (q2 (q7.run i))) q10
                                                                       (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ J _ _ (@Transfer.Prog.models_empty q7.stage)
                                                                       (@Rep.reidx q1 q4 _ J q2 q3 q7))) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q60 := (fun (q14 : Reidx q7.stage)
                                                                       (q15 : (i : ShelfModel.Sample) → q5 (q7.run (q14.run i)) → FMeasure (q2 (q7.run (q14.run i)))) (q16 : Rep q14.stage ν q15) => have q18 := (Transfer.Prog.models_push _
                                                                       (fun ρ => Type v) q4 _ J _ (fun i => q2 (q7.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q7) q14) :);
                                                                       have q19 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q5 (q7.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage)
                                                                       (Rep.reidx (Rep.reidx q6 q7) q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ J _ (fun i => q2 (q7.run (q14.run i))) q19 (Rep.reidx
                                                                       (Rep.reidx q3 q7) q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) (HMeasure I) _ μ _ (fun i => q8 (q14.run i)) q20 (Rep.reidx q9 q14) :);
                                                                       have q31 := (fun (q22 : Obj.El I) (q23 : Reidx q14.stage) (q24 : (i : ShelfModel.Sample) → q5 (q7.run (q14.run (q23.run i)))) (q25 : Rep q23.stage q22 q24) =>
                                                                       have q26 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q5 (q7.run (q14.run (q23.run i))))
                                                                       (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q7) q14) q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ q11 _
                                                                       (fun i => FMeasure (q2 (q7.run (q14.run (q23.run i))))) q26 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ J _ _
                                                                       (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ q4 _ J _ (Rep.reidx (Rep.reidx q3 q7) q14) q23))) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                       ρ.1.2 → ρ.2) q17 _ ν _ (fun i => q15 (q23.run i)) q27 (@Rep.reidx _ q17 _ ν q15 q16 q23) :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                       ρ.1.1.2) I _ q22 _ q24 q28 q25 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q11 ν q22) _ q29 :) :); have q32 := (opack_rep _ q11 (ieval ν) _ _ _ (Rep.reidx
                                                                       (Rep.reidx q6 q7) q14) (@Transfer.Prog.rep_readType _ _ _ _ _ q18) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → FMeasure ρ.1.2) q17 _ (opack
                                                                       (ieval ν)) _ (fun i x => q15 i x) q21 q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@bind._proof_1 I J μ (ieval ν)) _ q33 :);
                                                                       have q35 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Type v) (fun ρ => FMeasure ρ.2) q11 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                       Type v) q4 Transfer.Prog.empty J) (HMeasure.bind μ (ieval ν)) (fun i => ⟨PUnit.unit, q2 (q7.run (q14.run i))⟩) (fun i => FMeasure.bind (q8 (q14.run i)) fun x =>
                                                                       q15 i x) q18 q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@mass._proof_1 J (HMeasure.bind μ (ieval ν))) _ q35 :); have q50 := (fun (q38 : Obj.El I)
                                                                       (q39 : Reidx q14.stage) (q40 : (i : ShelfModel.Sample) → q5 (q7.run (q14.run (q39.run i)))) (q41 : Rep q39.stage q38 q40) => have q42 := (Transfer.Prog.models_push _
                                                                       (fun ρ => Type v) q4 _ J _ (fun i => q2 (q7.run (q14.run (q39.run i)))) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q14) q39) :);
                                                                       have q43 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q5 (q7.run (q14.run (q39.run i))))
                                                                       (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q7) q14) q39) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ q11 _
                                                                       (fun i => FMeasure (q2 (q7.run (q14.run (q39.run i))))) q43 (@Transfer.Prog.rep_readType _ _ _ _ _ q42) :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                       ρ.1.2 → ρ.2) q17 _ ν _ (fun i => q15 (q39.run i)) q44 (Rep.reidx q16 q39) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q38 _ q40 q45 q41 :);
                                                                       have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q11 ν q38) _ q46 :); have q48 := (@Transfer.Prog.models_push q39.stage ((_ : PUnit.{1}) × Type v)
                                                                       (fun ρ => FMeasure ρ.2) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q4 Transfer.Prog.empty J) (ieval ν q38) (fun i => ⟨PUnit.unit, q2 (q7.run (q14.run
                                                                       (q39.run i)))⟩) (fun i => q15 (q39.run i) (q40 i)) q42 q47 :); (Transfer.Prog.rep_read _ _ _ _ _ (@mass._proof_1 J (ieval ν q38)) _ q48 :) :);
                                                                       have q51 := (opackOn_rep _ _ (fun i => mass (ieval ν i)) _ _ (fun i i_1 => FMeasure.mass (q15 i i_1)) (Rep.reidx (Rep.reidx q6 q7) q14)
                                                                       (@Transfer.tr_std q14.stage Type ℝ) q50 (HFinset.pred (supp μ)) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q8
                                                                       (q14.run i)) q19 (Rep.reidx q9 q14) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I (fixed ℝ)) _ q37 _ (fun i i_1 => FMeasure.mass
                                                                       (q15 i i_1)) q52 q51 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 I μ q37) _ q53 :); have q55 := (Transfer.tr_eq _ _ (mass (HMeasure.bind μ
                                                                       (ieval ν))) (heval μ fun i => mass (ieval ν i)) _ _ q36 q54 :); have q58 := (fun (q56 : ShelfModel.Sample) => @q0 (q2 (q7.run (q14.run q56))) (q5 (q7.run (q14.run q56)))
                                                                       (q8 (q14.run q56)) (q15 q56) :); (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q55 q58) :) :); (Transfer.discharge _ _ q17 _ _ q13 q60 :) :);
                                                                       (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q5
                                                                       (@Transfer.Prog.models_empty q1) q6)) q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q63 :) :);
                                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q65 :)
                                                                     exact Transfer.doneClose _ _ q67); rename_i qc2 qc1 qc0; clear I J qc2 μ qc1 modMass_bind ν qc0 hν; intro J I μ ν); rfl
  rw [e]
  exact heval_mod μ (by exact fun I_1 => plot_fun fun J_1 r x a => Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type v) × FMeasure ρ.2) (fun ρ => ℝ) (fun ρ => FMeasure.mass ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type v)
    (fun ρ => FMeasure ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) (GermKit.U.standard (Type v)) Transfer.Prog.empty J) J_1) (Plot.app (hν J_1) ‹Plot x›))) (fun i _ => G.mod_mass _)



theorem reval_bind {ν : I → HMeasure J} [∀ i, G.ModMass (ν i)]
    [G.ModMass (bind μ ν)] {f : J → G.R} (hν : Legal ν) (hf : Legal f) :
    reval (bind μ ν) f = reval μ (fun i => reval (ν i) f) := by
  obtain ⟨a,ha⟩ := hf.approxRes
  have h := reval_approx (bind μ ν) (by exact fun I => legal_ieval_const a I) ha
  rw [heval_bind μ hν (by exact fun I => legal_ieval_const a I)] at h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 qi5
   let q2 := reval μ fun i => reval (ν i) f
   have q14 := fun (q3 : Probe) => have q12 := (fun (q4 : Probe) (q5 : Obj.El (Arr q4.obj q3.obj)) (q6 : Obj.El q4.obj → Obj.El I) (q7 : Plot q6) => have q9 := (fun (q8 : Obj.El q4.obj) => @slim_of_testable _ (ν (q6 q8)) qi2 :);
     have q10 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard (Type v))) J q4 :); (@plot_heval _ _ _ q9 _ q10 (Plot.app (hν q4) q7) (@legal_ieval_const J (fixed ℝ) a q4) :) :);
     (@plot_fun q3 (fun i => Obj.El I) (fun i x => Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i i_1 => heval (ν i_1)
        (ieval a)) q12 :)
   have q17 := fun (q16 : Probe) => @legal_ieval_const J (fixed ℝ) a q16
   have q19 := fun (q15 : Obj.El I) => @reval_approx _ _ _ (@slim_of_testable _ (ν q15) qi2) (qi4 q15) _ _ q17 ha
   have q20 := @reval_approx _ _ _ (@slim_of_testable _ μ qi1) qi3 _ _ q14 q19
   have q21 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q22 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q21 }
   let q23 := Tropic.Step.one q22
   let q24 := heval μ fun i => heval (ν i) (ieval a)
   let q25 := Scale.R.val q2
   let q26 := q24 - q25
   have q27 := @Iff.mp _ (¬Tropic.Cmp q22 (Scale.v G) q23 q26) (@Iff.refl _) q20
   let q29 := Tropic.Step.two q22
   let q30 := Scale.R.val (reval (HMeasure.bind μ ν) f)
   let q31 := Tropic.Op.sub q22 q30 q25
   let q32 := q24 - q30
   let q33 : (Tropic.Basis q22) := { base := 13, env := Tropic.fork q22 2 (Tropic.fork q22 0 (fun h => q26) (Tropic.fork q22 1 (fun h => q23) fun h => q31)) (Tropic.fork q22 4 (Tropic.fork q22 3 (fun h => q25) fun h => q30)
     (Tropic.fork q22 5 (fun h => q32) fun h => q24)) }
   have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q22 q33 5 q32 13 rfl rfl) _ _ (Tropic.spot_intro q22 q33 4 q30 13 rfl rfl) _ _ (Tropic.spot_intro q22 q33 6 q24 13 rfl rfl) (Tropic.Op.subRow q22 q24 q30)
   have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q22 q33 0 q26 13 rfl rfl) _ _ (Tropic.spot_intro q22 q33 3 q25 13 rfl rfl) _ _ (Tropic.spot_intro q22 q33 6 q24 13 rfl rfl) (Tropic.Op.subRow q22 q24 q25)
   have q36 := Tropic.Lin.rzPlus _ _ _ q34 _ (Tropic.Lin.rzNeg _ _ _ q35)
   have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q22 _ q31 _ (@Tropic.spot_intro q22 _ 2 q31 13 rfl rfl) q25 _ (@Tropic.spot_intro q22 _ 3 q25 13 rfl rfl) q30 _ (@Tropic.spot_intro q22 _ 4 q30 13 rfl rfl)
     (@Tropic.Op.subRow q22 q30 q25)) _ q36
   have q60 := fun (q1 : ¬reval (HMeasure.bind μ ν) f = q2) => have q41 := (fun (q39 : Tropic.Good q22 false false q31) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ q2) (@Iff.mpr _ _ (@Tropic.Op.eqSub q22 q30 q25) q39)) :); have q44 := (fun
     (q43 : q30 = q25) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ q2) q43) :); have q45 := (Tropic.Op.impApp _ _ (@Scale.R.gap G (reval (HMeasure.bind μ ν) f) q2) (Iff.mpr (@Iff.refl _) q44) :); have q47 := (fun (q42 : ¬Tropic.Cmp q22
     (Scale.v G) q23 q31) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q30 - q25)) (@Iff.refl _) q45 (@Iff.mpr _ _ (@Iff.refl _) q42) :); have q48 := (Tropic.Mag.weak q22 q33 (Scale.v G) (Scale.v G) q23 (Tropic.Pack.spot (Nat.pow 13 1))
     (Tropic.spot_intro q22 q33 1 q23 13 rfl rfl) q31 (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q22 q33 2 q31 13 rfl rfl) (Classical.byContradiction q47) (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.rootMark q22 (Scale.v G)) :);
     have q51 := (fun (q38 : Tropic.Cmp q22 q29 q31 q32) => have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q22 q33 2 q31 13 rfl rfl) _ _ (Tropic.spot_intro q22 q33 5 q32 13 rfl rfl) q38 q41 (Tropic.Mag.twoMark q22
     (Scale.v G)) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q22 q33 5 q32 13 rfl rfl) _ _ (Tropic.spot_intro q22 q33 1 q23 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) (Tropic.Step.cmp_link _ _ _ _ q38 q41) _
     (Tropic.Mag.plus _ _ _ _ q48 _ q49) (@Tropic.checked q22 q33 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :) :); have q52 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q22 q33 5 q32 13 rfl rfl) q51 :); have q57 := (fun
     (q28 : ¬Tropic.Cmp q22 q29 q31 q26) => have q53 := (Tropic.Lin.ofSmall q22 q33 false q31 false q26 (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q22 q33 0 q26 13 rfl rfl) q28 :); have q54 := (Tropic.Lin.plus q22 q33 false q31
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q52 (Tropic.Pack.spot (Nat.pow 13 0)) q53 :); have q55 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q31 _ q37) _ q54 :); (Tropic.Lin.finish q22 q33 false q31 false
     (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q22 _ 2 q31 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 0)))) q55 0 (@Tropic.checked q22 q33 _ 13 rfl rfl) q41 :) :); have q58 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) q41 :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) q27 q58 _ (@Tropic.Mag.plus q22 q33 _ _ q48 _ (@Tropic.Mag.weak q22 q33 _ q29 q31 _ (Tropic.spot_intro q22 q33 2 q31 13 rfl rfl) q26 _
     (Tropic.spot_intro q22 q33 0 q26 13 rfl rfl) (Classical.byContradiction q57) q41 (Tropic.Mag.twoMark q22 (Scale.v G)))) (@Tropic.checked q22 q33 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :)
   exact Classical.byContradiction q60)

omit [Testable I] [Testable J]
variable [SlimSupport μ]

theorem reval_prod (ν : HMeasure J) [G.ModMass ν] [SlimSupport ν]
    {f : (I ×ᵢ J) → G.R} (hf : Legal f) :
    reval (prod μ ν) f = reval μ (fun i => reval ν (fun j => f (ipair i j))) := by
  obtain ⟨a,ha⟩ := hf.approxRes_on (prod μ ν)
  have h := reval_approx_on (prod μ ν) (by exact fun I_1 => legal_ieval_const a I_1) ha
  rw [heval_prod μ ν (by exact fun I_1 => legal_ieval_const a I_1)] at h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @instModMassProd _ _ _ _ _ qi1 qi3
   have q18 := instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type u) × Type v)))
   let q19 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J
   have q29 := fun (q3 : Probe) => have q27 := (fun (q4 : Probe) (q5 : Obj.El (Arr q4.obj q3.obj)) (q6 : Obj.El q4.obj → Obj.El I) (q7 : Plot q6) => have q9 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard (Type v))) J q4 :);
     have q10 := (@legal_auto _ _ _ (instAllLegalEl (HMeasure J)) ν q4 :); have q24 := (fun (q11 : Probe) (q12 : Obj.El (Arr q11.obj q4.obj)) (q13 : Obj.El q11.obj → Obj.El J) (q14 : Plot q13) => have q17 := (fun (q15 : Obj.El q11.obj) =>
     @ipair._proof_1 I J (q6 (ieval q12 q15)) (q13 q15) :); have q20 := (Plot.app (@legal_ieval_const q11.obj q4.obj q12 q11) (plot_id q11) :); have q21 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q18 q19 q11)
     (Plot.app (Plot.asLegal q7 q11) q20) :); have q22 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q21 q14 :); (@Plot.app _ _ _ _ _ _ _ _ (@legal_ieval_const (ProdObj I J) (fixed ℝ) a q11) (fun i => ipair (q6 (ieval q12 i)) (q13 i))
     (@Transfer.Prog.plot_read _ _ _ _ _ _ q17 q22) :) :); have q25 := (@plot_fun q4 (fun i => Obj.El J) (fun i x => Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn J) (fun i x =>
     instLawElInternalSpaceDyn (fixed ℝ)) (fun i j => ieval a (ipair (q6 i) j)) q24 :); (@plot_heval _ _ _ (fun (q8 : Obj.El q4.obj) => qi4) _ q9 q10 q25 :) :);
     (@plot_fun q3 (fun i => Obj.El I) (fun i x => Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i i_1 => heval ν fun j => ieval a
        (ipair i_1 j)) q27 :)
   have q39 := instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2)))
   have q49 := fun (q30 : Obj.El I) (q31 : q30 ∈ supp μ) => have q45 := (fun (q32 : Probe) => have q43 := (fun (q33 : Probe) (q34 : Obj.El (Arr q33.obj q32.obj)) (q35 : Obj.El q33.obj → Obj.El J) (q36 : Plot q35) => have q38 := (fun
     (q37 : Obj.El q33.obj) => @ipair._proof_1 I J q30 (q35 q37) :); have q40 := (@legal_auto _ _ _ q39 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2) I q19 q30) q33 :); have q41 := (Transfer.Prog.plot_push _
     (fun ρ => ρ.1.2) q40 q36 :); (@Plot.app _ _ _ _ _ _ _ _ (@legal_ieval_const (ProdObj I J) (fixed ℝ) a q33) (fun i => ipair q30 (q35 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q38 q41) :) :); (@plot_fun q32 (fun i => Obj.El J)
     (fun i x => Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn J) (fun i x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i j => ieval a (ipair q30 j)) q43 :) :); have q48 := (fun
     (q46 : Obj.El J) (q47 : q46 ∈ supp ν) => ha _ (HMeasure.prod_mem q31 q47) :); (@reval_approx_on _ _ _ qi4 qi3 _ _ q45 q48 :)
   have q50 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q51 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q50 }
   let q52 := Tropic.Step.one q51
   let q53 := heval μ fun i => heval ν fun j => ieval a (ipair i j)
   let q54 := Scale.R.val (reval μ fun i => reval ν fun j => f (ipair i j))
   let q55 := q53 - q54
   have q56 := @Iff.mp _ (¬Tropic.Cmp q51 (Scale.v G) q52 q55) (@Iff.refl _) (@reval_approx_on _ _ _ qi2 qi1 _ _ q29 q49)
   let q58 := Tropic.Step.two q51
   let q59 := Scale.R.val (reval (prod μ ν) f)
   let q60 := Tropic.Op.sub q51 q59 q54
   let q61 := q53 - q59
   let q62 : (Tropic.Basis q51) := { base := 13, env := Tropic.fork q51 2 (Tropic.fork q51 0 (fun h => q55) (Tropic.fork q51 1 (fun h => q52) fun h => q60)) (Tropic.fork q51 4 (Tropic.fork q51 3 (fun h => q54) fun h => q59)
     (Tropic.fork q51 5 (fun h => q61) fun h => q53)) }
   have q63 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q51 q62 5 q61 13 rfl rfl) _ _ (Tropic.spot_intro q51 q62 4 q59 13 rfl rfl) _ _ (Tropic.spot_intro q51 q62 6 q53 13 rfl rfl) (Tropic.Op.subRow q51 q53 q59)
   have q64 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q51 q62 0 q55 13 rfl rfl) _ _ (Tropic.spot_intro q51 q62 3 q54 13 rfl rfl) _ _ (Tropic.spot_intro q51 q62 6 q53 13 rfl rfl) (Tropic.Op.subRow q51 q53 q54)
   have q65 := Tropic.Lin.rzPlus _ _ _ q63 _ (Tropic.Lin.rzNeg _ _ _ q64)
   have q66 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q51 _ q60 _ (@Tropic.spot_intro q51 _ 2 q60 13 rfl rfl) q54 _ (@Tropic.spot_intro q51 _ 3 q54 13 rfl rfl) q59 _ (@Tropic.spot_intro q51 _ 4 q59 13 rfl rfl)
     (@Tropic.Op.subRow q51 q59 q54)) _ q65
   have q89 := fun (q1 : ¬reval (prod μ ν) f = reval μ fun i => reval ν fun j => f (ipair i j)) => have q70 := (fun (q68 : Tropic.Good q51 false false q60) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ _) (@Iff.mpr _ _
     (@Tropic.Op.eqSub q51 q59 q54) q68)) :); have q73 := (fun (q72 : q59 = q54) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ _) q72) :); have q74 := (Tropic.Op.impApp _ _ (@Scale.R.gap G _ _) (Iff.mpr (@Iff.refl _) q73) :); have q76 := (fun
     (q71 : ¬Tropic.Cmp q51 (Scale.v G) q52 q60) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q59 - q54)) (@Iff.refl _) q74 (@Iff.mpr _ _ (@Iff.refl _) q71) :); have q77 := (Tropic.Mag.weak q51 q62 (Scale.v G) (Scale.v G) q52 (Tropic.Pack.spot
     (Nat.pow 13 1)) (Tropic.spot_intro q51 q62 1 q52 13 rfl rfl) q60 (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q51 q62 2 q60 13 rfl rfl) (Classical.byContradiction q76) (Tropic.Step.cmp_z _ _ _ _ q56) (Tropic.Mag.rootMark q51
     (Scale.v G)) :); have q80 := (fun (q67 : Tropic.Cmp q51 q58 q60 q61) => have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q51 q62 2 q60 13 rfl rfl) _ _ (Tropic.spot_intro q51 q62 5 q61 13 rfl rfl) q67 q70
     (Tropic.Mag.twoMark q51 (Scale.v G)) :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q51 q62 5 q61 13 rfl rfl) _ _ (Tropic.spot_intro q51 q62 1 q52 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h)
     (Tropic.Step.cmp_link _ _ _ _ q67 q70) _ (Tropic.Mag.plus _ _ _ _ q77 _ q78) (@Tropic.checked q51 q62 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :) :); have q81 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q51 q62 5 q61 13 rfl rfl) q80 :); have q86 := (fun (q57 : ¬Tropic.Cmp q51 q58 q60 q55) => have q82 := (Tropic.Lin.ofSmall q51 q62 false q60 false q55 (Tropic.Pack.spot (Nat.pow 13 0))
     (Tropic.spot_intro q51 q62 0 q55 13 rfl rfl) q57 :); have q83 := (Tropic.Lin.plus q51 q62 false q60 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q81 (Tropic.Pack.spot (Nat.pow 13 0)) q82 :);
     have q84 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q60 _ q66) _ q83 :); (Tropic.Lin.finish q51 q62 false q60 false (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q51 _ 2 q60 13 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot
     (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 0)))) q84 0
     (@Tropic.checked q51 q62 _ 13 rfl rfl) q70 :) :); have q87 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q86) q70 :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _
     (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) q56 q87 _ (@Tropic.Mag.plus q51 q62 _ _ q77 _ (@Tropic.Mag.weak q51 q62 _ q58 q60 _ (Tropic.spot_intro q51 q62 2 q60 13 rfl rfl) q55 _ (Tropic.spot_intro q51 q62 0 q55 13 rfl rfl)
     (Classical.byContradiction q86) q70 (Tropic.Mag.twoMark q51 (Scale.v G)))) (@Tropic.checked q51 q62 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q88 :)
   exact Classical.byContradiction q89)


theorem reval_comm
    (ν : HMeasure J) [G.ModMass ν] [SlimSupport ν]
    {f : I → J → G.R} (hf : Legal f) :
    reval μ (fun i => reval ν (f i)) = reval ν (fun j => reval μ (fun i => f i j)) := by
  obtain ⟨a,h⟩ := Legal.approxRes_on (prod μ ν) (f:=fun p => f (ifst p) (isnd p))
    (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (hf J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
          ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
          (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) J_1) ‹Plot x›))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
    (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) J_1) ‹Plot x›)))
  have ha i j (hi : i ∈ supp μ) (hj : j ∈ supp ν) :
      a (ipair i j) =ₐ[G.v] (f i j).val :=
    by simpa using h _ (prod_mem hi hj)
  have t := reval_approx_on μ (by exact fun I_1 => plot_fun fun J_1 r x a_1 => plot_heval (legal_auto J J_1) (legal_auto ν J_1) (plot_fun fun J_2 r x_1 a_2 => Plot.app (legal_ieval_const a J_2) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) (fun ρ => ρ.1.2)
    (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
    Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))) ‹Plot x_1›))))
    (fun i hi => reval_approx_on ν (by exact fun I_1 => plot_fun fun J_1 r x a_1 => Plot.app (legal_ieval_const a J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) × ρ.1.2) (fun ρ =>
       ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ =>
       ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) i) J_1) ‹Plot x›)))
       (fun j hj => ha i j hi hj))
  rw [heval_comm μ ν (by exact fun I_1 => plot_fun fun J_1 r x a_1 => plot_fun fun J_2 r x_1 a_2 => Plot.app (legal_ieval_const a J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) × ρ.1.2) (fun ρ =>
    ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2)
    (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) J_2) (Plot.app
    (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))) ‹Plot x_1›)))] at t
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   let q2 := reval μ fun i => reval ν (f i)
   let q3 := reval ν fun j => reval μ fun i => f i j
   have q19 := instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type u) × Type v)))
   let q20 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J
   have q30 := fun (q4 : Probe) => have q28 := (fun (q5 : Probe) (q6 : Obj.El (Arr q5.obj q4.obj)) (q7 : Obj.El q5.obj → Obj.El J) (q8 : Plot q7) => have q10 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard (Type u))) I q5 :);
     have q11 := (@legal_auto _ _ _ (instAllLegalEl (HMeasure I)) μ q5 :); have q25 := (fun (q12 : Probe) (q13 : Obj.El (Arr q12.obj q5.obj)) (q14 : Obj.El q12.obj → Obj.El I) (q15 : Plot q14) => have q18 := (fun (q16 : Obj.El q12.obj) =>
     @ipair._proof_1 I J (q14 q16) (q7 (ieval q13 q16)) :); have q21 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q19 q20 q12) q15 :); have q22 := (Plot.app (@legal_ieval_const q12.obj q5.obj q13 q12) (plot_id q12) :);
     have q23 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q21 (Plot.app (Plot.asLegal q8 q12) q22) :); (@Plot.app _ _ _ _ _ _ _ _ (@legal_ieval_const (ProdObj I J) (fixed ℝ) a q12) (fun i => ipair (q14 i) (q7 (ieval q13 i)))
     (@Transfer.Prog.plot_read _ _ _ _ _ _ q18 q23) :) :); have q26 := (@plot_fun q5 (fun i => Obj.El I) (fun i x => Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x =>
     instLawElInternalSpaceDyn (fixed ℝ)) (fun i i_1 => ieval a (ipair i_1 (q7 i))) q25 :); (@plot_heval _ _ _ (fun (q9 : Obj.El q5.obj) => qi2) _ q10 q11 q26 :) :);
     (@plot_fun q4 (fun i => Obj.El J) (fun i x => Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn J) (fun i x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i j => heval μ fun i => ieval a
        (ipair i j)) q28 :)
   have q49 := fun (q31 : Obj.El J) (q32 : q31 ∈ supp ν) => have q45 := (fun (q33 : Probe) => have q43 := (fun (q34 : Probe) (q35 : Obj.El (Arr q34.obj q33.obj)) (q36 : Obj.El q34.obj → Obj.El I) (q37 : Plot q36) => have q39 := (fun
     (q38 : Obj.El q34.obj) => @ipair._proof_1 I J (q36 q38) q31 :); have q40 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q19 q20 q34) q37 :); have q41 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q40
     (@legal_auto _ _ _ (instAllLegalEl J) q31 q34) :); (@Plot.app _ _ _ _ _ _ _ _ (@legal_ieval_const (ProdObj I J) (fixed ℝ) a q34) (fun i => ipair (q36 i) q31) (@Transfer.Prog.plot_read _ _ _ _ _ _ q39 q41) :) :); (@plot_fun q33
     (fun i => Obj.El I) (fun i x => Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i i_1 => ieval a (ipair i_1 q31)) q43 :) :);
     have q48 := (fun (q46 : Obj.El I) (q47 : q46 ∈ supp μ) => ha _ _ q47 q32 :); (@reval_approx_on _ _ _ qi2 qi1 _ _ q45 q48 :)
   have q50 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q51 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q50 }
   let q52 := Tropic.Step.one q51
   let q53 := heval ν fun j => heval μ fun i => ieval a (ipair i j)
   let q54 := Scale.R.val q3
   let q55 := q53 - q54
   have q56 := @Iff.mp _ (¬Tropic.Cmp q51 (Scale.v G) q52 q55) (@Iff.refl _) (@reval_approx_on _ _ _ qi4 qi3 _ _ q30 q49)
   let q58 := Tropic.Step.two q51
   let q59 := Scale.R.val q2
   let q60 := Tropic.Op.sub q51 q59 q54
   let q61 := q53 - q59
   let q62 : (Tropic.Basis q51) := { base := 13, env := Tropic.fork q51 2 (Tropic.fork q51 0 (fun h => q55) (Tropic.fork q51 1 (fun h => q52) fun h => q60)) (Tropic.fork q51 4 (Tropic.fork q51 3 (fun h => q54) fun h => q59)
     (Tropic.fork q51 5 (fun h => q61) fun h => q53)) }
   have q63 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q51 q62 5 q61 13 rfl rfl) _ _ (Tropic.spot_intro q51 q62 4 q59 13 rfl rfl) _ _ (Tropic.spot_intro q51 q62 6 q53 13 rfl rfl) (Tropic.Op.subRow q51 q53 q59)
   have q64 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q51 q62 0 q55 13 rfl rfl) _ _ (Tropic.spot_intro q51 q62 3 q54 13 rfl rfl) _ _ (Tropic.spot_intro q51 q62 6 q53 13 rfl rfl) (Tropic.Op.subRow q51 q53 q54)
   have q65 := Tropic.Lin.rzPlus _ _ _ q63 _ (Tropic.Lin.rzNeg _ _ _ q64)
   have q66 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q51 _ q60 _ (@Tropic.spot_intro q51 _ 2 q60 13 rfl rfl) q54 _ (@Tropic.spot_intro q51 _ 3 q54 13 rfl rfl) q59 _ (@Tropic.spot_intro q51 _ 4 q59 13 rfl rfl)
     (@Tropic.Op.subRow q51 q59 q54)) _ q65
   have q89 := fun (q1 : ¬q2 = q3) => have q70 := (fun (q68 : Tropic.Good q51 false false q60) => q1 (@Iff.mpr _ _ (@RTrop.eq G q2 q3) (@Iff.mpr _ _ (@Tropic.Op.eqSub q51 q59 q54) q68)) :); have q73 := (fun (q72 : q59 = q54) => q1
     (@Iff.mpr _ _ (@RTrop.eq G q2 q3) q72) :); have q74 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q2 q3) (Iff.mpr (@Iff.refl _) q73) :); have q76 := (fun (q71 : ¬Tropic.Cmp q51 (Scale.v G) q52 q60) => @Iff.mp _ (¬¬Grow (Scale.v G) 1
     (q59 - q54)) (@Iff.refl _) q74 (@Iff.mpr _ _ (@Iff.refl _) q71) :); have q77 := (Tropic.Mag.weak q51 q62 (Scale.v G) (Scale.v G) q52 (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q51 q62 1 q52 13 rfl rfl) q60 (Tropic.Pack.spot
     (Nat.pow 13 2)) (Tropic.spot_intro q51 q62 2 q60 13 rfl rfl) (Classical.byContradiction q76) (Tropic.Step.cmp_z _ _ _ _ q56) (Tropic.Mag.rootMark q51 (Scale.v G)) :); have q80 := (fun (q67 : Tropic.Cmp q51 q58 q60 q61) =>
     have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q51 q62 2 q60 13 rfl rfl) _ _ (Tropic.spot_intro q51 q62 5 q61 13 rfl rfl) q67 q70 (Tropic.Mag.twoMark q51 (Scale.v G)) :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q51 q62 5 q61 13 rfl rfl) _ _ (Tropic.spot_intro q51 q62 1 q52 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) t) (Tropic.Step.cmp_link _ _ _ _ q67 q70) _ (Tropic.Mag.plus _ _ _ _ q77 _ q78)
     (@Tropic.checked q51 q62 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :) :); have q81 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q51 q62 5 q61 13 rfl rfl) q80 :); have q86 := (fun
     (q57 : ¬Tropic.Cmp q51 q58 q60 q55) => have q82 := (Tropic.Lin.ofSmall q51 q62 false q60 false q55 (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q51 q62 0 q55 13 rfl rfl) q57 :); have q83 := (Tropic.Lin.plus q51 q62 false q60
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q81 (Tropic.Pack.spot (Nat.pow 13 0)) q82 :); have q84 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q60 _ q66) _ q83 :); (Tropic.Lin.finish q51 q62 false q60 false
     (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q51 _ 2 q60 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 0)))) q84 0 (@Tropic.checked q51 q62 _ 13 rfl rfl) q70 :) :); have q87 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q86) q70 :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) q56 q87 _ (@Tropic.Mag.plus q51 q62 _ _ q77 _ (@Tropic.Mag.weak q51 q62 _ q58 q60 _ (Tropic.spot_intro q51 q62 2 q60 13 rfl rfl) q55 _
     (Tropic.spot_intro q51 q62 0 q55 13 rfl rfl) (Classical.byContradiction q86) q70 (Tropic.Mag.twoMark q51 (Scale.v G)))) (@Tropic.checked q51 q62 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q88 :)
   exact Classical.byContradiction q89)

end

section
variable [Testable I] [Testable J] (P : HDist I)

theorem rexpect_dirac (i : I) {f : I → G.R} (hf : Legal f) :
    rexpect (HDist.dirac i) f = f i := by
  have e : HDist.measure (HDist.dirac i) = dirac i := by (suffices q0 : ∀ {I : Type u} (i : I), (FProb.dirac i).toFMeasure = FMeasure.dirac i from (by
                                                             set_option backward.isDefEq.respectTransparency false in
                                                             have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q17 := (fun (q4 : Reidx q1)
                                                               (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage i q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _
                                                               (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ i _ q5 q7 q6 :);
                                                               have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.dirac._proof_1 I i) _ q8 :); have q10 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Type u) (fun ρ =>
                                                               FProb ρ.2) (HDist I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (HDist.dirac i) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩)
                                                               (fun i => FProb.dirac (q5 i)) q7 q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.measure._proof_1 I (HDist.dirac i)) _ q10 :);
                                                               have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@dirac._proof_1 I i) _ q8 :); have q13 := (Transfer.tr_eq _ _ (HDist.measure (HDist.dirac i)) (dirac i) _ _ q11 q12 :);
                                                               have q15 := (fun (q14 : ShelfModel.Sample) => @q0 (q2 (q4.run q14)) (q5 q14) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q13 q15) :) :);
                                                               (Transfer.discharge _ _ _ _ _ q3 q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q18 :)
                                                             exact Transfer.doneClose _ _ q20); rename_i qc0; clear I qc0 rexpect_dirac i f hf; intro I i); rfl
  simp only [rexpect, e]
  exact reval_dirac i hf

theorem rexpect_map {g : I → J} {f : J → G.R} (hg : Legal g) (hf : Legal f) :
    rexpect (HDist.map P g) f = rexpect P (fun i => f (g i)) := by
  have e : HDist.measure (HDist.map P g) = HMeasure.map (HDist.measure P) g := by
    (suffices q0 : ∀ {J : Type v} {I : Type u} (P : FProb I) (capture : I → J), (FProb.map P capture).toFMeasure = FMeasure.map P.toFMeasure capture from (by
        set_option backward.isDefEq.respectTransparency false in
        have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → Type v) (q3 : Rep q1 J q2) => have q35 := (fun (q4 : ShelfModel.Sample → Type u) (q5 : Rep q1 I q4) => have q33 := (fun (q6 : Reidx q1)
          (q7 : (i : ShelfModel.Sample) → FProb (q4 (q6.run i))) (q8 : Rep q6.stage P q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q4 (q6.run i))
          (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q5 q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q2 (q6.run i)) q9 (Rep.reidx q3 q6) :);
          have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q32 := (fun (q12 : Reidx q6.stage) (q13 : (i : ShelfModel.Sample) → q4 (q6.run (q12.run i)) → q2 (q6.run (q12.run i))) (q14 : Rep q12.stage
          (opack g) q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q2 (q6.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q6) q12) :);
          have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q4 (q6.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q5 q6) q12) :);
          have q17 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q2 (q6.run (q12.run i))) q16 (Rep.reidx (Rep.reidx q3 q6) q12) :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
          FProb ρ.1.2) (HDist I) _ P _ (fun i => q7 (q12.run i)) q17 (Rep.reidx q8 q12) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr I J) _ (opack g) _ q13 q18 q14 :);
          have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.map._proof_1 I J P g) _ q19 :); have q21 := (@Transfer.Prog.models_push q12.stage ((_ : PUnit.{1}) × Type v) (fun ρ => FProb ρ.2) (HDist J)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) (GermKit.U.standard (Type v)) Transfer.Prog.empty J) (HDist.map P g) (fun i => ⟨PUnit.unit, q2 (q6.run (q12.run i))⟩) (fun i => FProb.map (q7 (q12.run i)) (q13 i)) q15 q20 :);
          have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.measure._proof_1 J (HDist.map P g)) _ q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.measure._proof_1 I P) _ (@Transfer.Prog.models_push _ _ _ _ _ P _ _ q16
          (Rep.reidx q8 q12)) :); have q24 := (@Transfer.Prog.models_push q12.stage ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => FMeasure ρ.1.2) (HMeasure I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v)
          (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) (HDist.measure P) (fun i => ⟨⟨PUnit.unit, q4 (q6.run (q12.run i))⟩, q2 (q6.run (q12.run i))⟩)
          (fun i => (q7 (q12.run i)).toFMeasure) q17 q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr I J) _ (opack g) _ q13 q24 q14 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HMeasure.map._proof_1 I J (HDist.measure P) g) _ q25 :); have q27 := (Transfer.tr_eq _ _ (HDist.measure (HDist.map P g)) (HMeasure.map (HDist.measure P) g) _ _ q22 q26 :); have q30 := (fun (q28 : ShelfModel.Sample) => @q0 (q2
          (q6.run (q12.run q28))) (q4 (q6.run (q12.run q28))) (q7 (q12.run q28)) (q13 q28) :); (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q27 q30) :) :); (Transfer.discharge _ _ (Arr I J) _ _ q11 q32 :) :); (Transfer.discharge _ _
          (HDist I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q4 (@Transfer.Prog.models_empty q1) q5)) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1))
          (Type u)) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q37 :)
        exact Transfer.doneClose _ _ q39); rename_i qc1 qc0; clear I J qc1 qc0 P rexpect_map g f hg hf; intro J I P capture); rfl
  simp only [rexpect, e]
  exact reval_map _ hg hf



theorem rexpect_bind {Q : I → HDist J} {f : J → G.R} (hQ : Legal Q) (hf : Legal f) :
    rexpect (HDist.bind P Q) f = rexpect P (fun i => rexpect (Q i) f) := by
  obtain ⟨Q,rfl⟩ := hQ.internal
  have e : HDist.measure (HDist.bind P Q) =
      bind (HDist.measure P) (fun i => HDist.measure (Q i)) := by
    (suffices q0 : ∀ {J : Type v} {I : Type u} (P : FProb I) (Q : I → FProb J), (FProb.bind P fun x => Q x).toFMeasure = FMeasure.bind P.toFMeasure fun i => (Q i).toFMeasure from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard (Type v)
        have q16 := @HDist.measure._proof_1 J (HDist.bind P (ieval Q))
        have q35 := @bind._proof_1 I J (HDist.measure P) (fun i => HDist.measure (ieval Q i))
        have q66 := fun (q1 : ShelfModel.Stage) => have q64 := (fun (q2 : ShelfModel.Sample → Type v) (q3 : Rep q1 J q2) => have q62 := (fun (q5 : ShelfModel.Sample → Type u) (q6 : Rep q1 I q5) => have q60 := (fun (q7 : Reidx q1)
          (q8 : (i : ShelfModel.Sample) → FProb (q5 (q7.run i))) (q9 : Rep q7.stage P q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q5 (q7.run i))
          (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q6 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ (HDist J) _ (fun i => FProb (q2 (q7.run i))) q10 (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ J _ _ (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 q4 _ J q2 q3 q7))) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q58 := (fun
          (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q5 (q7.run (q13.run i)) → FProb (q2 (q7.run (q13.run i)))) (q15 : Rep q13.stage Q q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ J _ (fun i => q2
          (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q5 (q7.run (q13.run i)))
          (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q6 q7) q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ J _ (fun i => q2 (q7.run (q13.run i))) q18 (Rep.reidx (Rep.reidx q3 q7) q13) :);
          have q20 := (Transfer.Prog.models_push _ (fun ρ => FProb ρ.1.2) (HDist I) _ P _ (fun i => q8 (q13.run i)) q19 (Rep.reidx q9 q13) :); have q30 := (fun (q21 : Obj.El I) (q22 : Reidx q13.stage) (q23 : (i : ShelfModel.Sample) → q5
          (q7.run (q13.run (q22.run i)))) (q24 : Rep q22.stage q21 q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q5 (q7.run (q13.run (q22.run i))))
          (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q7) q13) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ (HDist J) _ (fun i => FProb (q2 (q7.run (q13.run (q22.run i))))) q25
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ J _ _ (@Transfer.Prog.models_empty q22.stage) (@Rep.reidx _ q4 _ J _ (Rep.reidx (Rep.reidx q3 q7) q13) q22))) :);
          have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (HDist J)) _ Q _ (fun i => q14 (q22.run i)) q26 (@Rep.reidx _ _ _ Q q14 q15 q22) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) I _ q21 _ q23 q27 q24 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (HDist J) Q q21) _ q28 :) :); have q31 := (opack_rep _ (HDist J) (ieval Q) _ _ _ (Rep.reidx (Rep.reidx q6 q7) q13)
          (@Transfer.Prog.rep_readType _ _ _ _ _ q17) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → FProb ρ.1.2) (Arr I (HDist J)) _ (opack (ieval Q)) _ (fun i x => q14 i x) q20 q31 :);
          have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.bind._proof_1 I J P (ieval Q)) _ q32 :); have q34 := (@Transfer.Prog.models_push q13.stage ((_ : PUnit.{1}) × Type v) (fun ρ => FProb ρ.2) (HDist J)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q4 Transfer.Prog.empty J) (HDist.bind P (ieval Q)) (fun i => ⟨PUnit.unit, q2 (q7.run (q13.run i))⟩) (fun i => FProb.bind (q8 (q13.run i)) fun x => q14 i x) q17 q33 :);
          have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.measure._proof_1 I P) _ (@Transfer.Prog.models_push _ _ _ _ _ P _ _ q18 (Rep.reidx q9 q13)) :); have q37 := (@Transfer.Prog.models_push q13.stage
          ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => FMeasure ρ.1.2) (HMeasure I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
          (Type u)) Transfer.Prog.empty I) J) (HDist.measure P) (fun i => ⟨⟨PUnit.unit, q5 (q7.run (q13.run i))⟩, q2 (q7.run (q13.run i))⟩) (fun i => (q8 (q13.run i)).toFMeasure) q19 q36 :); have q50 := (fun (q38 : Obj.El I)
          (q39 : Reidx q13.stage) (q40 : (i : ShelfModel.Sample) → q5 (q7.run (q13.run (q39.run i)))) (q41 : Rep q39.stage q38 q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ J _ (fun i => q2 (q7.run (q13.run
          (q39.run i)))) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q39) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q5 (q7.run
          (q13.run (q39.run i)))) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q7) q13) q39) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ (HDist J) _ (fun i => FProb (q2 (q7.run (q13.run
          (q39.run i))))) q43 (@Transfer.Prog.rep_readType _ _ _ _ _ q42) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (HDist J)) _ Q _ (fun i => q14 (q39.run i)) q44 (Rep.reidx q15 q39) :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q38 _ q40 q45 q41 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (HDist J) Q q38) _ q46 :); have q48 := (@Transfer.Prog.models_push q39.stage
          ((_ : PUnit.{1}) × Type v) (fun ρ => FProb ρ.2) (HDist J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q4 Transfer.Prog.empty J) (ieval Q q38) (fun i => ⟨PUnit.unit, q2 (q7.run (q13.run (q39.run i)))⟩) (fun i => q14 (q39.run i)
          (q40 i)) q42 q47 :); (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.measure._proof_1 J (ieval Q q38)) _ q48 :) :); have q51 := (opack_rep _ (HMeasure J) (fun i => HDist.measure (ieval Q i)) _ _ (fun i i_1 => (q14 i i_1).toFMeasure)
          (Rep.reidx (Rep.reidx q6 q7) q13) (@Transfer.Prog.rep_readType _ _ _ _ _ q17) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → FMeasure ρ.1.2) (Arr I (HMeasure J)) _ (opack fun i => HDist.measure (ieval Q i)) _
          (fun i i_1 => (q14 i i_1).toFMeasure) q37 q51 :); have q53 := (Transfer.tr_eq _ _ (HDist.measure (HDist.bind P (ieval Q))) (HMeasure.bind (HDist.measure P) fun i => HDist.measure (ieval Q i)) _ _
          (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q34) (Transfer.Prog.rep_read _ _ _ _ _ q35 _ q52) :); have q56 := (fun (q54 : ShelfModel.Sample) => @q0 (q2 (q7.run (q13.run q54))) (q5 (q7.run (q13.run q54))) (q8 (q13.run q54))
          (q14 q54) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q53 q56) :) :); (Transfer.discharge _ _ (Arr I (HDist J)) _ _ q12 q58 :) :); (Transfer.discharge _ _ (HDist I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q5 (@Transfer.Prog.models_empty q1) q6)) q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q62 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q64 :)
        exact Transfer.doneClose _ _ q66); rename_i qc1 qc0; clear I J qc1 qc0 P rexpect_bind f hf Q hQ; intro J I P Q); rfl
  have := modMass_bind (G:=G) (HDist.measure P) (ν:=fun i => HDist.measure (Q i)) (by exact fun I_1 => plot_fun fun J_1 r x a => Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type v) × FProb ρ.2) (fun ρ => FMeasure ρ.1.2) (fun ρ =>
                                                                                        ρ.2.toFMeasure) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type v) (fun ρ => FProb ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type v)
    (GermKit.U.standard (Type v)) Transfer.Prog.empty J) J_1) (Plot.app (hQ J_1) ‹Plot x›)))
  simp only [rexpect, e]
  exact reval_bind _ (ν:=fun i => HDist.measure (Q i)) (by exact fun I_1 => plot_fun fun J_1 r x a => Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type v) × FProb ρ.2) (fun ρ => FMeasure ρ.1.2) (fun ρ => ρ.2.toFMeasure)
                                                             (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type v) (fun ρ => FProb ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) (GermKit.U.standard
    (Type v)) Transfer.Prog.empty J) J_1) (Plot.app (hQ J_1) ‹Plot x›))) hf

theorem rexpect_prod (Q : HDist J) [Testable (I ×ᵢ J)]
    {f : (I ×ᵢ J) → G.R} (hf : Legal f) :
    rexpect (HDist.prod P Q) f = rexpect P (fun i => rexpect Q (fun j => f (ipair i j))) := by
  have e : HDist.measure (HDist.prod P Q) = prod (HDist.measure P) (HDist.measure Q) := by
    (suffices q0 : ∀ {I : Type u} {J : Type v} (P : FProb I) (Q : FProb J), (FProb.prod P Q).toFMeasure = FMeasure.prod P.toFMeasure Q.toFMeasure from (by
        set_option backward.isDefEq.respectTransparency false in
        have q12 := @HDist.measure._proof_1 (ProdObj I J) (HDist.prod P Q)
        have q21 := @prod._proof_1 I J (HDist.measure P) (HDist.measure Q)
        let q23 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J
        have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q38 := (fun (q4 : ShelfModel.Sample → Type v) (q5 : Rep q1 J q4) => have q36 := (fun (q6 : Reidx q1)
          (q7 : (i : ShelfModel.Sample) → FProb (q2 (q6.run i))) (q8 : Rep q6.stage P q7) => have q34 := (fun (q9 : Reidx q6.stage) (q10 : (i : ShelfModel.Sample) → FProb (q4 (q6.run (q9.run i)))) (q11 : Rep q9.stage Q q10) =>
          have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q6.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q6) q9) :);
          have q14 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q6.run (q9.run i))) q13 (Rep.reidx (Rep.reidx q5 q6) q9) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type (max v u)) (GermKit.U.standard (Type (max v u))) _ (ProdObj I J) _ (fun i => q2 (q6.run (q9.run i)) × q4 (q6.run (q9.run i)))
          (@Transfer.Prog.models_empty q9.stage) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => FProb ρ.1.2) (HDist I) _ P _ (fun i => q7 (q9.run i)) q14 (Rep.reidx q8 q9) :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
          FProb ρ.1.2) (HDist J) _ Q _ q10 q17 q11 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.prod._proof_1 I J P Q) _ q18 :); have q20 := (@Transfer.Prog.models_push q9.stage ((_ : PUnit.{1}) × Type (max v u)) (fun ρ =>
          FProb ρ.2) (HDist (ProdObj I J)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max v u)) (GermKit.U.standard (Type (max v u))) Transfer.Prog.empty (ProdObj I J)) (HDist.prod P Q) (fun i => ⟨PUnit.unit, q2 (q6.run (q9.run i)) × q4
          (q6.run (q9.run i))⟩) (fun i => FProb.prod (q7 (q9.run i)) (q10 i)) q16 q19 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.measure._proof_1 I P) _ (@Transfer.Prog.models_push _ _ _ _ _ P _ _ q13 (Rep.reidx q8 q9)) :);
          have q24 := (@Transfer.Prog.models_push q9.stage ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => FMeasure ρ.1.2) (HMeasure I) q23 (HDist.measure P) (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q9.run i))⟩, q4 (q6.run (q9.run i))⟩)
          (fun i => (q7 (q9.run i)).toFMeasure) q14 q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q6.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx
          (Rep.reidx q5 q6) q9) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => FProb ρ.2) (HDist J) _ Q _ q10 q25 q11 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.measure._proof_1 J Q) _ q26 :);
          have q28 := (@Transfer.Prog.models_push q9.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FMeasure ρ.1.2) (fun ρ => FMeasure ρ.1.2) (HMeasure J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ =>
          FMeasure ρ.1.2) (HMeasure I) q23 (HDist.measure P)) (HDist.measure Q) (fun i => ⟨⟨⟨PUnit.unit, q2 (q6.run (q9.run i))⟩, q4 (q6.run (q9.run i))⟩, (q7 (q9.run i)).toFMeasure⟩) (fun i => (q10 i).toFMeasure) q24 q27 :);
          have q29 := (Transfer.tr_eq _ _ (HDist.measure (HDist.prod P Q)) (prod (HDist.measure P) (HDist.measure Q)) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q20) (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q28) :); have q32 := (fun
          (q30 : ShelfModel.Sample) => @q0 (q2 (q6.run (q9.run q30))) (q4 (q6.run (q9.run q30))) (q7 (q9.run q30)) (q10 q30) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q29 q32) :) :); (Transfer.discharge _ _ (HDist J) _ _
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ J q4 q5 q6))) q34 :) :); (Transfer.discharge _ _ (HDist I) _ _
          (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1))
          (Type v)) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q40 :)
        exact Transfer.doneClose _ _ q42); rename_i qc2 qc1 qc0; clear I J qc2 qc1 P rexpect_prod Q qc0 f hf; intro I J P Q); rfl
  simp only [rexpect, e]
  exact reval_prod _ _ hf

end
end OAI.NumberTheory.RankCircuits.NSA
