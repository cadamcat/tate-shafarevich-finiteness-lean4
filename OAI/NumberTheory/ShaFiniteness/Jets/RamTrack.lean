-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Jets.Track
public import OAI.NumberTheory.ShaFiniteness.Jets.Copy
public import OAI.NumberTheory.ShaFiniteness.Green.Defined
public import OAI.NumberTheory.RankCircuits.EC.Good

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Polynomial

variable {E : Geo} {u : Param} {K L : Amb} {p : Nat.Primes} {e : ℂ ≃+* Cp p}

-- Variant of OAI.NumberTheory.ShaFiniteness.rho_inertia; here we only want this for an integral affine point.
lemma close_integral (good : E.Good p) {g : AutC} {P}
    (hg : ∀ x ∈ L, (World.fin e).v x ≤ 1 → (World.fin e).v (g x-x) < 1)
    (hd : P ∈ Defined E L) (hp : E.rho (.fin e) P = 1) :
    E.rho (.fin e) (E.auto g P - P) < 1 := by
  obtain ⟨x,y⟩ := mem_defined.mp hd
  obtain ⟨ix,iy⟩ := E.xy_int _ hp
  have hx := hg _ x ix
  have h : E.rho (.fin e) (E.auto g P) = 1 := by
    rw [Model.rho_eq_one,E.auto_x]
    exact ⟨(map_ne_zero_iff _ (E.auto g).injective).mpr (by (set_option backward.isDefEq.respectTransparency false in
                                                             have q2 := Mist.Rule.eq_sign _ (Tropic.Step.one Mist.kit) true hp
                                                             have q5 := And.right (Model.rho_basic E.toModel (World.fin e) P)
                                                             have q9 := fun (q1 : ¬P ≠ 0) => have q4 := (fun (q3 : ¬P = 0) => q1 (Iff.mpr (Iff.refl (¬P = 0)) q3) :); have q6 := (Iff.mpr (And.right q5) (Classical.byContradiction q4) :);
                                                               have q7 := (Tropic.Step.of_zero Mist.kit (Model.rho E.toModel (World.fin e) P) true q6 :); have q8 := (@Iff.mp (Tropic.Good Mist.kit true true (Model.rho E.toModel
                                                               (World.fin e) P)) (Tropic.Good Mist.kit true true (Tropic.Step.one Mist.kit)) q2 q7 :); (Tropic.Step.pos_one _ q8 :)
                                                             exact Classical.byContradiction q9)), by (set_option backward.isDefEq.respectTransparency false in
                                                                                                       let q2 := World.v (World.fin e)
                                                                                                       let q3 := Theta.x E.T P
                                                                                                       let q4 := DFunLike.coe q2 (DFunLike.coe g q3)
                                                                                                       let q5 := Tropic.Step.one Mist.kit
                                                                                                       let q6 := Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q5)
                                                                                                       let q7 := DFunLike.coe q2 q3
                                                                                                       let q8 := DFunLike.coe q2 (DFunLike.coe g q3 - q3)
                                                                                                       let q9 : (Tropic.Basis Mist.kit) := { base := 13, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h =>
                                                                                                                                               q6) fun h => Real.log q5) (Tropic.fork Mist.kit 2 (fun h => Real.log q4) fun h =>
                                                                                                                                               Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q5))) (Tropic.fork Mist.kit 5
                                                                                                         (Tropic.fork Mist.kit 4 (fun h => Real.log q7) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q7)) (Tropic.fork Mist.kit 6
                                                                                                         (fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q8)) (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h =>
                                                                                                         Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q4)))) }
                                                                                                       have q10 := Tropic.spot_intro Mist.kit q9 1 (Real.log q5) 13 rfl rfl
                                                                                                       have q11 := Tropic.spot_intro Mist.kit q9 2 (Real.log q4) 13 rfl rfl
                                                                                                       have q12 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q5)
                                                                                                       have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q9 0 q6 13 rfl rfl) _ _ q10 _ _ q11 q12
                                                                                                       have q14 := Tropic.spot_intro Mist.kit q9 3 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q5)) 13 rfl rfl
                                                                                                       have q15 := Tropic.spot_intro Mist.kit q9 4 (Real.log q7) 13 rfl rfl
                                                                                                       have q16 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q5)
                                                                                                       have q17 := Tropic.spot_intro Mist.kit q9 5 (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q7)) 13 rfl rfl
                                                                                                       have q18 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q7)
                                                                                                       have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q14 _ _ q10 _ _ q15 q16) _ (Tropic.Lin.radd _ _ _ _ q17 _ _ q15 _ _ q11 q18)
                                                                                                       have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q19
                                                                                                       let q26 := Tropic.Op.sub Mist.kit q5 q8
                                                                                                       have q28 := fun (q25 : Tropic.Good Mist.kit true true q26) => @Iff.mp (q8 < 1) _ (Tropic.Op.ltNot Mist.kit q8 q5) hx (@Iff.mpr _ _
                                                                                                         (@Tropic.Op.leSub _ q5 q8) q25)
                                                                                                       have q30 := fun (q24 : ¬Tropic.Good Mist.kit true false q5) => Mist.Rule.bridge_pn q5 q8 false q28 (@And.left _ _
                                                                                                         (@Mist.Abs.basic _ _ q2 _)) (Tropic.Step.sign_cover _ _ q24)
                                                                                                       have q32 := Tropic.spot_intro Mist.kit q9 6 (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q8)) 13 rfl rfl
                                                                                                       have q33 := Tropic.spot_intro Mist.kit q9 7 (Real.log q8) 13 rfl rfl
                                                                                                       have q34 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log q8)
                                                                                                       have q35 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q32 _ _ q33 _ _ q10 q34)
                                                                                                       have q36 := Tropic.spot_intro Mist.kit q9 8 (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q4)) 13 rfl rfl
                                                                                                       have q37 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log q4)
                                                                                                       have q38 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q36 _ _ q11 _ _ q33 q37)
                                                                                                       have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ (Tropic.Lin.rzPlus _ _ _ q35 _ q38)
                                                                                                       have q42 := fun (q40 : ¬Tropic.Good Mist.kit true false q26) => @Iff.mp (q8 < 1) _ (Tropic.Op.ltNot Mist.kit q8 q5) hx (@Iff.mpr _ _
                                                                                                         (@Tropic.Op.leSub _ q5 q8) (@Tropic.Step.sign_cover _ q26 q40))
                                                                                                       have q43 := @Mist.Ultra.sub _ _ _ (DFunLike.coe g q3) q3 (@World.instUltraComplexVFin p e)
                                                                                                       have q52 := Mist.Rule.bridge_pn q5 q8 false q28 (@And.left _ _ (@Mist.Abs.basic _ _ q2 _))
                                                                                                       have q63 := fun (q1 : ¬q4 ≤ 1) => have q23 := (fun (q22 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q5)) => q1
                                                                                                         (@Iff.mpr _ _ (@Tropic.Op.leSub _ q4 q5) q22) :); have q46 := (Mist.Rule.bridge_pn q4 q5 false q23 (Classical.byContradiction q30) :);
                                                                                                         have q54 := (fun (q31 : ¬DFunLike.coe q2 (DFunLike.coe g q3) ≤ DFunLike.coe q2 q3) => have q44 := (Tropic.Op.orElim _ _ (And.right
                                                                                                         (And.right q43)) q31 :); have q45 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q8 q4))
                                                                                                         (Tropic.Op.eqSub Mist.kit q8 q4) q44 :); have q47 := (Mist.Rule.bridge_np q8 q4 false (Tropic.Step.of_zero _ _ false q45) q46 :);
                                                                                                         have q48 := (Mist.Rule.bridge_l q5 q8 false (Classical.byContradiction q42) q47 :); have q49 := (Tropic.Step.of_zero Mist.kit
                                                                                                         (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q4)) false (Mist.Rule.bridge_eq _ _ q45) :); have q50 := (Tropic.Lin.plus _ _ _ _
                                                                                                         (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Lin.ofGood _ _ true q6 false _ _ q32 q48) (Tropic.Pack.spot (Nat.pow 13 8))
                                                                                                         (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q36 q49) :); have q51 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q39) _ q50 :);
                                                                                                         (Tropic.Lin.finish Mist.kit q9 true q6 true (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro Mist.kit q9 0 q6 13 rfl rfl)
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                                                                                                         (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap
                                                                                                         (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8))
                                                                                                         (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                         (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 8)))) q51 0 (@Tropic.checked _ q9 _ 13 rfl rfl)
                                                                                                         (Mist.Rule.bridge_s q4 q5 false q23 q52) :) :); have q55 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q7))
                                                                                                         (Tropic.Op.leSub Mist.kit q4 q7) (Classical.byContradiction q54) :); have q57 := (fun (q21 : Tropic.Good Mist.kit true true q7) =>
                                                                                                         Mist.Rule.bridge_pn q4 q5 false q23 (Classical.byContradiction q30) (Mist.Rule.bridge_nn q4 q7 true q55 q21) :);
                                                                                                         have q58 := (Mist.Rule.bridge_lr q7 q5 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q7 q5) ix) q57 :);
                                                                                                         have q59 := (Tropic.Lin.ofGood _ _ true q6 true _ _ q17 (Mist.Rule.bridge_lr q4 q7 false q55 q46) :);
                                                                                                         have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))
                                                                                                         (Tropic.Lin.ofGood _ _ true q6 true _ _ q14 q58) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q59 :);
                                                                                                         have q61 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q20) _ q60 :);
                                                                                                         (Tropic.Lin.finish Mist.kit q9 true q6 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus
                                                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot
                                                                                                            (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                            (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))
                                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap
                                                                                                            (Tropic.Pack.spot (Nat.pow 13 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap
                                                                                                            (Tropic.Pack.spot (Nat.pow 13 5))))) q61 0 (@Tropic.checked _ q9 _ 13 rfl rfl) (Mist.Rule.bridge_s q4 q5 false q23 q52) :)
                                                                                                       exact Classical.byContradiction q63)⟩
  have b := E.xy_lower _ h hp
  rw [good.unit, Real.sqrt_one, one_mul, E.auto_x, E.auto_y] at b
  exact b.trans_lt (max_lt hx (hg _ y iy))

lemma inertia_eval {K' : Type*} [Field K'] [NumberField K']
    {σ τ : Gal(K'/ℚ)} {v : FinEmb K' p}
    (h : IsInertia v (σ * τ⁻¹)) (x : K') (hx : ‖v (τ x)‖ ≤ 1) :
    ‖v (σ x) - v (τ x)‖ < 1 ∧ ‖v (σ x)‖ ≤ 1 := by
  have he : ‖v (σ x) - v (τ x)‖ < 1 := by simpa using h (τ x) hx
  exact ⟨he, by simpa using
    (IsUltrametricDist.norm_add_le_max ..).trans (max_le he.le hx)⟩

variable [NumberField K] [IsGalois ℚ K]
    {v : FinEmb K p} {τ : Gal(K/ℚ)} (A : Arena E u K)

abbrev Circle (v : FinEmb K p) (τ : Gal(K/ℚ)) :=
  {σ : Gal(K/ℚ) // IsInertia v (σ * τ⁻¹)}

def Circle.base (v : FinEmb K p) (τ : Gal(K/ℚ)) : Circle v τ :=
  ⟨τ, by simp [IsInertia]⟩

/-- The polynomial used to pair against the gauge rows. -/
def rowVar (x : ℂ) : ℂ[X] := C x * (1 + X)

def Circle.node (σ : Circle v τ) := rowVar (A.h σ.val : ℂ)

lemma h_norm (e : ℂ ≃+* Cp p) (σ : Gal(K/ℚ)) :
    (World.fin e).v (A.h σ : ℂ) = 1 :=
  A.theta_unit _ ((e.toRingHom.comp K.val.toRingHom).comp (σ⁻¹ : Gal(K/ℚ)))

lemma node_poly (e : ℂ ≃+* Cp p) (σ : Circle v τ) :
    Circle.node A σ ∈ polys (slice K e) :=
  mul_mem (polys.c ⟨Subtype.property _, (h_norm A e _).le⟩) (add_mem (one_mem _) polys.x)

lemma h_close (he : ∀ x : K, e x = v (τ x)) (σ : Circle v τ) :
    (World.fin e).v ((A.h σ.val : ℂ) - A.h τ) < 1 := by
  change ‖e _‖ < 1
  have hn := inertia_eval σ.property (A.h σ.val)
    (by rw [← he]; exact (h_norm A e _).le)
  rw [map_sub, he, he, norm_sub_rev]
  simpa [Arena.h] using hn.1

include A in
private lemma shift_three (good : E.Good p) (e : ℂ ≃+* Cp p) (P : Pt) :
    ∃ U ∈ Defined E K, E.rho (.fin e) ((P+U)+(P+U)) = 1 ∧
      ∀ g : AutC, (∀ x ∈ K, (World.fin e).v x ≤ 1 → (World.fin e).v (g x-x) < 1) →
        E.auto g U = U := by
  by_cases h : E.rho (.fin e) (P+P) = 1
  · exact ⟨0,zero_mem _,by simpa, by simp⟩
  let U := (5:ℕ) • A.b15
  have hu : U ∈ Defined E K := nsmul_mem A.b15_mem _
  have hv : U ∈ grid 3 := by
    rw [mem_grid]
    unfold U
    rw [← mul_smul, ← addOrderOf_dvd_iff_nsmul_eq_zero,A.b15_order]; decide
  have h3 := (World.v_nat_unit e 3).mpr (Nat.not_dvd_of_pos_of_lt (by decide)
    (lt_of_lt_of_le (by decide) good.1))
  have h2 := E.rho_grid_unit _ h3 (add_mem hv hv) (by
    rw [← two_smul ℕ]
    unfold U
    rw [← mul_smul, Ne, ← addOrderOf_dvd_iff_nsmul_eq_zero,A.b15_order]; decide)
  refine ⟨U,hu,?_,?_⟩
  · rw [show (P+U)+(P+U) = (P+P)+(U+U) by abel]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q2 := Model.rho E.toModel (World.fin e) (P + P + (U + U))
     let q3 := Model.rho E.toModel (World.fin e) (P + P)
     let q4 := Tropic.Step.one Mist.kit
     let q5 := Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)
     let q6 := Model.rho E.toModel (World.fin e) (U + U)
     let q7 := Tropic.Op.sup Mist.kit q3 q2
     let q8 := Real.log q7
     have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q10 := World.loss (World.fin e) 2
     let q11 := Tropic.Op.mul Mist.kit q10 q7
     let q12 := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q4)
     let q13 : (Tropic.Basis Mist.kit) := { base := 25, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Real.log q3))
                                              (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit q8 (Real.log q3)) (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q10)))
                                              (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q10) q8) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q10) q8) (Real.log q11)) fun h => Real.log q11)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q11)) fun h => q12) (Tropic.fork Mist.kit 12 (fun h => Real.log q2)
       fun h => Tropic.Op.sub Mist.kit q8 (Real.log q2)))) }
     have q14 := Tropic.spot_intro Mist.kit q13 1 (Real.log q4) 25 rfl rfl
     have q15 := Tropic.spot_intro Mist.kit q13 2 (Real.log q3) 25 rfl rfl
     have q16 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q4)
     have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 0 q5 25 rfl rfl) _ _ q14 _ _ q15 q16
     have q18 := Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ q13 3 _ 25 rfl rfl) _ _ q14 (Mist.Rule.eq_log _ q4 h2)
     have q19 := Tropic.spot_intro Mist.kit q13 4 (Tropic.Op.sub Mist.kit q8 (Real.log q3)) 25 rfl rfl
     have q20 := Tropic.Lin.radd _ _ _ _ q19 _ _ q15 _ _ (Tropic.spot_intro Mist.kit q13 5 q8 25 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log q3))
     have q21 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q20)
     have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q13 _ _ (@Tropic.spot_intro _ q13 6 _ 25 rfl rfl) q8 _ (Tropic.spot_intro Mist.kit q13 5 q8 25 rfl rfl) _ _ (@Tropic.spot_intro _ q13 7 _ 25 rfl rfl) rfl) _
       (@Tropic.Lin.rzNeg _ q13 _ (@Tropic.Lin.radd _ q13 _ _ (@Tropic.spot_intro _ q13 8 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q13 9 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q13 7 _ 25 rfl rfl) (@Tropic.Op.subRow _ _ _)))
     have q23 := Tropic.spot_intro Mist.kit q13 6 (Real.log q10) 25 rfl rfl
     have q24 := @World.loss_ultra _ (@World.instUltraComplexVFin p e) 2
     have q25 := Tropic.Lin.req _ _ _ _ q23 _ _ q14 (Mist.Rule.eq_log _ q4 q24)
     have q26 := Tropic.spot_intro Mist.kit q13 10 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q11)) 25 rfl rfl
     have q27 := Tropic.spot_intro Mist.kit q13 9 (Real.log q11) 25 rfl rfl
     have q28 := Tropic.spot_intro Mist.kit q13 3 (Real.log q6) 25 rfl rfl
     have q29 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q11)
     have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q26 _ _ q27 _ _ q28 q29) _ (Tropic.Lin.rzNeg _ _ _ q25)
     have q31 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q30)
     have q32 := Tropic.Step.of_zero Mist.kit (Real.log q4) true Real.log_one
     have q33 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q31) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q14 q32)
     have q35 := Tropic.spot_intro Mist.kit q13 12 (Real.log q2) 25 rfl rfl
     have q36 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q4)
     have q37 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 11 q12 25 rfl rfl) _ _ q14 _ _ q35 q36
     have q38 := Tropic.spot_intro Mist.kit q13 13 (Tropic.Op.sub Mist.kit q8 (Real.log q2)) 25 rfl rfl
     have q39 := Tropic.Lin.radd _ _ _ _ q38 _ _ q35 _ _ (Tropic.spot_intro Mist.kit q13 5 q8 25 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log q2))
     have q40 := Tropic.Lin.rzPlus _ _ _ q37 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q39)
     have q41 := Tropic.Lin.rzPlus _ _ _ q40 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q30)
     have q42 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q41) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q14 q32)
     let q47 := Tropic.Op.sub Mist.kit q3 q4
     have q48 := @Iff.mp (q3 ≤ 1) (Tropic.Good Mist.kit true true q47) (Tropic.Op.leSub Mist.kit q3 q4) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ _ _)))
     have q50 := fun (q46 : Tropic.Good Mist.kit true false q47) => have q49 := (@Iff.mpr (q3 = 1) (Tropic.Good Mist.kit false false q47) (Tropic.Op.eqSub Mist.kit q3 q4) (Tropic.Step.sign_zero _ _ q46 q48) :);
       (Iff.mp (@Iff.refl _) h q49 :)
     have q51 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q11)) (Tropic.Op.leSub Mist.kit q6 q11) (@And.right _ _ (@And.right _ _ (@Model.rho_add_rules _ _ _ _)))
     have q52 := Mist.Rule.bridge_nn q7 q3 false (Tropic.Op.maxX Mist.kit q3 q2) (@And.left _ _ (@Model.rho_basic _ _ _))
     have q56 := fun (q45 : Tropic.Good Mist.kit false false q10) => have q53 := (Tropic.Step.prod_sign _ _ q7 q11 rfl _ false (Tropic.Step.of_zero Mist.kit q10 true q45) q52 :); have q54 := (@Iff.mp (Tropic.Good Mist.kit true true q6)
       (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ q4 true h2) (Mist.Rule.bridge_nn q6 q11 true q51 q53) :); (Mist.Rule.bridge_pn q3 q4 true q50 q54 (@And.left _ _ (@Model.rho_basic _ _ _)) :)
     let q59 := Model.rho E.toModel (World.fin e) A.b15
     have q60 := @Iff.mp (q59 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q59 q4)) (Tropic.Op.leSub Mist.kit q59 q4) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ _ _)))
     have q62 := fun (q58 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q59 q4 true q60 q58 (@And.left _ _ (@Model.rho_basic _ _ _))
     have q63 := @Iff.mpr (Tropic.Good Mist.kit true false q10) (Tropic.Good Mist.kit true false q4) (Mist.Rule.eq_sign _ q4 false q24) (Classical.byContradiction q62)
     have q67 := fun (q57 : Tropic.Good Mist.kit false false q7) => have q64 := (Tropic.Step.prod_sign _ _ _ q11 rfl _ _ q63 (Tropic.Step.of_zero _ _ true q57) :); have q65 := (@Iff.mp (Tropic.Good Mist.kit true true q6)
       (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ q4 true h2) (Mist.Rule.bridge_nn q6 q11 true q51 q64) :); (Mist.Rule.bridge_pn q3 q4 true q50 q65 (@And.left _ _ (@Model.rho_basic _ _ _)) :)
     have q68 := Tropic.Step.prod_nz Mist.kit q10 q7 q11 (@Eq.refl ℝ q11) q56 q67
     have q69 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) q8) (Real.log q11)) false (Mist.Rule.log_mul _ _ _ rfl q68)
     have q70 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro _ q13 8 _ 25 rfl rfl) q69
     have q73 := fun (q71 : Tropic.Good Mist.kit true true q6) => Mist.Rule.bridge_pn q3 q4 true q50 (@Iff.mp _ _ (Mist.Rule.eq_sign _ q4 true h2) q71) (@And.left _ _ (@Model.rho_basic _ _ _))
     have q74 := Tropic.Lin.ofGood _ _ true q12 true _ _ q26 (Mist.Rule.bridge_lr q6 q11 false q51 q73)
     have q75 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q70 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) q74
     let q78 := Tropic.Op.sub Mist.kit q2 q4
     have q79 := @Iff.mp (q2 ≤ 1) (Tropic.Good Mist.kit true true q78) (Tropic.Op.leSub Mist.kit q2 q4) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ _ _)))
     have q92 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro _ q13 8 _ 25 rfl rfl) q69
     have q93 := Tropic.Lin.ofGood _ _ true q5 true _ _ q26 (Mist.Rule.bridge_lr q6 q11 false q51 q73)
     have q94 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q92 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) q93
     have q103 := fun (q1 : ¬q2 = 1) => have q81 := (fun (q77 : Tropic.Good Mist.kit true false q78) => have q80 := (@Iff.mpr (q2 = 1) (Tropic.Good Mist.kit false false q78) (Tropic.Op.eqSub Mist.kit q2 q4)
       (Tropic.Step.sign_zero _ _ q77 q79) :); (q1 q80 :) :); have q89 := (fun (q34 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q7 q3)) => have q43 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q3 q2 q34) :);
       have q44 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q8 (Real.log q2)) true q43 :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))
       (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q38 q44) _ q75 :); have q83 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q3 q2 q34) :); have q87 := (fun (q82 : Tropic.Good Mist.kit true true q2) =>
       have q84 := (Tropic.Step.prod_sign _ _ q7 q11 rfl _ true q63 (Mist.Rule.bridge_nn q7 q2 true q83 q82) :); have q85 := (@Iff.mp (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ q4 true h2)
       (Mist.Rule.bridge_nn q6 q11 true q51 q84) :); (Mist.Rule.bridge_pn q3 q4 true q50 q85 (@And.left _ _ (@Model.rho_basic _ _ _)) :) :); (Tropic.Lin.finish Mist.kit q13 true q12 false (Tropic.Pack.spot (Nat.pow 25 11))
       (Tropic.spot_intro Mist.kit q13 11 q12 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 1)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot
       (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 25 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q76) 0 (@Tropic.checked _ q13 _ 25 rfl rfl)
       (Mist.Rule.bridge_sr q2 q4 false q81 q87) :) :); have q90 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q89) :); have q91 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q8 (Real.log q3)) true q90 :);
       have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q19 q91) _ q94 :); have q97 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q89) :);
       have q101 := (fun (q96 : Tropic.Good Mist.kit true true q3) => have q98 := (Tropic.Step.prod_sign _ _ q7 q11 rfl _ true q63 (Mist.Rule.bridge_nn q7 q3 true q97 q96) :); have q99 := (@Iff.mp (Tropic.Good Mist.kit true true q6)
       (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ q4 true h2) (Mist.Rule.bridge_nn q6 q11 true q51 q98) :); (Mist.Rule.bridge_pn q3 q4 true q50 q99 (@And.left _ _ (@Model.rho_basic _ _ _)) :) :);
       (Tropic.Lin.finish Mist.kit q13 true q5 false (Tropic.Pack.spot (Nat.pow 25 0)) (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 9)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))))))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))))
          (Tropic.Lin.plus _ _ _ _ _ q33 _ q95) 0 (@Tropic.checked _ q13 _ 25 rfl rfl) (Mist.Rule.bridge_sr q3 q4 false q50 q101) :)
     exact Classical.byContradiction q103)
  intro g hg
  rw [← sub_eq_zero]
  by_contra hn
  have h' : E.auto g U ∈ grid 3 := by rw [mem_grid, ← map_nsmul, mem_grid.mp hv, map_zero]
  exact (close_integral good hg hu (by (set_option backward.isDefEq.respectTransparency false in
                                        rename_i qi1 qi2
                                        let q2 := Model.rho E.toModel (World.fin e) U
                                        let q3 := Real.log q2
                                        let q4 := Tropic.Step.one Mist.kit
                                        let q5 := Tropic.Op.sub Mist.kit q3 (Real.log q4)
                                        let q6 := Model.rho E.toModel (World.fin e) (U + U)
                                        let q7 := Real.log q6
                                        let q8 := Tropic.Op.sup Mist.kit q2 q2
                                        let q9 := Real.log q8
                                        let q10 := Tropic.Op.sub Mist.kit q9 q3
                                        have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                        let q12 := World.loss (World.fin e) 2
                                        let q13 := Tropic.Op.add Mist.kit (Real.log q12) q9
                                        let q14 := Tropic.Op.mul Mist.kit q12 q8
                                        let q15 := Real.log q14
                                        let q16 := Tropic.Op.sub Mist.kit q13 q15
                                        let q17 : (Tropic.Basis Mist.kit) := { base := 25, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h =>
                                                                                 q3) (Tropic.fork Mist.kit 3 (fun h => q7) fun h => q10))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => q9) (Tropic.fork Mist.kit 6 (fun h =>
                                          Real.log q12) fun h => q13)) (Tropic.fork Mist.kit 8 (fun h => q16) (Tropic.fork Mist.kit 9 (fun h => q15) fun h => Tropic.Op.sub Mist.kit q7 q15))) }
                                        have q18 := Tropic.spot_intro Mist.kit q17 1 (Real.log q4) 25 rfl rfl
                                        have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q17 0 q5 25 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro Mist.kit q17 2 q3 25 rfl rfl) (Tropic.Op.subRow Mist.kit q3 (Real.log q4))
                                        have q20 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q17 3 q7 25 rfl rfl) _ _ q18 (Mist.Rule.eq_log _ q4 h2)
                                        have q21 := Tropic.Lin.radd Mist.kit q17 q10 (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.spot_intro Mist.kit q17 4 q10 25 rfl rfl) q3 (Tropic.Pack.spot (Nat.pow 25 2))
                                          (Tropic.spot_intro Mist.kit q17 2 q3 25 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.spot_intro Mist.kit q17 5 q9 25 rfl rfl) (Tropic.Op.subRow Mist.kit q9 q3)
                                        have q22 := Tropic.Lin.rzPlus Mist.kit q17 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) q20 (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) q21
                                        have q23 := Tropic.spot_intro Mist.kit q17 6 (Real.log q12) 25 rfl rfl
                                        have q24 := Tropic.Lin.radd _ _ _ _ q23 _ _ (Tropic.spot_intro Mist.kit q17 5 q9 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 7 q13 25 rfl rfl) rfl
                                        have q25 := Tropic.Lin.radd Mist.kit q17 q16 (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.spot_intro Mist.kit q17 8 q16 25 rfl rfl) q15 (Tropic.Pack.spot (Nat.pow 25 9))
                                          (Tropic.spot_intro Mist.kit q17 9 q15 25 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.spot_intro Mist.kit q17 7 q13 25 rfl rfl) (Tropic.Op.subRow Mist.kit q13 q15)
                                        have q26 := Tropic.Lin.rzNeg Mist.kit q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 25 7)))) q25
                                        have q27 := @World.loss_ultra _ (@World.instUltraComplexVFin p e) 2
                                        have q28 := Tropic.Lin.req _ _ _ _ q23 _ _ q18 (Mist.Rule.eq_log _ q4 q27)
                                        have q29 := Tropic.spot_intro Mist.kit q17 10 (Tropic.Op.sub Mist.kit q7 q15) 25 rfl rfl
                                        have q30 := Tropic.Lin.radd _ _ _ _ q29 _ _ (Tropic.spot_intro Mist.kit q17 9 q15 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 3 q7 25 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q15)
                                        have q31 := Tropic.Lin.rzPlus _ _ _ q30 _ (Tropic.Lin.rzNeg _ _ _ q28)
                                        have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q24 _ q26) _ q31
                                        have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q22) _ q32
                                        have q34 := Tropic.Step.of_zero Mist.kit (Real.log q4) true Real.log_one
                                        have q35 := Tropic.Lin.plus Mist.kit q17 true q5 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1)))
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 25 1)))))))) (Tropic.Lin.ofZero _ _ true q5 _ q33) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q18 q34)
                                        have q37 := fun (q36 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q8 q2)) => q36 (Tropic.Op.maxComp Mist.kit q2 q2 q36)
                                        have q38 := Mist.Rule.bridge_eq _ _ (Classical.byContradiction q37)
                                        have q39 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro Mist.kit q17 4 q10 25 rfl rfl) (Tropic.Step.of_zero Mist.kit q10 true q38)
                                        let q42 := Tropic.Op.sub Mist.kit q2 q4
                                        have q43 := @Iff.mp (Model.rho E.toModel (World.fin e) (5 • A.b15) ≤ 1) (Tropic.Good Mist.kit true true q42) (Tropic.Op.leSub Mist.kit q2 q4) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ _ _)))
                                        let q47 := Model.rho E.toModel (World.fin e) A.b15
                                        have q48 := @Iff.mp (q47 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q47 q4)) (Tropic.Op.leSub Mist.kit q47 q4) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ _ _)))
                                        have q50 := fun (q46 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q47 q4 true q48 q46 (@And.left _ _ (@Model.rho_basic _ _ _))
                                        have q51 := @Iff.mpr (Tropic.Good Mist.kit true false q12) (Tropic.Good Mist.kit true false q4) (Mist.Rule.eq_sign _ q4 false q27) (Classical.byContradiction q50)
                                        let q52 := Tropic.Op.sup Mist.kit q6 q2
                                        let q53 := Tropic.Op.mul Mist.kit q12 q52
                                        have q54 := And.right (Model.rho_add_rules E.toModel (World.fin e) U U)
                                        have q55 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q53)) (Tropic.Op.leSub Mist.kit q2 q53) (And.left q54)
                                        have q56 := Mist.Rule.bridge_nn q52 q6 false (Tropic.Op.maxX Mist.kit q6 q2) (@Iff.mpr _ _ (@Mist.Rule.eq_sign q6 q4 _ h2) (Classical.byContradiction q50))
                                        have q58 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q37)
                                        have q87 := fun (q1 : ¬q2 = 1) => have q45 := (fun (q41 : Tropic.Good Mist.kit true false q42) => have q44 := (@Iff.mpr (q2 = 1) (Tropic.Good Mist.kit false false q42) (Tropic.Op.eqSub Mist.kit q2 q4)
                                          (Tropic.Step.sign_zero _ _ q41 q43) :); (q1 q44 :) :); have q64 := (fun (q40 : Tropic.Good Mist.kit false false q12) => have q57 := (Tropic.Step.prod_sign _ _ q52 q53 rfl _ false
                                          (Tropic.Step.of_zero Mist.kit q12 true q40) q56 :); have q59 := (Mist.Rule.bridge_nn q8 q2 true q58 (Mist.Rule.bridge_nn q2 q53 true q55 q57) :);
                                          have q60 := (Tropic.Step.prod_sign _ _ q8 q14 rfl _ true q51 q59 :); have q61 := (Mist.Rule.bridge_nn q6 q14 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q14) (@And.left _ _
                                          (@Model.rho_add_rules _ _ U U))) q60 :); have q62 := (@Iff.mp (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ q4 true h2) q61 :);
                                          (Mist.Rule.bridge_pn q2 q4 true q45 q62 (@And.left _ _ (@Model.rho_basic _ _ _)) :) :); have q70 := (fun (q65 : Tropic.Good Mist.kit false false q8) =>
                                          have q66 := (Tropic.Step.prod_sign _ _ _ q14 rfl _ _ q51 (Tropic.Step.of_zero _ _ true q65) :); have q67 := (Mist.Rule.bridge_nn q6 q14 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q14) (@And.left _ _
                                          (Model.rho_add_rules E.toModel (World.fin e) U U))) q66 :); have q68 := (@Iff.mp (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ q4 true h2) q67 :);
                                          (Mist.Rule.bridge_pn q2 q4 true q45 q68 (@And.left _ _ (@Model.rho_basic _ _ _)) :) :); have q71 := (Tropic.Step.prod_nz Mist.kit q12 q8 q14 (@Eq.refl ℝ q14) q64 q70 :);
                                          have q72 := (Tropic.Step.of_zero Mist.kit q16 false (Mist.Rule.log_mul _ _ _ rfl q71) :); have q73 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro Mist.kit q17 8 q16 25 rfl rfl) q72 :);
                                          have q76 := (fun (q74 : Tropic.Good Mist.kit true true q6) => Mist.Rule.bridge_pn q2 q4 true q45 (@Iff.mp _ _ (Mist.Rule.eq_sign _ q4 true h2) q74) (@And.left _ _ (@Model.rho_basic _ _ _)) :);
                                          have q77 := (Mist.Rule.bridge_lr q6 q14 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q14) (@And.left _ _ (Model.rho_add_rules E.toModel (World.fin e) U U))) q76 :); have q78 := (Tropic.Lin.plus _ _ _ _
                                          (Tropic.Pack.spot (Nat.pow 25 8)) q73 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Lin.ofGood _ _ true q5 true _ _ q29 q77) :); have q79 := (Tropic.Lin.plus _ _ _ _
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) q39 _ q78 :); have q85 := (fun (q80 : Tropic.Good Mist.kit true true q2) => have q81 := (Tropic.Step.prod_sign _ _ q8 q14 rfl _ true q51
                                          (Mist.Rule.bridge_nn q8 q2 true q58 q80) :); have q82 := (Mist.Rule.bridge_nn q6 q14 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q14) (@And.left _ _ (Model.rho_add_rules E.toModel
                                          (World.fin e) U U))) q81 :); have q83 := (@Iff.mp (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ q4 true h2) q82 :);
                                          (Mist.Rule.bridge_pn q2 q4 true q45 q83 (@And.left _ _ (@Model.rho_basic _ _ _)) :) :);
                                          (Tropic.Lin.finish Mist.kit q17 true q5 false (Tropic.Pack.spot (Nat.pow 25 0)) (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 2)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot
                                             (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 9)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 9)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))))))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 25 10)))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q79) 0 (@Tropic.checked _ q17 _ 25 rfl rfl) (Mist.Rule.bridge_sr q2 q4 false q45 q85) :)
                                        exact Classical.byContradiction q87))).ne
    (E.rho_grid_unit _ h3 (sub_mem h' hv) hn)

variable {A} {z : Gal(K/ℚ) → Pt}

def Still (v : FinEmb K p) (τ : Gal(K/ℚ)) (z : Gal(K/ℚ) → Pt) : Prop :=
  ∀ σ, IsInertia v (σ * τ⁻¹) → z σ = z τ

theorem ram_track (need : A.Need p) (hd : ∀ σ, z σ ∈ Defined E K)
    (hf : Still v τ z ∨ A.Follows v τ z) :
    ∃ e : ℂ ≃+* Cp p, (∀ x : K, e x = v (τ x)) ∧
      ∃ a : Circle v τ → Option (Arc E K),
        (Still v τ z → ∀ σ, a σ = none) ∧
        (dial A e need (hd τ)).Track (fun σ => z σ.val) (Circle.node A) a := by
  by_cases hs : Still v τ z
  · obtain ⟨e,he⟩ := extendFinite (K := K) (v.comp τ)
    exact ⟨e,he,_,fun _ _ => rfl, Dial.still _ (fun σ => hs _ σ.property)
      (dial A e need (hd τ)).mem (hd τ) (node_poly A e)⟩
  obtain ⟨e,he,L,hL,P,hP,g,hg,hz,gen⟩ := hf.resolve_left hs
  have gen' (x) (hx : x ∈ L) (h : (World.fin e).v x ≤ 1) :
      ∃ f ∈ polys (ball e), ∀ σ : Circle v τ, Polynomial.eval (A.h σ.val : ℂ) f = g σ.val x := by
    obtain ⟨f,hf,he⟩ := gen x hx h
    exact ⟨f, polys.mem.mpr hf,fun σ => he _ σ.property⟩
  have inertia (σ : Circle v τ) (x) (hx : x ∈ L) (h : (World.fin e).v x ≤ 1) :
      (World.fin e).v (g σ.val x-x) < 1 := by
    obtain ⟨f,hf,h⟩ := gen' x hx h
    have eq : f.eval (A.h τ : ℂ) = x := (h (Circle.base v τ)).trans (hg x hx)
    rw [← h, ← eq]
    exact (eval_close hf (h_norm A e _).le (h_norm A e _).le).trans_lt (h_close A he σ)
  obtain ⟨U,hu,hfar,hfix⟩ := shift_three A need.good e P
  have hW := add_mem hP (Defined.mono hL hu)
  have diff (σ : Circle v τ) :
      z σ.val - z τ = E.auto (g σ.val) (P+U) - (P+U) := by
    rw [map_add, hfix _ (fun x hx => inertia σ x (hL hx)), add_sub_add_right_eq_sub]
    exact hz _ σ.property
  let D := dial A e need (hd τ)
  have hr : E.rho (.fin e) (P+U) = 1 := by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 := Model.rho E.toModel (World.fin e) (P + U)
                                            let q3 := Real.log q2
                                            let q4 := Tropic.Step.one Mist.kit
                                            let q5 := Tropic.Op.sub Mist.kit q3 (Real.log q4)
                                            let q6 := Model.rho E.toModel (World.fin e) (P + U + (P + U))
                                            let q7 := Real.log q6
                                            let q8 := Tropic.Op.sup Mist.kit q2 q2
                                            let q9 := Real.log q8
                                            let q10 := Tropic.Op.sub Mist.kit q9 q3
                                            have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                            let q12 := World.loss (World.fin e) 2
                                            let q13 := Tropic.Op.add Mist.kit (Real.log q12) q9
                                            let q14 := Tropic.Op.mul Mist.kit q12 q8
                                            let q15 := Real.log q14
                                            let q16 := Tropic.Op.sub Mist.kit q13 q15
                                            let q17 : (Tropic.Basis Mist.kit) := { base := 25, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2
                                                                                     (fun h => q3) (Tropic.fork Mist.kit 3 (fun h => q7) fun h => q10))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => q9) (Tropic.fork Mist.kit 6
                                              (fun h => Real.log q12) fun h => q13)) (Tropic.fork Mist.kit 8 (fun h => q16) (Tropic.fork Mist.kit 9 (fun h => q15) fun h => Tropic.Op.sub Mist.kit q7 q15))) }
                                            have q18 := Tropic.spot_intro Mist.kit q17 1 (Real.log q4) 25 rfl rfl
                                            have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q17 0 q5 25 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro Mist.kit q17 2 q3 25 rfl rfl) (Tropic.Op.subRow Mist.kit q3 (Real.log q4))
                                            have q20 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q17 3 q7 25 rfl rfl) _ _ q18 (Mist.Rule.eq_log _ q4 hfar)
                                            have q21 := Tropic.Lin.radd Mist.kit q17 q10 (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.spot_intro Mist.kit q17 4 q10 25 rfl rfl) q3 (Tropic.Pack.spot (Nat.pow 25 2))
                                              (Tropic.spot_intro Mist.kit q17 2 q3 25 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.spot_intro Mist.kit q17 5 q9 25 rfl rfl) (Tropic.Op.subRow Mist.kit q9 q3)
                                            have q22 := Tropic.Lin.rzPlus Mist.kit q17 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) q20 (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) q21
                                            have q23 := Tropic.spot_intro Mist.kit q17 6 (Real.log q12) 25 rfl rfl
                                            have q24 := Tropic.Lin.radd _ _ _ _ q23 _ _ (Tropic.spot_intro Mist.kit q17 5 q9 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 7 q13 25 rfl rfl) rfl
                                            have q25 := Tropic.Lin.radd Mist.kit q17 q16 (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.spot_intro Mist.kit q17 8 q16 25 rfl rfl) q15 (Tropic.Pack.spot (Nat.pow 25 9))
                                              (Tropic.spot_intro Mist.kit q17 9 q15 25 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.spot_intro Mist.kit q17 7 q13 25 rfl rfl) (Tropic.Op.subRow Mist.kit q13 q15)
                                            have q26 := Tropic.Lin.rzNeg Mist.kit q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 25 7)))) q25
                                            have q27 := @World.loss_ultra _ (@World.instUltraComplexVFin p e) 2
                                            have q28 := Tropic.Lin.req _ _ _ _ q23 _ _ q18 (Mist.Rule.eq_log _ q4 q27)
                                            have q29 := Tropic.spot_intro Mist.kit q17 10 (Tropic.Op.sub Mist.kit q7 q15) 25 rfl rfl
                                            have q30 := Tropic.Lin.radd _ _ _ _ q29 _ _ (Tropic.spot_intro Mist.kit q17 9 q15 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 3 q7 25 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q15)
                                            have q31 := Tropic.Lin.rzPlus _ _ _ q30 _ (Tropic.Lin.rzNeg _ _ _ q28)
                                            have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q24 _ q26) _ q31
                                            have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q22) _ q32
                                            have q34 := Tropic.Step.of_zero Mist.kit (Real.log q4) true Real.log_one
                                            have q35 := Tropic.Lin.plus Mist.kit q17 true q5 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))))) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.swap
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))))) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.swap
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))))))) (Tropic.Lin.ofZero _ _ true q5 _ q33) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 25 1))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q18 q34)
                                            have q37 := fun (q36 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q8 q2)) => q36 (Tropic.Op.maxComp Mist.kit q2 q2 q36)
                                            have q38 := Mist.Rule.bridge_eq _ _ (Classical.byContradiction q37)
                                            have q39 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro Mist.kit q17 4 q10 25 rfl rfl) (Tropic.Step.of_zero Mist.kit q10 true q38)
                                            let q42 := Tropic.Op.sub Mist.kit q2 q4
                                            have q43 := @Iff.mp (q2 ≤ 1) (Tropic.Good Mist.kit true true q42) (Tropic.Op.leSub Mist.kit q2 q4) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ _ _)))
                                            let q47 := Model.rho E.toModel (World.fin e) U
                                            have q48 := @Iff.mp (q47 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q47 q4)) (Tropic.Op.leSub Mist.kit q47 q4) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ _ U)))
                                            have q50 := fun (q46 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q47 q4 true q48 q46 (@And.left _ _ (@Model.rho_basic _ _ U))
                                            have q51 := @Iff.mpr (Tropic.Good Mist.kit true false q12) (Tropic.Good Mist.kit true false q4) (Mist.Rule.eq_sign _ q4 false q27) (Classical.byContradiction q50)
                                            let q52 := Tropic.Op.sup Mist.kit (Model.rho E.toModel (World.fin e) P) q47
                                            let q53 := Tropic.Op.mul Mist.kit q12 q52
                                            have q54 := Tropic.Op.maxY Mist.kit (Model.rho E.toModel (World.fin e) P) q47
                                            have q55 := Mist.Rule.bridge_nn q52 q47 false q54 (@And.left _ _ (@Model.rho_basic _ _ U))
                                            have q57 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q53)) (Tropic.Op.leSub Mist.kit q2 q53) (@And.left _ _ (@Model.rho_add_rules _ _ P U))
                                            have q58 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q37)
                                            have q87 := fun (q1 : ¬q2 = 1) => have q45 := (fun (q41 : Tropic.Good Mist.kit true false q42) => have q44 := (@Iff.mpr (q2 = 1) (Tropic.Good Mist.kit false false q42)
                                              (Tropic.Op.eqSub Mist.kit q2 q4) (Tropic.Step.sign_zero _ _ q41 q43) :); (q1 q44 :) :); have q64 := (fun (q40 : Tropic.Good Mist.kit false false q12) =>
                                              have q56 := (Tropic.Step.prod_sign _ _ q52 q53 (@Eq.refl ℝ q53) _ false (Tropic.Step.of_zero Mist.kit q12 true q40) q55 :); have q59 := (Mist.Rule.bridge_nn q8 q2 true q58
                                              (Mist.Rule.bridge_nn q2 q53 true q57 q56) :); have q60 := (Tropic.Step.prod_sign _ _ q8 q14 rfl _ true q51 q59 :); have q61 := (Mist.Rule.bridge_nn q6 q14 true (@Iff.mp _ _
                                              (@Tropic.Op.leSub _ q6 q14) (@And.left _ _ (@Model.rho_add_rules _ _ _ _))) q60 :); have q62 := (@Iff.mp (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q4)
                                              (Mist.Rule.eq_sign _ q4 true hfar) q61 :); (Mist.Rule.bridge_pn q2 q4 true q45 q62 (@And.left _ _ (@Model.rho_basic _ _ _)) :) :); have q70 := (fun (q65 : Tropic.Good Mist.kit false false q8) =>
                                              have q66 := (Tropic.Step.prod_sign _ _ _ q14 rfl _ _ q51 (Tropic.Step.of_zero _ _ true q65) :); have q67 := (Mist.Rule.bridge_nn q6 q14 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q14)
                                              (@And.left _ _ (@Model.rho_add_rules _ _ _ _))) q66 :); have q68 := (@Iff.mp (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ q4 true hfar) q67 :);
                                              (Mist.Rule.bridge_pn q2 q4 true q45 q68 (@And.left _ _ (@Model.rho_basic _ _ _)) :) :); have q71 := (Tropic.Step.prod_nz Mist.kit q12 q8 q14 (@Eq.refl ℝ q14) q64 q70 :);
                                              have q72 := (Tropic.Step.of_zero Mist.kit q16 false (Mist.Rule.log_mul _ _ _ rfl q71) :); have q73 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro Mist.kit q17 8 q16 25 rfl rfl) q72 :);
                                              have q76 := (fun (q74 : Tropic.Good Mist.kit true true q6) => Mist.Rule.bridge_pn q2 q4 true q45 (@Iff.mp _ _ (Mist.Rule.eq_sign _ q4 true hfar) q74) (@And.left _ _ (@Model.rho_basic _ _ _)) :);
                                              have q77 := (Mist.Rule.bridge_lr q6 q14 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q14) (@And.left _ _ (@Model.rho_add_rules _ _ _ _))) q76 :); have q78 := (Tropic.Lin.plus _ _ _ _
                                              (Tropic.Pack.spot (Nat.pow 25 8)) q73 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Lin.ofGood _ _ true q5 true _ _ q29 q77) :); have q79 := (Tropic.Lin.plus _ _ _ _
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) q39 _ q78 :); have q85 := (fun (q80 : Tropic.Good Mist.kit true true q2) => have q81 := (Tropic.Step.prod_sign _ _ q8 q14 rfl _ true q51
                                              (Mist.Rule.bridge_nn q8 q2 true q58 q80) :); have q82 := (Mist.Rule.bridge_nn q6 q14 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q14) (@And.left _ _ (@Model.rho_add_rules _ _ _ _))) q81 :);
                                              have q83 := (@Iff.mp (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ q4 true hfar) q82 :); (Mist.Rule.bridge_pn q2 q4 true q45 q83 (@And.left _ _
                                              (@Model.rho_basic _ _ _)) :) :); (Tropic.Lin.finish Mist.kit q17 true q5 false (Tropic.Pack.spot (Nat.pow 25 0)) (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap
                                                                                  (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                  (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                  (Nat.pow 25 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot
                                                                                  (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8))
                                                                                  (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                  (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.swap
                                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                  (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap
                                                                                  (Tropic.Pack.spot (Nat.pow 25 10)))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q79) 0 (@Tropic.checked _ q17 _ 25 rfl rfl)
                                                                                  (Mist.Rule.bridge_sr q2 q4 false q45 q85) :)
                                            exact Classical.byContradiction q87)
  have hm (σ : Circle v τ) : z σ.val ∈ D.disk := by
    change E.rho (.fin e) (z σ.val - z τ) < 1
    rw [diff]
    exact close_integral need.good (inertia σ) hW hr
  let B : Dial E L e :=
    ⟨need.good,z τ,P+U-z τ,sub_mem hW (Defined.mono hL (hd τ)),by simpa⟩
  obtain ⟨f,hf,h⟩ := gen' _ (mem_defined.mp hW).1 (E.xy_int _ hr).1
  have val (σ : Circle v τ) : B.coord.eval (z σ.val) = f.eval (A.h σ.val : ℂ) := by
    rw [h, ← E.auto_x, B.eval]
    rw [show z σ.val + B.a = (z σ.val-z τ) + (P+U) by dsimp [B]; abel,
      diff, sub_add_cancel]
  have clean : B.disk.Clean L D.coord :=
    ⟨(FF.based_x L).shift (Defined.mono hL D.defined), D.clean.holds⟩
  obtain ⟨r,hR,h⟩ := B.through_eval (z := fun σ : Circle v τ => z σ.val)
    hm (fun σ => Defined.mono hL (hd _)) clean
  have hR' : r ∈ polys (ball e) := polys.mem.mpr fun i => (polys.cf hR i).2
  have eq (σ : Circle v τ) : (r.comp f).eval ((Circle.node A σ).eval 0) =
      D.coord.eval (z σ.val) := by simp [Circle.node,rowVar,h,val]
  have h1 (σ : Circle v τ) : (derivative (Circle.node A σ)).eval 0 ≠ 0 := by
    have hn : (A.h σ.val : ℂ) ≠ 0 := (World.fin e).v.pos_iff.mp (by rw [h_norm]; exact one_pos)
    simpa [Circle.node,rowVar] using hn
  obtain ⟨a,ha⟩ := D.track (z := fun σ : Circle v τ => z σ.val) hm (fun σ => hd _)
    (node_poly A e) h1 (polys.comp hR' hf) eq
  exact ⟨e,he,a,fun h => (hs h).elim,ha⟩

end OAI.NumberTheory.ShaFiniteness.Jets
