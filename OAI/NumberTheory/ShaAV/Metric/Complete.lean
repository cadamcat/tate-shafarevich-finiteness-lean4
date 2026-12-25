-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaAV.Metric.Aff
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Contraction principle in a chordal ball

A closed ball of radius <1 at a nonarchimedean world embeds isometrically
as a closed subset of an affine space over a complete field.
-/

public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace SAV.PV

variable (X : PV)

private lemma closed_aff {F : Type*} [NontriviallyNormedField F]
    (e : ℂ ≃+* F) (i : X.ι) :
    _root_.IsClosed ((fun x => e ∘ X.aff x i) '' {x | X.coord x i ≠ 0}) := by
  apply isClosed_of_closure_subset
  intro z hz
  let u := e.symm ∘ z
  have he : e ∘ u = z := funext fun j => e.apply_symm_apply _
  have hi : u i = 1 := by
    apply e.injective
    rw [map_one, show e (u i) = z i from congrFun he _]
    exact closure_minimal (t := {z : X.ι → F | z i = 1})
      (by rintro _ ⟨x,hx,rfl⟩; simpa [aff] using congrArg e (div_self hx))
      (isClosed_eq (show Continuous (fun z : X.ι → F => z i) from continuous_apply i) continuous_const) hz
  have hn : u ≠ 0 := by intro h; simp [h] at hi
  have hv (d : ℕ) (P : MvPolynomial X.ι ℂ) (hd : P.IsHomogeneous d)
      (hp : ∀ x, P.eval (X.coord x) = 0) : P.eval u = 0 := by
    apply e.injective
    change e.toRingHom _ = e.toRingHom _
    rw [MvPolynomial.map_eval, map_zero, show e.toRingHom ∘ u = z from he]
    refine closure_minimal (t := {z | (P.map e.toRingHom).eval z = 0}) ?_
      (isClosed_eq (MvPolynomial.continuous_eval _) continuous_const) hz
    rintro _ ⟨x,-,rfl⟩
    change (P.map e.toRingHom).eval (e.toRingHom ∘ X.aff x i) = 0
    rw [← MvPolynomial.map_eval, X.aff_eq_inv_smul, hd.eval_smul, hp, mul_zero, map_zero]
  obtain ⟨x,c,hx⟩ := X.cut_smul hn hv
  rw [hx, Pi.smul_apply, smul_eq_mul] at hi
  have hxi : X.coord x i ≠ 0 := by intro h; simp [h] at hi
  refine ⟨x, hxi, ?_⟩
  have hu : X.aff x i = u := by
    rw [hx, X.aff_eq_inv_smul, ← inv_eq_of_mul_eq_one_left hi]
  change e ∘ X.aff x i = z
  rw [hu, he]

private lemma cp_dist {p : Nat.Primes} (e : ℂ ≃+* Cp p) (i : X.ι) (x y : X) :
    dist (e ∘ X.aff x i) (e ∘ X.aff y i) = (World.fin e).sup (X.aff x i - X.aff y i) := by
  rw [dist_eq_norm, show e ∘ X.aff x i - e ∘ X.aff y i =
    e ∘ (X.aff x i - X.aff y i) from funext fun j => (map_sub e _ _).symm]
  generalize X.aff x i - X.aff y i = z
  exact le_antisymm
    ((pi_norm_le_iff_of_nonneg ((World.fin e).sup_nonneg z)).mpr fun j => (World.fin e).le_sup z j)
    ((World.fin e).sup_le (norm_nonneg _) fun j => norm_le_pi_norm (e ∘ z) j)

/-- The closed ball admits a complete metric with the prescribed distance. -/
private lemma complete_ball (w : World) [Mist.Ultra w.v] (a : X) {r : ℝ} (hr : r < 1) :
    ∃ _ : MetricSpace {x : X // X.chord w x a ≤ r},
      CompleteSpace {x : X // X.chord w x a ≤ r} ∧
      ∀ x y : {x : X // X.chord w x a ≤ r}, dist x y = X.chord w x y := by
  cases w with
  | inf g => exact (World.not_ultra g inferInstance).elim
  | @fin p e =>
    let w := World.fin e
    let B := {x : X // X.chord w x a ≤ r}
    obtain ⟨i, hi⟩ := X.exists_peak w a
    have hp (x : B) : X.Peak w x.val i :=
      hi.of_chord_lt_one (by rw [X.chord_comm]; exact x.property.trans_lt hr)
    let f (x : B) := e ∘ X.aff x.val i
    have hd (x y : B) : dist (f x) (f y) = X.chord w x.val y.val :=
      (X.cp_dist ..).trans ((hp x).aff_sub_eq (hp y))
    have hinj : Function.Injective f := fun x y h =>
      Subtype.ext ((X.chord_eq_zero w).mp (by rw [← hd, h, dist_self]))
    letI : MetricSpace B := MetricSpace.induced f hinj inferInstance
    have hiso : Isometry f := Isometry.of_dist_eq fun _ _ => rfl
    refine ⟨inferInstanceAs (MetricSpace B), hiso.isUniformInducing.completeSpace ?_, hd⟩
    have hrge : Set.range f =
        (fun x => e ∘ X.aff x i) '' {x | X.coord x i ≠ 0} ∩
        Metric.closedBall (e ∘ X.aff a i) r := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨⟨x.val, (hp x).ne, rfl⟩, ?_⟩
        exact Metric.mem_closedBall.mpr
          (((X.cp_dist ..).trans ((hp x).aff_sub_eq hi)).le.trans x.property)
      · rintro ⟨⟨x, hx, rfl⟩, he⟩
        have h : w.sup (X.aff x i - X.aff a i) ≤ r :=
          (X.cp_dist ..).ge.trans (Metric.mem_closedBall.mp he)
        exact ⟨⟨x, by (set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1
                       let q2 := chord X w x a
                       let q3 := Real.log q2
                       let q4 : ℝ := Tropic.Op.sub Mist.kit q3 (Real.log r)
                       have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       let q6 := World.loss w 2
                       let q7 := World.sup w (aff X x i - aff X a i)
                       let q8 := Real.log q7
                       let q9 : ℝ := Tropic.Op.add Mist.kit (Real.log q6) q8
                       let q10 : ℝ := Tropic.Op.mul Mist.kit q6 q7
                       let q11 := Real.log q10
                       let q12 : ℝ := Tropic.Op.sub Mist.kit q9 q11
                       let q13 : (Tropic.Basis Mist.kit) := { base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log r) (Tropic.fork Mist.kit 2 (fun h => q3)
                                                                (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => q8))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => q9) (Tropic.fork Mist.kit 6 (fun h => q12) fun h =>
                         q11)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit q3 q11) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit q8 (Real.log r)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }
                       have q14 := Tropic.spot_intro Mist.kit q13 3 (Real.log q6) 23 rfl rfl
                       have q15 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro Mist.kit q13 4 q8 23 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q13 5 q9 23 rfl rfl) (@Eq.refl ℝ q9)
                       have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 6 q12 23 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q13 7 q11 23 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q13 5 q9 23 rfl rfl)
                         (Tropic.Op.subRow Mist.kit q9 q11)
                       have q17 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q16)
                       have q18 := Tropic.spot_intro Mist.kit q13 1 (Real.log r) 23 rfl rfl
                       have q19 := Tropic.Lin.radd Mist.kit q13 q4 (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.spot_intro Mist.kit q13 0 q4 23 rfl rfl) (Real.log r) (Tropic.Pack.spot (Nat.pow 23 1)) q18 q3 (Tropic.Pack.spot (Nat.pow 23 2))
                         (Tropic.spot_intro Mist.kit q13 2 q3 23 rfl rfl) (Tropic.Op.subRow Mist.kit q3 (Real.log r))
                       have q20 := Tropic.Lin.rzNeg Mist.kit q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) q19
                       have q21 := Tropic.spot_intro Mist.kit q13 10 (Real.log (Tropic.Step.one Mist.kit)) 23 rfl rfl
                       have q22 := Mist.Rule.eq_log _ (Tropic.Step.one Mist.kit) (@World.loss_ultra _ qi1 2)
                       have q23 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q14 _ _ q21 q22)
                       have q24 := Tropic.spot_intro Mist.kit q13 9 (Tropic.Op.sub Mist.kit q8 (Real.log r)) 23 rfl rfl
                       have q25 := Tropic.Lin.radd _ _ _ _ q24 _ _ q18 _ _ (Tropic.spot_intro Mist.kit q13 4 q8 23 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log r))
                       have q26 := Tropic.spot_intro Mist.kit q13 8 (Tropic.Op.sub Mist.kit q3 q11) 23 rfl rfl
                       have q27 := Tropic.Lin.radd _ _ _ _ q26 _ _ (Tropic.spot_intro Mist.kit q13 7 q11 23 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q13 2 q3 23 rfl rfl) (Tropic.Op.subRow Mist.kit q3 q11)
                       have q28 := Tropic.Lin.rzPlus _ _ _ q27 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q23)
                       have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q20 _ q17) _ q28
                       have q35 := @World.sup_nonneg w _ (@Finite.of_fintype X.ι X.fin) (aff X x i - aff X a i)
                       have q36 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 r)) (Tropic.Op.leSub Mist.kit q7 r) h
                       have q37 := fun (q34 : ¬Tropic.Good Mist.kit true false r) => Mist.Rule.bridge_np q7 r true q36 q34 q35
                       have q39 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q10)) (Tropic.Op.leSub Mist.kit q2 q10) (chord_le_aff _ w hx a)
                       have q44 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q6)) (Tropic.Op.leSub Mist.kit q2 q6) (chord_le X w x a)
                       have q46 := fun (q43 : ¬Tropic.Good Mist.kit true false q6) => Mist.Rule.bridge_np q2 q6 true q44 q43 (chord_nonneg X w x a)
                       have q59 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one
                       have q60 := Tropic.Lin.ofGood Mist.kit q13 true q4 true (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 23 10)) q21 q59
                       have q70 := fun (q1 : ¬q2 ≤ r) => have q33 := (fun (q31 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 r)) => have q32 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 r))
                         (Tropic.Op.leSub Mist.kit q2 r) q31 :); (q1 q32 :) :); have q41 := (fun (q30 : Tropic.Good Mist.kit false false q6) => have q38 := (Tropic.Step.prod_sign Mist.kit q6 q7 q10 (@Eq.refl ℝ q10) true false
                         (Tropic.Step.of_zero Mist.kit q6 true q30) q35 :); (Mist.Rule.bridge_pn q2 r false q33 (Classical.byContradiction q37) (Mist.Rule.bridge_nn q2 q10 true q39 q38) :) :); have q49 := (fun
                         (q42 : Tropic.Good Mist.kit false false q7) => have q47 := (Tropic.Step.prod_sign _ _ _ q10 rfl _ _ (Classical.byContradiction q46) (Tropic.Step.of_zero Mist.kit q7 true q42) :); (Mist.Rule.bridge_pn q2 r false q33
                         (Classical.byContradiction q37) (Mist.Rule.bridge_nn q2 q10 true q39 q47) :) :); have q50 := (Tropic.Step.prod_nz Mist.kit q6 q7 q10 rfl q41 q49 :); have q51 := (Tropic.Step.of_zero Mist.kit q12 false
                         (Mist.Rule.log_mul _ _ _ rfl q50) :); have q52 := (Tropic.Lin.ofGood Mist.kit q13 true q4 false q12 (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro Mist.kit q13 6 q12 23 rfl rfl) q51 :);
                         have q53 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q29) (Tropic.Pack.spot (Nat.pow 23 6)) q52 :); have q57 := (fun (q54 : Tropic.Good Mist.kit true true q7) =>
                         have q55 := (Tropic.Step.prod_sign _ _ _ q10 rfl _ _ (Classical.byContradiction q46) q54 :); (Mist.Rule.bridge_pn q2 r false q33 (Classical.byContradiction q37) (Mist.Rule.bridge_nn q2 q10 true q39 q55) :) :);
                         have q58 := (Tropic.Lin.ofGood _ _ true q4 true _ _ q24 (Mist.Rule.bridge_lr q7 r false q36 q57) :); have q61 := (Tropic.Lin.plus Mist.kit q13 true q4 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q58
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q60 :); have q62 := (Mist.Rule.bridge_pn q2 r false q33 (Classical.byContradiction q37) :); have q63 := (Tropic.Lin.ofGood _ _ true q4 true _ _ q26
                         (Mist.Rule.bridge_lr q2 q10 false q39 q62) :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q63 _ q61 :); have q68 := (fun (q65 : Tropic.Good Mist.kit true true r) =>
                         have q66 := (Tropic.Step.prod_sign Mist.kit q6 q7 q10 (@Eq.refl ℝ q10) false true (Classical.byContradiction q46) (Mist.Rule.bridge_nn q7 r true q36 q65) :); (Mist.Rule.bridge_pn q2 r false q33
                         (Classical.byContradiction q37) (Mist.Rule.bridge_nn q2 q10 true q39 q66) :) :);
                         (Tropic.Lin.finish Mist.kit q13 true q4 true (Tropic.Pack.spot (Nat.pow 23 0)) (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8))
                            (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 1)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))))) (Tropic.Pack.spot
                            (Nat.pow 23 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 23 10)))))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q64) 0 (@Tropic.checked _ q13 _ 23 rfl rfl) (Mist.Rule.bridge_s q2 r false q33 q68) :)
                       exact Classical.byContradiction q70)⟩, rfl⟩
    rw [hrge]
    exact ((X.closed_aff e i).inter Metric.isClosed_closedBall).isComplete

lemma chord_fixedPoint (w : World) [Mist.Ultra w.v] (a : X)
    {r K : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hK0 : 0 ≤ K) (hK : K < 1)
    (f : X → X)
    (hf : ∀ x, X.chord w x a ≤ r → X.chord w (f x) a ≤ r)
    (hc : ∀ x y, X.chord w x a ≤ r → X.chord w y a ≤ r →
      X.chord w (f x) (f y) ≤ K * X.chord w x y) :
    ∃ x, X.chord w x a ≤ r ∧ f x = x := by
  obtain ⟨_,_,hd⟩ := X.complete_ball w a hr
  let B := {x : X // X.chord w x a ≤ r}
  have : Nonempty B := ⟨a, by simpa⟩
  let g (x : B) : B := ⟨f x.val, hf _ x.property⟩
  have hg : ContractingWith ⟨K,hK0⟩ g :=
    ⟨hK, LipschitzWith.of_dist_le_mul fun x y => by
      rw [hd, hd]; exact hc _ _ x.property y.property⟩
  exact ⟨_, (ContractingWith.fixedPoint g hg).property,
    congrArg Subtype.val hg.fixedPoint_isFixedPt⟩

end SAV.PV
