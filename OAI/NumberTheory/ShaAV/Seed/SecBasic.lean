-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Seed.Sec
public import OAI.NumberTheory.ShaAV.PV.Forms
public import OAI.NumberTheory.ShaAV.Seed.Trace

/-!
# Basic section and fee lemmas
-/

@[expose] public section
noncomputable section

namespace SAV.AV

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Real

variable (X : AV)

/-! ## Sections -/

section

variable [X.Standard]

/-- Linear equivalence converting functions to geometric coordinates. -/
def geoEquiv (n l : ℕ) : (X → ℂ) ≃ₗ[ℂ] (X → ℂ) where
  __ := X.geoLM n l
  invFun f x := f x / X.normer n x ^ l
  left_inv _ := funext fun _ => mul_div_cancel_left₀ _ (pow_ne_zero _ (X.normer_ne_zero _ _))
  right_inv _ := funext fun _ => mul_div_cancel₀ _ (pow_ne_zero _ (X.normer_ne_zero _ _))

lemma geoEquiv_apply (n l : ℕ) (f : X → ℂ) : X.geoEquiv n l f = X.geo n l f := rfl

/-- Section space equivalence with forms. -/
def secEquiv (n l : ℕ) : X.sec n l ≃ₗ[ℂ] X.forms (n^2*l) :=
  (X.geoEquiv n l).ofSubmodule' _

lemma secEquiv_apply (n l : ℕ) (f : X.sec n l) : (X.secEquiv n l f).val = X.geo n l f := rfl

instance sec_finite (n l : ℕ) : FiniteDimensional ℂ (X.sec n l) :=
  Module.Finite.equiv (X.secEquiv n l).symm

lemma finrank_sec (n l : ℕ) :
    Module.finrank ℂ (X.sec n l) = Module.finrank ℂ (X.forms (n ^ 2 * l)) :=
  (X.secEquiv n l).finrank_eq

lemma geo_eq_zero (n l : ℕ) (f : X → ℂ) (x : X) :
    X.geo n l f x = 0 ↔ f x = 0 :=
  mul_eq_zero_iff_left (pow_ne_zero _ (X.normer_ne_zero _ _))

end

lemma geo_mul (n l k : ℕ) (f g : X → ℂ) :
    X.geo n (l+k) (f * g) = X.geo n l f * X.geo n k g := by
  funext
  simp only [geo, pow_add, Pi.mul_apply]
  ring

lemma sec_mul {n l k : ℕ} {f g : X → ℂ}
    (hf : f ∈ X.sec n l) (hg : g ∈ X.sec n k) :
    f * g ∈ X.sec n (l+k) := by
  rw [mem_sec, geo_mul, mul_add]
  exact X.toPV.mul_mem hf hg

lemma sec_pow {n l : ℕ} {f : X → ℂ} (hf : f ∈ X.sec n l) (k : ℕ) :
    f ^ k ∈ X.sec n (l*k) := by
  induction k with
  | zero =>
    rw [pow_zero, mul_zero, mem_sec, mul_zero, show X.geo n 0 1 = 1 by
      funext; simp [geo]]
    exact X.one_mem
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact X.sec_mul ih hf

/-! ## Fees -/

@[simp] lemma fee_zero (n l : ℕ) (w : World) (x : X) :
    X.fee n l w 0 x = 0 := by
  simp [fee]

lemma fee_smul (n l : ℕ) (w : World) (c : ℂ) (f : X → ℂ) (x : X) :
    X.fee n l w (c • f) x = w.v c * X.fee n l w f x := by
  rw [fee, fee, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

lemma fee_mul (n l k : ℕ) (w : World) (f g : X → ℂ) (x : X) :
    X.fee n (l+k) w (f * g) x = X.fee n l w f x * X.fee n k w g x := by
  simp only [fee, meter, Pi.mul_apply, map_mul, pow_add]
  ring

lemma fee_pow (n l k : ℕ) (w : World) (f : X → ℂ) (x : X) :
    X.fee n (l*k) w (f ^ k) x = X.fee n l w f x ^ k := by
  simp only [fee, meter, Pi.pow_apply, map_pow, pow_mul, mul_pow]

section

variable [MetricKit] [X.Standard] [X.Algebraic]

lemma fee_add_le (n l : ℕ) {p : Nat.Primes} (e : Pad p) (f g : X → ℂ) (x : X) :
    X.fee n l (.fin e) (f + g) x ≤ max (X.fee n l (.fin e) f x) (X.fee n l (.fin e) g x) := by
  simp only [fee, Pi.add_apply]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := World.v (World.fin e)
   let q3 := DFunLike.coe q2 (f x + g x)
   let q4 := meter X n l (World.fin e) x
   let q5 := DFunLike.coe q2 (f x)
   let q6 := DFunLike.coe q2 (g x)
   let q7 := log q4
   let q8 : ℝ := Tropic.Op.mul Mist.kit q3 q4
   let q9 := log q8
   let q10 : ℝ := Tropic.Op.mul Mist.kit q5 q4
   let q11 : ℝ := Tropic.Op.mul Mist.kit q6 q4
   let q12 : ℝ := Tropic.Op.sup Mist.kit q10 q11
   let q13 : ℝ := Tropic.Op.sub Mist.kit q9 (log q12)
   let q14 : (Tropic.Basis Mist.kit) := { base := 27, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => log q3) fun h => q7) (Tropic.fork Mist.kit 2 (fun h =>
                                            Tropic.Op.add Mist.kit (log q3) q7) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q3) q7) q9)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q9) fun h => log q5)
                                            (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit (log q5) q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q5) q7) (log q10)) fun h => log q10))))
                                            (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (log q12) (log q10)) fun h => log q12) (Tropic.fork Mist.kit 11 (fun h => q13)
     (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (log q3) (log q5)) fun h => log q6))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.add Mist.kit (log q6) q7) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (log q6) q7) (log q11)) (Tropic.fork Mist.kit 16 (fun h => log q11) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (log q12) (log q11)) fun h => Tropic.Op.sub Mist.kit (log q6) (log q3))))) }
   have q15 := Tropic.spot_intro Mist.kit q14 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q3) q7) q9) 27 rfl rfl
   have q16 := Tropic.spot_intro Mist.kit q14 2 (Tropic.Op.add Mist.kit (log q3) q7) 27 rfl rfl
   have q17 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (log q3) q7) q9
   have q18 := Tropic.Lin.radd _ _ _ _ q15 _ _ (Tropic.spot_intro Mist.kit q14 4 q9 27 rfl rfl) _ _ q16 q17
   have q19 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q14 _ _ (@Tropic.spot_intro _ q14 5 _ 27 rfl rfl) q7 _ (@Tropic.spot_intro _ q14 1 q7 27 rfl rfl) _ _ (@Tropic.spot_intro _ q14 6 _ 27 rfl rfl) rfl)
   have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q19
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 27 rfl rfl) rfl) _ q20
   have q22 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q14 7 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q14 8 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q14 6 _ 27 rfl rfl) (@Tropic.Op.subRow _ _ _)
   have q23 := Tropic.spot_intro Mist.kit q14 9 (Tropic.Op.sub Mist.kit (log q12) (log q10)) 27 rfl rfl
   have q24 := Tropic.spot_intro Mist.kit q14 8 (log q10) 27 rfl rfl
   have q25 := Tropic.spot_intro Mist.kit q14 10 (log q12) 27 rfl rfl
   have q26 := Tropic.Lin.radd _ _ _ _ q23 _ _ q24 _ _ q25 (Tropic.Op.subRow Mist.kit (log q12) (log q10))
   have q27 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzNeg _ _ _ q26)
   have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 11 q13 27 rfl rfl) _ _ q25 _ _ (Tropic.spot_intro Mist.kit q14 4 q9 27 rfl rfl) (Tropic.Op.subRow Mist.kit q9 (log q12))
   have q29 := Tropic.spot_intro Mist.kit q14 5 (log q5) 27 rfl rfl
   have q30 := Tropic.spot_intro Mist.kit q14 12 (Tropic.Op.sub Mist.kit (log q3) (log q5)) 27 rfl rfl
   have q31 := Tropic.spot_intro Mist.kit q14 0 (log q3) 27 rfl rfl
   have q32 := Tropic.Lin.radd _ _ _ _ q30 _ _ q29 _ _ q31 (Tropic.Op.subRow Mist.kit (log q3) (log q5))
   have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q28) _ q32
   have q34 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q33)
   have q40 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q4
   have q42 := fun (q39 : ¬Tropic.Good Mist.kit true false q4) => @Iff.mp (0 < q4) (¬Tropic.Good Mist.kit true true q4) q40 (@meter_pos _ qi2 qi1 qi3 n l (World.fin e) x) (Tropic.Step.sign_cover _ _ q39)
   have q43 := Tropic.Step.prod_sign _ q6 _ q11 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ q2 _)) (Classical.byContradiction q42)
   have q44 := Mist.Rule.bridge_nn q12 q11 false (Tropic.Op.maxY Mist.kit q10 q11) q43
   have q49 := fun (q47 : Tropic.Good Mist.kit false false q4) => @Iff.mp (0 < q4) (¬Tropic.Good Mist.kit true true q4) q40 (@meter_pos _ qi2 qi1 qi3 n l (World.fin e) x) (Tropic.Step.of_zero Mist.kit q4 true q47)
   have q55 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ (@Tropic.Lin.rzNeg _ q14 _ (@Tropic.Lin.radd _ q14 _ _ (@Tropic.spot_intro _ q14 13 _ 27 rfl rfl) q7 _ (@Tropic.spot_intro _ q14 1 q7 27 rfl rfl) _ _
     (@Tropic.spot_intro _ q14 14 _ 27 rfl rfl) rfl))
   have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q14 _ _ q31 q7 _ (@Tropic.spot_intro _ q14 1 q7 27 rfl rfl) _ _ q16 rfl) _ q55
   have q57 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q14 15 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q14 16 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q14 14 _ 27 rfl rfl) (@Tropic.Op.subRow _ _ _)
   have q58 := Tropic.spot_intro Mist.kit q14 17 (Tropic.Op.sub Mist.kit (log q12) (log q11)) 27 rfl rfl
   have q59 := Tropic.spot_intro Mist.kit q14 16 (log q11) 27 rfl rfl
   have q60 := Tropic.Lin.radd _ _ _ _ q58 _ _ q59 _ _ q25 (Tropic.Op.subRow Mist.kit (log q12) (log q11))
   have q61 := Tropic.Lin.rzPlus _ _ _ q57 _ (Tropic.Lin.rzNeg _ _ _ q60)
   have q62 := Tropic.spot_intro Mist.kit q14 13 (log q6) 27 rfl rfl
   have q63 := Tropic.spot_intro Mist.kit q14 18 (Tropic.Op.sub Mist.kit (log q6) (log q3)) 27 rfl rfl
   have q64 := Tropic.Lin.radd _ _ _ _ q63 _ _ q31 _ _ q62 (Tropic.Op.subRow Mist.kit (log q6) (log q3))
   have q65 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q28) _ (Tropic.Lin.rzNeg _ _ _ q64)
   have q66 := Tropic.Lin.rzPlus _ _ _ q56 _ (Tropic.Lin.rzPlus _ _ _ q61 _ q65)
   have q97 := Tropic.Step.prod_sign _ q5 _ q10 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ q2 _)) (Classical.byContradiction q42)
   have q107 := fun (q1 : ¬q3 * q4 ≤ max (q5 * q4) (q6 * q4)) => have q38 := (fun (q36 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q12)) => have q37 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
     (Tropic.Op.sub Mist.kit q8 q12)) (Tropic.Op.leSub Mist.kit q8 q12) q36 :); (q1 q37 :) :); have q46 := (fun (q35 : Tropic.Good Mist.kit false false q3) => have q45 := (Tropic.Step.prod_sign _ _ _ q8 rfl _ _
     (Tropic.Step.of_zero Mist.kit q3 true q35) (Classical.byContradiction q42) :); (Mist.Rule.bridge_pn q8 q12 false q38 q44 q45 :) :); have q50 := (Tropic.Step.prod_nz Mist.kit q3 q4 q8 rfl q46 q49 :);
     have q51 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q3) q7) q9) false (Mist.Rule.log_mul _ _ _ rfl q50) :); have q52 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q34)
     (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q15 q51) :); have q67 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q66) (Tropic.Pack.spot (Nat.pow 27 3))
     (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q15 q51) :); have q73 := (fun (q71 : Tropic.Good Mist.kit true true q3) => have q72 := (Tropic.Step.prod_sign _ _ _ q8 rfl _ _ q71 (Classical.byContradiction q42) :);
     (Mist.Rule.bridge_pn q8 q12 false q38 q44 q72 :) :); have q88 := (fun (q54 : ¬DFunLike.coe q2 (f x + g x) ≤ DFunLike.coe q2 (f x)) => have q69 := (Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.add _ _ q2 _ _
     (@World.instUltraComplexVFin p e))) q54 :); have q70 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q6 q3)) (Tropic.Op.eqSub Mist.kit q6 q3) q69 :); have q75 := (fun
     (q68 : Tropic.Good Mist.kit false false q6) => Mist.Rule.bridge_np q6 q3 false (Tropic.Step.of_zero _ _ false q70) q73 (Tropic.Step.of_zero Mist.kit q6 true q68) :); have q76 := (Tropic.Step.prod_nz Mist.kit q6 q4 q11 rfl q75 q49 :);
     have q77 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q6) q7) (log q11)) true (Mist.Rule.log_mul _ _ _ rfl q76) :); have q78 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _
     (@Tropic.spot_intro _ q14 15 _ 27 rfl rfl) q77 :); have q81 := (fun (q79 : Tropic.Good Mist.kit true true q11) => Tropic.Step.prod_nz Mist.kit q6 q4 q11 rfl q75 q49 (Tropic.Step.sign_zero _ _ q43 q79) :);
     have q82 := (Mist.Rule.bridge_l q12 q11 false (Tropic.Op.maxY Mist.kit q10 q11) q81 :); have q83 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (log q6) (log q3)) false (Mist.Rule.bridge_eq _ _ q70) :);
     have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Lin.ofGood _ _ true q13 false _ _ q58 q82) (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q63 q83) :);
     have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) q78 _ q84 :); have q86 := (Mist.Rule.bridge_np q12 q11 false (Tropic.Op.maxY Mist.kit q10 q11) q81 :);
     (Tropic.Lin.finish Mist.kit q14 true q13 true (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.spot_intro Mist.kit q14 11 q13 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13)))))))) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Pack.spot (Nat.pow 27 18))))) (Tropic.Lin.plus _ _ _ _ _ q67 _ q85) 0 (@Tropic.checked _ q14 _ 27 rfl rfl) (Mist.Rule.bridge_s q8 q12 false q38 q86) :) :);
     have q89 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q5)) (Tropic.Op.leSub Mist.kit q3 q5) (Classical.byContradiction q88) :); have q92 := (fun (q53 : Tropic.Good Mist.kit false false q5) =>
     have q90 := (Mist.Rule.bridge_nn q3 q5 true q89 (Tropic.Step.of_zero Mist.kit q5 true q53) :); have q91 := (Tropic.Step.prod_sign Mist.kit q3 q4 q8 (@Eq.refl ℝ q8) true false q90 (Classical.byContradiction q42) :);
     (Mist.Rule.bridge_pn q8 q12 false q38 q44 q91 :) :); have q93 := (Tropic.Step.prod_nz Mist.kit q5 q4 q10 rfl q92 q49 :); have q94 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q5) q7)
     (log q10)) true (Mist.Rule.log_mul _ _ _ rfl q93) :); have q95 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro _ q14 7 _ 27 rfl rfl) q94 :); have q99 := (fun (q96 : Tropic.Good Mist.kit true true q10) =>
     Tropic.Step.prod_nz Mist.kit q5 q4 q10 rfl q92 q49 (Tropic.Step.sign_zero _ _ q97 q96) :); have q100 := (Mist.Rule.bridge_l q12 q10 false (Tropic.Op.maxX Mist.kit q10 q11) q99 :);
     have q101 := (Tropic.Lin.ofGood _ _ true q13 false _ _ q23 q100 :); have q102 := (Tropic.Lin.ofGood _ _ true q13 true _ _ q30 (Mist.Rule.bridge_lr q3 q5 false q89 q73) :); have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 27 9)) q101 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) q102 :); have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q95 _ q103 :);
     have q105 := (Mist.Rule.bridge_np q12 q10 false (Tropic.Op.maxX Mist.kit q10 q11) q99 :); (Tropic.Lin.finish Mist.kit q14 true q13 true (Tropic.Pack.spot (Nat.pow 27 11)) (@Tropic.spot_intro _ _ 11 _ 27 rfl rfl) (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot
                                                                                                  (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 27 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7))
                                                                                                  (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))))
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10)))
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12))
                                                                                                  (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))))) (Tropic.Pack.spot (Nat.pow 27 3)))
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 27 12)))))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q104) 0 (@Tropic.checked _ q14 _ 27 rfl rfl)
                                                                                                  (Mist.Rule.bridge_s q8 q12 false q38 q105) :)
   exact Classical.byContradiction q107)

lemma fee_sum_le {ι : Type*} {s : Finset ι} {n l : ℕ} {p : Nat.Primes} {e : Pad p}
    {f : ι → X → ℂ} {x : X} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ i ∈ s, X.fee n l (.fin e) (f i) x ≤ b) :
    X.fee n l (.fin e) (∑ i ∈ s, f i) x ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (X.fee_add_le ..).trans <| max_le (hf i (Finset.mem_insert_self ..))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

end

/-! ## Small sections -/

namespace SmallSec

variable {X} {n l k : ℕ} {act : AutC → X → X} {K L : Amb} {B C : ℝ} {f g : X → ℂ}

lemma smallW (h : X.SmallSec n l act K B f) :
    SmallW (X.meter n l) B f :=
  h.bound

lemma mono (h : X.SmallSec n l act K B f) (hb : B ≤ C) : X.SmallSec n l act K C f :=
  ⟨h.mem, h.cov, h.smallW.mono hb⟩

lemma mono_field (h : X.SmallSec n l act K B f) (hkl : K ≤ L) :
    X.SmallSec n l act L B f :=
  ⟨h.mem, fun _ hg => h.cov _ (hg.mono hkl), h.bound⟩

lemma fin (h : X.SmallSec n l act K B f) {p : Nat.Primes} (e : Pad p) (x : X) :
    X.fee n l (.fin e) f x ≤ 1 :=
  (h.bound _ x).trans_eq exp_zero

lemma arch (h : X.SmallSec n l act K B f) (e : AutC) (x : X) :
    X.fee n l (.inf e) f x ≤ exp B :=
  h.bound _ x

lemma smul (h : X.SmallSec n l act K B f)
    {c : ℂ} (hc : c ∈ K) (hv : ∀ w : World, w.v c ≤ exp (winf C w)) :
    X.SmallSec n l act K (C+B) (c • f) := by
  refine ⟨(X.sec _ _).smul_mem _ h.mem, fun σ hσ x => ?_, h.smallW.smul hv⟩
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, hσ _ hc, h.cov _ hσ x]

lemma mul [MetricKit] [X.Standard] [X.Algebraic]
    (h : X.SmallSec n l act K B f) (j : X.SmallSec n k act K C g) :
    X.SmallSec n (l+k) act K (B+C) (f*g) := by
  refine ⟨X.sec_mul h.mem j.mem, fun σ hσ x => ?_, fun w x => ?_⟩
  · rw [Pi.mul_apply, Pi.mul_apply, map_mul, h.cov _ hσ, j.cov _ hσ]
  · rw [fee_mul, show winf (B+C) w = winf B w + winf C w by cases w; rfl; exact (zero_add _).symm,
      exp_add]
    exact mul_le_mul (h.bound _ _) (j.bound _ _) (X.fee_nonneg ..) (exp_pos _).le

end SmallSec

end SAV.AV
