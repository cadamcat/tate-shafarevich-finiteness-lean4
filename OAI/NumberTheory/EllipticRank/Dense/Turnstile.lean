-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Dense.Polar

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Dense
open NSA Growth Obj Runner
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ} {s : Obs G}
variable {X Y Z : C.Obj} {I J : NSA.Obj.{0}} [G.Small I] [G.Small J]

/-- A legal unital integer action. -/
structure Turnstile (X : C.Obj) where
  act : ℤˢ → (X ⟶ₕ X)
  legal : Legal act
  one : act 1 = Hom.id _
  add (a b) : act (a+b) = act a + act b
  mul (a b) : act (a*b) = (act a).comp (act b)


/-- Scalar actions on moderate integers are forced. -/
lemma scalar_rigid (f : G.Integer → (X ⟶ₕ X)) (zero : f 0 = 0)
    (step : ∀ a, f (a+1) = f a + Hom.id X) (a : G.Integer)
    (lf : Legal f) :
    f a = Hom.scalar X a := by
  apply sub_eq_zero.mp
  rw [Hom.integer_constant (hu := by exact fun I => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_sub J) (legal_auto X J) :) (legal_auto X J) :) (Plot.app (lf J) a :) :) (Plot.app (Plot.app (Hom.legal_scalar J)
    (legal_auto X J) :) a :) :)) (fun z => f z - Hom.scalar X z)
      (fun z => by rw [step,Hom.scalar_step,add_sub_add_right_eq_sub]),
    zero, Hom.scalar_zero, sub_self]

namespace Turnstile
variable (r : Turnstile X)

lemma zero : r.act 0 = 0 := by simpa using (r.add 0 0).symm

lemma small (a : G.Integer) : r.act a = Hom.scalar X a :=
  scalar_rigid (lf := by exact fun I => plot_fun fun J r_1 x a => Plot.app (r.legal J) (plot_val ‹Plot x›)) (fun a => r.act a) r.zero
    (fun _ => by rw [Subring.coe_add,Subring.coe_one,r.add,r.one]) a

lemma scale (a : G.Integer) (x : ℤˢ) : r.act (a * x) = a • r.act x := by
  rw [r.mul,r.small]; rfl

lemma small_image (a : G.Integer) (U : X.Sub) : (r.act a).image U ≤ U := by
  rw [r.small]
  exact Hom.image_le_iff.mpr fun _ => smul_mem _

open Polar

def tower (j : ℕˢ) : ℕˢ := 2 ^ (2^j : ℕˢ)

private lemma split_bound {x e m i : ℕ} (h : x < 4*m*e^2) (hi : i < m) (he : 0 < e) :
    x % (2*m*e) + i*(x / (2*m*e)) < 4*m*e := by
  have : 0 < m := by omega
  have b : 0 < 2*m*e := by positivity
  have d : x / (2*m*e) < 2*e := by
    rw [Nat.div_lt_iff_lt_mul b]
    exact h.trans_le (by apply le_of_eq; ring)
  exact lt_of_lt_of_eq
    (add_lt_add_of_lt_of_le (Nat.mod_lt _ b) (Nat.mul_le_mul hi.le d.le)) (by ring)

variable [Flat X] {k : ℕˢ}

set_option maxHeartbeats 4000000 in
/-- Polar descent: tower guards give stability up to `tower k`. -/
lemma nat_stable (ready : Ready G k) (U : X.Sub)
    (gate : ∀ j, j < k → (r.act (tower j)).image U ≤ U)
    (x : ℕˢ) (bound : x < tower k) :
    (r.act x).image U ≤ U := by
  let m := samples k
  let next : Arr ℕˢ (Arr ℕˢ (Arr (HFin (samples k)) ℕˢ)) :=
    Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ → ℕ → Fin (Nat.cast (nat_lit 4) * (delta% ρ.2) + Nat.cast (nat_lit 4)) → ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) (j x : ℕ) (i : Fin (Nat.cast
      (nat_lit 4) * (delta% ρ.2) + Nat.cast (nat_lit 4))) => let b : ℕ := OfNat.ofNat (nat_lit 2) * (Nat.cast (nat_lit 4) * (delta% ρ.2) + Nat.cast (nat_lit 4)) * OfNat.ofNat (nat_lit 2) ^ OfNat.ofNat (nat_lit 2) ^ j;
      x % b + i.val * (x / b)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty k) (Arr (fixed ℕ) (Arr (fixed ℕ) (Arr (HFin (samples k)) (fixed ℕ)))) (by
        (set_option backward.isDefEq.respectTransparency false in
         let q17 := Arr (fixed ℕ) (Arr (HFin (samples k)) (fixed ℕ))
         have q23 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℕ) :);
           have q21 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
           (@instMulHy._proof_1 ℕ instMulNat 4 k) _ (@Transfer.Prog.models_push q1 _ _ _ _ k _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :);
           have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (4 * k) _ (fun i => Nat.cast 4 * q2 i) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i =>
           Nat.cast 4) q7 (@Transfer.tr_std q1 ℕ (Nat.cast 4)) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (4 * k) 4) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
           (samples k) _ (fun i => Nat.cast 4 * q2 i + Nat.cast 4) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type)
           (GermKit.U.standard Type) _ (HFin (samples k)) _ (fun i => Fin (Nat.cast 4 * q2 i + Nat.cast 4)) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
           (fixed ℕ) _ (fun i => ℕ) q12 (@Transfer.tr_std q1 Type ℕ) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Arr
           (HFin (samples k)) (fixed ℕ)) _ (fun i => Fin (Nat.cast 4 * q2 i + Nat.cast 4) → ℕ) q5 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type)
           (GermKit.U.standard Type) _ q17 _ (fun i => ℕ → Fin (Nat.cast 4 * q2 i + Nat.cast 4) → ℕ) q5 q16 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q20 := (@Transfer.Prog.fits q1
           ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ → ℕ → Fin (Nat.cast 4 * ρ.2 + Nat.cast 4) → ℕ) ((fun ρ j x i => let b := 2 * (Nat.cast 4 * ρ.2 + Nat.cast 4) * 2 ^ 2 ^ j; x % b + i.val * (x / b) : ((ρ : (_ : PUnit.{1}) × ℕ) → ℕ → ℕ → Fin
           (Nat.cast 4 * ρ.2 + Nat.cast 4) → ℕ)) :) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) (Arr (fixed ℕ) q17) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q19 :); (Transfer.doneBase q1 _ q20 :) :);
           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :)
         exact Transfer.doneClose _ _ q23))
  have mm : G.Mod m := ready.samples_mod
  refine Polar.stable (lok := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ =>
    ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) ‹Plot x_1›) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (4 * m)) J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 ^ ρ.2)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty 2) J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ =>
    ρ.1.2 ^ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty 2) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
    (legal_ieval_const r J_1) (plot_id J_1))))))))))) (lop := by exact fun I => plot_fun fun J r_1 x a => Plot.app (r.legal J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) ‹Plot x›))) (S:=ℕˢ) ready U (fun j x => x < 4*m*tower j)
    (fun x => r.act x) next ?_ ?_ x ?_
  · intro a ha
    have : (a : ℝˢ) < 8*m := by
      (suffices q0 : ∀ (x18 : ℕ), ∀ {x19 : ℕ}, (@LT.lt ℕ _ x18 (@HMul.hMul ℕ ℕ ℕ _ (Nat.cast (nat_lit 4) * (Nat.cast (nat_lit 4) * x19 + Nat.cast (nat_lit 4))) (@HPow.hPow ℕ ℕ ℕ _ (Nat.cast (nat_lit 2)) (@HPow.hPow ℕ ℕ ℕ _ (Nat.cast
         (nat_lit 2)) (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0))))) → @LT.lt ℝ _ (Nat.cast x18) (Nat.cast (nat_lit 8) * Nat.cast (Nat.cast (nat_lit 4) * x19 + Nat.cast (nat_lit 4))) from (by
          set_option backward.isDefEq.respectTransparency false in
          have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
          have q8 := @instMulHy._proof_1 ℕ instMulNat (4 * m) (tower 0)
          have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
          have q18 := @instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (@HPow.hPow (NSA.Obj.El (fixed ℕ)) (NSA.Obj.El (fixed ℕ)) (NSA.Obj.El (fixed ℕ)) _ 2 0)
          have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
          have q31 := @instMulHy._proof_1 ℝ Real.instMul 8 (hnatCast m)
          have q49 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i => Nat.cast 4) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 4)) :);
            have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
            (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 0) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q19 (@Transfer.tr_std q1 ℕ _)) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (@HPow.hPow (NSA.Obj.El (fixed ℕ))
            (NSA.Obj.El (fixed ℕ)) (NSA.Obj.El (fixed ℕ)) _ 2 0) _ ((fun i => Nat.cast 2 ^ 0 : (ShelfModel.Sample → ℕ)) :) q19 q20 :); have q47 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 a q2) =>
            have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q45 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 k q4) => have q10 := (Transfer.Prog.rep_read _ _ _ _ _
            (@instMulHy._proof_1 ℕ instMulNat 4 k) _ (@Transfer.Prog.models_push q1 _ _ _ _ k _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 4))) q5) :);
            have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (4 * k) _ (fun i => Nat.cast 4 * q4 i) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i =>
            Nat.cast 4) q11 (@Transfer.tr_std q1 ℕ (Nat.cast 4)) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (4 * k) 4) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _
            (fun i => Nat.cast 4 * q4 i + Nat.cast 4) q9 q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 4 m) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (4 * m) _
            (fun i => Nat.cast 4 * (Nat.cast 4 * q4 i + Nat.cast 4)) (@Transfer.Prog.models_empty q1) q15 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (tower 0) _ ((fun i =>
            Nat.cast 2 ^ Nat.cast 2 ^ 0 : (ShelfModel.Sample → ℕ)) :) q16 (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q21) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (4 * m * tower 0) _ (fun i =>
            Nat.cast 4 * (Nat.cast 4 * q4 i + Nat.cast 4) * Nat.cast 2 ^ Nat.cast 2 ^ 0 :) q6 (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q22) :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q23 :); have q44 := (fun
            (q25 : Reidx q1) (q26 : (∀ (i : ShelfModel.Sample), q2 (q25.run i) < Nat.cast 4 * (Nat.cast 4 * q4 (q25.run i) + Nat.cast 4) * Nat.cast 2 ^ Nat.cast 2 ^ 0 :)) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ a _ (fun i => q2 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q3 q25) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast a) _ q27 :);
            have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast a) _ (fun i => Nat.cast (q2 (q25.run i))) (@Transfer.Prog.models_empty q25.stage) q28 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
            (fixed ℝ) _ 8 _ (fun i => Nat.cast 8) (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std q25.stage ℝ (Nat.cast 8)) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 4 k) _
            (@Transfer.Prog.models_push _ _ _ _ _ k _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx q1 _ _ k q4 q5 q25)) :);
            have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (4 * k) _ (fun i => Nat.cast 4 * q4 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ 4 _ (fun i => Nat.cast 4) q34 (@Transfer.tr_std q25.stage ℕ (Nat.cast 4)) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (4 * k) 4) _ q35 :);
            have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => Nat.cast 4 * q4 (q25.run i) + Nat.cast 4) (@Transfer.Prog.models_empty q25.stage) q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _
            (@hnatCast._proof_1 ℝ Real.instNatCast m) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast m) _ (fun i => Nat.cast (Nat.cast 4 * q4 (q25.run i) + Nat.cast 4)) q32 q38 :);
            have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (8 * hnatCast m) _ (fun i => Nat.cast 8 * Nat.cast (Nat.cast 4 * q4 (q25.run i) + Nat.cast 4)) q29 (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q39) :);
            have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q40 :); have q43 := (Transfer.finish _ _ q41 (fun (q42 : ShelfModel.Sample) => q0 _ (q26 q42)) :); (Transfer.doneBase q25.stage _ q43 :) :);
            (Transfer.dischargeProof _ _ _ ha _ q24 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q47 :)
          exact Transfer.doneClose _ _ q49); clear k nat_stable ready gate bound m next mm a ha; intro a k ha); push_cast at *
      exact_mod_cast (show a < 8*_ from lt_of_lt_of_eq ha (by ring))
    exact r.small_image (num a (by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 : (Hy ℝ) := hnatCast a
                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                    let q6 := Tropic.Step.one q5
                                    have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                    have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                    let q11 : (Hy ℝ) := 8 * hnatCast m
                                    have q12 := Tropic.Op.scaleMul q5 8 (hnatCast m) q11 1 8 rfl (Tropic.Op.castRow q5 8)
                                    let q13 := Tropic.Op.sub q5 q11 q2
                                    let q14 : (Tropic.Basis q5) := { base := 23, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast m) (Tropic.fork q5 3 (fun h => q11) fun h => q13)) }
                                    have q15 := Tropic.spot_intro q5 q14 2 (hnatCast m) 23 rfl rfl
                                    have q16 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q14 3 q11 23 rfl rfl) _ _ q15 _ _ q12
                                    have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 q13 _ (@Tropic.spot_intro q5 q14 4 q13 23 rfl rfl) q2 _
                                      (@Tropic.spot_intro q5 q14 1 q2 23 rfl rfl) q11 _ (Tropic.spot_intro q5 q14 3 q11 23 rfl rfl) (@Tropic.Op.subRow q5 q11 q2)))
                                    have q21 := fun (q19 : ¬Tropic.Good q5 true false q13) => Iff.mp (Tropic.Op.ltNot q5 q2 q11) this (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q11 q2) (@Tropic.Step.sign_cover q5 q13 q19))
                                    have q22 := Tropic.Lin.ofGood q5 q14 true q2 false q13 (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q5 q14 4 q13 23 rfl rfl) (Classical.byContradiction q21)
                                    have q33 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 23 1)))))) 23 rfl rfl
                                    have q35 := fun (q1 : ¬Scale.Mod G q2) => have q27 := (fun (q25 : Tropic.Good q5 true true q2) => have q26 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast a) q25 :); (Tropic.Step.cmp_z q5
                                      (Scale.v G) q2 q6 q1 q26 :) :); have q29 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (hnatCast m)) => have q18 := (Tropic.Lin.times q5 q14 true q2 (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 23 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q15 q9) 8 :); have q23 := (Tropic.Lin.plus q5 q14 true q2 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) 8) q18
                                      (Tropic.Pack.spot (Nat.pow 23 4)) q22 :); have q24 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q17) _ q23 :); (Tropic.Lin.finish q5 q14 true q2 true (Tropic.Pack.spot (Nat.pow 23 1))
                                      (@Tropic.spot_intro q5 _ 1 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 3)) 1) (Tropic.Pack.swap
                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 2)) 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 23 3)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) 8) (Tropic.Pack.spot (Nat.pow 23 4)))) q24 0
                                      (@Tropic.checked q5 q14 _ 23 rfl rfl) q27 :) :); have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :);
                                      have q31 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q5 q14 0 q6 23 rfl rfl) mm q30 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _
                                      (Tropic.spot_intro q5 q14 1 q2 23 rfl rfl) _ _ q15 (Classical.byContradiction q29) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                                      have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q6 23 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q2 23 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q31 _ q32) q33 :);
                                      (Tropic.Mag.finish _ _ q34 :)
                                    exact Classical.byContradiction q35))) U
  · intro j a hj ha
    let b := 2*m*tower j
    constructor
    · intro i
      (suffices q0 : ∀ (x22 : ℕ), ∀ {x23 : ℕ}, ∀ (x24 : ℕ), (@LT.lt ℕ _ x22 (@HMul.hMul ℕ ℕ ℕ _ (Nat.cast (nat_lit 4) * (Nat.cast (nat_lit 4) * x23 + Nat.cast (nat_lit 4))) (@HPow.hPow ℕ ℕ ℕ _ (Nat.cast (nat_lit 2)) (@HPow.hPow ℕ ℕ ℕ _
         (Nat.cast (nat_lit 2)) (@HAdd.hAdd ℕ ℕ ℕ _ x24 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))))) → ∀ (i : Fin (Nat.cast (nat_lit 4) * x23 + Nat.cast (nat_lit 4))), (fun (j x : ℕ) (i : Fin (Nat.cast (nat_lit 4) * x23 + Nat.cast
         (nat_lit 4))) => let b : ℕ := OfNat.ofNat (nat_lit 2) * (Nat.cast (nat_lit 4) * x23 + Nat.cast (nat_lit 4)) * OfNat.ofNat (nat_lit 2) ^ OfNat.ofNat (nat_lit 2) ^ j; x % b + i.val * (x / b)) x24 x22 i < Nat.cast
         (nat_lit 4) * (Nat.cast (nat_lit 4) * x23 + Nat.cast (nat_lit 4)) * Nat.cast (nat_lit 2) ^ Nat.cast (nat_lit 2) ^ x24 from (by
          set_option backward.isDefEq.respectTransparency false in
          have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
          let q10 := 4 * m
          let q11 := j + 1
          let q12 := tower q11
          let q14 := 4 * k
          have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
          have q23 := @instPowHy._proof_1 ℕ ℕ NPow.toPow 2 ((2 ^ q11 : (NSA.Obj.El (fixed ℕ))) :)
          let q46 := HFin (samples k)
          let q47 := Arr q46 (fixed ℕ)
          let q48 := Arr (fixed ℕ) q47
          have q49 := @ieval._proof_1 q46 (fixed ℕ) (ieval (ieval next j) a) i
          let q56 := GermKit.U.standard Type
          let q81 := Arr (fixed ℕ) q48
          have q85 := fun (q63 : ShelfModel.Stage) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q56 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q63) (@Transfer.tr_std q63 Type ℕ) :); have q83 := (fun
            (q64 : ShelfModel.Sample → ℕ) (q65 : Rep q63 k q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q64 (@Transfer.Prog.models_empty q63) q65 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _
            (@instMulHy._proof_1 ℕ instMulNat 4 k) _ (@Transfer.Prog.models_push q63 _ _ _ _ k _ q64 (@Transfer.Prog.models_push q63 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q63) (@Transfer.tr_std q63 ℕ _)) q65) :);
            have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => Nat.cast 4 * q64 i) (@Transfer.Prog.models_empty q63) q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i =>
            Nat.cast 4) q69 (@Transfer.tr_std q63 ℕ (Nat.cast 4)) :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q14 4) _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
            (samples k) _ (fun i => Nat.cast 4 * q64 i + Nat.cast 4) (@Transfer.Prog.models_empty q63) q71 :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q56 _ q46 _ (fun i => Fin (Nat.cast 4 * q64 i + Nat.cast 4)) (@Transfer.Prog.models_empty q63) q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q56 _ (fixed ℕ) _ (fun i => ℕ) q74
            (@Transfer.tr_std q63 Type ℕ) :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q56 _ q47 _ (fun i => Fin
            (Nat.cast 4 * q64 i + Nat.cast 4) → ℕ) q67 q76 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q56 _ q48 _ (fun i => ℕ → Fin
            (Nat.cast 4 * q64 i + Nat.cast 4) → ℕ) q67 q78 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q79 :); have q82 := (@Transfer.Prog.fits q63 ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ → ℕ → Fin
            (Nat.cast 4 * ρ.2 + Nat.cast 4) → ℕ) ((fun ρ j x i => let b := 2 * (Nat.cast 4 * ρ.2 + Nat.cast 4) * 2 ^ 2 ^ j; x % b + i.val * (x / b) : ((ρ : (_ : PUnit.{1}) × ℕ) → ℕ → ℕ → Fin (Nat.cast 4 * ρ.2 + Nat.cast 4) → ℕ)) :)
            (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) q81 (fun i => ⟨PUnit.unit, q64 i⟩) q66 q80 :); (Transfer.doneBase q63 _ q82 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q63 Type ℕ) q83 :)
          have q98 := @instPowHy._proof_1 ℕ ℕ NPow.toPow 2 ((2 ^ j : (NSA.Obj.El (fixed ℕ))) :)
          have q117 := fun (q1 : ShelfModel.Stage) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i => Nat.cast 4) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 4)) :);
            have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q115 := (fun (q2 : ShelfModel.Sample → ℕ)
            (q3 : Rep q1 a q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q113 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 k q4) =>
            have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 4 k) _ (@Transfer.Prog.models_push q1 _ _ _ _ k _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
            (@Transfer.tr_std q1 ℕ (Nat.cast 4))) q5) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => Nat.cast 4 * q4 i) (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.models_push _
            (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i => Nat.cast 4) q16 (@Transfer.tr_std q1 ℕ (Nat.cast 4)) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q14 4) _ q17 :);
            have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => Nat.cast 4 * q4 i + Nat.cast 4) q13 q18 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 4 m) _ q19 :);
            have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => Nat.cast 4 * (Nat.cast 4 * q4 i + Nat.cast 4)) (@Transfer.Prog.models_empty q1) q20 :); have q111 := (fun (q6 : ShelfModel.Sample → ℕ)
            (q7 : Rep q1 j q6) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q25
            (@Transfer.tr_std q1 ℕ 1) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat j 1) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => q6 i + 1) q24 q27 :);
            have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q11) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ q11 : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i =>
            Nat.cast 2 ^ (q6 i + 1) : (ShelfModel.Sample → ℕ)) :) q24 q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ ((fun i => Nat.cast 2 ^ Nat.cast 2 ^ (q6 i + 1) : (ShelfModel.Sample → ℕ)) :) q21
            (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q30) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q10 q12) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q10 * q12) _
            (fun i => Nat.cast 4 * (Nat.cast 4 * q4 i + Nat.cast 4) * Nat.cast 2 ^ Nat.cast 2 ^ (q6 i + 1) :) q8 q32 :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q33 :); have q110 := (fun (q35 : Reidx q1)
            (q36 : (∀ (i : ShelfModel.Sample), q2 (q35.run i) < Nat.cast 4 * (Nat.cast 4 * q4 (q35.run i) + Nat.cast 4) * Nat.cast 2 ^ Nat.cast 2 ^ (q6 (q35.run i) + 1) :)) => have q37 := (Transfer.Prog.rep_read _ _ _ _ _
            (@instMulHy._proof_1 ℕ instMulNat 4 k) _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q35.stage) (@Transfer.tr_std _ ℕ _))
            (@Rep.reidx q1 _ _ k q4 q5 q35)) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => Nat.cast 4 * q4 (q35.run i)) (@Transfer.Prog.models_empty q35.stage) q37 :);
            have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i => Nat.cast 4) q38 (@Transfer.tr_std q35.stage ℕ (Nat.cast 4)) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
            (@instAddHy._proof_1 ℕ instAddNat q14 4) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (samples k) _ (fun i => Nat.cast 4 * q4 (q35.run i) + Nat.cast 4)
            (@Transfer.Prog.models_empty q35.stage) q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q41 :); have q109 := (fun (q43 : Reidx q35.stage) (q44 : (i : ShelfModel.Sample) → Fin (Nat.cast 4 * q4 (q35.run
            (q43.run i)) + Nat.cast 4)) (q45 : Rep q43.stage i q44) => have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 4 k) _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q43.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ k _ (@Rep.reidx q1 _ _ k q4 q5 q35) q43)) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _
            (fun i => Nat.cast 4 * q4 (q35.run (q43.run i))) (@Transfer.Prog.models_empty q43.stage) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i => Nat.cast 4) q51 (@Transfer.tr_std q43.stage ℕ
            (Nat.cast 4)) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q14 4) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (samples k) _ (fun i => Nat.cast 4 * q4
            (q35.run (q43.run i)) + Nat.cast 4) (@Transfer.Prog.models_empty q43.stage) q53 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q54 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q56 _ q46 _
            (fun i => Fin (Nat.cast 4 * q4 (q35.run (q43.run i)) + Nat.cast 4)) (@Transfer.Prog.models_empty q43.stage) q55 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q56 _ (fixed ℕ) _ (fun i => ℕ) q57
            (@Transfer.tr_std q43.stage Type ℕ) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q56 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q43.stage) (@Transfer.tr_std q43.stage Type ℕ) :);
            have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q56 _ q47 _ (fun i => Fin (Nat.cast 4 * q4 (q35.run (q43.run i)) + Nat.cast 4) → ℕ) q59 (@Transfer.Prog.rep_readType _ _ _ _ _ q58) :);
            have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q56 _ q48 _ (fun i => ℕ → Fin (Nat.cast 4 * q4 (q35.run
            (q43.run i)) + Nat.cast 4) → ℕ) q59 q61 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q4 (q35.run (q43.run i))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx q5 q35) q43) :);
            have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q85) _ q86 :); have q88 := (@Transfer.Prog.models_push q43.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q81 (Transfer.Prog.push
            ((_ : PUnit.{1}) × Type) (fun ρ => Type) q56 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q56 Transfer.Prog.empty (fixed ℕ)) q48) next (fun i => ⟨⟨PUnit.unit, ℕ⟩, ℕ → Fin (Nat.cast 4 * q4 (q35.run
            (q43.run i)) + Nat.cast 4) → ℕ⟩) ((fun i j x i_1 => let b := 2 * (Nat.cast 4 * q4 (q35.run (q43.run i)) + Nat.cast 4) * 2 ^ 2 ^ j; x % b + i_1.val * (x / b) : ((i : ShelfModel.Sample) → ℕ → ℕ → Fin (Nat.cast 4 * q4 (q35.run
            (q43.run i)) + Nat.cast 4) → ℕ)) :) q62 q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ j _ (fun i => q6 (q35.run (q43.run i))) q88 (Rep.reidx (Rep.reidx q7 q35) q43) :);
            have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q48 next j) _ q89 :); have q91 := (@Transfer.Prog.models_push q43.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q48
            (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q56 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q56 Transfer.Prog.empty (fixed ℕ)) q47) (ieval next j) (fun i => ⟨⟨PUnit.unit, ℕ⟩, Fin (Nat.cast 4 * q4 (q35.run
            (q43.run i)) + Nat.cast 4) → ℕ⟩) ((fun i x i_1 => let b := 2 * (Nat.cast 4 * q4 (q35.run (q43.run i)) + Nat.cast 4) * 2 ^ 2 ^ q6 (q35.run (q43.run i)); x % b + i_1.val * (x / b) : ((i : ShelfModel.Sample) → ℕ → Fin
            (Nat.cast 4 * q4 (q35.run (q43.run i)) + Nat.cast 4) → ℕ)) :) q60 q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ a _ (fun i => q2 (q35.run (q43.run i))) q91 (Rep.reidx (Rep.reidx q3 q35) q43) :);
            have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q47 (ieval next j) a) _ q92 :); have q94 := (@Transfer.Prog.models_push q43.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q47
            (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q56 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q56 Transfer.Prog.empty q46) (fixed ℕ)) (ieval (ieval next j) a) (fun i => ⟨⟨PUnit.unit, Fin (Nat.cast 4 * q4
            (q35.run (q43.run i)) + Nat.cast 4)⟩, ℕ⟩) ((fun i i_1 => let b := 2 * (Nat.cast 4 * q4 (q35.run (q43.run i)) + Nat.cast 4) * 2 ^ 2 ^ q6 (q35.run (q43.run i)); q2 (q35.run (q43.run i)) % b + i_1.val * (q2 (q35.run
            (q43.run i)) / b) : ((i : ShelfModel.Sample) → Fin (Nat.cast 4 * q4 (q35.run (q43.run i)) + Nat.cast 4) → ℕ)) :) q58 q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q46 _ i _ q44 q94 q45 :);
            have q96 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval (ieval (ieval next j) a) i) _ (fun i => let b := 2 * (Nat.cast 4 * q4 (q35.run (q43.run i)) + Nat.cast 4) * 2 ^ 2 ^ q6 (q35.run (q43.run i)); q2 (q35.run
            (q43.run i)) % b + (q44 i).val * (q2 (q35.run (q43.run i)) / b) :) (@Transfer.Prog.models_empty q43.stage) (Transfer.Prog.rep_read _ _ _ _ _ q49 _ q95) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _
            (fun i => Nat.cast 4 * (Nat.cast 4 * q4 (q35.run (q43.run i)) + Nat.cast 4)) (@Transfer.Prog.models_empty q43.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 4 m) _
            (@Transfer.Prog.models_push _ _ _ _ _ m _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q43.stage) (@Transfer.tr_std q43.stage ℕ (Nat.cast 4))) q53)) :);
            have q99 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q43.stage) (@Transfer.tr_std q43.stage ℕ (Nat.cast 2)) :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _
            (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 j) _ (@Transfer.Prog.models_push _ _ _ _ _ j _ _ q99 (Rep.reidx (Rep.reidx q7 q35) q43)) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ j : (NSA.Obj.El
            (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ q6 (q35.run (q43.run i)) : (ShelfModel.Sample → ℕ)) :) q99 q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (tower j) _ ((fun i => Nat.cast 2 ^ Nat.cast 2 ^ q6
            (q35.run (q43.run i)) : (ShelfModel.Sample → ℕ)) :) q97 (Transfer.Prog.rep_read _ _ _ _ _ q98 _ q101) :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q10 (tower j)) _ q102 :);
            have q104 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q10 * tower j) _ (fun i => Nat.cast 4 * (Nat.cast 4 * q4 (q35.run (q43.run i)) + Nat.cast 4) * Nat.cast 2 ^ Nat.cast 2 ^ q6 (q35.run
            (q43.run i)) :) q96 q103 :); have q105 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q104 :); have q107 := (fun (q106 : ShelfModel.Sample) => q0 _ _ (q36 (q43.run q106)) (q44 q106) :); (Transfer.doneBase q43.stage _
            (Transfer.finish _ _ q105 q107) :) :); (Transfer.discharge _ _ q46 _ _ q42 q109 :) :); (Transfer.dischargeProof _ _ _ ha _ q34 q110 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q111 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q113 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q115 :)
          exact Transfer.doneClose _ _ q117); clear k nat_stable ready gate bound m next mm j a hj ha b i; intro a k j ha i)
      push_cast at *
      exact split_bound (ha.trans_le (by rw [pow_succ,pow_mul])) i.isLt (by positivity)
    refine ⟨r.act (↑(a%b : ℕˢ)), r.act (↑(a/b : ℕˢ)), r.act b, ?_, ?_, fun i => ⟨?_,?_⟩⟩
    · unfold b
      rw [hnatCast_mul,r.mul,Hom.image_comp]
      exact ((r.act _).image_mono (gate _ hj)).trans
        (r.small_image (num (2*m) (by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  let q3 : (Hy ℝ) := 2 * hnatCast m
                                                  have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                  let q7 := Tropic.Step.one q6
                                                  have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                                  have q11 := Tropic.Op.scaleMul q6 2 (hnatCast m) q3 1 2 rfl (Tropic.Op.castRow q6 2)
                                                  have q12 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast m) }) 1 q3 7 rfl rfl
                                                  have q13 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast m) }) 2 (hnatCast m) 7 rfl rfl
                                                  have q14 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q12 _ _ q13 _ _ q11)
                                                  have q20 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast m) }) 0 q7 7 rfl rfl
                                                  have q23 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast m) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                  have q25 := fun (q1 : ¬Scale.Mod G q3) => have q18 := (fun (q10 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q3 (hnatCast m)) => have q15 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q13 q10) 2 :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q14) _ q15 :);
                                                    (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) _ q16 0 (@Tropic.checked q6 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q7 q1) :) :);
                                                    have q19 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q7 q1) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q20 mm q19
                                                    (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q22 := (Tropic.Mag.plus _ _ _ _ q21 _ (@Tropic.Mag.weak q6 _ _ _ q3 _ q12 _ _ q13 (Classical.byContradiction q18) (Tropic.Step.cmp_z q6
                                                    (Scale.v G) q3 q7 q1) (@Tropic.Mag.twoMark q6 _)) :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ q12 q1 q9 _ q22 q23 :); (Tropic.Mag.finish _ _ q24 :)
                                                  exact Classical.byContradiction q25))) U)
    · rw [← r.mul,← r.add]
      congr 1
      (suffices q0 : ∀ (a : ℕ) {k : ℕ} (j : ℕ), Nat.cast a = Nat.cast (a % (Nat.cast (nat_lit 2) * (Nat.cast (nat_lit 4) * k + Nat.cast (nat_lit 4)) * HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (HPow.hPow (α := ℕ) (Nat.cast
         (nat_lit 2)) j))) + HMul.hMul (α := ℤ) (Nat.cast (Nat.cast (nat_lit 2) * (Nat.cast (nat_lit 4) * k + Nat.cast (nat_lit 4)) * HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) j))) (Nat.cast
         (a / (Nat.cast (nat_lit 2) * (Nat.cast (nat_lit 4) * k + Nat.cast (nat_lit 4)) * HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) j)))) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q10 : (Hy ℤ) := hnatCast (a / b)
          have q11 := @instAddHy._proof_1 ℤ Int.instAdd (hnatCast (a % b)) (hnatCast b * q10)
          have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
          have q13 := @instMulHy._proof_1 ℕ instMulNat (2 * m) (tower j)
          have q22 := @instPowHy._proof_1 ℕ ℕ NPow.toPow 2 ((2 ^ j : (NSA.Obj.El (fixed ℕ))) :)
          have q31 := @instMulHy._proof_1 ℤ Int.instMul (hnatCast b) q10
          have q49 := fun (q1 : ShelfModel.Stage) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q47 := (fun
            (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 a q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
            (@hnatCast._proof_1 ℤ instNatCastInt a) _ q8 :); have q45 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 k q4) => have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 4 k) _
            (@Transfer.Prog.models_push q1 _ _ _ _ k _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q5) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ (4 * k) _ (fun i => Nat.cast 4 * q4 i) (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i => Nat.cast 4) q16 (@Transfer.tr_std q1 ℕ (Nat.cast 4)) :);
            have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (4 * k) 4) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => Nat.cast 4 * q4 i + Nat.cast 4) q14 q18 :);
            have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 m) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * m) _ (fun i => Nat.cast 2 * (Nat.cast 4 * q4 i + Nat.cast 4))
            (@Transfer.Prog.models_empty q1) q20 :); have q43 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 j q6) => have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 j) _
            (@Transfer.Prog.models_push q1 _ _ _ _ j _ q6 q14 q7) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ j : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i =>
            Nat.cast 2 ^ q6 i : (ShelfModel.Sample → ℕ)) :) q14 q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (tower j) _ ((fun i => Nat.cast 2 ^ Nat.cast 2 ^ q6 i : (ShelfModel.Sample → ℕ)) :) q21
            (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q24) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ (fun i => Nat.cast 2 * (Nat.cast 4 * q4 i + Nat.cast 4) * Nat.cast 2 ^ Nat.cast 2 ^ q6 i :) q8
            (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q25) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instModHy._proof_1 ℕ Nat.instMod a b) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (a % b) _
            (fun i => q2 i % (Nat.cast 2 * (Nat.cast 4 * q4 i + Nat.cast 4) * Nat.cast 2 ^ Nat.cast 2 ^ q6 i) :) (@Transfer.Prog.models_empty q1) q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt
            (a % b)) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast (a % b)) _ ((fun i => Nat.cast
            (q2 i % (Nat.cast 2 * (Nat.cast 4 * q4 i + Nat.cast 4) * Nat.cast 2 ^ Nat.cast 2 ^ q6 i)) : (ShelfModel.Sample → ℤ)) :) (@Transfer.Prog.models_empty q1) q29 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
            (@hnatCast._proof_1 ℤ instNatCastInt b) _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ b _ _ (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q25)) :); have q33 := (Transfer.Prog.models_push _
            (fun ρ => ℤ) (fixed ℤ) _ (hnatCast b) _ ((fun i => Nat.cast (Nat.cast 2 * (Nat.cast 4 * q4 i + Nat.cast 4) * Nat.cast 2 ^ Nat.cast 2 ^ q6 i) : (ShelfModel.Sample → ℤ)) :) (@Transfer.Prog.models_empty q1) q32 :);
            have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@instDivHy._proof_1 ℕ Nat.instDiv a b) _ q26 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (a / b) _ (fun i =>
            q2 i / (Nat.cast 2 * (Nat.cast 4 * q4 i + Nat.cast 4) * Nat.cast 2 ^ Nat.cast 2 ^ q6 i) :) (@Transfer.Prog.models_empty q1) q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt
            (a / b)) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q10 _ ((fun i => Nat.cast
            (q2 i / (Nat.cast 2 * (Nat.cast 4 * q4 i + Nat.cast 4) * Nat.cast 2 ^ Nat.cast 2 ^ q6 i)) : (ShelfModel.Sample → ℤ)) :) q33 q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast b * q10) _
            ((fun i => Nat.cast (Nat.cast 2 * (Nat.cast 4 * q4 i + Nat.cast 4) * Nat.cast 2 ^ Nat.cast 2 ^ q6 i) * Nat.cast
            (q2 i / (Nat.cast 2 * (Nat.cast 4 * q4 i + Nat.cast 4) * Nat.cast 2 ^ Nat.cast 2 ^ q6 i)) : (ShelfModel.Sample → ℤ)) :) q30 (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q37) :); have q39 := (Transfer.tr_eq _ _ (hnatCast a) _ _ _ q9
            (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q38) :); have q41 := (fun (q40 : ShelfModel.Sample) => @q0 (q2 q40) (q4 q40) (q6 q40) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q39 q41) :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q1 Type ℕ) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q47 :)
          exact Transfer.doneClose _ _ q49); clear k nat_stable ready gate bound m next mm j a hj ha b; intro a k j)
      rw [← Nat.cast_mul, ← Nat.cast_add,Nat.mod_add_div]
    · rw [← r.scale,← r.add]
      apply congrArg r.act
      change _ = _ + (hval i : ℤˢ) * _
      (suffices q0 : ∀ {k : ℕ} (j a : ℕ) (i : Fin (Nat.cast (nat_lit 4) * k + Nat.cast (nat_lit 4))), Nat.cast ((fun (j x : ℕ) (i : Fin (Nat.cast (nat_lit 4) * k + Nat.cast (nat_lit 4))) =>
         let b : ℕ := OfNat.ofNat (nat_lit 2) * (Nat.cast (nat_lit 4) * k + Nat.cast (nat_lit 4)) * OfNat.ofNat (nat_lit 2) ^ OfNat.ofNat (nat_lit 2) ^ j; x % b + i.val * (x / b)) j a i) = Nat.cast (a % (Nat.cast (nat_lit 2) * (Nat.cast
         (nat_lit 4) * k + Nat.cast (nat_lit 4)) * HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) j))) + HMul.hMul (α := ℤ) (Nat.cast i.val) (Nat.cast (a / (Nat.cast (nat_lit 2) * (Nat.cast
         (nat_lit 4) * k + Nat.cast (nat_lit 4)) * HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) j)))) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q8 := 4 * k
          let q18 := HFin (samples k)
          let q19 := Arr q18 (fixed ℕ)
          let q20 := Arr (fixed ℕ) q19
          let q21 := ieval (ieval (ieval next j) a) i
          have q22 := @ieval._proof_1 q18 (fixed ℕ) (ieval (ieval next j) a) i
          let q29 := GermKit.U.standard Type
          let q54 := Arr (fixed ℕ) q20
          have q58 := fun (q36 : ShelfModel.Stage) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q36) (@Transfer.tr_std q36 Type ℕ) :); have q56 := (fun
            (q37 : ShelfModel.Sample → ℕ) (q38 : Rep q36 k q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q37 (@Transfer.Prog.models_empty q36) q38 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _
            (@instMulHy._proof_1 ℕ instMulNat 4 k) _ (@Transfer.Prog.models_push q36 _ _ _ _ k _ q37 (@Transfer.Prog.models_push q36 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q36) (@Transfer.tr_std q36 ℕ _)) q38) :);
            have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => Nat.cast 4 * q37 i) (@Transfer.Prog.models_empty q36) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i =>
            Nat.cast 4) q42 (@Transfer.tr_std q36 ℕ (Nat.cast 4)) :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q8 4) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
            (samples k) _ (fun i => Nat.cast 4 * q37 i + Nat.cast 4) (@Transfer.Prog.models_empty q36) q44 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q29 _ q18 _ (fun i => Fin (Nat.cast 4 * q37 i + Nat.cast 4)) (@Transfer.Prog.models_empty q36) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ (fixed ℕ) _ (fun i => ℕ) q47
            (@Transfer.tr_std q36 Type ℕ) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ q19 _ (fun i => Fin
            (Nat.cast 4 * q37 i + Nat.cast 4) → ℕ) q40 q49 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ q20 _ (fun i => ℕ → Fin
            (Nat.cast 4 * q37 i + Nat.cast 4) → ℕ) q40 q51 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q52 :); have q55 := (@Transfer.Prog.fits q36 ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ → ℕ → Fin
            (Nat.cast 4 * ρ.2 + Nat.cast 4) → ℕ) ((fun ρ j x i => let b := 2 * (Nat.cast 4 * ρ.2 + Nat.cast 4) * 2 ^ 2 ^ j; x % b + i.val * (x / b) : ((ρ : (_ : PUnit.{1}) × ℕ) → ℕ → ℕ → Fin (Nat.cast 4 * ρ.2 + Nat.cast 4) → ℕ)) :)
            (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) q54 (fun i => ⟨PUnit.unit, q37 i⟩) q39 q53 :); (Transfer.doneBase q36 _ q55 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 Type ℕ) q56 :)
          let q71 : (Hy ℤ) := hnatCast (a / b)
          have q72 := @instAddHy._proof_1 ℤ Int.instAdd (hnatCast (a % b)) (hnatCast (hval i) * q71)
          have q74 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
          have q75 := @instMulHy._proof_1 ℕ instMulNat (2 * m) (tower j)
          have q78 := @instPowHy._proof_1 ℕ ℕ NPow.toPow 2 ((2 ^ j : (NSA.Obj.El (fixed ℕ))) :)
          have q88 := @instMulHy._proof_1 ℤ Int.instMul (hnatCast (hval i)) q71
          have q111 := fun (q1 : ShelfModel.Stage) => have q109 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 4 k) _
            (@Transfer.Prog.models_push q1 _ _ _ _ k _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ q8 _ (fun i => Nat.cast 4 * q2 i) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i => Nat.cast 4) q10 (@Transfer.tr_std q1 ℕ (Nat.cast 4)) :);
            have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q8 4) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (samples k) _ (fun i => Nat.cast 4 * q2 i + Nat.cast 4)
            (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q107 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 j q4) => have q105 := (fun
            (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 a q6) => have q104 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → Fin (Nat.cast 4 * q2 (q15.run i) + Nat.cast 4)) (q17 : Rep q15.stage i q16) =>
            have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 4 k) _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q15.stage)
            (@Transfer.tr_std _ ℕ _)) (@Rep.reidx q1 _ _ k q2 q3 q15)) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => Nat.cast 4 * q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) q23 :);
            have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i => Nat.cast 4) q24 (@Transfer.tr_std q15.stage ℕ (Nat.cast 4)) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _
            (@instAddHy._proof_1 ℕ instAddNat q8 4) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (samples k) _ (fun i => Nat.cast 4 * q2 (q15.run i) + Nat.cast 4)
            (@Transfer.Prog.models_empty q15.stage) q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ q18 _ (fun i => Fin (Nat.cast 4 * q2
            (q15.run i) + Nat.cast 4)) (@Transfer.Prog.models_empty q15.stage) q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ (fixed ℕ) _ (fun i => ℕ) q30 (@Transfer.tr_std q15.stage Type ℕ) :);
            have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q15.stage) (@Transfer.tr_std q15.stage Type ℕ) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q29 _ q19 _ (fun i => Fin (Nat.cast 4 * q2 (q15.run i) + Nat.cast 4) → ℕ) q32 (@Transfer.Prog.rep_readType _ _ _ _ _ q31) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :);
            have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q29 _ q20 _ (fun i => ℕ → Fin (Nat.cast 4 * q2 (q15.run i) + Nat.cast 4) → ℕ) q32 q34 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i =>
            q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q58) _ q59 :); have q61 := (@Transfer.Prog.models_push q15.stage
            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q54 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q29 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q29 Transfer.Prog.empty (fixed ℕ)) q20) next
            (fun i => ⟨⟨PUnit.unit, ℕ⟩, ℕ → Fin (Nat.cast 4 * q2 (q15.run i) + Nat.cast 4) → ℕ⟩) ((fun i j x i_1 => let b := 2 * (Nat.cast 4 * q2 (q15.run i) + Nat.cast 4) * 2 ^ 2 ^ j;
            x % b + i_1.val * (x / b) : ((i : ShelfModel.Sample) → ℕ → ℕ → Fin (Nat.cast 4 * q2 (q15.run i) + Nat.cast 4) → ℕ)) :) q35 q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ j _ (fun i => q4
            (q15.run i)) q61 (Rep.reidx q5 q15) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q20 next j) _ q62 :); have q64 := (@Transfer.Prog.models_push q15.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
            (fun ρ => ρ.1.2 → ρ.2) q20 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q29 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q29 Transfer.Prog.empty (fixed ℕ)) q19) (ieval next j) (fun i => ⟨⟨PUnit.unit, ℕ⟩, Fin
            (Nat.cast 4 * q2 (q15.run i) + Nat.cast 4) → ℕ⟩) ((fun i x i_1 => let b := 2 * (Nat.cast 4 * q2 (q15.run i) + Nat.cast 4) * 2 ^ 2 ^ q4 (q15.run i); x % b + i_1.val * (x / b) : ((i : ShelfModel.Sample) → ℕ → Fin (Nat.cast 4 * q2
            (q15.run i) + Nat.cast 4) → ℕ)) :) q33 q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ a _ (fun i => q6 (q15.run i)) q64 (Rep.reidx q7 q15) :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _
            (@ieval._proof_1 (fixed ℕ) q19 (ieval next j) a) _ q65 :); have q67 := (@Transfer.Prog.models_push q15.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
            Type) q29 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q29 Transfer.Prog.empty q18) (fixed ℕ)) (ieval (ieval next j) a) (fun i => ⟨⟨PUnit.unit, Fin (Nat.cast 4 * q2 (q15.run i) + Nat.cast 4)⟩, ℕ⟩) ((fun i i_1 =>
            let b := 2 * (Nat.cast 4 * q2 (q15.run i) + Nat.cast 4) * 2 ^ 2 ^ q4 (q15.run i); q6 (q15.run i) % b + i_1.val * (q6 (q15.run i) / b) : ((i : ShelfModel.Sample) → Fin (Nat.cast 4 * q2
            (q15.run i) + Nat.cast 4) → ℕ)) :) q31 q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q18 _ i _ q16 q67 q17 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q21 _ (fun i =>
            let b := 2 * (Nat.cast 4 * q2 (q15.run i) + Nat.cast 4) * 2 ^ 2 ^ q4 (q15.run i); q6 (q15.run i) % b + (q16 i).val * (q6 (q15.run i) / b) :) (@Transfer.Prog.models_empty q15.stage)
            (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q68) :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q21) _ q69 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ (fun i =>
            q6 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q7 q15) :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 m) _ (@Transfer.Prog.models_push _ _ _ _ _ m _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q15.stage) (@Transfer.tr_std _ ℕ _)) q26) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * m) _ (fun i =>
            Nat.cast 2 * (Nat.cast 4 * q2 (q15.run i) + Nat.cast 4)) (@Transfer.Prog.models_empty q15.stage) q76 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2)
            (@Transfer.Prog.models_empty q15.stage) (@Transfer.tr_std q15.stage ℕ (Nat.cast 2)) :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 j) _ (@Transfer.Prog.models_push _ _ _ _ _ j _ _ q79
            (Rep.reidx q5 q15)) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ j : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ q4 (q15.run i) : (ShelfModel.Sample → ℕ)) :) q79 q80 :);
            have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (tower j) _ ((fun i => Nat.cast 2 ^ Nat.cast 2 ^ q4 (q15.run i) : (ShelfModel.Sample → ℕ)) :) q77 (Transfer.Prog.rep_read _ _ _ _ _ q78 _ q81) :);
            have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ (fun i => Nat.cast 2 * (Nat.cast 4 * q2 (q15.run i) + Nat.cast 4) * Nat.cast 2 ^ Nat.cast 2 ^ q4 (q15.run i) :) q73
            (Transfer.Prog.rep_read _ _ _ _ _ q75 _ q82) :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (@instModHy._proof_1 ℕ Nat.instMod a b) _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (a % b) _
            (fun i => q6 (q15.run i) % (Nat.cast 2 * (Nat.cast 4 * q2 (q15.run i) + Nat.cast 4) * Nat.cast 2 ^ Nat.cast 2 ^ q4 (q15.run i)) :) (@Transfer.Prog.models_empty q15.stage) q84 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _
            (@hnatCast._proof_1 ℤ instNatCastInt (a % b)) _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast (a % b)) _ ((fun i => Nat.cast (q6 (q15.run i) % (Nat.cast 2 * (Nat.cast 4 * q2
            (q15.run i) + Nat.cast 4) * Nat.cast 2 ^ Nat.cast 2 ^ q4 (q15.run i))) : (ShelfModel.Sample → ℤ)) :) (@Transfer.Prog.models_empty q15.stage) q86 :); have q89 := (Transfer.Prog.models_push _ (fun ρ =>
            Fin ρ.2) q18 _ i _ q16 q27 q17 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (samples k) i) _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q16 i).val)
            (@Transfer.Prog.models_empty q15.stage) q90 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (hval i)) _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast
            (hval i)) _ (fun i => Nat.cast (q16 i).val) (@Transfer.Prog.models_empty q15.stage) q92 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (@instDivHy._proof_1 ℕ Nat.instDiv a b) _ q83 :); have q95 := (Transfer.Prog.models_push _
            (fun ρ => ℕ) (fixed ℕ) _ (a / b) _ (fun i => q6 (q15.run i) / (Nat.cast 2 * (Nat.cast 4 * q2 (q15.run i) + Nat.cast 4) * Nat.cast 2 ^ Nat.cast 2 ^ q4 (q15.run i)) :) (@Transfer.Prog.models_empty q15.stage) q94 :);
            have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (a / b)) _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q71 _ ((fun i => Nat.cast (q6
            (q15.run i) / (Nat.cast 2 * (Nat.cast 4 * q2 (q15.run i) + Nat.cast 4) * Nat.cast 2 ^ Nat.cast 2 ^ q4 (q15.run i))) : (ShelfModel.Sample → ℤ)) :) q93 q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _
            (hnatCast (hval i) * q71) _ ((fun i => Nat.cast (q16 i).val * Nat.cast (q6 (q15.run i) / (Nat.cast 2 * (Nat.cast 4 * q2 (q15.run i) + Nat.cast 4) * Nat.cast 2 ^ Nat.cast 2 ^ q4 (q15.run i))) : (ShelfModel.Sample → ℤ)) :) q87
            (Transfer.Prog.rep_read _ _ _ _ _ q88 _ q97) :); have q99 := (Transfer.tr_eq _ _ (hnatCast q21) _ _ _ q70 (Transfer.Prog.rep_read _ _ _ _ _ q72 _ q98) :); have q102 := (fun (q100 : ShelfModel.Sample) => @q0 (q2 (q15.run q100))
            (q4 (q15.run q100)) (q6 (q15.run q100)) (q16 q100) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q99 q102) :) :); (Transfer.discharge _ _ q18 _ _ q14 q104 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q1 Type ℕ) q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q109 :)
          exact Transfer.doneClose _ _ q111); clear k nat_stable ready gate bound m next mm j a hj ha b i; intro k j a i); push_cast; rfl
    · rw [← r.mul,← r.mul,mul_comm]
  · (suffices q0 : ∀ (x : ℕ) {k : ℕ}, x < Nat.cast (nat_lit 2) ^ Nat.cast (nat_lit 2) ^ k → x < Nat.cast (nat_lit 4) * (Nat.cast (nat_lit 4) * k + Nat.cast (nat_lit 4)) * Nat.cast (nat_lit 2) ^ Nat.cast (nat_lit 2) ^ k from (by
        set_option backward.isDefEq.respectTransparency false in
        have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q8 := @instPowHy._proof_1 ℕ ℕ NPow.toPow 2 ((2 ^ k : (NSA.Obj.El (fixed ℕ))) :)
        have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
        have q18 := @instMulHy._proof_1 ℕ instMulNat (4 * m) (tower k)
        have q39 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q37 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q35 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 k q4) =>
          have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 k) _ (@Transfer.Prog.models_push q1 _ _ _ _ k _ q4 q9 q5) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          ((2 ^ k : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ q4 i : (ShelfModel.Sample → ℕ)) :) q9 q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (tower k) _ ((fun i =>
          Nat.cast 2 ^ Nat.cast 2 ^ q4 i : (ShelfModel.Sample → ℕ)) :) q6 (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q11) :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q12 :); have q34 := (fun (q14 : Reidx q1)
          (q15 : (∀ (i : ShelfModel.Sample), q2 (q14.run i) < Nat.cast 2 ^ Nat.cast 2 ^ q4 (q14.run i) :)) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ (fun i => q2 (q14.run i))
          (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i => Nat.cast 4) (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std q14.stage ℕ
          (Nat.cast 4)) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 4 k) _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std q14.stage ℕ (Nat.cast 4))) (@Rep.reidx q1 _ _ k q4 q5 q14)) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (4 * k) _ (fun i => Nat.cast 4 * q4
          (q14.run i)) (@Transfer.Prog.models_empty q14.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i => Nat.cast 4) q21 (@Transfer.tr_std q14.stage ℕ (Nat.cast 4)) :);
          have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (4 * k) 4) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => Nat.cast 4 * q4
          (q14.run i) + Nat.cast 4) q19 q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 4 m) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (4 * m) _ (fun i =>
          Nat.cast 4 * (Nat.cast 4 * q4 (q14.run i) + Nat.cast 4)) (@Transfer.Prog.models_empty q14.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2)
          (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std q14.stage ℕ (Nat.cast 2)) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ k : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ q4
          (q14.run i) : (ShelfModel.Sample → ℕ)) :) q27 (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 k) _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _ q27 (@Rep.reidx q1 _ _ k q4 q5 q14))) :);
          have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (tower k) _ ((fun i => Nat.cast 2 ^ Nat.cast 2 ^ q4 (q14.run i) : (ShelfModel.Sample → ℕ)) :) q26 (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q28) :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (4 * m * tower k) _ (fun i => Nat.cast 4 * (Nat.cast 4 * q4 (q14.run i) + Nat.cast 4) * Nat.cast 2 ^ Nat.cast 2 ^ q4 (q14.run i) :) q16
          (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q29) :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q30 :); have q33 := (Transfer.finish _ _ q31 (fun (q32 : ShelfModel.Sample) => q0 _ (q15 q32)) :);
          (Transfer.doneBase q14.stage _ q33 :) :); (Transfer.dischargeProof _ _ _ bound _ q13 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q35 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q37 :)
        exact Transfer.doneClose _ _ q39); clear k nat_stable ready gate x bound m next mm; intro x k bound)
    push_cast at *
    exact bound.trans_le (Nat.le_mul_of_pos_left _ (by positivity))

set_option maxHeartbeats 4000000 in
/-- Extend scalar stability to all integers, given also a bound on characteristic. -/
lemma stable (ready : Ready G k) (U : X.Sub)
    (gate : ∀ j, j < k → (r.act (tower j)).image U ≤ U)
    {N : ℕˢ} (pos : 0 < N) (bound : N ≤ tower k) (kills : r.act N = 0)
    (x : ℤˢ) :
    (r.act x).image U ≤ U := by
  obtain ⟨a,b,h,rfl⟩ : ∃ (a : ℕˢ) (b : ℤˢ), a < N ∧ x = a + N*b := by
    (suffices q0 : ∀ {x16 : ℕ}, (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x16) → ∀ (x : ℤ), ∃ a b, a < x16 ∧ x = Nat.cast a + Nat.cast x16 * b from (by
        set_option backward.isDefEq.respectTransparency false in
        have q44 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q42 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 N q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q41 := (fun
          (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q39 := (fun (q9 : ShelfModel.Sample → ℤ) (q10 : Rep q7.stage x q9) => have q34 := (fun (q11 : NSA.Obj.El (fixed ℕ)) (q12 : Reidx q7.stage)
          (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q12.stage q11 q13) => have q32 := (fun (q15 : NSA.Obj.El (fixed ℤ)) (q16 : Reidx q12.stage) (q17 : ShelfModel.Sample → ℤ) (q18 : Rep q16.stage q15 q17) =>
          have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => q13 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q14 q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ N _ (fun i => q2 (q7.run (q12.run (q16.run i)))) q19 (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q20 :);
          have q22 := (@instAddHy._proof_1 ℤ Int.instAdd (hnatCast q11) (hnatCast N * q15) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q11) _ q19 :); have q24 := (Transfer.Prog.models_push _
          (fun ρ => ℤ) (fixed ℤ) _ (hnatCast q11) _ (fun i => Nat.cast (q13 (q16.run i))) (@Transfer.Prog.models_empty q16.stage) q23 :); have q25 := (@instMulHy._proof_1 ℤ Int.instMul (hnatCast N) q15 :);
          have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q2 (q7.run (q12.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) :);
          have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt N) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast N) _ (fun i => Nat.cast (q2 (q7.run (q12.run
          (q16.run i))))) (@Transfer.Prog.models_empty q16.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q15 _ q17 q28 q18 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _
          (hnatCast N * q15) _ (fun i => Nat.cast (q2 (q7.run (q12.run (q16.run i)))) * q17 i) q24 (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q29) :); have q31 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx (Rep.reidx q10 q12) q16)
          (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q30) :); (Transfer.tr_and _ _ _ _ q21 q31 :) :); (Transfer.tr_ex _ _ (fun b => q11 < N ∧ x = hnatCast q11 + hnatCast N * b) (fun i b => q13 i < q2 (q7.run (q12.run i)) ∧ q9
          (q12.run i) = Nat.cast (q13 i) + Nat.cast (q2 (q7.run (q12.run i))) * b) (@Transfer.tr_std q12.stage Type ℤ) q32 :) :); have q35 := (Transfer.tr_ex _ _ (fun a => ∃ b, a < N ∧ x = hnatCast a + hnatCast N * b) (fun i a =>
          ∃ b, a < q2 (q7.run i) ∧ q9 i = Nat.cast a + Nat.cast (q2 (q7.run i)) * b) (@Transfer.tr_std q7.stage Type ℕ) q34 :); have q37 := (fun (q36 : ShelfModel.Sample) => q0 (q8 q36) (q9 q36) :); (Transfer.doneBase q7.stage _
          (Transfer.finish _ _ q35 q37) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℤ) q39 :) :); (Transfer.dischargeProof _ _ _ pos _ q6 q41 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q42 :)
        exact Transfer.doneClose _ _ q44); clear N pos bound kills x; intro N pos x)
    have p : (0:ℤ) < N := by exact_mod_cast pos
    have nn := Int.emod_nonneg x p.ne'
    refine ⟨(x%N).toNat,x/N,?_,?_⟩
    · exact_mod_cast (Int.toNat_lt nn).mpr (Int.emod_lt_of_pos _ p)
    · rw [Int.toNat_of_nonneg nn, Int.emod_add_mul_ediv]
  rw [r.add,r.mul,kills,show (0 : X ⟶ₕ X).comp (r.act b) = 0 by ext; simp,add_zero]
  exact r.nat_stable ready U gate a (h.trans_le bound)

end Turnstile
end OAI.NumberTheory.RankCircuits.HX.Dense
