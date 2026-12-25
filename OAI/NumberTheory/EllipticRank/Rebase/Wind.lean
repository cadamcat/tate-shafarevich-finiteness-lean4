-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Rebase.Toll
public import OAI.NumberTheory.RankCircuits.Rectangle.Gap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

namespace Plates
variable (z : Plates true) [Rooted z]

abbrev wind₂ (s p) (e : ℕˢ) := z.ver₂ s p (z.powMat p e)

omit [Rooted z] in
theorem legal_wind₂ : Legal z.wind₂ := by unfold wind₂; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (legal_ver₂ z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2)
                                            (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))
                                            (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K)
  (fun ρ => ρ.1.2 • ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (Transfer.Prog.plot_push
  ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => ρ.1.1.2.K) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
  ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) z.L) z.L) J_2) (Transfer.Prog.plot_read
  ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℤ) (fun ρ => ρ.1.1.2.K) (fun ρ => ↑↑ρ.1.2 ^ ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℤ) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.toAmbient.1) J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
  (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_2) ‹Plot x_2›)))))
  (legal_auto 1 J_2)))

/-- With the separation bill applied, any local integral matrix flies
at the canonical model. -/
theorem flies_cleared {p} {A : z.localMat p} (a : z.OkLocal A) (s) :
    z.Flies s p .canon .canon (z.vertical p (z.powMat p (z.sepBill s p)) * A) := by
  have f : z.Flies s p .canon .sep A := z.flies_sep a Mode.sep.shape_min le_rfl (by simp) _
  exact z.flies_to_sub (z.sub_sep s p) (z.flies_mul (z.flies_twist ..) f)

variable {s p} (hs : z.Live s) (hp : z.Has p)
include hs hp

theorem air_vertical {A} (a : z.OK A) :
    z.air.fly₂ s p (z.vertical p A) = z.ver₂ s p A :=
  z.breeze.fly₂_ver hs hp a

theorem air_power (e : ℕˢ) :
    z.air.fly₂ s p (z.vertical p (z.powMat p e)) = z.wind₂ s p e :=
  z.air_vertical hs hp (z.ok_powMat p e)

theorem wind₂_zero : z.wind₂ s p 0 = Hom.id _ := by
  unfold wind₂
  rw [show ((0:ℕˢ):ℤˢ) = 0 by (suffices q0 : @Eq ℤ (@Nat.cast ℤ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0)) (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0) from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                  have q2 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q1 (@Transfer.tr_std ShelfModel.Stage.first ℕ 0)
                                  have q3 := Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt 0) _ q2
                                  have q4 := Transfer.tr_eq _ _ (hnatCast 0) _ _ _ q3 (@Transfer.tr_std ShelfModel.Stage.first ℤ 0)
                                  exact Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0))); rfl,z.powMat_zero,z.double_one hs hp]

theorem wind₂_add (a b) :
    z.wind₂ s p (a+b) = (z.wind₂ s p a).comp (z.wind₂ s p b) := by
  rw [← z.air_power hs hp,show ((a+b:ℕˢ):ℤˢ)=a+b by (suffices q0 : ∀ (a b : ℕ), Nat.cast (a + b) = HAdd.hAdd (α := ℤ) (Nat.cast a) (Nat.cast b) from (by
                                                        set_option backward.isDefEq.respectTransparency false in
                                                        have q11 := @instAddHy._proof_1 ℤ Int.instAdd (hnatCast a) (hnatCast b)
                                                        have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 a q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ q2
                                                          (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt a) _ q6 :); have q13 := (Transfer.Prog.models_push _
                                                          (fun ρ => ℤ) (fixed ℤ) _ (hnatCast a) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q12 :); have q21 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 b q4) =>
                                                          have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat a b) _ q7 :);
                                                          have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (a + b) _ (fun i => q2 i + q4 i) (@Transfer.Prog.models_empty q1) q8 :);
                                                          have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (a + b)) _ q9 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ q4
                                                          (@Transfer.Prog.models_empty q1) q5 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt b) _ q14 :); have q16 := (Transfer.Prog.models_push _
                                                          (fun ρ => ℤ) (fixed ℤ) _ (hnatCast b) _ (fun i => Nat.cast (q4 i)) q13 q15 :); have q17 := (Transfer.tr_eq _ _ (hnatCast (a + b)) _ _ _ q10
                                                          (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q16) :); have q19 := (fun (q18 : ShelfModel.Sample) => q0 (q2 q18) (q4 q18) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q17 q19) :) :);
                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
                                                        exact Transfer.doneClose _ _ q25); clear a b; intro a b); simp,
    z.powMat_add,z.vertical_mul,z.breeze.fly₂_mul hs hp (z.flies_pow ..) (z.flies_pow ..),
    z.air_power hs hp,z.air_power hs hp]

theorem wind₂_deep {e}
    (h : z.bar^2 ≤ z.fare p (e:ℕˢ)) : z.wind₂ s p (e+e) = 0 := by
  have kill := z.powY_range_le hs hp z.valid_canon (show z.G.Mod z.bar by (set_option backward.isDefEq.respectTransparency false in
                                                                           let q2 := z.toSettings
                                                                           let q3 := q2.bar
                                                                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                           let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                           have q6 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (Params.d z.toParams)) q3 (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))
                                                                           have q7 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q3 (Tropic.Step.one q5) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                                           have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h)
                                                                                                                fun h => Tropic.Step.cost q5 (Scale.v q2.h))) (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h =>
                                                                             Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 2 (Tropic.Step.cost q5 (Scale.v q2.h)) 7 rfl rfl
                                                                           have q9 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v q2.r) (Scale.v q2.h)) (Scale.v q2.G))
                                                                           have q10 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q9)
                                                                           have q11 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.r) (Scale.v q2.h) (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                                                           let q12 := Tropic.Step.two q5
                                                                           have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h)
                                                                                                                 fun h => Tropic.Step.cost q5 (Scale.v q2.h))) (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h =>
                                                                             Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 1 (Scale.v q2.h) 7 rfl rfl
                                                                           have q14 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v q2.r) (Scale.v q2.h)) (Scale.v q2.G))
                                                                           have q15 := Tropic.Mag.weak _ _ _ q12 _ _ q13 _ _ q8 (Tropic.Step.cost_lb q5 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q11) q14
                                                                           have q16 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q8 q10) _ q15
                                                                           have q17 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl))) _ q16
                                                                           have q18 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                             (@And.right _ _ (@Settings.on_h q2))) q7 _ q17 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                                                           have q19 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.h) (Scale.v q2.G) (Tropic.Step.one q5)) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                                                           have q20 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h)
                                                                                                                 fun h => Tropic.Step.cost q5 (Scale.v q2.h))) (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h =>
                                                                             Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 3 (Scale.v q2.G) 7 rfl rfl
                                                                           have q21 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h)
                                                                                                                 fun h => Tropic.Step.cost q5 (Scale.v q2.h))) (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h =>
                                                                             Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 4 (Tropic.Step.cost q5 (Scale.v q2.G)) 7 rfl rfl
                                                                           have q22 := Tropic.Mag.weak _ _ _ q12 _ _ q20 _ _ q21 (Tropic.Step.cost_lb q5 (Scale.v q2.G)) (Tropic.Step.cmp_z _ _ _ _ q19) q14
                                                                           have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 4 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q9)) _ q22
                                                                           have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl))) _ q23
                                                                           have q25 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h)
                                                                                                                 fun h => Tropic.Step.cost q5 (Scale.v q2.h))) (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h =>
                                                                             Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 0 (Tropic.Step.one q5) 7 rfl rfl
                                                                           have q26 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h)
                                                                                                              fun h => Tropic.Step.cost q5 (Scale.v q2.h))) (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h =>
                                                                             Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.plus
                                                                             (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))))) 7 rfl rfl
                                                                           have q27 := Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q20 q19 q7 _ q24 q26
                                                                           have q30 := fun (q1 : ¬Scale.Mod q2.G q3) => have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ (@Tropic.spot_intro q5 _ 5 q3 7 rfl rfl) q1 q7 _
                                                                             (@Tropic.Mag.weak q5 _ _ _ q3 _ (@Tropic.spot_intro q5 _ 5 q3 7 rfl rfl) _ _ q25 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                                             (@Tropic.Mag.leftMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q9))) (@Tropic.checked q5 _ _ 7 rfl rfl) :); have q29 := (Tropic.Mag.joinOut _ _ _ _
                                                                             (Tropic.Mag.joinOut _ _ _ _ q18 q27) q28 :); (Tropic.Mag.finish _ _ q29 :)
                                                                           exact Classical.byContradiction q30))
    (e := e) (by
      have k : Mode.canon.flag = 1 := by simp [Mode.flag]; (suffices q0 : @Not (@Eq (Fin 3) (@Gauge.shape (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) (@Fin.instOfNat 3 Mode.canon._proof_1 (nat_lit 0))) 0)) (@Gauge.shape (@Gauge.mk
                                                              (@OfNat.ofNat (Fin 3) (nat_lit 2) (@Fin.instOfNat 3 Mode.canon._proof_1 (nat_lit 2))) 0))) from (by
                                                               set_option backward.isDefEq.respectTransparency false in
                                                               have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                               have q2 := @Transfer.tr_std ShelfModel.Stage.first Gauge (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0)
                                                               have q3 := Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ Mode.canon _ (fun (i : ShelfModel.Sample) => @Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0) q1 q2
                                                               have q4 := Transfer.Prog.rep_read _ _ _ _ _ (Mode.shape._proof_1 Mode.canon) _ q3
                                                               have q5 := @Transfer.tr_std ShelfModel.Stage.first Gauge (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 2) _) 0)
                                                               have q6 := Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ Mode.ratio _ (fun (i : ShelfModel.Sample) => @Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 2) _) 0) q1 q5
                                                               have q7 := Transfer.Prog.rep_read _ _ _ _ _ (Mode.shape._proof_1 Mode.ratio) _ q6
                                                               have q8 := Transfer.tr_eq _ _ (Mode.shape Mode.canon) (Mode.shape Mode.ratio) _ _ q4 q7
                                                               exact Transfer.finish _ _ (Transfer.tr_not (Mode.IsRatio Mode.canon) _ q8) (fun (q9 : ShelfModel.Sample) => q0))); decide
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := z.toParams
       let q3 := q2.toSettings
       let q4 := Scale.v q3.sharp
       let q5 := q3.bar
       let q6 := q5 * Slot.b s
       let q7 := Slot.t s * HPrime.log p
       let q8 := Mode.flag Mode.canon
       let q9 := q7 * q8
       let q10 := Params.fare q2 p (hnatCast e) - q9
       have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q13 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q12 }
       let q14 := Tropic.Step.two q13
       let q15 := q5 ^ 2
       let q16 := q6 - q10
       let q17 := max q16 0
       let q18 := Tropic.Step.zero q13
       let q19 := Params.slotCap q2
       let q20 := Tropic.Step.one q13
       let q21 := Params.floorWide q2
       let q22 := Scale.v (Params.d q2)
       have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q24 := Tropic.Op.inv q13 2
       let q25 : (Tropic.Basis q13) := { base := 25, env := Tropic.fork q13 14 (Tropic.fork q13 6 (Tropic.fork q13 2 (Tropic.fork q13 0 (fun h => Tropic.Op.sub q13 q17 q18) (Tropic.fork q13 1 (fun h => q18) fun h => q17)) (Tropic.fork q13 4
                                           (Tropic.fork q13 3 (fun h => q10) fun h => q9) (Tropic.fork q13 5 (fun h => hintCast (hnatCast e) * HPrime.log p / hnatCast q3.n) fun h => q16))) (Tropic.fork q13 10 (Tropic.fork q13 8
                                           (Tropic.fork q13 7 (fun h => q6) fun h => Tropic.Op.sub q13 q17 q16) (Tropic.fork q13 9 (fun h => Tropic.Op.sub q13 q15 (hintCast (hnatCast e) * HPrime.log p / hnatCast q3.n)) fun h => q15))
                                           (Tropic.fork q13 12 (Tropic.fork q13 11 (fun h => Tropic.Op.sub q13 (HB.b (Slot.I s)) q19) fun h => q19) (Tropic.fork q13 13 (fun h => HB.b (Slot.I s)) fun h => q20)))) (Tropic.fork q13 21
         (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q5) (Tropic.fork q13 16 (fun h => Tropic.Step.cost q13 q19) fun h => q21)) (Tropic.fork q13 19 (Tropic.fork q13 18 (fun h => Tropic.Step.cost q13 q21) fun h => q22)
         (Tropic.fork q13 20 (fun h => Tropic.Step.cost q13 q22) fun h => 1 / 2))) (Tropic.fork q13 25 (Tropic.fork q13 23 (Tropic.fork q13 22 (fun h => q24) fun h => Tropic.Op.sub q13 (1 / 2) (HPrime.log p)) (Tropic.fork q13 24 (fun h =>
         HPrime.log p) fun h => Tropic.Op.sub q13 (Slot.t s) q19)) (Tropic.fork q13 27 (Tropic.fork q13 26 (fun h => Slot.t s) fun h => Tropic.Op.sub q13 q8 q20) (Tropic.fork q13 28 (fun h => q8) fun h => q7)))) }
       have q26 := Tropic.spot_intro q13 q25 5 (hintCast (hnatCast e) * HPrime.log p / hnatCast q3.n) 25 rfl rfl
       have q27 := Tropic.Op.subRow q13 (hintCast (hnatCast e) * HPrime.log p / hnatCast q3.n) q9
       have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q13 q25 3 q10 25 rfl rfl) _ _ (Tropic.spot_intro q13 q25 4 q9 25 rfl rfl) _ _ q26 q27
       have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q13 q25 6 q16 25 rfl rfl) _ _ (Tropic.spot_intro q13 q25 3 q10 25 rfl rfl) _ _ (Tropic.spot_intro q13 q25 7 q6 25 rfl rfl) (Tropic.Op.subRow q13 q6 q10)
       have q30 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzNeg _ _ _ q29)
       have q31 := Tropic.Lin.rzPlus _ _ _ q30 _ (@Tropic.Lin.rzPlus q13 q25 _ (@Tropic.Lin.radd q13 q25 _ _ (@Tropic.spot_intro q13 q25 8 _ 25 rfl rfl) q16 _ (Tropic.spot_intro q13 q25 6 q16 25 rfl rfl) q17 _
         (@Tropic.spot_intro q13 q25 2 q17 25 rfl rfl) (@Tropic.Op.subRow q13 q17 q16)) _ (@Tropic.Lin.radd q13 q25 _ _ (@Tropic.spot_intro q13 q25 9 _ 25 rfl rfl) _ _ q26 q15 _ (@Tropic.spot_intro q13 q25 10 q15 25 rfl rfl)
         (@Tropic.Op.subRow q13 q15 _)))
       have q33 := @Iff.mp _ (¬Tropic.Cmp q13 q22 q5 q20) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
       have q34 := Tropic.Step.cmp_link q13 (Scale.v q3.r) q5 q20 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q33)
       have q35 := Tropic.spot_intro q13 q25 13 (HB.b (Slot.I s)) 25 rfl rfl
       have q38 := fun (q36 : Tropic.Good q13 false false q15) => Tropic.Step.cmp_z _ _ _ _ q33 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q13 q5 q15 1 rfl) q36)
       let q41 := Tropic.Mag.join q13 (Tropic.Mag.join q13 q22 q19) q21
       have q42 := Tropic.Mag.ofUnit _ _ q41 _ (@Tropic.Mag.negUnit q13 q25 _ (@Tropic.Mag.ofPow q13 q25 q5 _ (Tropic.spot_intro q13 q25 15 q5 25 rfl rfl) q15 _ (@Tropic.spot_intro q13 q25 10 q15 25 rfl rfl) 2 rfl
         (Tropic.Step.cmp_z _ _ _ _ q33)))
       have q45 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q13 q41 _ q21 (@Tropic.Mag.rootMark q13 q41))
       have q46 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q13 q25 16 _ 25 rfl rfl) q45
       let q47 := Scale.v q3.u
       have q48 := @Iff.mp _ (¬Tropic.Cmp q13 q47 q19 q20) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
       have q49 := Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q13 q25 12 q19 25 rfl rfl) _ _ (@Tropic.spot_intro q13 q25 16 _ 25 rfl rfl) (Tropic.Step.cost_lb q13 q19) (Tropic.Step.cmp_z _ _ _ _ q48) (Tropic.Mag.twoMark q13 q41)
       have q53 := Tropic.spot_intro q13 q25 11 (Tropic.Op.sub q13 (HB.b (Slot.I s)) q19) 25 rfl rfl
       have q54 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 (HB.b (Slot.I s)) q19)) (Tropic.Op.leSub q13 (HB.b (Slot.I s)) q19) (@And.left _ _ hs)
       have q55 := Tropic.Lin.ofGood _ _ _ (HB.b (Slot.I s)) _ _ _ q53 q54
       have q60 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
       have q62 := fun (q59 : ¬Tropic.Good q13 true false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q13 true true q5) (Tropic.Op.ltNot q13 q18 q5) q60 (Tropic.Step.sign_cover _ _ q59)
       have q75 := @Iff.mp _ (¬Tropic.Cmp q13 q19 q21 q20) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
       have q76 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q13 q25 14 q20 25 rfl rfl)
       have q77 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q13 q25 18 _ 25 rfl rfl) (@Tropic.Mag.rightMark q13 q41 _ q21 (@Tropic.Mag.rootMark q13 q41))
       have q78 := @Iff.mp _ (¬Tropic.Cmp q13 q47 q21 q20) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
       have q79 := Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q13 q25 17 q21 25 rfl rfl) _ _ (@Tropic.spot_intro q13 q25 18 _ 25 rfl rfl) (Tropic.Step.cost_lb q13 q21) (Tropic.Step.cmp_z _ _ _ _ q78) (Tropic.Mag.twoMark q13 q41)
       have q80 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q41 _ q76) _ (Tropic.Mag.plus _ _ _ _ q77 _ q79)
       have q81 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q25 14 q20 25 rfl rfl) _ _ (Tropic.spot_intro q13 q25 17 q21 25 rfl rfl) q75 q34 _ q80 (@Tropic.checked q13 q25 _ 25 rfl rfl)
       have q82 := @Iff.mp _ (¬Tropic.Cmp q13 q21 q22 q20) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
       have q83 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q13 q41 _ q21 (@Tropic.Mag.rootMark q13 q41))
       have q84 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q13 q25 20 _ 25 rfl rfl) q83
       have q85 := @Iff.mp _ (¬Tropic.Cmp q13 q47 q22 q20) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
       have q86 := Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q13 q25 19 q22 25 rfl rfl) _ _ (@Tropic.spot_intro q13 q25 20 _ 25 rfl rfl) (Tropic.Step.cost_lb q13 q22) (Tropic.Step.cmp_z _ _ _ _ q85) (Tropic.Mag.twoMark q13 q41)
       have q87 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q41 _ q76) _ (Tropic.Mag.plus _ _ _ _ q84 _ q86)
       have q88 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q25 14 q20 25 rfl rfl) _ _ (Tropic.spot_intro q13 q25 19 q22 25 rfl rfl) q82 q34 _ q87 (@Tropic.checked q13 q25 _ 25 rfl rfl)
       have q90 := fun (q32 : Tropic.Promo q13 true q15 q6) => have q39 := (Tropic.Step.cmp_link _ q14 _ _ (Tropic.Step.promo_cmp _ _ _ _ q32) q38 :); have q40 := (Tropic.Mag.ofMul _ _ _ _
         (Tropic.spot_intro q13 q25 15 q5 25 rfl rfl) _ _ q35 _ _ (Tropic.spot_intro q13 q25 7 q6 25 rfl rfl) rfl q39 :); have q43 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q41 _ q40) _ q42 :); have q44 := (Tropic.Mag.plus _ _ _ _
         (@Tropic.Mag.ofUnit q13 q25 _ _ (@Tropic.Mag.ofOne q13 q25 _ (Tropic.spot_intro q13 q25 14 q20 25 rfl rfl))) _ q43 :); have q50 := (Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q13 q25 10 q15 25 rfl rfl) _ _
         (Tropic.spot_intro q13 q25 7 q6 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q32) q38 (Tropic.Mag.twoMark q13 q41) :); have q64 := (fun (q58 : Tropic.Good q13 true true (HB.b (Slot.I s))) => have q63 := (Tropic.Step.prod_sign q13 q5
         (HB.b (Slot.I s)) q6 rfl false true (Classical.byContradiction q62) q58 :); (Tropic.Step.promo_sign _ _ _ _ q32 q63 :) :); have q66 := (fun (q51 : ¬Tropic.Promo q13 true (HB.b (Slot.I s)) q19) =>
         have q52 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q25 12 q19 25 rfl rfl) q51 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) q52 (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 25 11))) q55 :); have q57 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q25 _ _ _ (@Tropic.Lin.radd q13 q25 _ _ (@Tropic.spot_intro q13 q25 11 _ 25 rfl rfl) q19 _
         (Tropic.spot_intro q13 q25 12 q19 25 rfl rfl) _ _ q35 (@Tropic.Op.subRow q13 _ q19))) _ q56 :); (Tropic.Lin.finish q13 q25 true (HB.b (Slot.I s)) true (Tropic.Pack.spot (Nat.pow 25 13)) q35 (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))) q57 0 (@Tropic.checked q13 q25 _ 25 rfl rfl) q64 :) :); have q67 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q66) :); have q71 := (fun
         (q68 : Tropic.Good q13 false false (HB.b (Slot.I s))) => have q69 := (Tropic.Step.prod_right q13 q5 (HB.b (Slot.I s)) q6 rfl q68 :); (Tropic.Step.cmp_link _ q14 _ _ (Tropic.Step.promo_cmp _ _ _ _ q32) q38 q69 :) :);
         have q72 := (Tropic.Mag.weak _ _ _ q14 _ _ q35 _ _ (Tropic.spot_intro q13 q25 12 q19 25 rfl rfl) q67 q71 (Tropic.Mag.twoMark q13 q41) :); have q73 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q46 _ q49) _
         (Tropic.Mag.plus _ _ _ _ q50 _ q72) :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q25 14 q20 25 rfl rfl) _ _ (Tropic.spot_intro q13 q25 15 q5 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
         (@Params.gaps_d q2))) q34 _ (Tropic.Mag.plus _ _ _ _ q44 _ q73) (@Tropic.checked q13 q25 _ 25 rfl rfl) :); have q89 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q74 q81) q88 :); (Tropic.Mag.finish _ _ q89 :)
       have q91 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q25 7 q6 25 rfl rfl) q90
       have q93 := Tropic.spot_intro q13 q25 26 (Slot.t s) 25 rfl rfl
       have q94 := Tropic.spot_intro q13 q25 24 (HPrime.log p) 25 rfl rfl
       have q97 := fun (q95 : Tropic.Good q13 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q13 true true (Slot.t s)) (Tropic.Op.ltNot q13 q18 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q13 (Slot.t s) true q95)
       have q99 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q13 q20 2) (Tropic.Op.oneRow q13)
       have q100 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q13 q25 21 (1 / 2) 25 rfl rfl) _ _ (Tropic.spot_intro q13 q25 22 q24 25 rfl rfl) _ _ q99
       have q101 := Tropic.Lin.rzPlus _ _ _ q100 _ (@Tropic.Lin.radd q13 q25 _ _ (@Tropic.spot_intro q13 q25 23 _ 25 rfl rfl) _ _ q94 _ _ (Tropic.spot_intro q13 q25 21 (1 / 2) 25 rfl rfl) (@Tropic.Op.subRow q13 _ _))
       have q102 := Tropic.spot_intro q13 q25 23 (Tropic.Op.sub q13 (1 / 2) (HPrime.log p)) 25 rfl rfl
       have q103 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q13 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
       have q106 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q13 2)
       have q108 := fun (q98 : ¬Tropic.Promo q13 true q24 (HPrime.log p)) => have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 24))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q94 q98) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 25 23))) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q102 q103) :); have q105 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q101) _ q104 :);
         (Tropic.Lin.finish q13 q25 true q24 true (Tropic.Pack.spot (Nat.pow 25 22)) (Tropic.spot_intro q13 q25 22 q24 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
            (Nat.pow 25 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 22)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 23)) (Tropic.Pack.spot (Nat.pow 25 24))) (Tropic.Pack.swap
            (Tropic.Pack.spot (Nat.pow 25 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 23))))) q105 0 (@Tropic.checked q13 q25 _ 25 rfl rfl)
            (Tropic.Op.scalePos _ _ _ _ q106) :)
       have q109 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q108)
       have q112 := fun (q110 : Tropic.Good q13 false false q24) => Tropic.Op.scalePos _ _ _ _ q106 (Tropic.Step.of_zero _ _ true q110)
       have q113 := Tropic.Step.prod_nz q13 (Slot.t s) (HPrime.log p) q7 rfl q97 (Tropic.Step.cmp_link _ q14 _ _ q109 q112)
       have q114 := Tropic.Mag.ofMul _ _ _ _ q93 _ _ q94 _ _ (Tropic.spot_intro q13 q25 29 q7 25 rfl rfl) rfl q113
       let q115 := Tropic.Mag.join q13 q41 q47
       have q119 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q13 q115 _ q21 (@Tropic.Mag.leftMark q13 q115 q41 q47 (@Tropic.Mag.rootMark q13 q115)))
       have q120 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q13 q25 16 _ 25 rfl rfl) q119
       have q121 := Tropic.Mag.plus _ _ _ _ q120 _ (@Tropic.Mag.weak q13 q25 q115 q14 q19 _ (Tropic.spot_intro q13 q25 12 q19 25 rfl rfl) _ _ (@Tropic.spot_intro q13 q25 16 _ 25 rfl rfl) (Tropic.Step.cost_lb q13 q19)
         (Tropic.Step.cmp_z _ _ _ _ q48) (@Tropic.Mag.twoMark q13 q115))
       have q122 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q25 q115 _ (@Tropic.Mag.negUnit q13 q25 _ (@Tropic.Mag.ofPow q13 q25 q5 _ (Tropic.spot_intro q13 q25 15 q5 25 rfl rfl) q15 _
         (Tropic.spot_intro q13 q25 10 q15 25 rfl rfl) 2 rfl (Tropic.Step.cmp_z _ _ _ _ q33)))) _ q121
       have q123 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q13 q115)
       have q124 := Tropic.Mag.weak _ _ _ _ _ _ q94 _ _ (Tropic.spot_intro q13 q25 14 q20 25 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q14 _ _ q109 q112) q123
       have q125 := Tropic.Mag.strong _ _ q115 _ _ _ (Tropic.spot_intro q13 q25 14 q20 25 rfl rfl) _ _ (Tropic.spot_intro q13 q25 15 q5 25 rfl rfl) q33 q34
       have q129 := Tropic.spot_intro q13 q25 25 (Tropic.Op.sub q13 (Slot.t s) q19) 25 rfl rfl
       have q130 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 (Slot.t s) q19)) (Tropic.Op.leSub q13 (Slot.t s) q19) (@And.right _ _ (@And.right _ _ hs))
       have q131 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q129 q130
       have q135 := fun (q127 : ¬Tropic.Promo q13 true (Slot.t s) q19) => have q128 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q25 12 q19 25 rfl rfl) q127 :); have q132 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 25 12))) q128 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 25))) q131 :); have q133 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q25 _ _ _ (@Tropic.Lin.radd q13 q25 _ _
         (@Tropic.spot_intro q13 q25 25 _ 25 rfl rfl) q19 _ (Tropic.spot_intro q13 q25 12 q19 25 rfl rfl) _ _ q93 (@Tropic.Op.subRow q13 _ q19))) _ q132 :);
         (Tropic.Lin.finish q13 q25 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 25 26)) q93 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 25)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap
            (Tropic.Pack.spot (Nat.pow 25 26)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 25))))) q133 0 (@Tropic.checked q13 q25 _ 25 rfl rfl) (@Iff.mp _ _
         (Tropic.Op.ltNot q13 q18 (Slot.t s)) (Slot.t_pos s)) :)
       have q136 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q135)
       have q137 := Tropic.Mag.weak _ _ _ q14 _ _ q93 _ _ (Tropic.spot_intro q13 q25 12 q19 25 rfl rfl) q136 q97 (Tropic.Mag.twoMark q13 q115)
       have q140 := Tropic.spot_intro q13 q25 27 (Tropic.Op.sub q13 q8 q20) 25 rfl rfl
       have q141 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q13 q8 q20) k)
       have q147 := fun (q145 : ¬Tropic.Good q13 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q13 true true (Slot.t s)) (Tropic.Op.ltNot q13 q18 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q145)
       have q150 := fun (q148 : ¬Tropic.Good q13 true false (HPrime.log p)) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q108) (Tropic.Step.sign_cover _ _ q148)
       have q151 := Tropic.Step.prod_sign q13 (Slot.t s) (HPrime.log p) q7 rfl false false (Classical.byContradiction q147) (Classical.byContradiction q150)
       have q164 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q13 q25 18 _ 25 rfl rfl) (@Tropic.Mag.rightMark q13 q115 _ q21 (@Tropic.Mag.leftMark q13 q115 q41 q47 (Tropic.Mag.rootMark q13 q115)))
       have q165 := Tropic.Mag.plus _ _ _ _ q164 _ (@Tropic.Mag.weak q13 q25 q115 q14 q21 _ (Tropic.spot_intro q13 q25 17 q21 25 rfl rfl) _ _ (@Tropic.spot_intro q13 q25 18 _ 25 rfl rfl) (Tropic.Step.cost_lb q13 q21)
         (Tropic.Step.cmp_z _ _ _ _ q78) (Tropic.Mag.twoMark q13 q115))
       have q166 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q115 _ q76) _ q165
       have q167 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q25 14 q20 25 rfl rfl) _ _ (Tropic.spot_intro q13 q25 17 q21 25 rfl rfl) q75 q34 _ q166 (@Tropic.checked q13 q25 _ 25 rfl rfl)
       have q168 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q13 q115 _ q21 (@Tropic.Mag.leftMark q13 q115 q41 q47 (Tropic.Mag.rootMark q13 q115)))
       have q169 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q13 q25 20 _ 25 rfl rfl) q168
       have q170 := Tropic.Mag.plus _ _ _ _ q169 _ (@Tropic.Mag.weak q13 q25 q115 q14 q22 _ (Tropic.spot_intro q13 q25 19 q22 25 rfl rfl) _ _ (@Tropic.spot_intro q13 q25 20 _ 25 rfl rfl) (Tropic.Step.cost_lb q13 q22)
         (Tropic.Step.cmp_z _ _ _ _ q85) (Tropic.Mag.twoMark q13 q115))
       have q171 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q115 _ q76) _ q170
       have q172 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q25 14 q20 25 rfl rfl) _ _ (Tropic.spot_intro q13 q25 19 q22 25 rfl rfl) q82 q34 _ q171 (@Tropic.checked q13 q25 _ 25 rfl rfl)
       have q175 := fun (q92 : Tropic.Promo q13 true q15 q9) => have q116 := (Tropic.Step.cmp_link _ q14 _ _ (Tropic.Step.promo_cmp _ _ _ _ q92) q38 :); have q117 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q13 q25 29 q7 25 rfl rfl) _ _
         (Tropic.spot_intro q13 q25 28 q8 25 rfl rfl) _ _ (Tropic.spot_intro q13 q25 4 q9 25 rfl rfl) rfl q116 :); have q118 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q115 _ q114) _ (Tropic.Mag.ofUnit _ _ q115 _ q117) :);
         have q126 := (Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q13 q25 10 q15 25 rfl rfl) _ _ (Tropic.spot_intro q13 q25 4 q9 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q92) q38 (Tropic.Mag.twoMark q13 q115) :); have q153 := (fun
         (q144 : Tropic.Good q13 true true q8) => have q152 := (Tropic.Step.prod_sign q13 q7 q8 q9 rfl false true q151 q144 :); (Tropic.Step.promo_sign _ _ _ _ q92 q152 :) :); have q155 := (fun (q138 : ¬Tropic.Cmp q13 q14 q8 q20) =>
         have q139 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q13 q25 14 q20 25 rfl rfl) q138 :); have q142 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))) q139 (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 25 27))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q140 q141) :); have q143 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q25 _ q8 _ (@Tropic.Lin.radd q13 q25 _ _
         (@Tropic.spot_intro q13 q25 27 _ 25 rfl rfl) q20 _ (Tropic.spot_intro q13 q25 14 q20 25 rfl rfl) q8 _ (Tropic.spot_intro q13 q25 28 q8 25 rfl rfl) (@Tropic.Op.subRow q13 q8 q20))) _ q142 :); (Tropic.Lin.finish q13 q25 true q8 true
         (Tropic.Pack.spot (Nat.pow 25 28)) (Tropic.spot_intro q13 q25 28 q8 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 27)) (Tropic.Pack.spot (Nat.pow 25 14))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 25 28)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 27))))) q143 0 (@Tropic.checked q13 q25 _ 25 rfl rfl) q153 :) :);
         have q158 := (fun (q156 : Tropic.Good q13 false false q8) => Tropic.Step.cmp_link _ q14 _ _ (Tropic.Step.promo_cmp _ _ _ _ q92) q38 (Tropic.Step.prod_right q13 q7 q8 q9 rfl q156) :); have q159 := (Tropic.Mag.weak _ _ _ _ _ _
         (Tropic.spot_intro q13 q25 28 q8 25 rfl rfl) _ _ (Tropic.spot_intro q13 q25 14 q20 25 rfl rfl) (Classical.byContradiction q155) q158 (Tropic.Mag.twoMark q13 q115) :); have q160 := (Tropic.Mag.plus _ _ _ _ q126 _
         (Tropic.Mag.plus _ _ _ _ q137 _ q159) :); have q161 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q124 _ q125) _ q160 :); have q162 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q118 _ q122) _ q161 :);
         have q163 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q25 14 q20 25 rfl rfl) _ _ (Tropic.spot_intro q13 q25 15 q5 25 rfl rfl) q33 q34 _ q162 (@Tropic.checked q13 q25 _ 25 rfl rfl) :);
         have q173 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q163 q167) q172 :); have q174 := (Tropic.Mag.joinOut _ _ _ _ q173 (@Tropic.Mag.forceOut q13 q25 q115 q47 q20 _ (Tropic.spot_intro q13 q25 14 q20 25 rfl rfl) q19 _
         (Tropic.spot_intro q13 q25 12 q19 25 rfl rfl) q48 q34 _ (@Tropic.Mag.plus q13 q25 q115 _ (Tropic.Mag.ofUnit _ _ q115 _ q76) _ q121) (@Tropic.checked q13 q25 _ 25 rfl rfl)) :); (Tropic.Mag.finish _ _ q174 :)
       have q176 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q25 4 q9 25 rfl rfl) q175
       have q177 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) q91 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) q176
       have q178 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q31) _ q177
       have q181 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q13 q25 _ (@Tropic.Lin.radd q13 q25 _ _ (@Tropic.spot_intro q13 q25 0 _ 25 rfl rfl) q18 _ (@Tropic.spot_intro q13 q25 1 q18 25 rfl rfl) q17 _
         (Tropic.spot_intro q13 q25 2 q17 25 rfl rfl) (@Tropic.Op.subRow q13 q17 q18)))
       have q182 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q18)
       have q183 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q13 q25 1 q18 25 rfl rfl) q182
       have q184 := Tropic.Lin.ofGood _ _ true q17 false _ _ (@Tropic.spot_intro q13 q25 0 _ 25 rfl rfl) (Tropic.Op.maxY q13 q16 q18)
       have q185 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 1)) q183 (Tropic.Pack.spot (Nat.pow 25 0)) q184
       have q187 := fun (q180 : ¬Tropic.Good q13 true false q17) => Tropic.Lin.finish q13 q25 true q17 false (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q13 q25 2 q17 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.spot
         (Nat.pow 25 0)))) (Tropic.Lin.plus _ _ _ _ _ q181 _ q185) 0 (@Tropic.checked q13 q25 _ 25 rfl rfl) q180
       have q189 := fun (q179 : Tropic.Promo q13 false q15 q17) => Tropic.Step.promo_sign _ _ _ _ q179 (Classical.byContradiction q187)
       have q190 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q25 2 q17 25 rfl rfl) q189
       have q192 := Tropic.spot_intro q13 q25 9 (Tropic.Op.sub q13 q15 (hintCast (hnatCast e) * HPrime.log p / hnatCast q3.n)) 25 rfl rfl
       have q193 := @Iff.mp (q15 ≤ Params.fare q2 p (hnatCast e)) (Tropic.Good q13 true true (Tropic.Op.sub q13 q15 (hintCast (hnatCast e) * HPrime.log p / hnatCast q3.n))) (@Tropic.Op.leSub q13 q15 _) h
       have q198 := fun (q196 : Tropic.Good q13 true true q15) => Tropic.Step.cmp_z _ _ _ _ q33 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q13 q5 q15 1 rfl) (@Tropic.Step.sign_zero q13 q15 (@Tropic.Step.pow_even q13 q5 q15 1 rfl) q196))
       have q200 := fun (q11 : ¬Tropic.Cmp q13 q14 q15 (Tropic.Op.sub q13 q17 q16)) => have q191 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q13 q25 8 _ 25 rfl rfl) q11 :); have q194 := (Tropic.Lin.plus _ _ _ _
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) q191 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q192 q193) :); have q195 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
         (Nat.pow 25 2)) q190 _ q194 :); (Tropic.Lin.finish q13 q25 true q15 true (Tropic.Pack.spot (Nat.pow 25 10)) (@Tropic.spot_intro q13 _ 10 q15 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9))
                                            (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 25 9)))))) (Tropic.Lin.plus _ _ _ _ _ q178 _ q195) 0 (@Tropic.checked q13 q25 _ 25 rfl rfl) q198 :)
       have q201 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q200) q38
       have q202 := Tropic.Step.of_zero _ (Tropic.Op.sub q13 q17 q18) true (Tropic.Op.maxComp q13 q16 q18 q201)
       have q203 := Tropic.spot_intro q13 q25 0 (Tropic.Op.sub q13 q17 q18) 25 rfl rfl
       have q204 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q18)
       have q205 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q13 q25 1 q18 25 rfl rfl) q204
       have q206 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))) q205 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q203 q202)
       have q207 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.radd q13 q25 _ _ q203 q18 _ (Tropic.spot_intro q13 q25 1 q18 25 rfl rfl) q17 _ (Tropic.spot_intro q13 q25 2 q17 25 rfl rfl) (@Tropic.Op.subRow q13 q17 q18))
       have q215 := fun (q1 : ¬AlmostLE q4 q6 q10) => have q210 := (fun (q209 : ¬Tropic.Cmp q13 q4 q20 q17) => q1 (@Iff.mpr _ _ (@Iff.refl _) q209) :); have q213 := (fun (q208 : Tropic.Good q13 true true q17) =>
         have q211 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q187) q208 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q210) q34 q211 :) :);
         (Tropic.Lin.finish q13 q25 true q17 true (Tropic.Pack.spot (Nat.pow 25 2)) (@Tropic.spot_intro _ _ 2 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot
            (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))))
            (Tropic.Lin.plus _ _ _ _ _ q207 _ q206) 0 (@Tropic.checked q13 q25 _ 25 rfl rfl) q213 :)
       exact Classical.byContradiction q215))
  rw [show z.G.res z.bar = z.B by rfl,(z.free_Y_mass hs hp z.valid_canon).kill] at kill
  have w := z.pour_ver hs hp z.zero_seat z.valid_canon z.valid_canon
    (z.ok_powMat p e) (z.flies_pow ..)
  have f := z.free_Y₂_mass hs hp
  have d := dim_crop w (z.wrap_pour hs hp z.zero_seat _) f f
    (half_pos z.B_pos).le (half_lt_self z.B_pos).le
    (z.tray_base hs hp) (z.tray_base hs hp) f
  rw [bot_unique ((Hom.image_le_range _ _).trans kill), Obj.Sub.dim_bot, Hom.image_top] at d
  have k : (z.wind₂ s p e).range.roll z.B = ⊥ :=
    Obj.Sub.dim_eq_zero.mp d.symm
  have late : (z.wind₂ s p e).range ≤ (z.Y₂ s p).rollIm z.B := by
    rw [f.im,show 2*z.B-z.B=z.B by ring,Obj.rollKer,← Obj.Sub.roll_le]
    exact k.le
  have v : (z.wind₂ s p (e+e)).range ≤ ⊥ := by
    rw [z.wind₂_add hs hp,Hom.range,Hom.image_comp, Hom.image_top]
    apply le_trans (Hom.image_mono _ late)
    rw [Hom.image_rollIm,k]
  ext x
  rw [Hom.zero_apply]
  exact Obj.Sub.mem_bot.mp (v (Hom.apply_mem_range _ x))

theorem exists_stop :
    ∃ k : ℕˢ, z.G.Mod k ∧ z.wind₂ s p (k*z.n) = 0 := by
  obtain ⟨k,l,r⟩ : ∃ k : ℕˢ, z.bar^3 ≤ (k : ℝˢ) ∧ (k : ℝˢ) ≤ z.bar^3+1 := by
    have t : 0 ≤ z.bar^3 := by (set_option backward.isDefEq.respectTransparency false in
                                let q2 := z.bar
                                let q3 := q2 ^ 3
                                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                have q7 := And.right (And.right (Settings.gaps z.toSettings))
                                have q9 := fun (q4 : ¬Tropic.Good q6 true false q3) => @Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q2) (And.left q7) (@Iff.mp _ _
                                  (@Tropic.Step.pow_odd q6 q2 q3 1 rfl _) (@Tropic.Step.sign_cover q6 q3 q4))
                                have q10 := fun (q1 : ¬0 ≤ q3) => q1 (Classical.byContradiction q9)
                                exact Classical.byContradiction q10)
    (suffices q0 : ∀ (capture : ℝ), 0 ≤ capture ^ 3 → ∃ k, capture ^ 3 ≤ Nat.cast k ∧ Nat.cast k ≤ capture ^ 3 + 1 from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := z.bar
        have q6 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 3 q4
        let q8 := q4 ^ 3
        have q34 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q32 := (fun
          (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 q4 q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ q8 _ (fun i => q2 i ^ 3 :) q5 (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q7) :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9 :); have q31 := (fun (q11 : Reidx q1)
          (q12 : (∀ (i : ShelfModel.Sample), 0 ≤ q2 (q11.run i) ^ 3 :)) => have q27 := (fun (q13 : NSA.Obj.El (fixed ℕ)) (q14 : Reidx q11.stage) (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q14.stage q13 q15) =>
          have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4 _ (fun i => q2 (q11.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q11) q14) :);
          have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q4 ^ 3 :) _ (fun i => q2 (q11.run (q14.run i)) ^ 3 :) (@Transfer.Prog.models_empty q14.stage) (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q17) :);
          have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ q15 (@Transfer.Prog.models_empty q14.stage) q16 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q13) _ q19 :);
          have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q13) _ (fun i => Nat.cast (q15 i)) q18 q20 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q21 :);
          have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q13) _ (fun i => Nat.cast (q15 i)) (@Transfer.Prog.models_empty q14.stage) q20 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℝ Real.instAdd q8 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q8 _ _ (@Transfer.Prog.models_empty q14.stage) (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q17))
          (@Transfer.tr_std _ ℝ _)) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q8 + 1) _ (fun i => q2 (q11.run (q14.run i)) ^ 3 + 1 :) q23 q24 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q25 :); (Transfer.tr_and _ _ _ _ q22 q26 :) :); have q28 := (@Transfer.tr_ex q11.stage (fixed ℕ) (fun i => ℕ) (fun k => q4 ^ 3 ≤ hnatCast k ∧ hnatCast k ≤ q8 + 1 :) (fun i k => q2
          (q11.run i) ^ 3 ≤ Nat.cast k ∧ Nat.cast k ≤ q2 (q11.run i) ^ 3 + 1 :) (@Transfer.tr_std q11.stage Type ℕ) q27 :); have q30 := (Transfer.finish _ _ q28 (fun (q29 : ShelfModel.Sample) => q0 _ (q12 q29)) :);
          (Transfer.doneBase q11.stage _ q30 :) :); (Transfer.dischargeProof _ _ _ t _ q10 q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q32 :)
        exact Transfer.doneClose _ _ q34); clear t; intro capture t)
    exact ⟨_,Nat.le_ceil _,(Nat.ceil_lt_add_one t).le⟩
  refine ⟨k+k,?_,?_⟩
  · rw [show ((k+k:ℕˢ) : ℝˢ)=k+k by (suffices q0 : ∀ (k : ℕ), Nat.cast (k + k) = HAdd.hAdd (α := ℝ) (Nat.cast k) (Nat.cast k) from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        have q9 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast k) (hnatCast k)
                                        have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2
                                          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
                                          (@instAddHy._proof_1 ℕ instAddNat k k) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k + k) _ (fun i => q2 i + q2 i) (@Transfer.Prog.models_empty q1) q6 :);
                                          have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (k + k)) _ q7 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast k) _ q4 :);
                                          have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast k) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.models_push _
                                          (fun ρ => ℝ) (fixed ℝ) _ (hnatCast k) _ (fun i => Nat.cast (q2 i)) q11 q10 :); have q13 := (Transfer.tr_eq _ _ (hnatCast (k + k)) _ _ _ q8 (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q12) :);
                                          have q15 := (Transfer.finish _ _ q13 (fun (q14 : ShelfModel.Sample) => q0 (q2 q14)) :); (Transfer.doneBase q1 _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q16 :)
                                        exact Transfer.doneClose _ _ q18); clear k l r; intro k); simp]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := z.toParams
     let q3 := q2.toSettings
     let q4 := q3.G
     let q5 : (Hy ℝ) := hnatCast k + hnatCast k
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := q3.bar
     let q9 := Tropic.Step.one q7
     have q10 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v (Params.d q2)) q8 q9) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
     let q11 := Scale.v q3.r
     have q12 := Tropic.Step.cmp_link q7 q11 q8 q9 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
     have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q15 := Tropic.Op.inv q7 2
     have q16 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q7 q9 2) (Tropic.Op.oneRow q7)
     let q17 := Params.floorWide q2
     let q18 := Tropic.Op.sub q7 (hnatCast k) (q8 ^ 3 + 1)
     let q19 : (Tropic.Basis q7) := { base := 31, env := Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q5) (Tropic.fork q7 2 (fun h => HPrime.log p) (Tropic.fork q7 3 (fun h => q15) fun h =>
                                        Params.slotCap q2))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 (Params.slotCap q2)) (Tropic.fork q7 6 (fun h => q17) fun h => Tropic.Step.cost q7 q17)) (Tropic.fork q7 8
                                        (fun h => Scale.v (Params.d q2)) (Tropic.fork q7 9 (fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) fun h => q8)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h =>
       Scale.v q3.h) fun h => Tropic.Step.cost q7 (Scale.v q3.h)) (Tropic.fork q7 13 (fun h => Scale.v q4) (Tropic.fork q7 14 (fun h => Tropic.Step.cost q7 (Scale.v q4)) fun h => 1 / 2))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h =>
       Tropic.Op.sub q7 (1 / 2) (HPrime.log p)) (Tropic.fork q7 17 (fun h => hnatCast k) fun h => q8 ^ 3)) (Tropic.fork q7 19 (fun h => q8 ^ 3 + 1) (Tropic.fork q7 20 (fun h => q18) fun h => Tropic.Op.sub q7 (q8 ^ 3) (hnatCast k))))) }
     have q20 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q19 15 (1 / 2) 31 rfl rfl) _ _ (Tropic.spot_intro q7 q19 3 q15 31 rfl rfl) _ _ q16
     have q21 := Tropic.spot_intro q7 q19 2 (HPrime.log p) 31 rfl rfl
     have q22 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q19 16 _ 31 rfl rfl) _ _ q21 _ _ (Tropic.spot_intro q7 q19 15 (1 / 2) 31 rfl rfl) (Tropic.Op.subRow q7 (1 / 2) (HPrime.log p))
     have q23 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q22)
     have q24 := Tropic.spot_intro q7 q19 16 (Tropic.Op.sub q7 (1 / 2) (HPrime.log p)) 31 rfl rfl
     have q25 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q7 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
     have q27 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
     have q29 := fun (q13 : ¬Tropic.Promo q7 true q15 (HPrime.log p)) => have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q21 q13) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q24 q25) :); (Tropic.Lin.finish q7 q19 true q15 true (Tropic.Pack.spot (Nat.pow 31 3)) (@Tropic.spot_intro q7 _ 3 q15 31 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                              (Tropic.Pack.spot (Nat.pow 31 3)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 2)))
                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.spot (Nat.pow 31 16))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q26) 0 (@Tropic.checked q7 q19 _ 31 rfl rfl)
                                                                                              (Tropic.Op.scalePos _ _ _ _ q27) :)
     have q30 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q29)
     have q33 := fun (q31 : Tropic.Good q7 false false q15) => Tropic.Op.scalePos _ _ _ _ q27 (Tropic.Step.of_zero _ _ true q31)
     let q34 := Tropic.Step.two q7
     let q35 := Scale.v q3.u
     have q36 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q4) q35) (Params.slotCap q2)) q17) (Scale.v (Params.d q2))) q11)
       (Scale.v q3.h))
     have q37 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q36)
     have q38 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q37)
     have q39 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q38)
     have q40 := Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q7 q19 0 q9 31 rfl rfl) (Tropic.Op.impApp _ _ (Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q34 _ _ q30 q33) q39
     have q42 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 18 _ 31 rfl rfl) q9 _ (Tropic.spot_intro q7 q19 0 q9 31 rfl rfl) _ _
       (@Tropic.spot_intro q7 q19 19 _ 31 rfl rfl) rfl)) 2
     have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 17 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 17 _ 31 rfl rfl) q5 _
       (Tropic.spot_intro q7 q19 1 q5 31 rfl rfl) rfl)) _ q42
     have q44 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q18 _ (@Tropic.spot_intro q7 q19 20 q18 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 19 _ 31 rfl rfl) _ _
       (@Tropic.spot_intro q7 q19 17 _ 31 rfl rfl) (@Tropic.Op.subRow q7 _ _))) 2
     have q45 := Tropic.Lin.rzPlus _ _ _ q44 _ (@Tropic.Lin.rzTimes q7 q19 _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.rscale q7 q19 q15 _ (Tropic.spot_intro q7 q19 3 q15 31 rfl rfl) q9 _
       (Tropic.spot_intro q7 q19 0 q9 31 rfl rfl) 2 1 q27)) 2)
     have q46 := Tropic.Lin.ofZero _ _ false q5 _ (Tropic.Lin.rzPlus _ _ _ q43 _ q45)
     have q48 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q19 0 q9 31 rfl rfl)
     have q49 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q4) q11) (Scale.v q3.h)) _ (Tropic.Mag.negUnit _ _ _ q48)
     have q50 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q49 2) _ (@Tropic.Mag.ofUnit q7 q19 _ _ (@Tropic.Mag.ofPow q7 q19 q8 _ (@Tropic.spot_intro q7 q19 10 q8 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 18 _ 31 rfl rfl) 3 rfl
       (Tropic.Step.cmp_z _ _ _ _ q10)))
     have q51 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q4) q11) (Scale.v q3.h))
     have q52 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q51)
     have q53 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 10 q8 31 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q9 31 rfl rfl) (And.right (Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10) q52
     have q56 := @Iff.mp _ (¬Tropic.Cmp q7 q11 (Scale.v q3.h) q9) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))
     have q57 := Tropic.spot_intro q7 q19 11 (Scale.v q3.h) 31 rfl rfl
     have q58 := Tropic.spot_intro q7 q19 12 (Tropic.Step.cost q7 (Scale.v q3.h)) 31 rfl rfl
     have q59 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q4) q11) (Scale.v q3.h))
     have q60 := Tropic.Mag.weak _ _ _ q34 _ _ q57 _ _ q58 (Tropic.Step.cost_lb q7 (Scale.v q3.h)) (Tropic.Step.cmp_z _ _ _ _ q56) q59
     have q61 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q19 _ _ _ (@Tropic.spot_intro q7 q19 12 _ 31 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ q51)) _ q60
     have q62 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q19 _ _ q48) _ q61
     have q63 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q9 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 11 _ 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))) q12 _ q62
       (@Tropic.checked q7 q19 _ 31 rfl rfl)
     have q64 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.h) (Scale.v q4) q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
     have q65 := Tropic.Mag.weak _ _ _ q34 _ _ (@Tropic.spot_intro q7 q19 13 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 14 _ 31 rfl rfl) (@Tropic.Step.cost_lb q7 _) (Tropic.Step.cmp_z _ _ _ _ q64) q59
     have q66 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q19 _ _ _ (@Tropic.spot_intro q7 q19 14 _ 31 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ q11 (Tropic.Mag.leftMark _ _ _ _ q51))) _ q65
     have q67 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q19 _ _ q48) _ q66
     have q68 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q9 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 13 _ 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))) q12 _ q67
       (@Tropic.checked q7 q19 _ 31 rfl rfl)
     have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 21 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 17 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 18 _ 31 rfl rfl) (@Tropic.Op.subRow q7 _ _)) _
       (@Tropic.Lin.rzPlus q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 18 _ 31 rfl rfl) q9 _ (Tropic.spot_intro q7 q19 0 q9 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 19 _ 31 rfl rfl) rfl) _
       (@Tropic.Lin.radd q7 q19 q18 _ (Tropic.spot_intro q7 q19 20 q18 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 19 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 17 _ 31 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
     have q77 := Tropic.spot_intro q7 q19 21 (Tropic.Op.sub q7 (q8 ^ 3) (hnatCast k) :) 31 rfl rfl
     have q78 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (q8 ^ 3) (hnatCast k)) :) (@Tropic.Op.leSub q7 _ _) l
     have q99 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q4) q35) (Params.slotCap q2)) q17) (Scale.v (Params.d q2))) q11)
       (Scale.v q3.h))
     have q102 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))))))) 31 rfl rfl
     have q104 := @Iff.mp _ (¬Tropic.Cmp q7 q35 (Params.slotCap q2) q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
     have q105 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q19 _ _ q48) _ (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.marked q7 q19 _ _ _ (@Tropic.spot_intro q7 q19 5 _ 31 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ q38)) _
       (@Tropic.Mag.weak q7 q19 _ q34 _ _ (@Tropic.spot_intro q7 q19 4 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 5 _ 31 rfl rfl) (@Tropic.Step.cost_lb q7 _) (@Tropic.Step.cmp_z q7 q35 _ q9 q104) q99))
     have q106 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q9 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 4 _ 31 rfl rfl) q104 q12 _ q105 (@Tropic.checked q7 q19 _ 31 rfl rfl)
     have q107 := @Iff.mp _ (¬Tropic.Cmp q7 (Params.slotCap q2) q17 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
     have q108 := @Iff.mp _ (¬Tropic.Cmp q7 q35 q17 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
     have q109 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q19 6 q17 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 7 _ 31 rfl rfl) (Tropic.Step.cost_lb q7 q17) (Tropic.Step.cmp_z _ _ _ _ q108) q99
     have q110 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q19 _ q17 _ (@Tropic.spot_intro q7 q19 7 _ 31 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q17 (Tropic.Mag.leftMark _ _ _ _ q37))) _ q109
     have q111 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q19 _ _ q48) _ q110
     have q112 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q9 31 rfl rfl) _ _ (Tropic.spot_intro q7 q19 6 q17 31 rfl rfl) q107 q12 _ q111 (@Tropic.checked q7 q19 _ 31 rfl rfl)
     have q114 := @Iff.mp _ (¬Tropic.Cmp q7 q17 (Scale.v (Params.d q2)) q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
     have q115 := @Iff.mp _ (¬Tropic.Cmp q7 q35 (Scale.v (Params.d q2)) q9) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
     have q116 := Tropic.Mag.weak _ _ _ q34 _ _ (@Tropic.spot_intro q7 q19 8 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 9 _ 31 rfl rfl) (@Tropic.Step.cost_lb q7 _) (Tropic.Step.cmp_z _ _ _ _ q115) q99
     have q117 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q19 _ _ _ (@Tropic.spot_intro q7 q19 9 _ 31 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ q37)) _ q116
     have q118 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q19 _ _ q48) _ q117
     have q119 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q9 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 8 _ 31 rfl rfl) q114 q12 _ q118 (@Tropic.checked q7 q19 _ 31 rfl rfl)
     have q121 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q19 _ _ q48) _ (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.marked q7 q19 _ _ _ q58 (@Tropic.Mag.rightMark q7 _ _ _ q36)) _ (@Tropic.Mag.weak q7 q19 _ q34 _ _ q57 _ _ q58
       (Tropic.Step.cost_lb q7 (Scale.v q3.h)) (Tropic.Step.cmp_z _ _ _ _ q56) q99))
     have q122 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q9 31 rfl rfl) _ _ q57 q56 q12 _ q121 (@Tropic.checked q7 q19 _ 31 rfl rfl)
     have q123 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q19 _ _ q48) _ (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.marked q7 q19 _ _ _ (@Tropic.spot_intro q7 q19 14 _ 31 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ q35
       (Tropic.Mag.leftMark _ _ _ _ q38))) _ (@Tropic.Mag.weak q7 q19 _ q34 _ _ (@Tropic.spot_intro q7 q19 13 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 14 _ 31 rfl rfl) (@Tropic.Step.cost_lb q7 _) (Tropic.Step.cmp_z _ _ _ _ q64) q99))
     have q124 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q9 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 13 _ 31 rfl rfl) q64 q12 _ q123 (@Tropic.checked q7 q19 _ 31 rfl rfl)
     have q126 := fun (q1 : ¬Scale.Mod q4 q5) => have q70 := (fun (q47 : (Tropic.Cmp q7 q34 q5 (q8 ^ 3) :)) => have q54 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q53 3) _ (@Tropic.Mag.weak q7 q19 _ q34 q5 _
       (Tropic.spot_intro q7 q19 1 q5 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 18 _ 31 rfl rfl) q47 (@Tropic.Step.cmp_z q7 _ q5 q9 q1) (@Tropic.Mag.twoMark q7 _)) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q19 0 q9 31 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q5 31 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q50 _ q54) (@Tropic.checked q7 q19 _ 31 rfl rfl) :); have q69 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q55 q63) q68 :); (Tropic.Mag.finish _ _ q69 :) :); have q71 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q7 q19 18 _ 31 rfl rfl) q70 :); have q72 := (Tropic.Lin.times _ _ _ _
       (Tropic.Pack.spot (Nat.pow 31 18)) q71 2 :); have q91 := (fun (q73 : Tropic.Cmp q7 q34 q5 q18) => have q84 := (fun (q81 : Tropic.Good q7 true false q18) => have q82 := (Tropic.Step.sign_zero _ _ q81 (@Iff.mp _ _
       (@Tropic.Op.leSub q7 _ _) r) :); (Tropic.Step.cmp_link _ _ _ _ q73 (@Tropic.Step.cmp_z q7 _ q5 q9 q1) q82 :) :); have q86 := (fun (q74 : ¬Tropic.Cmp q7 q34 q18 q9) => have q76 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q7 q19 0 q9 31 rfl rfl) q74 :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q76 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21)))
       (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q77 q78) :); have q80 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q75) _ q79 :); (Tropic.Lin.finish q7 q19 true q18 false (Tropic.Pack.spot (Nat.pow 31 20))
       (Tropic.spot_intro q7 q19 20 q18 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 21)) (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 18)) (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 31 20)) (Tropic.Pack.spot (Nat.pow 31 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 21))))) q80 0 (@Tropic.checked q7 q19 _ 31 rfl rfl) q84 :) :); have q87 := (Tropic.Step.cmp_link _ _ _ _ q73 (@Tropic.Step.cmp_z q7 _ q5 q9 q1) :); have q88 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q7 q19 20 q18 31 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q9 31 rfl rfl) (Classical.byContradiction q86) q87 (Tropic.Mag.twoMark q7 (Scale.v q4)) :); have q89 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.weak q7 q19 _ q34 q5 _ (Tropic.spot_intro q7 q19 1 q5 31 rfl rfl) q18 _ (Tropic.spot_intro q7 q19 20 q18 31 rfl rfl) q73 (@Tropic.Step.cmp_z q7 _ q5 q9 q1) (@Tropic.Mag.twoMark q7 _)) _ q88 :);
       have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q9 31 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q5 31 rfl rfl) q1 q12 _ q89 (@Tropic.checked q7 q19 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q90 :) :);
       have q92 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q19 20 q18 31 rfl rfl) q91 :); have q93 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 20)) q92 2 :); have q98 := (fun
       (q41 : ¬Tropic.Cmp q7 q34 q5 q15) => have q94 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q19 3 q15 31 rfl rfl) q41 :); have q95 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 3)) q94 4 :);
       have q96 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q46 _ q72) _ (Tropic.Lin.plus _ _ _ _ _ q93 _ q95) :); (Tropic.Lin.finish q7 q19 false q5 false (Tropic.Pack.spot (Nat.pow 31 1))
       (Tropic.spot_intro q7 q19 1 q5 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.Pack.spot
       (Nat.pow 31 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 18)) (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 19))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 20)) (Tropic.Pack.spot (Nat.pow 31 19))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 17))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 3)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 0)) 1)))) 2)))
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 18)) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 20)) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 3)) 4))) q96 0
       (@Tropic.checked q7 q19 _ 31 rfl rfl) (@Tropic.Step.cmp_z q7 _ q5 q9 q1) :) :); have q100 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q5 31 rfl rfl) _ _ (Tropic.spot_intro q7 q19 3 q15 31 rfl rfl)
       (Classical.byContradiction q98) (Tropic.Step.cmp_z q7 (Scale.v q4) q5 q9 q1) q99 :); have q101 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q19 _ q34 q15 _ (Tropic.spot_intro q7 q19 3 q15 31 rfl rfl) _ _ q21 q30 q33
       (@Tropic.Mag.twoMark q7 _)) _ q100 :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q9 31 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q5 31 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q40 _ q101) q102 :);
       have q113 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q103 q106) q112 :); have q120 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q113 q119) (@Tropic.Mag.forceOut q7 q19 _ _ q9 _
       (Tropic.spot_intro q7 q19 0 q9 31 rfl rfl) q8 _ (Tropic.spot_intro q7 q19 10 q8 31 rfl rfl) q10 q12 _ (@Tropic.Mag.weak q7 q19 _ q11 q8 _ (Tropic.spot_intro q7 q19 10 q8 31 rfl rfl) q9 _ (Tropic.spot_intro q7 q19 0 q9 31 rfl rfl)
       (And.right (Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.rightMark q7 _ _ q11 (Tropic.Mag.leftMark _ _ _ _ q36))) (@Tropic.checked q7 q19 _ 31 rfl rfl)) :); have q125 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q120 q122) q124 :); (Tropic.Mag.finish _ _ q125 :)
     exact Classical.byContradiction q126)
  rw [show (k+k)*z.n=k*z.n+k*z.n by (suffices q0 : ∀ (k capture : ℕ), (k + k) * capture = k * capture + k * capture from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        let q6 := z.n
                                        let q13 := k * q6
                                        have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2
                                          (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 q7 q3 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
                                          (@instAddHy._proof_1 ℕ instAddNat k k) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k + k) _ (fun i => q2 i + q2 i) (@Transfer.Prog.models_empty q1) q9 :);
                                          have q22 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 q6 q4) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ q4 q10 q5 :);
                                          have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (k + k) q6) _ q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ q4 q7 q5 :);
                                          have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat k q6) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => q2 i * q4 i)
                                          (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => q2 i * q4 i) q16 q15 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
                                          (@instAddHy._proof_1 ℕ instAddNat q13 q13) _ q17 :); have q20 := (fun (q19 : ShelfModel.Sample) => q0 (q2 q19) (q4 q19) :); have q21 := (Transfer.finish _ _
                                          (Transfer.tr_eq _ _ _ _ _ _ q12 q18) q20 :); (Transfer.doneBase q1 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :)
                                        exact Transfer.doneClose _ _ q26); clear k l r; intro k capture); ring]
  apply z.wind₂_deep hs hp
  rw [show z.fare p ((k*z.n:ℕˢ):ℤˢ) = (k:ℝˢ)*p.log by
    have t := z.n_pos
    (suffices q0 : ∀ (capture : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture) → ∀ (k : ℕ) {p : Nat.Primes}, Int.cast (Nat.cast (k * capture)) * Real.log (Nat.cast p.val) / Nat.cast capture = Nat.cast k * Real.log
       (Nat.cast p.val) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := z.n
        let q14 := k * q4
        let q15 : (Hy ℤ) := hnatCast q14
        let q16 : (Hy ℝ) := hintCast q15
        let q17 := q16 * HPrime.log p
        let q18 : (Hy ℝ) := hnatCast q4
        have q19 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q17 q18
        have q20 := @instMulHy._proof_1 ℝ Real.instMul q16 (HPrime.log p)
        have q29 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
        have q40 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast k) (HPrime.log p)
        have q55 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q53 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q6 :); have q52 := (fun
          (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), 0 < q2 (q8.run i)) => have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage)
          (@Rep.reidx q1 _ _ _ q2 q3 q8) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q37 :); have q50 := (fun (q10 : ShelfModel.Sample → ℕ) (q11 : Rep q8.stage k q10) =>
          have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q10 (@Transfer.Prog.models_empty q8.stage) q11 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q8.run i)) q21
          (@Rep.reidx q1 _ _ _ q2 q3 q8) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat k q4) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => q10 i * q2
          (q8.run i)) (@Transfer.Prog.models_empty q8.stage) q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q14) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q15 _
          (fun i => Nat.cast (q10 i * q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast q15) _ q26 :);
          have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q16 _ (fun i => Int.cast (Nat.cast (q10 i * q2 (q8.run i)))) (@Transfer.Prog.models_empty q8.stage) q27 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast k) _ q21 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast k) _ (fun i => Nat.cast (q10 i)) (@Transfer.Prog.models_empty q8.stage) q41 :); have q48 := (fun
          (q12 : ShelfModel.Sample → Nat.Primes) (q13 : Rep q8.stage p q12) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q12 (@Transfer.Prog.models_empty q8.stage) q13 :);
          have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q12 i).val)
          (@Transfer.Prog.models_empty q8.stage) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HPrime.num p) _ (fun i => Nat.cast (q12 i).val) (@Transfer.Prog.models_empty q8.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q32) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num p)) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HPrime.log p) _ (fun i =>
          Real.log (Nat.cast (q12 i).val)) q28 q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q17 _ (fun i => Int.cast (Nat.cast (q10 i * q2 (q8.run i))) * Real.log (Nat.cast (q12 i).val))
          (@Transfer.Prog.models_empty q8.stage) (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q35) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q18 _ (fun i => Nat.cast (q2 (q8.run i))) q36 q38 :);
          have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HPrime.log p) _ (fun i => Real.log (Nat.cast (q12 i).val)) q42 q34 :); have q44 := (Transfer.tr_eq _ _ (Params.fare z.toParams p q15) _ _ _
          (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q39) (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q43) :); have q46 := (fun (q45 : ShelfModel.Sample) => @q0 _ (q9 q45) (q10 q45) (q12 q45) :); (Transfer.doneBase q8.stage _
          (Transfer.finish _ _ q44 q46) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type Nat.Primes) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℕ) q50 :) :);
          (Transfer.dischargeProof _ _ _ t _ q7 q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q53 :)
        exact Transfer.doneClose _ _ q55); clear p hp exists_stop k l r t; intro capture t k p)
    push_cast
    rw [div_eq_iff (by positivity)]
    ring]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toSettings
   let q3 := q2.bar
   let q4 := q3 ^ 2
   let q5 := hnatCast k * HPrime.log p
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.two q7
   let q9 := Tropic.Step.one q7
   have q10 := @Iff.mp _ (¬Tropic.Cmp q7 q8 (Scale.v q2.G) q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
   have q11 := Tropic.Step.cmp_link q7 (Scale.v q2.sharp) (Scale.v q2.G) q9 (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q10)
   let q12 := Scale.v (Params.d z.toParams)
   let q13 := q3 ^ 3
   let q14 := Tropic.Op.sub q7 (hnatCast k) (q3 ^ 3 + 1)
   have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q16 := Tropic.Op.inv q7 2
   let q17 : (Tropic.Basis q7) := { base := 21, env := Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q3) fun h => q13)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => q14) fun h => q3 ^ 3 + 1)
                                      (Tropic.fork q7 5 (fun h => hnatCast k) fun h => q16))) (Tropic.fork q7 9 (Tropic.fork q7 7 (fun h => 1 / 2) (Tropic.fork q7 8 (fun h => Tropic.Op.sub q7 (1 / 2) (HPrime.log p)) fun h => HPrime.log p))
     (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => Tropic.Op.sub q7 q4 q5) fun h => q5) (Tropic.fork q7 12 (fun h => q4) fun h => Tropic.Op.sub q7 q13 (hnatCast k)))) }
   have q18 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q17 0 q9 21 rfl rfl)
   have q19 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q18) 2
   have q20 := @Iff.mp _ (¬Tropic.Cmp q7 q12 q3 q9) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))
   have q21 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q17 1 q3 21 rfl rfl) _ _ (Tropic.spot_intro q7 q17 2 q13 21 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q20)
   have q22 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q21)
   have q24 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
   have q25 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q17 6 q16 21 rfl rfl) _ _ (Tropic.spot_intro q7 q17 0 q9 21 rfl rfl) _ _ q24
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 q14 _ (Tropic.spot_intro q7 q17 3 q14 21 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 4 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 5 _ 21 rfl rfl)
     (@Tropic.Op.subRow q7 _ _))) _ (Tropic.Lin.rzNeg _ _ _ q25)
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 q13 _ (Tropic.spot_intro q7 q17 2 q13 21 rfl rfl) q9 _ (Tropic.spot_intro q7 q17 0 q9 21 rfl rfl) _ _
     (@Tropic.spot_intro q7 q17 4 _ 21 rfl rfl) rfl)) _ q26
   have q28 := Tropic.spot_intro q7 q17 5 (hnatCast k) 21 rfl rfl
   have q30 := Tropic.spot_intro q7 q17 9 (HPrime.log p) 21 rfl rfl
   have q33 := fun (q31 : Tropic.Good q7 false false q13) => Tropic.Step.cmp_z _ _ _ _ q20 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q3 q13 2 rfl) q31)
   have q35 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q7 q9 2) (Tropic.Op.oneRow q7)
   have q36 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q17 7 (1 / 2) 21 rfl rfl) _ _ (Tropic.spot_intro q7 q17 6 q16 21 rfl rfl) _ _ q35
   have q37 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 8 _ 21 rfl rfl) _ _ q30 _ _ (Tropic.spot_intro q7 q17 7 (1 / 2) 21 rfl rfl) (@Tropic.Op.subRow q7 _ _))
   have q38 := Tropic.spot_intro q7 q17 8 (Tropic.Op.sub q7 (1 / 2) (HPrime.log p)) 21 rfl rfl
   have q39 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q7 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
   have q43 := fun (q34 : ¬Tropic.Promo q7 true q16 (HPrime.log p)) => have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q30 q34) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 8))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q38 q39) :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q37) _ q40 :);
     (Tropic.Lin.finish q7 q17 true q16 true (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.spot_intro q7 q17 6 q16 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 7)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 6)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 21 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) q41 0 (@Tropic.checked q7 q17 _ 21 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q24) :)
   have q44 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q43)
   have q47 := fun (q45 : Tropic.Good q7 false false q16) => Tropic.Op.scalePos _ _ _ _ q24 (Tropic.Step.of_zero _ _ true q45)
   have q53 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 10 _ 21 rfl rfl) q5 _ (Tropic.spot_intro q7 q17 11 q5 21 rfl rfl) q4 _
     (Tropic.spot_intro q7 q17 12 q4 21 rfl rfl) (@Tropic.Op.subRow q7 q4 q5)))
   have q63 := fun (q61 : ¬Tropic.Good q7 true false (HPrime.log p)) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q43) (Tropic.Step.sign_cover _ _ q61)
   have q64 := Tropic.Step.prod_sign q7 (hnatCast k) (HPrime.log p) q5 rfl false false (trop_hnatCast k) (Classical.byContradiction q63)
   have q71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q7 q17 _ q36 2) _ (@Tropic.Lin.rzTimes q7 q17 _ (@Tropic.Lin.radd q7 q17 _ _ q38 _ _ q30 _ _ (Tropic.spot_intro q7 q17 7 (1 / 2) 21 rfl rfl) (@Tropic.Op.subRow q7 _ _)) 2)
   have q72 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q71)
   have q74 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (@Tropic.Lin.ofGood q7 q17 _ q9 _ _ _ q38 q39) 2
   have q77 := fun (q70 : ¬Tropic.Cmp q7 q8 q9 (HPrime.log p)) => have q73 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q30 q70) 2 :);
     have q75 := (Tropic.Lin.plus _ _ _ _ _ q72 _ (Tropic.Lin.plus _ _ _ _ _ q73 _ q74) :);
     (Tropic.Lin.finish q7 q17 true q9 true (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.spot_intro q7 q17 0 q9 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 6)) 2)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 21 6)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))) 2)))
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) 2))) q75 0 (@Tropic.checked q7 q17 _ 21 rfl rfl)
        (Tropic.Step.pos_one q7) :)
   have q78 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q9 21 rfl rfl) _ _ q30 (Classical.byContradiction q77) q11 (Tropic.Mag.twoMark q7 q12)
   have q87 := fun (q85 : ¬Tropic.Good q7 true false q16) => Tropic.Op.scalePos _ _ _ _ q24 (Tropic.Step.sign_cover _ _ q85)
   have q88 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q7 q17 6 q16 21 rfl rfl) (Classical.byContradiction q87)
   have q89 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 6)) q88 2
   have q92 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q94 := fun (q91 : Tropic.Good q7 true true q13) => @Iff.mp (0 < q3) (¬Tropic.Good q7 true true q3) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q3) q92 (@Iff.mp _ _ (@Tropic.Step.pow_odd q7 q3 q13 1 rfl _) q91)
   have q99 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 13 _ 21 rfl rfl) _ _ q28 q13 _ (Tropic.spot_intro q7 q17 2 q13 21 rfl rfl) (@Tropic.Op.subRow q7 q13 _)) _ (@Tropic.Lin.rzPlus q7 q17 _
     (@Tropic.Lin.radd q7 q17 q13 _ (Tropic.spot_intro q7 q17 2 q13 21 rfl rfl) q9 _ (Tropic.spot_intro q7 q17 0 q9 21 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 4 _ 21 rfl rfl) rfl) _ (@Tropic.Lin.radd q7 q17 q14 _
     (Tropic.spot_intro q7 q17 3 q14 21 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 4 _ 21 rfl rfl) _ _ q28 (@Tropic.Op.subRow q7 _ _)))
   have q101 := Tropic.spot_intro q7 q17 13 (Tropic.Op.sub q7 q13 (hnatCast k)) 21 rfl rfl
   have q102 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q13 (hnatCast k))) (Tropic.Op.leSub q7 q13 (hnatCast k)) l
   have q116 := fun (q1 : ¬q4 ≤ q5) => have q57 := (fun (q55 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q4 q5)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q4 q5) (@Tropic.Step.sign_cover q7 _ q55)) :);
     have q58 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro q7 q17 10 _ 21 rfl rfl) (Classical.byContradiction q57) :); have q82 := (fun (q29 : Tropic.Cmp q7 q8 q13 (hnatCast k)) => have q48 := (Tropic.Step.prod_nz q7
     (hnatCast k) (HPrime.log p) q5 rfl (Tropic.Step.cmp_link _ _ _ _ q29 q33) (Tropic.Step.cmp_link _ q8 _ _ q44 q47) :); have q49 := (Tropic.Mag.ofMul _ _ _ _ q28 _ _ q30 _ _ (Tropic.spot_intro q7 q17 11 q5 21 rfl rfl) rfl q48 :);
     have q50 := (Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q49) :); have q51 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q17 q12 _ (@Tropic.Mag.ofPow q7 q17 q3 _ (Tropic.spot_intro q7 q17 1 q3 21 rfl rfl) q4 _
     (@Tropic.spot_intro q7 q17 12 q4 21 rfl rfl) 2 rfl (Tropic.Step.cmp_z _ _ _ _ q20))) _ q50 :); have q66 := (fun (q60 : Tropic.Good q7 true true q5) => Tropic.Step.prod_nz q7 (hnatCast k) (HPrime.log p) q5 rfl
     (Tropic.Step.cmp_link _ _ _ _ q29 q33) (Tropic.Step.cmp_link _ q8 _ _ q44 q47) (Tropic.Step.sign_zero _ _ q64 q60) :); have q68 := (fun (q52 : ¬Tropic.Cmp q7 q8 q5 q4) => have q54 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q7 q17 12 q4 21 rfl rfl) q52 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))) q54 (Tropic.Pack.spot (Nat.pow 21 10)) q58 :); (Tropic.Lin.finish q7 q17 true q5 true
     (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.spot_intro q7 q17 11 q5 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 11)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.spot (Nat.pow 21 10)))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q59) 0
     (@Tropic.checked q7 q17 _ 21 rfl rfl) q66 :) :); have q69 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 11 q5 21 rfl rfl) _ _ (Tropic.spot_intro q7 q17 12 q4 21 rfl rfl) (Classical.byContradiction q68) q48
     (Tropic.Mag.twoMark q7 q12) :); have q79 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q17 q12 _ q22 _ (@Tropic.Mag.weak q7 q17 q12 q8 q13 _ (Tropic.spot_intro q7 q17 2 q13 21 rfl rfl) _ _ q28 q29 q33
     (@Tropic.Mag.twoMark q7 q12))) _ (Tropic.Mag.plus _ _ _ _ q69 _ q78) :); have q80 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q19 _ q51) _ q79 :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q17 0 q9 21 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q3 21 rfl rfl) q20 q11 _ q80 (@Tropic.checked q7 q17 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q81 :) :); have q83 := (Tropic.Lin.plus q7 q17 true q13
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 21 6)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 0)) 1)))))) (Tropic.Lin.ofZero _ _ true q13 _ q27) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))
     (Tropic.Lin.ofSmall _ _ true _ true _ _ q28 q82) :); have q96 := (fun (q23 : ¬Tropic.Cmp q7 q8 q13 q14) => have q84 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q17 3 q14 21 rfl rfl) q23 :);
     have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 3)) q84 _ q89 :); (Tropic.Lin.finish q7 q17 true q13 true (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q7 q17 2 q13 21 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 21 6)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 0)) 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3))
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 6)) 2))) (Tropic.Lin.plus _ _ _ _ _ q83 _ q90) 0 (@Tropic.checked q7 q17 _ 21 rfl rfl) q94 :) :); have q97 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 2 q13 21 rfl rfl) _ _
     (Tropic.spot_intro q7 q17 3 q14 21 rfl rfl) (Classical.byContradiction q96) q33 (Tropic.Mag.twoMark q7 q12) :); have q108 := (fun (q105 : Tropic.Good q7 true false q14) => have q106 := (Tropic.Step.sign_zero _ _ q105 (@Iff.mp _ _
     (@Tropic.Op.leSub q7 _ _) r) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q96) q33 q106 :) :); have q110 := (fun (q98 : ¬Tropic.Cmp q7 q8 q14 q9) => have q100 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q7 q17 0 q9 21 rfl rfl) q98 :); have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q100 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13)))
     (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q101 q102) :); have q104 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q99) _ q103 :); (Tropic.Lin.finish q7 q17 true q14 false (Tropic.Pack.spot (Nat.pow 21 3))
     (Tropic.spot_intro q7 q17 3 q14 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 13))))) q104 0 (@Tropic.checked q7 q17 _ 21 rfl rfl) q108 :) :); have q111 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q96) q33 :); have q112 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q17 3 q14 21 rfl rfl) _ _ (Tropic.spot_intro q7 q17 0 q9 21 rfl rfl) (Classical.byContradiction q110) q111 (Tropic.Mag.twoMark q7 q12) :); have q113 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q17 q12 _
     (@Tropic.Mag.strong q7 q17 q12 q12 q9 _ (Tropic.spot_intro q7 q17 0 q9 21 rfl rfl) q3 _ (Tropic.spot_intro q7 q17 1 q3 21 rfl rfl) q20 q11) 2) _ (Tropic.Mag.plus _ _ _ _ q97 _ q112) :); have q114 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q19 _ q22) _ q113 :); have q115 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 21 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
     (@Params.gaps_d _))) q11 _ q114 (@Tropic.checked q7 q17 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q115 :)
   exact Classical.byContradiction q116)

end Plates
end OAI.NumberTheory.RankCircuits.Square
