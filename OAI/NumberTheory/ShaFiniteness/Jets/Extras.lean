-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Jets.Turn
public import OAI.NumberTheory.ShaFiniteness.Jets.Sides
import OAI.NumberTheory.ShaFiniteness.FS.RankOp

/-!
## Lifting auxiliary matrices from finite comparisons

Both for paths (at ordinary terms) and for endpoints (at the
distinguished term), the low rank survives passage to the full
spectator. We take the auxiliary pole-moving patch at a sufficiently
large *standard* dyadic length, which divides the station jet length.
So the estimates in `Sides` suffice, even though not uniform in that
auxiliary length.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets
open OAI.NumberTheory.RankCircuits EC NSA Pas Growth Classical

/-- Auxiliary dyadic length. -/
def patchLength (u : Param) := upDy ((tiny u)⁻¹)

lemma patchLength_dvd {n k : ℕˢ} {x : ℝ} (h : Sized n k x) (u : Param) :
    std (patchLength u) ∣ k := by
  apply (PowTwo.std (upDySpec _).2.1).dvd h.dyadic
  have e : std ((patchLength u : ℕ):ℝ) ≤ (k : ℝˢ) := by (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 : (Hy ℝ) := std (Nat.cast (patchLength u))
                                                         let q3 : (Hy ℝ) := hnatCast k
                                                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                         have q8 := fun (q4 : Tropic.Good q6 false false (Tropic.Step.one q6)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                                         have q10 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q3) (Tropic.fork q6 2 (fun h => q2) fun h =>
                                                           Tropic.Op.sub q6 q2 q3) }) 3 (Tropic.Op.sub q6 q2 q3) 7 rfl rfl
                                                         have q11 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q3) (Tropic.fork q6 2 (fun h => q2) fun h =>
                                                           Tropic.Op.sub q6 q2 q3) }) 1 q3 7 rfl rfl
                                                         have q12 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q3) (Tropic.fork q6 2 (fun h => q2) fun h =>
                                                           Tropic.Op.sub q6 q2 q3) }) 2 q2 7 rfl rfl
                                                         have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (Tropic.Op.subRow q6 q2 q3)
                                                         have q14 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q13)
                                                         have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                         let q23 := Tropic.Step.two q6
                                                         have q24 := @Iff.mp _ (¬Tropic.Cmp q6 q23 q3 (Tropic.Step.one q6)) (Iff.refl (¬Grow 2 q3 1)) (Sized.large h)
                                                         have q25 := fun (q20 : Tropic.Good q6 true true q3) => have q21 := (Tropic.Step.sign_zero q6 q3 (trop_hnatCast k) q20 :); (Tropic.Step.cmp_z _ _ _ _ q24 q21 :)
                                                         have q30 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q3) (Tropic.fork q6 2 (fun h => q2) fun h =>
                                                           Tropic.Op.sub q6 q2 q3) }) 0 (Tropic.Step.one q6) 7 rfl rfl
                                                         have q33 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q3) (Tropic.fork q6 2 (fun h => q2) fun h =>
                                                           Tropic.Op.sub q6 q2 q3) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                         have q35 := fun (q1 : ¬q2 ≤ q3) => have q17 := (fun (q15 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q2 q3)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q2 q3)
                                                           (@Tropic.Step.sign_cover q6 _ q15)) :); have q18 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q10 (byContradiction q17) :); have q27 := (fun (q9 : ¬Tropic.Promo q6 true q3 q2) =>
                                                           have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (@Tropic.Lin.ofNotPromo q6 _ q3 _ q2 _ q12 q9) (Tropic.Pack.spot (Nat.pow 7 3)) q18 :);
                                                           (Tropic.Lin.finish q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q3) (Tropic.fork q6 2 (fun h => q2) fun h =>
                                                           Tropic.Op.sub q6 q2 q3) }) true q3 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q19) 0 (@Tropic.checked q6 _ _ 7 rfl rfl) q25 :) :);
                                                           have q28 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q27) :); have q29 := (Tropic.Step.cmp_link _ q23 _ _ q28 (Tropic.Step.cmp_z _ _ _ _ q24) :);
                                                           have q31 := (Tropic.Mag.weak _ _ _ q23 _ _ q12 _ _ q30 (And.left (trop_std (Nat.cast (patchLength u)))) q29 (Tropic.Mag.rootMark q6 q23) :);
                                                           have q32 := (Tropic.Mag.plus _ _ _ _ q31 _ (@Tropic.Mag.weak q6 _ q23 q23 q3 _ q11 q2 _ q12 q28 (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.rootMark q6 q23)) :);
                                                           have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q11 q24 q8 _ q32 q33 :); (Tropic.Mag.finish _ _ q34 :)
                                                         exact byContradiction q35)
  (suffices q0 : ∀ {k : ℕ}, LE.le (α := ℝ) (Nat.cast (patchLength u)) (Nat.cast k) → Subtype.val (p := fun (k : ℕ) => (∃ (l : ℕ), k = OfNat.ofNat (nat_lit 2) ^ l) ∧ (tiny u)⁻¹ ≤ Nat.cast k ∧ Nat.cast k ≤ OfNat.ofNat (nat_lit 2) * max
     (OfNat.ofNat (nat_lit 1)) (tiny u)⁻¹) (upDySpec (tiny u)⁻¹) ≤ k from (by
      set_option backward.isDefEq.respectTransparency false in
      have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q21 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std (Nat.cast (patchLength u))) _ (fun i => Nat.cast (patchLength u)) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ
        (Nat.cast (patchLength u))) :); have q19 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast k) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast k) _ (fun i => Nat.cast (q2 i)) q4 q6 :);
        have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q18 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), LE.le (α := ℝ) (Nat.cast (patchLength u)) (Nat.cast (q2 (q9.run i)))) =>
        have q12 := (@Transfer.tr_std q9.stage ℕ ((upDySpec (tiny u)⁻¹).val) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std (upDySpec (tiny u)⁻¹).val) _ (fun i => (upDySpec (tiny u)⁻¹).val)
        (@Transfer.Prog.models_empty q9.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q9.run i)) q13 (Rep.reidx q3 q9) :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q14 :); have q17 := (Transfer.finish _ _ q15 (fun (q16 : ShelfModel.Sample) => q0 (q10 q16)) :); (Transfer.doneBase q9.stage _ q17 :) :); (Transfer.dischargeProof _ _ _ e _ q8 q18 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
      exact Transfer.doneClose _ _ q21); clear k h e; intro k e)
  exact_mod_cast e

lemma patchLength_le {u : Param} {a b : ℕ} (h : a * patchLength u ≤ b) :
    (a : ℝ) / b ≤ tiny u := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @FloorSemiring.instCharZero ℝ Real.instRing.toSemiring Real.partialOrder FloorRing.toFloorSemiring
   have q4 := @CharP.cast_eq_zero _ _ _ (@CharP.ofCharZero _ _ q3)
   have q5 := @div_zero ℝ Field.toSemifield.toDivisionSemiring.toGroupWithZero (Nat.cast a)
   have q6 := Eq.trans (@congrArg _ ℝ _ _ (HDiv.hDiv (Nat.cast a)) q4) q5
   have q7 := congrFun' (@congrArg _ (ℝ → Prop) _ _ LE.le q6) (tiny u)
   have q8 := Eq.trans q7 (propext (@ge_iff_le ℝ Real.instLE (tiny u) 0))
   have q10 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q11 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u))
   have q12 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
   have q13 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q12
   have q14 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q13
   have q15 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q11 q14) (Param.r_eq u)
   have q16 := HeckeWeil.Money.stepTL _ _ _ q10 (HeckeWeil.Money.flipEq _ _ q15)
   let q18 : ℝ := Nat.cast (Param.r u) ^ 100
   let q19 := q18 ^ 40000
   have q23 := fun (q17 : q19 ≤ 0) => have q22 := (fun (q20 : 0 < q18) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.evenPos _ 40000 q20) q17 :); (HeckeWeil.Money.refuteLt _ _ q22 :)
   let q25 := q19⁻¹
   have q29 := fun (q24 : q25 ≤ 0) => have q28 := (fun (q26 : 0 < q19) => have q27 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q19) q26 :); (HeckeWeil.Money.absurdLt _ _ q27 q24 :) :); (HeckeWeil.Money.refuteLt _ _ q28 :)
   have q30 := HeckeWeil.Money.Translate.rdiv 1 (Param.P u ^ (20 * Param.A) :)
   have q31 := HeckeWeil.Money.Translate.rpowN (Param.P u) (20 * Param.A)
   have q32 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q11 (HeckeWeil.Money.NormLemma.qp_nat 99)
   have q33 := HeckeWeil.Money.NormLemma.rpnat (Nat.cast (Param.r u)) 99
   have q34 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) (HeckeWeil.Money.NormLemma.tr _ _ _ q32 q33)
   have q35 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 19) (HeckeWeil.Money.NormLemma.qp_nat 1999)
   have q36 := HeckeWeil.Money.NormLemma.qp_mul 19 0 1999 0 39999 0 rfl
   have q37 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 20 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 20 Param.A) (HeckeWeil.Money.NormLemma.tr _ _ _ q35 q36)
   have q38 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q34 q37
   have q39 := HeckeWeil.Money.NormLemma.tr _ _ _ q38 (HeckeWeil.Money.NormLemma.rpnat q18 39999)
   have q40 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 20) * Param.A)) :) _ q31 q39
   have q41 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q40)
   have q42 := HeckeWeil.Money.NormLemma.tr _ _ _ q41 (HeckeWeil.Money.NormLemma.ti1' q25)
   have q43 := HeckeWeil.Money.Translate.r_lt _ (tiny u) _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.tr _ _ _ q30 q42)
   have q47 := fun (q9 : ¬0 < tiny u) => have q44 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q43 q9) :); have q45 := (HeckeWeil.Money.protectCut _ q23 (HeckeWeil.Money.protectCut _ q29 q44) :);
     (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.DB.evenPos _ 100 q16) q45 :)
   have q48 := fun (q2 : a * patchLength u ≤ 0) => Eq.mpr (id q8) (LT.lt.le (byContradiction q47))
   have q50 := fun (q1 : b = 0) => @Eq.ndrec ℕ 0 (fun {b} => a * patchLength u ≤ b → Nat.cast a / Nat.cast b ≤ tiny u) q48 b (Eq.symm q1) h
   let q53 : ℝ := (Nat.cast b)⁻¹ * Nat.cast a
   let q54 : ℝ := Nat.cast (patchLength u)
   let q55 := Real.log q54
   let q56 := HeckeWeil.Money.scale 1 (Real.log (q54 * Nat.cast a)) + HeckeWeil.Money.scale 1 q55
   let q57 := HeckeWeil.Money.scale 1 (Real.log q53) + HeckeWeil.Money.scale 1 (Real.log (Nat.cast a)) + q56
   have q58 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log q25)) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log q19))
   have q59 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (Nat.cast b)⁻¹) + HeckeWeil.Money.scale 1 (Real.log (Nat.cast b))) _ q58
   have q60 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q57 _ q59)
   have q61 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log q19)) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log q25))
   have q62 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (Nat.cast b)⁻¹) + HeckeWeil.Money.scale 1 (Real.log (Nat.cast b))) _ q61
   have q63 := HeckeWeil.Money.payLe _ _ _ _ _ _ q60 (HeckeWeil.Money.payLeft _ _ _ q57 _ q62) (@HeckeWeil.Money.flipEq _ _ (@Real.log_inv q19))
   have q64 := HeckeWeil.Money.payLeaf 0 1 (Real.log (Nat.cast b)⁻¹)
   have q65 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (Nat.cast b))) _ q64
   let q66 := HeckeWeil.Money.scale 2 (Real.log q25)
   let q67 := HeckeWeil.Money.scale 2 (Real.log q19) + q66
   have q68 := HeckeWeil.Money.payLeft _ _ _ q57 _ (HeckeWeil.Money.payRight _ _ _ q67 _ q65)
   have q69 := HeckeWeil.Money.payLeaf 0 1 (Real.log (Nat.cast b))
   have q70 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Nat.cast b)⁻¹)) _ q69
   have q71 := HeckeWeil.Money.payLeft _ _ _ q57 _ (HeckeWeil.Money.payRight _ _ _ q67 _ q70)
   have q72 := HeckeWeil.Money.weakenEq _ _ (Real.log_inv (Nat.cast b))
   have q73 := HeckeWeil.Money.payLe _ _ _ _ _ _ q68 (HeckeWeil.Money.payNeg _ _ _ _ q71) q72
   have q74 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (Nat.cast a))) _ (HeckeWeil.Money.payLeaf 0 1 (Real.log q53))
   have q75 := HeckeWeil.Money.payRight _ _ _ (q67 + (HeckeWeil.Money.scale 0 (Real.log (Nat.cast b)⁻¹) + HeckeWeil.Money.scale 0 (Real.log (Nat.cast b)))) _ (HeckeWeil.Money.payLeft _ _ _ q56 _ q74)
   let q76 := HeckeWeil.Money.scale 1 (Real.log (Nat.cast b)⁻¹) + HeckeWeil.Money.scale 0 (Real.log (Nat.cast b))
   let q77 := q67 + q76
   have q78 := HeckeWeil.Money.payLeaf 1 1 (Real.log (Nat.cast a))
   have q79 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log q53)) _ q78
   have q80 := HeckeWeil.Money.payRight _ _ _ q77 _ (HeckeWeil.Money.payLeft _ _ _ q56 _ q79)
   have q81 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ q67 _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ q64))) q80
   have q82 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q19) (HeckeWeil.Money.DB.evenNN q18 20000)
   have q83 := HeckeWeil.Money.Translate.rdiv (Nat.cast a) (Nat.cast b)
   have q84 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast a) ((Nat.cast b)⁻¹)
   have q85 := HeckeWeil.Money.Translate.r_le _ (tiny u) _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q83 q84) (HeckeWeil.Money.NormLemma.tr _ _ _ q30 q42)
   let q90 := HeckeWeil.Money.scale 0 (Real.log q53) + HeckeWeil.Money.scale 1 (Real.log (Nat.cast a))
   have q91 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (q54 * Nat.cast a))) _ (HeckeWeil.Money.payLeaf 0 1 q55)
   have q92 := HeckeWeil.Money.payRight _ _ _ q77 _ (HeckeWeil.Money.payRight _ _ _ q90 _ q91)
   have q93 := HeckeWeil.Money.payLeaf 1 1 (Real.log (q54 * Nat.cast a))
   have q94 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q55) _ q93
   have q95 := HeckeWeil.Money.payRight _ _ _ q77 _ (HeckeWeil.Money.payRight _ _ _ q90 _ q94)
   have q96 := HeckeWeil.Money.DB.evenPos _ 40000 (HeckeWeil.Money.DB.evenPos _ 100 q16)
   have q97 := HeckeWeil.Money.Translate.r_le ((tiny u)⁻¹) _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q19 (@HeckeWeil.Money.NormLemma.co _ _ q25 (HeckeWeil.Money.NormLemma.tr _ _ _ q30 q42)) (@HeckeWeil.Money.NormLemma.iviv q19))
     (HeckeWeil.Money.NormLemma.rr q54)
   have q98 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q99 := @Subtype.property ℕ (fun k => (∃ l, k = 2 ^ l) ∧ (tiny u)⁻¹ ≤ Nat.cast k ∧ Nat.cast k ≤ 2 * max 1 (tiny u)⁻¹ :) (upDySpec (tiny u)⁻¹)
   have q100 := HeckeWeil.Money.Translate.yes _ _ q97 (And.left (And.right q99))
   have q106 := fun (q101 : 0 < q53) (q102 : @LE.le ℝ _ 0 ((Nat.cast b)⁻¹)) => have q105 := (fun (q103 : @LE.le ℝ _ (Nat.cast a) 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q102 q103) q101 :);
     (HeckeWeil.Money.refuteLe _ _ q105 :)
   have q107 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast b))
   have q108 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame (Nat.cast b)) q107
   let q113 := HeckeWeil.Money.scale 2 (Real.log (q54 * Nat.cast a))
   have q114 := HeckeWeil.Money.payLeft _ _ _ (q90 + (q113 + HeckeWeil.Money.scale 0 q55)) _ (@HeckeWeil.Money.payLeft 1 _ q67 q76 _ (@HeckeWeil.Money.payLeft 1 _ _ q66 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log q19))))
   let q115 := HeckeWeil.Money.scale 1 (Real.log q19)
   have q116 := HeckeWeil.Money.payRight _ _ _ (q115 + q66 + q76) _ (@HeckeWeil.Money.payRight 1 _ _ q90 q55 (@HeckeWeil.Money.payRight 1 _ _ q113 q55 (HeckeWeil.Money.payLeaf 0 1 q55)))
   have q117 := HeckeWeil.Money.payLe _ _ _ _ _ _ q114 q116 (HeckeWeil.Money.DB.logPosLe _ _ q96 q100)
   have q118 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q19) q96
   have q119 := HeckeWeil.Money.payLeft _ _ _ (q90 + (q113 + HeckeWeil.Money.scale 1 q55)) _ (@HeckeWeil.Money.payLeft 1 _ _ q76 _ (@HeckeWeil.Money.payRight 1 _ q66 q115 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log q25))))
   let q120 := q115 + HeckeWeil.Money.scale 1 (Real.log q25) + q76
   have q121 := HeckeWeil.Money.payLeft _ _ _ (q113 + HeckeWeil.Money.scale 1 q55) _ q74
   have q123 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast a) q54
   have q124 := HeckeWeil.Money.Translate.r_le _ _ _ _ q123 (HeckeWeil.Money.NormLemma.rr (Nat.cast b))
   have q125 := @Nat.cast_mul ℝ Real.semiring.toNonAssocSemiring a (patchLength u)
   have q126 := congrFun' (@congrArg _ (ℝ → Prop) _ _ LE.le (Eq.symm q125)) (Nat.cast b)
   have q127 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ Real.instIsOrderedAddMonoid
   have q128 := @Nat.cast_le _ _ _ q127 Real.instZeroLEOneClass q3 (a * patchLength u) b
   have q129 := HeckeWeil.Money.Translate.yes _ _ q124 (cast (Eq.symm (Eq.trans q126 (propext q128))) h)
   have q133 := fun (q52 : ¬Nat.cast a / Nat.cast b ≤ tiny u) => have q86 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q85 q52) :); have q87 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepLT _ _ _ q82 q86) :);
     have q88 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q75 q81 (HeckeWeil.Money.weakenEq _ _ q87) :); have q89 := (HeckeWeil.Money.stepLL _ _ _ q63 (HeckeWeil.Money.stepLL _ _ _ q73 q88) :); have q109 := (HeckeWeil.Money.protectCut _ q106
     (HeckeWeil.Money.stepLT _ _ _ q82 q86) q108 :); have q110 := (HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.stepTL _ _ _ q96 q100) q109 :); have q111 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q110) :);
     have q112 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q92 q80) q95 q111 :); have q122 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q119 (HeckeWeil.Money.payRight _ _ _ q120 _ q121)
     (HeckeWeil.Money.DB.logPosLt _ _ q118 q86) :); have q130 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 q57 _ q120 _ (@HeckeWeil.Money.payRight 1 q56 _ _ _ (@HeckeWeil.Money.payLeft 1 _ q113 _ _ q93)))
     (@HeckeWeil.Money.payLeft 1 q120 _ q57 _ (@HeckeWeil.Money.payRight 1 q76 _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _ q69))) (HeckeWeil.Money.DB.logPosLe _ _ q110 q129) :); have q131 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q112 q117) (HeckeWeil.Money.stepTL _ _ _ q122 q130) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q89 q131) :)
   exact @Or.casesOn _ _ (fun x => Nat.cast a / Nat.cast b ≤ tiny u) (Nat.eq_zero_or_pos b) q50 (fun (q51 : b > 0) => byContradiction q133))

namespace Workshop
variable {E : Geo} {u : Param} {M : Type} {D : ActData E u} {s : ℝ}
    (W : Workshop D s) (l : Layout u M) (S : Switch D.arena M) (i : u.Index)

section
variable {A : Obj.{0}} [HIdx A] {p : HP D.S A} {B : HMatrix A A D.K}

def short (u : Param) {K : Type} [Field K] (B : HMatrix A A K) : Prop :=
  @Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) K) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × Matrix
    (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) K) => @LE.le ℕ _ (@HMul.hMul ℕ ℕ ℕ _ (@Matrix.rank (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) K (delta% (delta% ρ.1).2) _ (delta% ρ.2)) (patchLength u))
    (@Fintype.card (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2))) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) (fun ρ => Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) K) (HMatrix A A K)
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype (delta% ρ.2)) (FintObj A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) idxFin) B)

lemma turn_low (h : short u B) (r : (mount D.script p B).Rat D.n) :
    Low D.n (tiny u) (W.turn l S i (mount D.script p B)) := by
  refine ⟨_,_,_,(W.bend_inv_good l S i).rat,r,(W.bend_good l S i).rat,mount_pure,?_,rfl⟩
  rw [mount_apply,Op.rank_inflate]
  refine ((Op.rank_hasSt _).le (HasSt.of_std _)).mpr (.of_le ?_)
  have e : (Op.ofMatrix B : Op A D.K Gate).matrix = B := Op.matrix_ofMatrix B
  (suffices q0 : ∀ {A : Type} (capture : Fintype A) {B : Matrix A A ↥D.K}, Matrix.rank B * patchLength u ≤ Fintype.card A → (Matrix.map (Matrix.map B (MonoidAlgebra.single (OfNat.ofNat (nat_lit 1)))) fun (a : MonoidAlgebra (↥D.K) Gate) =>
     DFunLike.coe a.coeff (OfNat.ofNat (nat_lit 1))) = B → Nat.cast (Matrix.rank (Matrix.map (Matrix.map B (MonoidAlgebra.single (OfNat.ofNat (nat_lit 1)))) fun (a : MonoidAlgebra (ActData.script D).K Gate) => DFunLike.coe a.coeff
     (OfNat.ofNat (nat_lit 1)))) / Nat.cast (Nat.card A) ≤ tiny u from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q19 := @Op.matrix._proof_1 A ↥D.K Gate (IntermediateField.toField D.K) Gate.instGroup (Op.ofMatrix B)
      have q21 := @Op.ofMatrix._proof_1 A ↥D.K Gate (IntermediateField.toField D.K) Gate.instGroup B
      let q27 := @hnatCast ℝ _ (@Op.rawRank A ((ActData.script D).K) Gate _ _ _ (Op.ofMatrix B))
      have q28 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q27 (hnatCast (hcard A))
      have q29 := @hnatCast._proof_1 ℝ Real.instNatCast (Op.rawRank (G := Gate) (Op.ofMatrix B))
      have q30 := @Op.rawRank._proof_1 A ((ActData.script D).K) Gate ((ActData.script D).field) Gate.instGroup qi1 (Op.ofMatrix B)
      have q31 := @Op.ofMatrix._proof_1 A ((ActData.script D).K) Gate ((ActData.script D).field) Gate.instGroup B
      have q57 := fun (q1 : ShelfModel.Stage) => have q55 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q53 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := FintObj A) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run i))
        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :);
        have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q8 :); have q51 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run i))) (q2 (q4.run (q10.run i))) ↥D.K)
        (q12 : Rep q10.stage B q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj A) _ idxFin _ (fun i => q5 (q10.run i)) q13 (Rep.reidx q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ↥D.K)
        (HMatrix A A ↥D.K) _ B _ q11 q14 q12 :); have q16 := (Transfer.Prog.tr_readProp _ (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × Matrix ρ.1.2 ρ.1.2 ↥D.K) => @LE.le ℕ _ (@HMul.hMul ℕ ℕ ℕ _
        (@Matrix.rank ρ.1.1.2 ρ.1.1.2 ↥D.K ρ.1.2 _ ρ.2) (patchLength u)) (@Fintype.card ρ.1.1.2 ρ.1.2)) _ _ q15 :); have q50 := (fun (q17 : Reidx q10.stage) (q18 : ∀ (i : ShelfModel.Sample), Matrix.rank (q11
        (q17.run i)) * patchLength u ≤ Fintype.card (q2 (q4.run (q10.run (q17.run i))))) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q10.run (q17.run i))))
        (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ q21 _ (@Transfer.Prog.models_push _ _ _ _ _ B _ _ q20 (@Rep.reidx _ _ _ B q11 q12 q17)) :);
        have q23 := (@Transfer.Prog.models_push q17.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra (↥D.K) Gate)) (opObj A (↥D.K) Gate) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty A) (Op.ofMatrix B) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q17.run i)))⟩) (fun i => Matrix.map (q11 (q17.run i)) (MonoidAlgebra.single 1)) q20 q22 :); have q24 := (Transfer.tr_eq _ _
        (Op.matrix (G := Gate) (Op.ofMatrix B)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q23) (@Rep.reidx _ _ _ B q11 q12 q17) :); have q49 := (fun (q25 : Reidx q17.stage) (q26 : ∀ (i : ShelfModel.Sample), (Matrix.map (Matrix.map (q11
        (q17.run (q25.run i))) (MonoidAlgebra.single (OfNat.ofNat (nat_lit 1)))) fun (a : MonoidAlgebra (↥D.K) Gate) => DFunLike.coe a.coeff (OfNat.ofNat (nat_lit 1))) = q11 (q17.run (q25.run i))) =>
        have q32 := (Transfer.Prog.rep_read _ _ _ _ _ q31 _ (@Transfer.Prog.models_push _ _ _ _ _ B _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ _ _ A _ (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q4) q10) q17) q25)) (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B q11 q12 q17) q25)) :); have q33 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) q25 :); have q34 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q10.run (q17.run (q25.run i))))) (@Transfer.Prog.models_empty q25.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2)
        (FintObj A) _ idxFin _ (fun i => q5 (q10.run (q17.run (q25.run i)))) q34 (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q17) q25) :); have q36 := (@Transfer.Prog.models_push q25.stage ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ =>
        Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra (ActData.script D).K Gate)) (opObj A (ActData.script D).K Gate) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.2) (FintObj A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty A) idxFin) (Op.ofMatrix B) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q10.run (q17.run (q25.run i))))⟩, q5 (q10.run (q17.run (q25.run i)))⟩) (fun i => Matrix.map (q11 (q17.run (q25.run i)))
        (MonoidAlgebra.single 1)) q35 q32 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Op.rawRank (G := Gate) (Op.ofMatrix B)) _ (fun (i : ShelfModel.Sample) => Matrix.rank (Matrix.map (Matrix.map (q11 (q17.run
        (q25.run i))) (MonoidAlgebra.single (OfNat.ofNat (nat_lit 1)))) fun (a : MonoidAlgebra (ActData.script D).K Gate) => DFunLike.coe a.coeff (OfNat.ofNat (nat_lit 1)))) (@Transfer.Prog.models_empty q25.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q36) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q27 _ (fun (i : ShelfModel.Sample) => Nat.cast (Matrix.rank (Matrix.map (Matrix.map (q11 (q17.run (q25.run i)))
        (MonoidAlgebra.single (OfNat.ofNat (nat_lit 1)))) fun (a : MonoidAlgebra (ActData.script D).K Gate) => DFunLike.coe a.coeff (OfNat.ofNat (nat_lit 1))))) (@Transfer.Prog.models_empty q25.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q37) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 A) _ q34 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard A) _ (fun i => Nat.card (q2 (q4.run
        (q10.run (q17.run (q25.run i)))))) (@Transfer.Prog.models_empty q25.stage) q39 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard A)) _ q40 :); have q42 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard A)) _ (fun i => Nat.cast (Nat.card (q2 (q4.run (q10.run (q17.run (q25.run i))))))) q38 q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q27 / hnatCast (hcard A)) _
        (fun (i : ShelfModel.Sample) => Nat.cast (Matrix.rank (Matrix.map (Matrix.map (q11 (q17.run (q25.run i))) (MonoidAlgebra.single (OfNat.ofNat (nat_lit 1)))) fun (a : MonoidAlgebra (ActData.script D).K Gate) => DFunLike.coe a.coeff
        (OfNat.ofNat (nat_lit 1)))) / Nat.cast (Nat.card (q2 (q4.run (q10.run (q17.run (q25.run i))))))) (@Transfer.Prog.models_empty q25.stage) (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q42) :); have q44 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ (std (tiny u)) _ (fun i => tiny u) q43 (@Transfer.tr_std q25.stage ℝ (tiny u)) :); have q45 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q44 :); have q47 := (fun (q46 : ShelfModel.Sample) =>
        q0 _ (q18 (q25.run q46)) (q26 q46) :); (Transfer.doneBase q25.stage _ (Transfer.finish _ _ q45 q47) :) :); (Transfer.dischargeProof _ _ _ e _ q24 q49 :) :); (Transfer.dischargeProof _ _ _ h _ q16 q50 :) :); (Transfer.discharge _ _
        (HMatrix A A ↥D.K) _ _ q9 q51 :) :); (Transfer.discharge _ _ (FintObj A) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) q53 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q55 :)
      exact Transfer.doneClose _ _ q57); rename_i qc0; clear A qc0 p B turn_low h r e; intro A capture B h e)
  rw [e,Nat.card_eq_fintype_card]
  exact patchLength_le h

lemma mount_plain {a : ℝˢ} (h : HTag B a) (hu : (@Transfer.Prog.readProp (@Sigma ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × DecidableEq (delta% (delta% ρ.1).2)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype
  (delta% ρ.2)) × DecidableEq (delta% (delta% ρ.1).2)) => @Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (@Subtype ℂ (fun (x : ℂ) => @Membership.mem ℂ Amb (@SetLike.instMembership Amb ℂ _) D.K x)))) (fun
  (ρ : @Sigma ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × DecidableEq (delta% (delta% ρ.1).2)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × DecidableEq (delta% (delta% ρ.1).2)) => @Matrix
  (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (@Subtype ℂ (fun (x : ℂ) => @Membership.mem ℂ Amb (@SetLike.instMembership Amb ℂ _) D.K x)))) => @IsUnit (@Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2)
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) (@Subtype ℂ (fun (x : ℂ) => @Membership.mem ℂ Amb (@SetLike.instMembership Amb ℂ _) D.K x))) (@Semiring.toMonoid (@Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2)
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) (@Subtype ℂ (fun (x : ℂ) => @Membership.mem ℂ Amb (@SetLike.instMembership Amb ℂ _) D.K x))) (@Matrix.semiring (delta% (delta% (delta% (delta% ρ.1).1).1).2) (@Subtype ℂ (fun (x : ℂ) =>
  @Membership.mem ℂ Amb (@SetLike.instMembership Amb ℂ _) D.K x)) (@DivisionSemiring.toSemiring (@Subtype ℂ (fun (x : ℂ) => @Membership.mem ℂ Amb (@SetLike.instMembership Amb ℂ _) D.K x)) (@Semifield.toDivisionSemiring (@Subtype ℂ (fun
  (x : ℂ) => @Membership.mem ℂ Amb (@SetLike.instMembership Amb ℂ _) D.K x)) (@Field.toSemifield (@Subtype ℂ (fun (x : ℂ) => @Membership.mem ℂ Amb (@SetLike.instMembership Amb ℂ _) D.K x)) (@IntermediateField.toField ℚ ℂ _ _
  (@DivisionRing.toRatAlgebra ℂ _ (by
                                                    (set_option backward.isDefEq.respectTransparency false in
                                                     exact Complex.instCharZero))) D.K)))) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2))) (delta% ρ.2)) (@Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × DecidableEq (delta% (delta% ρ.1).2)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × DecidableEq (delta% (delta% ρ.1).2)) => @Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (@Subtype ℂ (fun (x : ℂ) => @Membership.mem ℂ Amb (@SetLike.instMembership Amb ℂ _) D.K x))) (@HMatrix A A (@Subtype ℂ (fun (x : ℂ) => @Membership.mem ℂ Amb (@SetLike.instMembership Amb ℂ _) D.K x))) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) (fun ρ => DecidableEq (delta% (delta% ρ.1).2)) (DecEqObj A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype (delta% ρ.2)) (FintObj A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) idxFin) idxDec) B))) (ha : a ≼ (D.n:ℝˢ)) :
    Plain D.n p (mount D.script p B) := by
  refine ⟨mount_on,mount_pure,h.rat ha p,?_⟩
  apply IsUnit.map
  rw [isUnit_iff_exists]
  (suffices q0 : ∀ {x12 : Type}, ∀ (capture : Fintype x12), ∀ (x14 : DecidableEq x12), ∀ {x15 : Matrix x12 x12 ↥D.K}, (IsUnit x15) → @Exists (Matrix x12 x12 (ActData.script D).K) (fun (b : Matrix x12 x12 (ActData.script D).K) => @And (@Eq
     (Matrix x12 x12 (ActData.script D).K) (@HMul.hMul (Matrix x12 x12 (ActData.script D).K) (Matrix x12 x12 (ActData.script D).K) (Matrix x12 x12 (ActData.script D).K) _ x15 b) (@OfNat.ofNat (Matrix x12 x12 (ActData.script D).K)
     (nat_lit 1) (@One.toOfNat1 (Matrix x12 x12 (ActData.script D).K) (@Matrix.one x12 ((ActData.script D).K) _ instMulZeroClassOfSemiring.toZero Field.toSemifield.toDivisionSemiring.toNonAssocSemiring.toAddCommMonoidWithOne.toOne)))) (@Eq
     (Matrix x12 x12 (ActData.script D).K) (b * x15) (@OfNat.ofNat (Matrix x12 x12 (ActData.script D).K) (nat_lit 1) (@One.toOfNat1 (Matrix x12 x12 (ActData.script D).K) (@Matrix.one x12
     ((ActData.script D).K) _ instMulZeroClassOfSemiring.toZero Field.toSemifield.toDivisionSemiring.toNonAssocSemiring.toAddCommMonoidWithOne.toOne))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q28 := HMatrix A A (ActData.script D).K
      have q39 := @HMatrix.instOneElOfZero._proof_1 A ((ActData.script D).K) qi1 instMulZeroClassOfSemiring.toZero Field.toSemifield.toDivisionSemiring.toNonAssocSemiring.toAddCommMonoidWithOne.toOne
      have q59 := fun (q1 : ShelfModel.Stage) => have q57 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q55 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := FintObj A) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q53 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage
        (I := DecEqObj A) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run (q7.run i)))) idxDec q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q7.run i)))
        (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q7.run i))) q10 (Rep.reidx
        (Rep.reidx q3 q4) q7) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q11 :); have q51 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q7.run (q13.run i)))) (q2
        (q4.run (q7.run (q13.run i)))) ↥D.K) (q15 : Rep q13.stage B q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q7.run (q13.run i))))
        (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj A) _ idxFin _ (fun i => q5 (q7.run (q13.run i))) q16 (Rep.reidx
        (Rep.reidx q6 q7) q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj A) _ idxDec _ (fun i => q8 (q13.run i)) q17 (Rep.reidx q9 q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.1.2 ↥D.K) (HMatrix A A ↥D.K) _ B _ q14 q18 q15 :); have q20 := (Transfer.Prog.tr_readProp _ (fun (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × DecidableEq ρ.1.2) × Matrix ρ.1.1.2 ρ.1.1.2 ↥D.K) =>
        @IsUnit (Matrix ρ.1.1.1.2 ρ.1.1.1.2 ↥D.K) (@Semiring.toMonoid (Matrix ρ.1.1.1.2 ρ.1.1.1.2 ↥D.K) (@Matrix.semiring ρ.1.1.1.2 ↥D.K _ ρ.1.1.2 ρ.1.2)) ρ.2) _ _ q19 :); have q50 := (fun (q21 : Reidx q13.stage)
        (q22 : ∀ (i : ShelfModel.Sample), IsUnit (q14 (q21.run i))) => have q23 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q13) q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _
        (fun i => q2 (q4.run (q7.run (q13.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q7.run (q13.run
        (q21.run i))))) q24 q23 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (ActData.script D).K) _ _ q25 :); have q45 := (fun (q27 : Obj.El q28) (q29 : Reidx q21.stage) (q30 : (i : ShelfModel.Sample) → Matrix
        (q2 (q4.run (q7.run (q13.run (q21.run (q29.run i)))))) (q2 (q4.run (q7.run (q13.run (q21.run (q29.run i)))))) (ActData.script D).K) (q31 : Rep q29.stage q27 q30) => have q32 := (@HMatrix.mul._proof_1 A A A
        ((ActData.script D).K) Field.toSemifield.toDivisionSemiring.toSemiring qi1 B q27 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q7.run (q13.run (q21.run
        (q29.run i)))))) (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ A _ q23 q29) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q7.run (q13.run (q21.run
        (q29.run i)))))) q33 (Rep.reidx q23 q29) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q7.run (q13.run (q21.run (q29.run i)))))) q34 (Rep.reidx q23 q29) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj A) _ idxFin _ (fun i => q5 (q7.run (q13.run (q21.run (q29.run i))))) q35 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx
        (Rep.reidx q6 q7) q13) q21) q29) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (ActData.script D).K) q28 _ B _ (fun i => q14 (q21.run (q29.run i))) q36 (@Rep.reidx _ _ _ B _
        (@Rep.reidx _ _ _ B q14 q15 q21) q29) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (ActData.script D).K) q28 _ q27 _ q30 q37 q31 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ q39 _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q33 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q9 q13) q21) q29)) :); have q41 := (Transfer.tr_eq _ _ (B * q27) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q32 _ q38) q40 :);
        have q42 := (@HMatrix.mul._proof_1 A A A ((ActData.script D).K) Field.toSemifield.toDivisionSemiring.toSemiring qi1 q27 B :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ q42 _ (@Transfer.Prog.models_push _ _ _ q28 _ B _ _
        (@Transfer.Prog.models_push _ _ _ q28 _ q27 _ q30 q36 q31) (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B q14 q15 q21) q29)) :); (Transfer.tr_and _ _ _ _ q41 (Transfer.tr_eq _ _ (q27 * B) _ _ _ q43 q40) :) :);
        have q46 := (@Transfer.tr_ex q21.stage q28 (fun i => Matrix (q2 (q4.run (q7.run (q13.run (q21.run i))))) (q2 (q4.run (q7.run (q13.run (q21.run i))))) (ActData.script D).K) (fun b => B * b = 1 ∧ b * B = 1) (fun i b => q14
        (q21.run i) * b = 1 ∧ b * q14 (q21.run i) = 1) q26 q45 :); have q48 := (fun (q47 : ShelfModel.Sample) => q0 _ _ (q22 q47) :); (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q46 q48) :) :);
        (Transfer.dischargeProof _ _ _ hu _ q20 q50 :) :); (Transfer.discharge _ _ (HMatrix A A ↥D.K) _ _ q12 q51 :) :); (Transfer.discharge _ _ (DecEqObj A) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ A q2 q3 q4))) q53 :) :); (Transfer.discharge _ _ (FintObj A) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q57 :)
      exact Transfer.doneClose _ _ q59); rename_i qc0; clear A qc0 p B mount_plain h hu; intro A capture capture B hu)
  exact isUnit_iff_exists.mp hu

end

lemma both_on (B) : OnPort W.port (mount D.script (W.both i) B) := by
  obtain ⟨p,hp⟩ := W.both_inside i
  rw [hp]
  exact OnPort.larger mount_on

lemma both_ne {B} {x y g} (h : (mount D.script (W.both i) B).coeff x y g ≠ 0) :
    B (ipair (W.station i x) (W.probe x)) (ipair (W.station i y) (W.probe y)) ≠ 0 := by
  rw [mount_coeff h,both_apply,both_apply] at h
  exact h

abbrev LeafOp (D : ActData E u) (s : ℝ) (i : u.Index) :=
  HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K

def sided {i} (B : LeafOp D s i) : Prop :=
  Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × ℕ) × Matrix ((Grid (Param.lvl u i) × Fin (upDy (Nat.cast (delta% ρ.2) * Param.jScale u s i))) × Fin (upDy (Nat.cast (delta% ρ.2) * (s * Param.L u ^ 2)))) ((Grid (Param.lvl u i) × Fin (upDy
    (Nat.cast (delta% ρ.2) * Param.jScale u s i))) × Fin (upDy (Nat.cast (delta% ρ.2) * (s * Param.L u ^ 2)))) ↥D.K) (fun ρ => ∀ (x y : (Grid (Param.lvl u i) × Fin (upDy (Nat.cast (delta% (delta% ρ.1).2) * Param.jScale u s i))) × Fin (upDy
    (Nat.cast (delta% (delta% ρ.1).2) * (s * Param.L u ^ 2)))), (delta% ρ.2) x y ≠ 0 → edge x y) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix ((Grid (Param.lvl u i) × Fin (upDy (Nat.cast
    (delta% ρ.2) * Param.jScale u s i))) × Fin (upDy (Nat.cast (delta% ρ.2) * (s * Param.L u ^ 2)))) ((Grid (Param.lvl u i) × Fin (upDy (Nat.cast (delta% ρ.2) * Param.jScale u s i))) × Fin (upDy (Nat.cast
    (delta% ρ.2) * (s * Param.L u ^ 2)))) ↥D.K) (LeafOp D s i) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (delta% D.toSpectator.2)) B)

set_option maxHeartbeats 4000000 in
lemma sided_turn {B : LeafOp D s i} (hb : sided B) :
    W.turn l S i (mount D.script (W.both i) B) = mount D.script (W.both i) B := by
  refine W.turn_fixed l S i mount_pure (fun _ _ _ h => ?_)
  have k := W.both_ne i h
  (suffices q0 : ∀ (capture : ℕ) {B : Matrix ((Grid (Param.lvl u i) × Fin (upDy (Nat.cast capture * Param.jScale u s i))) × Fin (upDy (Nat.cast capture * (s * Param.L u ^ 2)))) ((Grid (Param.lvl u i) × Fin (upDy
                                    (Nat.cast capture * Param.jScale u s i))) × Fin (upDy (Nat.cast capture * (s * Param.L u ^ 2)))) ↥D.K}, (∀ (x y : (Grid (Param.lvl u i) × Fin (upDy (Nat.cast capture * Param.jScale u s i))) × Fin (upDy
     (Nat.cast capture * (s * Param.L u ^ 2)))), B x y ≠ 0 → edge x y) → ∀ (capture_1 : Type) (capture_2 : Port capture_1 (Grid (Param.lvl u i) × Fin (upDy (Nat.cast capture * Param.jScale u s i)))) (x : capture_1)
     (capture_3 : Port capture_1 (Fin (upDy (Nat.cast capture * (s * Param.L u ^ 2))))) (x_1 : capture_1), ¬B (capture_2.get x, capture_3.get x) (capture_2.get x_1, capture_3.get x_1) = 0 → (capture_2.get x).1 = (capture_2.get x_1).1 from
     (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 _
      let q4 := D.n
      let q5 := GermKit.U.standard Type
      let q6 := fixed (Grid (Param.lvl u i))
      let q10 := Param.j u q4 s i
      let q13 := HFin q10
      let q16 := Station u q4 s i
      let q21 := Probe u q4 s
      have q30 := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
      have q31 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q30)
      have q32 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ q31
      have q33 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q32
      let q39 := D.S
      let q54 := HP q39 q16
      let q55 := station W i
      let q72 := ProdObj q16 q21
      let q73 := hpGet q55
      let q74 := ieval q73 qi1
      let q75 := hpGet (probe W)
      let q76 := ieval q75 qi1
      let q77 := ipair q74 q76
      let q78 := ieval q73 qi2
      let q79 := ieval q75 qi2
      let q80 := ipair q78 q79
      have q81 := @HMatrix.entry._proof_1 q72 q72 ((ActData.script D).K) B q77 q80
      let q103 := Arr q39 q16
      let q141 := ProdObj q6 q13
      have q166 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q6 _ (fun i_1 => Grid (Param.lvl u i)) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (Grid (Param.lvl u i))) :);
        have q164 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
        (dyLen._proof_1 q4 (Param.jScale u s i)) _ q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i_1 => upDy (Nat.cast (q2 i_1) * Param.jScale u s i)) (@Transfer.Prog.models_empty q1) q9 :);
        have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q13 _ (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * Param.jScale u s i))) q7 q12 :);
        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q16 _ (fun i_1 => Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * Param.jScale u s i)))
        (@Transfer.Prog.models_empty q1) q15 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * Param.L u ^ 2 :)) _ q8 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Param.k u q4 s) _ (fun i =>
        upDy (Nat.cast (q2 i) * (s * Param.L u ^ 2)) :) (@Transfer.Prog.models_empty q1) q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q21 _
        (fun i => Fin (upDy (Nat.cast (q2 i) * (s * Param.L u ^ 2))) :) q17 q20 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _
        (WheelIdx D s i) _ (fun i_1 => (Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 i_1) * (s * Param.L u ^ 2))) :) (@Transfer.Prog.models_empty q1) q23 :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (WheelIdx D s i) _ (fun i_1 => (Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * Param.jScale u s i))) × Fin (upDy (Nat.cast
        (q2 i_1) * (s * Param.L u ^ 2))) :) q24 q23 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q25 :); have q162 := (fun (q27 : Reidx q1) (q28 : ((i_1 : ShelfModel.Sample) → Matrix ((Grid
        (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q27.run i_1)) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q27.run i_1)) * (s * Param.L u ^ 2)))) ((Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2
        (q27.run i_1)) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q27.run i_1)) * (s * Param.L u ^ 2)))) ↥D.K :)) (q29 : Rep q27.stage B q28) => have q34 := (Transfer.Prog.tr_readProp _ ((fun ρ => ∀ (x y : (Grid
        (Param.lvl u i) × Fin (upDy (Nat.cast ρ.1.2 * Param.jScale u s i))) × Fin (upDy (Nat.cast ρ.1.2 * (s * Param.L u ^ 2)))), ρ.2 x y ≠ 0 → edge x y : ((ρ : (_ : PUnit.{1}) × ℕ) × Matrix ((Grid (Param.lvl u i) × Fin (upDy
        (Nat.cast ρ.2 * Param.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * Param.L u ^ 2)))) ((Grid (Param.lvl u i) × Fin (upDy (Nat.cast ρ.2 * Param.jScale u s i))) × Fin (upDy
        (Nat.cast ρ.2 * (s * Param.L u ^ 2)))) ↥D.K → Prop :)) :) _ _ (@Transfer.Prog.models_push _ _ _ _ _ B _ q28 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ _ q2 q3 q27)) q29) :); have q161 := (fun (q35 : Reidx q27.stage) (q36 : (∀ (i_1 : ShelfModel.Sample) (x y : (Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q27.run (q35.run i_1))) * Param.jScale u s i))) × Fin
        (upDy (Nat.cast (q2 (q27.run (q35.run i_1))) * (s * Param.L u ^ 2)))), q28 (q35.run i_1) x y ≠ 0 → edge x y :)) => have q41 := (@Transfer.tr_std q35.stage Type (Grid (Param.lvl u i)) :); have q42 := (Transfer.Prog.models_push _
        (fun ρ => Type) q5 _ q6 _ (fun i_1 => Grid (Param.lvl u i)) (@Transfer.Prog.models_empty q35.stage) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q27.run (q35.run i)))
        (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q3 q27) q35) :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (Param.jScale u s i)) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q10 _ (fun i_1 => upDy (Nat.cast (q2 (q27.run (q35.run i_1))) * Param.jScale u s i)) (@Transfer.Prog.models_empty q35.stage) q44 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q45 :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q13 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q27.run (q35.run i_1))) * Param.jScale u s i))) q42 q46 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q47 :); have q159 := (fun (q37 : ShelfModel.Sample → Type) (q38 : Rep q35.stage q39 q37) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q39 _ q37 (@Transfer.Prog.models_empty q35.stage) q38 :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q16 _ (fun i_1 => Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q27.run (q35.run i_1))) * Param.jScale u s i))) q40 q48 :); have q50 := (Transfer.Prog.rep_readType _
        (fun ρ => Port ρ.1.2 ρ.2) _ _ q49 :); have q158 := (fun (q51 : Reidx q35.stage) (q52 : (i_1 : ShelfModel.Sample) → Port (q37 (q51.run i_1)) (Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q27.run (q35.run
        (q51.run i_1)))) * Param.jScale u s i)))) (q53 : Rep q51.stage q55 q52) => have q156 := (fun (q56 : Reidx q51.stage) (q57 : (i : ShelfModel.Sample) → q37 (q51.run (q56.run i))) (q58 : Rep q56.stage qi1 q57) =>
        have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q39 _ (fun i => q37 (q51.run (q56.run i))) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx (Rep.reidx q38 q51) q56) :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _
        (dyLen._proof_1 q4 (s * Param.L u ^ 2 :)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q56.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q27) q35) q51) q56)) :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Param.k u q4 s) _ (fun i => upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run i))))) * (s * Param.L u ^ 2)) :) (@Transfer.Prog.models_empty q56.stage) q60 :);
        have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q21 _ (fun i => Fin (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run
        (q56.run i))))) * (s * Param.L u ^ 2))) :) q59 q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q63 :); have q155 := (fun (q65 : Reidx q56.stage) (q66 : ((i : ShelfModel.Sample) → Port (q37 (q51.run
        (q56.run (q65.run i)))) (Fin (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run i)))))) * (s * Param.L u ^ 2)))) :)) (q67 : Rep q65.stage (probe W) q66) => have q68 := (Rep.reidx (Rep.reidx
        (Rep.reidx q38 q51) q56) q65 :); have q96 := (Rep.reidx (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B q28 q29 q35) q51) q56) q65 :); have q154 := (fun (q69 : Reidx q65.stage) (q70 : (i : ShelfModel.Sample) → q37
        (q51.run (q56.run (q65.run (q69.run i))))) (q71 : Rep q69.stage qi2 q70) => have q82 := (@Transfer.tr_std q69.stage Type (Grid (Param.lvl u i)) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q6 _ (fun i_1 => Grid
        (Param.lvl u i)) (@Transfer.Prog.models_empty q69.stage) q82 :); have q84 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q27) q35) q51) q56) q65) q69 :);
        have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q27.run (q35.run (q51.run (q56.run (q65.run (q69.run i))))))) (@Transfer.Prog.models_empty q69.stage) q84 :);
        have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (Param.jScale u s i)) _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i_1 => upDy (Nat.cast (q2 (q27.run (q35.run (q51.run
        (q56.run (q65.run (q69.run i_1))))))) * Param.jScale u s i)) (@Transfer.Prog.models_empty q69.stage) q86 :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q5 _ q13 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run (q69.run i_1))))))) * Param.jScale u s i))) q83 q88 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q89 :);
        have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q16 _ (fun i_1 => Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run (q69.run i_1))))))) * Param.jScale u s i)))
        (@Transfer.Prog.models_empty q69.stage) q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q21 _ (fun i => Fin (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run
        (q69.run i))))))) * (s * Param.L u ^ 2))) :) q91 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q69.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
        (dyLen._proof_1 q4 (s * Param.L u ^ 2 :)) _ q85))) :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q72 _ (fun i_1 => (Grid
        (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run (q69.run i_1))))))) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run
        (q69.run i_1))))))) * (s * Param.L u ^ 2))) :) (@Transfer.Prog.models_empty q69.stage) q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q72 _ (fun i_1 => (Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q27.run
        (q35.run (q51.run (q56.run (q65.run (q69.run i_1))))))) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run (q69.run i_1))))))) * (s * Param.L u ^ 2))) :) q94 q93 :);
        have q97 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 (ActData.script D).K) (HMatrix q72 q72 (ActData.script D).K) _ B _ (fun i => q28 (q35.run (q51.run (q56.run (q65.run (q69.run i)))))) q95 (Rep.reidx q96 q69) :);
        have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q39 _ (fun i => q37 (q51.run (q56.run (q65.run (q69.run i))))) (@Transfer.Prog.models_empty q69.stage) (Rep.reidx q68 q69) :); have q99 := (Transfer.Prog.models_push _
        (fun ρ => Type) q5 _ q16 _ (fun i_1 => Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run (q69.run i_1))))))) * Param.jScale u s i))) q98 q90 :); have q100 := (Rep.reidx
        (@Rep.reidx _ q54 _ q55 _ (@Rep.reidx _ q54 _ q55 q52 q53 q56) q65) q69 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q54 _ q55 _ (fun i => q52 (q56.run (q65.run (q69.run i)))) q99 q100 :);
        have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q39 q16 q55) _ q101 :); have q104 := (@Transfer.Prog.models_push q69.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q103 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty q39) q16) q73 (fun i_1 => ⟨⟨PUnit.unit, q37 (q51.run (q56.run (q65.run (q69.run i_1))))⟩, Grid (Param.lvl u i) × Fin
        (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run (q69.run i_1))))))) * Param.jScale u s i))⟩) (fun i_1 => (q52 (q56.run (q65.run (q69.run i_1)))).get) q99 q102 :); have q105 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q39 _ qi1 _ (fun i => q57 (q65.run (q69.run i))) q104 (Rep.reidx (Rep.reidx q58 q65) q69) :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q39 q16 q73 qi1) _ q105 :);
        have q107 := (@Transfer.Prog.models_push q69.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q5 Transfer.Prog.empty q16) q21) q74 ((fun i_1 => ⟨⟨PUnit.unit, Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run (q69.run i_1))))))) * Param.jScale u s i))⟩, Fin (upDy (Nat.cast (q2
        (q27.run (q35.run (q51.run (q56.run (q65.run (q69.run i_1))))))) * (s * Param.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i_1 => (q52 (q56.run (q65.run (q69.run i_1)))).get (q57 (q65.run
        (q69.run i_1)))) q92 q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q21 _ (fun i => Fin (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run (q69.run i))))))) * (s * Param.L u ^ 2))) :) q98
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q69.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (s * Param.L u ^ 2 :)) _ q85))) :);
        have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q39 q21 (probe W)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q108 (@Rep.reidx _ _ _ _ q66 q67 q69)) :); have q110 := (@Transfer.Prog.models_push q69.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q39 q21) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty q39) q21) q75 ((fun i =>
        ⟨⟨PUnit.unit, q37 (q51.run (q56.run (q65.run (q69.run i))))⟩, Fin (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run
        (q69.run i))))))) * (s * Param.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q66 (q69.run i)).get) q108 q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q39 _ qi1 _
        (fun i => q57 (q65.run (q69.run i))) q110 (Rep.reidx (Rep.reidx q58 q65) q69) :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q39 q21 q75 qi1) _ q111 :); have q113 := (@Transfer.Prog.models_push q69.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q21 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty q16) q21) q74) q76 ((fun i_1 => ⟨⟨⟨PUnit.unit, Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run
        (q69.run i_1))))))) * Param.jScale u s i))⟩, Fin (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run (q69.run i_1))))))) * (s * Param.L u ^ 2)))⟩, (q52 (q56.run (q65.run (q69.run i_1)))).get (q57 (q65.run
        (q69.run i_1)))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)) :) (fun i => (q66 (q69.run i)).get (q57 (q65.run (q69.run i)))) q107 q112 :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ipair._proof_1 q16 q21 q74 q76) _ q113 :); have q115 := (@Transfer.Prog.models_push q69.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActData.script D).K) (fun ρ => ρ.1.1.2) q72 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (ActData.script D).K) (HMatrix q72 q72 (ActData.script D).K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q5 Transfer.Prog.empty q72) q72) B) q77 ((fun i_1 => ⟨⟨⟨PUnit.unit, (Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run (q69.run i_1))))))) * Param.jScale u s i))) × Fin (upDy (Nat.cast
        (q2 (q27.run (q35.run (q51.run (q56.run (q65.run (q69.run i_1))))))) * (s * Param.L u ^ 2)))⟩, (Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run
        (q69.run i_1))))))) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run (q69.run i_1))))))) * (s * Param.L u ^ 2)))⟩, q28 (q35.run (q51.run (q56.run (q65.run
        (q69.run i_1)))))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActData.script D).K)) :) (fun i_1 => ((q52 (q56.run (q65.run (q69.run i_1)))).get (q57 (q65.run (q69.run i_1))), (q66
        (q69.run i_1)).get (q57 (q65.run (q69.run i_1))))) q97 q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q39 _ qi2 _ q70 q104 q71 :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q39 q16 q73 qi2) _ q116 :); have q118 := (@Transfer.Prog.models_push q69.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty q16) q21) q78 ((fun i_1 => ⟨⟨PUnit.unit, Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run
        (q69.run i_1))))))) * Param.jScale u s i))⟩, Fin (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run (q69.run i_1))))))) * (s * Param.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :)
        (fun i_1 => (q52 (q56.run (q65.run (q69.run i_1)))).get (q70 i_1)) q92 q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q39 _ qi2 _ q70 q110 q71 :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q39 q21 q75 qi2) _ q119 :); have q121 := (@Transfer.Prog.models_push q69.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q21 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty q16) q21) q78) q79 ((fun i_1 => ⟨⟨⟨PUnit.unit, Grid (Param.lvl u i) × Fin
        (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run (q69.run i_1))))))) * Param.jScale u s i))⟩, Fin (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run (q69.run i_1))))))) * (s * Param.L u ^ 2)))⟩, (q52
        (q56.run (q65.run (q69.run i_1)))).get (q70 i_1)⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)) :) (fun i => (q66 (q69.run i)).get (q70 i)) q118 q120 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ipair._proof_1 q16 q21 q78 q79) _ q121 :); have q123 := (@Transfer.Prog.models_push q69.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActData.script D).K) × ρ.1.1.2) (fun ρ => ρ.1.1.2) q72
        (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActData.script D).K) (fun ρ => ρ.1.1.2) q72 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2
        (ActData.script D).K) (HMatrix q72 q72 (ActData.script D).K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty q72) q72) B) q77) q80 ((fun i_1 =>
        ⟨⟨⟨⟨PUnit.unit, (Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run (q69.run i_1))))))) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run
        (q69.run i_1))))))) * (s * Param.L u ^ 2)))⟩, (Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run (q69.run i_1))))))) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q27.run (q35.run
        (q51.run (q56.run (q65.run (q69.run i_1))))))) * (s * Param.L u ^ 2)))⟩, q28 (q35.run (q51.run (q56.run (q65.run (q69.run i_1)))))⟩, ((q52 (q56.run (q65.run (q69.run i_1)))).get (q57 (q65.run (q69.run i_1))), (q66 (q69.run i_1)).get
        (q57 (q65.run (q69.run i_1))))⟩ : (ShelfModel.Sample → (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActData.script D).K) × ρ.1.1.2)) :) (fun i_1 => ((q52 (q56.run (q65.run (q69.run i_1)))).get (q70 i_1), (q66
        (q69.run i_1)).get (q70 i_1))) q115 q122 :); have q124 := (@Transfer.tr_std q69.stage ((ActData.script D).K) 0 :); have q125 := (Transfer.tr_eq _ _ (HMatrix.entry B q77 q80) _ _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q81 _ q123) q124 :); have q152 := (fun (q126 : Reidx q69.stage) (q127 : ∀ (i_1 : ShelfModel.Sample), ¬q28 (q35.run (q51.run (q56.run (q65.run (q69.run (q126.run i_1)))))) ((q52 (q56.run (q65.run
        (q69.run (q126.run i_1))))).get (q57 (q65.run (q69.run (q126.run i_1)))), (q66 (q69.run (q126.run i_1))).get (q57 (q65.run (q69.run (q126.run i_1))))) ((q52 (q56.run (q65.run (q69.run (q126.run i_1))))).get (q70
        (q126.run i_1)), (q66 (q69.run (q126.run i_1))).get (q70 (q126.run i_1))) = 0) => have q128 := (@Transfer.tr_std q126.stage Type (Grid (Param.lvl u i)) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q6 _
        (fun i_1 => Grid (Param.lvl u i)) (@Transfer.Prog.models_empty q126.stage) q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i_1 => upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run
        (q69.run (q126.run i_1)))))))) * Param.jScale u s i)) (@Transfer.Prog.models_empty q126.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (Param.jScale u s i)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
        (@Transfer.Prog.models_empty q126.stage) (@Rep.reidx _ _ _ _ _ q84 q126))) :); have q131 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q13 _
        (fun i_1 => Fin (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run (q69.run (q126.run i_1)))))))) * Param.jScale u s i))) q129 q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q39 _ (fun i => q37
        (q51.run (q56.run (q65.run (q69.run (q126.run i)))))) (@Transfer.Prog.models_empty q126.stage) (@Rep.reidx _ q5 _ _ _ (Rep.reidx q68 q69) q126) :); have q134 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q132 :);
        have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q16 _ (fun i_1 => Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run (q69.run
        (q126.run i_1)))))))) * Param.jScale u s i))) q133 q134 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q54 _ q55 _ (fun i => q52 (q56.run (q65.run (q69.run (q126.run i))))) q135 (Rep.reidx q100 q126) :);
        have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q39 q16 q55) _ q136 :); have q138 := (@Transfer.Prog.models_push q126.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q103 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty q39) q16) q73 (fun i_1 => ⟨⟨PUnit.unit, q37 (q51.run (q56.run (q65.run (q69.run (q126.run i_1)))))⟩, Grid
        (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run (q69.run (q126.run i_1)))))))) * Param.jScale u s i))⟩) (fun i_1 => (q52 (q56.run (q65.run (q69.run (q126.run i_1))))).get) q135 q137 :);
        have q139 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q39 _ qi1 _ (fun i => q57 (q65.run (q69.run (q126.run i)))) q138 (@Rep.reidx _ _ _ qi1 _ (Rep.reidx (Rep.reidx q58 q65) q69) q126) :);
        have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q39 q16 q73 qi1) _ q139 :); have q142 := (@Transfer.Prog.models_push q126.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q141 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty q6) q13) q74 (fun i_1 => ⟨⟨PUnit.unit, Grid (Param.lvl u i)⟩, Fin (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run
        (q56.run (q65.run (q69.run (q126.run i_1)))))))) * Param.jScale u s i))⟩) (fun i_1 => (q52 (q56.run (q65.run (q69.run (q126.run i_1))))).get (q57 (q65.run (q69.run (q126.run i_1))))) q132 q140 :);
        have q143 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q6 q13 q74) _ q142 :); have q144 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q39 q16 q73 qi2) _ (@Transfer.Prog.models_push _ _ _ q39 _ qi2 _ _ q138
        (@Rep.reidx _ _ _ qi2 q70 q71 q126)) :); have q145 := (@Transfer.Prog.models_push q126.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q141 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty q6) q13) q78 (fun i_1 => ⟨⟨PUnit.unit, Grid (Param.lvl u i)⟩, Fin (upDy (Nat.cast (q2 (q27.run (q35.run (q51.run (q56.run (q65.run (q69.run
        (q126.run i_1)))))))) * Param.jScale u s i))⟩) (fun i_1 => (q52 (q56.run (q65.run (q69.run (q126.run i_1))))).get (q70 (q126.run i_1))) q132 q144 :); have q146 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ifst._proof_1 q6 q13 q78) _ q145 :); have q147 := (Transfer.tr_eq _ _ (ifst q74) (ifst q78) _ _ q143 q146 :); have q150 := (fun (q148 : ShelfModel.Sample) => have q149 := (q36 (q51.run (q56.run (q65.run (q69.run
        (q126.run q148))))) :); (q0 _ q149 _ _ _ _ _ (q127 q148) :) :); (Transfer.doneBase q126.stage _ (Transfer.finish _ _ q147 q150) :) :); (Transfer.dischargeProof _ _ _ k _ (Transfer.tr_not _ _ q125) q152 :) :);
        (Transfer.discharge _ _ _ _ _ q68 q154 :) :); (Transfer.discharge _ _ (HP q39 q21) _ _ q64 q155 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q38 q51) q156 :) :); (Transfer.discharge _ _ q54 _ _ q50 q158 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35.stage (Type 1) Type) q159 :) :); (Transfer.dischargeProof _ _ _ hb _ q34 q161 :) :); (Transfer.discharge _ _ (LeafOp D s i) _ _ q26 q162 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q164 :)
      exact Transfer.doneClose _ _ q166); rename_i qc2 qc1 _; clear B hb qc2 qc1 h k; intro capture B hb capture capture _ capture _ k)
  exact (hb _ _ k).1

lemma sided_tri {B : LeafOp D s i} (hb : sided B) :
    Tri W (mount D.script (W.both i) B) := by
  intro x y g h
  have k := W.both_ne i h
  (suffices q0 : ∀ (capture : ℕ) {B : Matrix ((Grid (Param.lvl u i) × Fin (upDy (Nat.cast capture * Param.jScale u s i))) × Fin (upDy (Nat.cast capture * (s * Param.L u ^ 2)))) ((Grid (Param.lvl u i) × Fin (upDy
                                    (Nat.cast capture * Param.jScale u s i))) × Fin (upDy (Nat.cast capture * (s * Param.L u ^ 2)))) ↥D.K}, (∀ (x y : (Grid (Param.lvl u i) × Fin (upDy (Nat.cast capture * Param.jScale u s i))) × Fin (upDy
     (Nat.cast capture * (s * Param.L u ^ 2)))), B x y ≠ 0 → edge x y) → ∀ (capture_1 : Type) (capture_2 : Port capture_1 (Grid (Param.lvl u i) × Fin (upDy (Nat.cast capture * Param.jScale u s i)))) (x : capture_1)
     (capture_3 : Port capture_1 (Fin (upDy (Nat.cast capture * (s * Param.L u ^ 2))))) (y : capture_1), ¬B (capture_2.get x, capture_3.get x) (capture_2.get y, capture_3.get y) = 0 → (capture_3.get x).val ≤ (capture_3.get y).val from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.n
      let q5 := Param.lvl u i
      let q6 := GermKit.U.standard Type
      let q10 := Param.j u q4 s i
      let q13 := HFin q10
      let q16 := Station u q4 s i
      let q19 := Param.k u q4 s
      let q22 := Probe u q4 s
      have q31 := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
      have q32 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q31)
      have q33 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ q32
      have q34 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q33
      let q40 := D.S
      let q54 := HP q40 q16
      let q71 := ProdObj q16 q22
      let q72 := hpGet (station W i)
      let q73 := ieval q72 x
      let q74 := hpGet (probe W)
      let q75 := ieval q74 x
      let q76 := ipair q73 q75
      let q77 := ieval q72 y
      let q78 := ieval q74 y
      let q79 := ipair q77 q78
      have q80 := @HMatrix.entry._proof_1 q71 q71 ((ActData.script D).K) B q76 q79
      let q108 := Arr q40 q22
      have q163 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed (Grid q5)) _ (fun i => Grid q5) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (Grid q5)) :);
        have q161 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
        (dyLen._proof_1 q4 (Param.jScale u s i)) _ q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i_1 => upDy (Nat.cast (q2 i_1) * Param.jScale u s i)) (@Transfer.Prog.models_empty q1) q9 :);
        have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q13 _ (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * Param.jScale u s i))) q7 q12 :);
        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q16 _ (fun i_1 => Grid q5 × Fin (upDy (Nat.cast (q2 i_1) * Param.jScale u s i)))
        (@Transfer.Prog.models_empty q1) q15 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * Param.L u ^ 2 :)) _ q8 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q19 _ (fun i => upDy
        (Nat.cast (q2 i) * (s * Param.L u ^ 2)) :) (@Transfer.Prog.models_empty q1) q18 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _
        (fun i => Fin (upDy (Nat.cast (q2 i) * (s * Param.L u ^ 2))) :) q17 q21 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
        (WheelIdx D s i) _ (fun i_1 => (Grid q5 × Fin (upDy (Nat.cast (q2 i_1) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 i_1) * (s * Param.L u ^ 2))) :) (@Transfer.Prog.models_empty q1) q24 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (WheelIdx D s i) _ (fun i_1 => (Grid q5 × Fin (upDy (Nat.cast (q2 i_1) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 i_1) * (s * Param.L u ^ 2))) :) q25 q24 :);
        have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q26 :); have q159 := (fun (q28 : Reidx q1) (q29 : ((i_1 : ShelfModel.Sample) → Matrix ((Grid q5 × Fin (upDy (Nat.cast (q2
        (q28.run i_1)) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q28.run i_1)) * (s * Param.L u ^ 2)))) ((Grid q5 × Fin (upDy (Nat.cast (q2 (q28.run i_1)) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2
        (q28.run i_1)) * (s * Param.L u ^ 2)))) ↥D.K :)) (q30 : Rep q28.stage B q29) => have q35 := (Transfer.Prog.tr_readProp _ ((fun ρ => ∀ (x y : (Grid q5 × Fin (upDy (Nat.cast ρ.1.2 * Param.jScale u s i))) × Fin (upDy
        (Nat.cast ρ.1.2 * (s * Param.L u ^ 2)))), ρ.2 x y ≠ 0 → edge x y : ((ρ : (_ : PUnit.{1}) × ℕ) × Matrix ((Grid q5 × Fin (upDy (Nat.cast ρ.2 * Param.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * Param.L u ^ 2)))) ((Grid q5 × Fin
        (upDy (Nat.cast ρ.2 * Param.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * Param.L u ^ 2)))) ↥D.K → Prop :)) :) _ _ (@Transfer.Prog.models_push _ _ _ _ _ B _ q29 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q28)) q30) :); have q158 := (fun (q36 : Reidx q28.stage) (q37 : (∀ (i_1 : ShelfModel.Sample) (x y : (Grid q5 × Fin (upDy (Nat.cast (q2 (q28.run
        (q36.run i_1))) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q28.run (q36.run i_1))) * (s * Param.L u ^ 2)))), q29 (q36.run i_1) x y ≠ 0 → edge x y :)) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed
        (Grid q5)) _ (fun i => Grid q5) (@Transfer.Prog.models_empty q36.stage) (@Transfer.tr_std q36.stage Type (Grid q5)) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q28.run (q36.run i)))
        (@Transfer.Prog.models_empty q36.stage) (Rep.reidx (Rep.reidx q3 q28) q36) :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (Param.jScale u s i)) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q10 _ (fun i_1 => upDy (Nat.cast (q2 (q28.run (q36.run i_1))) * Param.jScale u s i)) (@Transfer.Prog.models_empty q36.stage) q44 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q45 :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q13 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q28.run (q36.run i_1))) * Param.jScale u s i))) q42 q46 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q47 :); have q156 := (fun (q38 : ShelfModel.Sample → Type) (q39 : Rep q36.stage q40 q38) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q40 _ q38 (@Transfer.Prog.models_empty q36.stage) q39 :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q16 _ (fun i_1 => Grid q5 × Fin (upDy (Nat.cast (q2 (q28.run (q36.run i_1))) * Param.jScale u s i))) q41 q48 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q49 :); have q155 := (fun (q51 : Reidx q36.stage) (q52 : (i_1 : ShelfModel.Sample) → Port (q38 (q51.run i_1)) (Grid q5 × Fin (upDy (Nat.cast (q2 (q28.run (q36.run (q51.run i_1)))) * Param.jScale u s i))))
        (q53 : Rep q51.stage (station W i) q52) => have q153 := (fun (q55 : Reidx q51.stage) (q56 : (i : ShelfModel.Sample) → q38 (q51.run (q55.run i))) (q57 : Rep q55.stage x q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q6 _ q40 _ (fun i => q38 (q51.run (q55.run i))) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx (Rep.reidx q39 q51) q55) :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * Param.L u ^ 2 :)) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q55.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q28) q36) q51) q55)) :); have q60 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q19 _ (fun i => upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run i))))) * (s * Param.L u ^ 2)) :) (@Transfer.Prog.models_empty q55.stage) q59 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i => Fin (upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run i))))) * (s * Param.L u ^ 2))) :) q58 q61 :);
        have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q62 :); have q152 := (fun (q64 : Reidx q55.stage) (q65 : ((i : ShelfModel.Sample) → Port (q38 (q51.run (q55.run (q64.run i)))) (Fin (upDy (Nat.cast (q2 (q28.run
        (q36.run (q51.run (q55.run (q64.run i)))))) * (s * Param.L u ^ 2)))) :)) (q66 : Rep q64.stage (probe W) q65) => have q67 := (Rep.reidx (Rep.reidx (Rep.reidx q39 q51) q55) q64 :); have q96 := (Rep.reidx (@Rep.reidx _ _ _ B _
        (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B q29 q30 q36) q51) q55) q64 :); have q151 := (fun (q68 : Reidx q64.stage) (q69 : (i : ShelfModel.Sample) → q38 (q51.run (q55.run (q64.run (q68.run i))))) (q70 : Rep q68.stage y q69) =>
        have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed (Grid q5)) _ (fun i => Grid q5) (@Transfer.Prog.models_empty q68.stage) (@Transfer.tr_std q68.stage Type (Grid q5)) :); have q82 := (Rep.reidx
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q28) q36) q51) q55) q64) q68 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q28.run (q36.run
        (q51.run (q55.run (q64.run (q68.run i))))))) (@Transfer.Prog.models_empty q68.stage) q82 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (Param.jScale u s i)) _ q83 :); have q85 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i_1 => upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run (q64.run (q68.run i_1))))))) * Param.jScale u s i)) (@Transfer.Prog.models_empty q68.stage) q84 :);
        have q86 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q13 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run (q64.run
        (q68.run i_1))))))) * Param.jScale u s i))) q81 q86 :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q16 _ (fun i_1 => Grid q5 × Fin (upDy
        (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run (q64.run (q68.run i_1))))))) * Param.jScale u s i))) (@Transfer.Prog.models_empty q68.stage) q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q19 _ (fun i =>
        upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run (q64.run (q68.run i))))))) * (s * Param.L u ^ 2)) :) (@Transfer.Prog.models_empty q68.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4
        (s * Param.L u ^ 2 :)) _ q83) :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i => Fin (upDy (Nat.cast (q2 (q28.run (q36.run
        (q51.run (q55.run (q64.run (q68.run i))))))) * (s * Param.L u ^ 2))) :) q89 q91 :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q71 _
        (fun i_1 => (Grid q5 × Fin (upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run (q64.run (q68.run i_1))))))) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run (q64.run
        (q68.run i_1))))))) * (s * Param.L u ^ 2))) :) (@Transfer.Prog.models_empty q68.stage) q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q71 _ (fun i_1 => (Grid q5 × Fin (upDy (Nat.cast (q2 (q28.run (q36.run
        (q51.run (q55.run (q64.run (q68.run i_1))))))) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run (q64.run (q68.run i_1))))))) * (s * Param.L u ^ 2))) :) q94 q93 :);
        have q97 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 (ActData.script D).K) (HMatrix q71 q71 (ActData.script D).K) _ B _ (fun i => q29 (q36.run (q51.run (q55.run (q64.run (q68.run i)))))) q95 (Rep.reidx q96 q68) :);
        have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q40 _ (fun i => q38 (q51.run (q55.run (q64.run (q68.run i))))) (@Transfer.Prog.models_empty q68.stage) (Rep.reidx q67 q68) :); have q99 := (Transfer.Prog.models_push _
        (fun ρ => Type) q6 _ q16 _ (fun i_1 => Grid q5 × Fin (upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run (q64.run (q68.run i_1))))))) * Param.jScale u s i))) q98 q88 :); have q100 := (Rep.reidx (@Rep.reidx _ q54 _ _ _
        (@Rep.reidx _ q54 _ _ q52 q53 q55) q64) q68 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q54 _ (station W i) _ (fun i => q52 (q55.run (q64.run (q68.run i)))) q99 q100 :);
        have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q40 q16 (station W i)) _ q101 :); have q103 := (@Transfer.Prog.models_push q68.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q40 q16)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q40) q16) q72 (fun i_1 => ⟨⟨PUnit.unit, q38 (q51.run (q55.run (q64.run
        (q68.run i_1))))⟩, Grid q5 × Fin (upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run (q64.run (q68.run i_1))))))) * Param.jScale u s i))⟩) (fun i_1 => (q52 (q55.run (q64.run (q68.run i_1)))).get) q99 q102 :);
        have q104 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q40 _ x _ (fun i => q56 (q64.run (q68.run i))) q103 (Rep.reidx (Rep.reidx q57 q64) q68) :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q40 q16 q72 x) _ q104 :); have q106 := (@Transfer.Prog.models_push q68.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q16) q22) q73 ((fun i_1 => ⟨⟨PUnit.unit, Grid q5 × Fin (upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run (q64.run
        (q68.run i_1))))))) * Param.jScale u s i))⟩, Fin (upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run (q64.run (q68.run i_1))))))) * (s * Param.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :)
        (fun i_1 => (q52 (q55.run (q64.run (q68.run i_1)))).get (q56 (q64.run (q68.run i_1)))) q92 q105 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q40 q22 (probe W)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q6 _ q22 _ _ q98 q91) (@Rep.reidx _ _ _ _ q65 q66 q68)) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i => Fin (upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run
        (q64.run (q68.run i))))))) * (s * Param.L u ^ 2))) :) q98 q91 :); have q110 := (@Transfer.Prog.models_push q68.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q108 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q40) q22) q74 ((fun i => ⟨⟨PUnit.unit, q38 (q51.run (q55.run (q64.run (q68.run i))))⟩, Fin (upDy (Nat.cast (q2 (q28.run (q36.run (q51.run
        (q55.run (q64.run (q68.run i))))))) * (s * Param.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q65 (q68.run i)).get) q109 q107 :); have q111 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q40 _ x _ (fun i => q56 (q64.run (q68.run i))) q110 (Rep.reidx (Rep.reidx q57 q64) q68) :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q40 q22 q74 x) _ q111 :);
        have q113 := (@Transfer.Prog.models_push q68.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q22 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q16 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q16) q22) q73) q75 ((fun i_1 => ⟨⟨⟨PUnit.unit, Grid q5 × Fin (upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run
        (q64.run (q68.run i_1))))))) * Param.jScale u s i))⟩, Fin (upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run (q64.run (q68.run i_1))))))) * (s * Param.L u ^ 2)))⟩, (q52 (q55.run (q64.run (q68.run i_1)))).get (q56 (q64.run
        (q68.run i_1)))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)) :) (fun i => (q65 (q68.run i)).get (q56 (q64.run (q68.run i)))) q106 q112 :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ipair._proof_1 q16 q22 q73 q75) _ q113 :); have q115 := (@Transfer.Prog.models_push q68.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActData.script D).K) (fun ρ => ρ.1.1.2) q71 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (ActData.script D).K) (HMatrix q71 q71 (ActData.script D).K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q6 Transfer.Prog.empty q71) q71) B) q76 ((fun i_1 => ⟨⟨⟨PUnit.unit, (Grid q5 × Fin (upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run (q64.run (q68.run i_1))))))) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q28.run
        (q36.run (q51.run (q55.run (q64.run (q68.run i_1))))))) * (s * Param.L u ^ 2)))⟩, (Grid q5 × Fin (upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run (q64.run (q68.run i_1))))))) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2
        (q28.run (q36.run (q51.run (q55.run (q64.run (q68.run i_1))))))) * (s * Param.L u ^ 2)))⟩, q29 (q36.run (q51.run (q55.run (q64.run
        (q68.run i_1)))))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActData.script D).K)) :) (fun i_1 => ((q52 (q55.run (q64.run (q68.run i_1)))).get (q56 (q64.run (q68.run i_1))), (q65
        (q68.run i_1)).get (q56 (q64.run (q68.run i_1))))) q97 q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q40 _ y _ q69 q103 q70 :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q40 q16 q72 y) _ q116 :); have q118 := (@Transfer.Prog.models_push q68.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q16) q22) q77 ((fun i_1 => ⟨⟨PUnit.unit, Grid q5 × Fin (upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run (q64.run
        (q68.run i_1))))))) * Param.jScale u s i))⟩, Fin (upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run (q64.run (q68.run i_1))))))) * (s * Param.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :)
        (fun i_1 => (q52 (q55.run (q64.run (q68.run i_1)))).get (q69 i_1)) q92 q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q40 _ y _ q69 q110 q70 :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q40 q22 q74 y) _ q119 :); have q121 := (@Transfer.Prog.models_push q68.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q22 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q16) q22) q77) q78 ((fun i_1 => ⟨⟨⟨PUnit.unit, Grid q5 × Fin (upDy (Nat.cast
        (q2 (q28.run (q36.run (q51.run (q55.run (q64.run (q68.run i_1))))))) * Param.jScale u s i))⟩, Fin (upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run (q64.run (q68.run i_1))))))) * (s * Param.L u ^ 2)))⟩, (q52 (q55.run (q64.run
        (q68.run i_1)))).get (q69 i_1)⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)) :) (fun i => (q65 (q68.run i)).get (q69 i)) q118 q120 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ipair._proof_1 q16 q22 q77 q78) _ q121 :); have q123 := (@Transfer.Prog.models_push q68.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActData.script D).K) × ρ.1.1.2) (fun ρ => ρ.1.1.2) q71
        (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActData.script D).K) (fun ρ => ρ.1.1.2) q71 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2
        (ActData.script D).K) (HMatrix q71 q71 (ActData.script D).K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q71) q71) B) q76) q79 ((fun i_1 =>
        ⟨⟨⟨⟨PUnit.unit, (Grid q5 × Fin (upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run (q64.run (q68.run i_1))))))) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run (q64.run
        (q68.run i_1))))))) * (s * Param.L u ^ 2)))⟩, (Grid q5 × Fin (upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run (q64.run (q68.run i_1))))))) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run
        (q64.run (q68.run i_1))))))) * (s * Param.L u ^ 2)))⟩, q29 (q36.run (q51.run (q55.run (q64.run (q68.run i_1)))))⟩, ((q52 (q55.run (q64.run (q68.run i_1)))).get (q56 (q64.run (q68.run i_1))), (q65 (q68.run i_1)).get (q56 (q64.run
        (q68.run i_1))))⟩ : (ShelfModel.Sample → (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActData.script D).K) × ρ.1.1.2)) :) (fun i_1 => ((q52 (q55.run (q64.run (q68.run i_1)))).get (q69 i_1), (q65
        (q68.run i_1)).get (q69 i_1))) q115 q122 :); have q124 := (@Transfer.tr_std q68.stage ((ActData.script D).K) 0 :); have q125 := (Transfer.tr_eq _ _ (HMatrix.entry B q76 q79) _ _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q80 _ q123) q124 :); have q149 := (fun (q126 : Reidx q68.stage) (q127 : ∀ (i_1 : ShelfModel.Sample), ¬q29 (q36.run (q51.run (q55.run (q64.run (q68.run (q126.run i_1)))))) ((q52 (q55.run (q64.run
        (q68.run (q126.run i_1))))).get (q56 (q64.run (q68.run (q126.run i_1)))), (q65 (q68.run (q126.run i_1))).get (q56 (q64.run (q68.run (q126.run i_1))))) ((q52 (q55.run (q64.run (q68.run (q126.run i_1))))).get (q69
        (q126.run i_1)), (q65 (q68.run (q126.run i_1))).get (q69 (q126.run i_1))) = 0) => have q128 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q19 _ (fun i => upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run (q64.run
        (q68.run (q126.run i)))))))) * (s * Param.L u ^ 2)) :) (@Transfer.Prog.models_empty q126.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (s * Param.L u ^ 2 :)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
        (@Transfer.Prog.models_empty q126.stage) (@Rep.reidx _ _ _ _ _ q82 q126))) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q40 _ (fun i => q38 (q51.run (q55.run (q64.run (q68.run (q126.run i))))))
        (@Transfer.Prog.models_empty q126.stage) (@Rep.reidx _ q6 _ _ _ (Rep.reidx q67 q68) q126) :); have q130 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q128 :); have q131 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q6 _ q22 _ (fun i => Fin (upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run (q64.run (q68.run (q126.run i)))))))) * (s * Param.L u ^ 2))) :) q129 q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 ρ.2) (HP q40 q22) _ (probe W) _ (fun i => q65 (q68.run (q126.run i))) q131 (Rep.reidx (@Rep.reidx _ _ _ _ q65 q66 q68) q126) :); have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q40 q22
        (probe W)) _ q132 :); have q134 := (@Transfer.Prog.models_push q126.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q108 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q40) q22) q74 ((fun i => ⟨⟨PUnit.unit, q38 (q51.run (q55.run (q64.run (q68.run (q126.run i)))))⟩, Fin (upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run
        (q64.run (q68.run (q126.run i)))))))) * (s * Param.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q65 (q68.run (q126.run i))).get) q131 q133 :); have q135 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) q40 _ x _ (fun i => q56 (q64.run (q68.run (q126.run i)))) q134 (@Rep.reidx _ _ _ x _ (Rep.reidx (Rep.reidx q57 q64) q68) q126) :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q40 q22 q74 x) _ q135 :); have q137 := (@Transfer.Prog.models_push q126.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin q19) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q19) q75
        ((fun i => ⟨PUnit.unit, upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run (q64.run (q68.run (q126.run i)))))))) * (s * Param.L u ^ 2))⟩ : (ShelfModel.Sample → (_ : PUnit.{1}) × ℕ)) :) (fun i => (q65 (q68.run (q126.run i))).get
        (q56 (q64.run (q68.run (q126.run i))))) q128 q136 :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q19 q75) _ q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q75) _ (fun i => ((q65
        (q68.run (q126.run i))).get (q56 (q64.run (q68.run (q126.run i))))).val) (@Transfer.Prog.models_empty q126.stage) q138 :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q40 q22 q74 y) _
        (@Transfer.Prog.models_push _ _ _ q40 _ y _ _ q134 (@Rep.reidx _ _ _ y q69 q70 q126)) :); have q141 := (@Transfer.Prog.models_push q126.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin q19)
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q19) q78 ((fun i => ⟨PUnit.unit, upDy (Nat.cast (q2 (q28.run (q36.run (q51.run (q55.run (q64.run (q68.run
        (q126.run i)))))))) * (s * Param.L u ^ 2))⟩ : (ShelfModel.Sample → (_ : PUnit.{1}) × ℕ)) :) (fun i => (q65 (q68.run (q126.run i))).get (q69 (q126.run i))) q128 q140 :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hval._proof_1 q19 q78) _ q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q78) _ (fun i => ((q65 (q68.run (q126.run i))).get (q69 (q126.run i))).val) q139 q142 :);
        have q144 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q143 :); have q147 := (fun (q145 : ShelfModel.Sample) => have q146 := (q37 (q51.run (q55.run (q64.run (q68.run (q126.run q145))))) :); (q0 _ q146 _ _ _ _ _
        (q127 q145) :) :); (Transfer.doneBase q126.stage _ (Transfer.finish _ _ q144 q147) :) :); (Transfer.dischargeProof _ _ _ k _ (Transfer.tr_not _ _ q125) q149 :) :); (Transfer.discharge _ _ _ _ _ q67 q151 :) :);
        (Transfer.discharge _ _ (HP q40 q22) _ _ q63 q152 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q39 q51) q153 :) :); (Transfer.discharge _ _ q54 _ _ q50 q155 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36.stage
        (Type 1) Type) q156 :) :); (Transfer.dischargeProof _ _ _ hb _ q35 q158 :) :); (Transfer.discharge _ _ (LeafOp D s i) _ _ q27 q159 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q161 :)
      exact Transfer.doneClose _ _ q163); clear B hb x y h k; intro capture B hb capture capture x capture y k)
  exact (hb _ _ k).2

end Workshop
end OAI.NumberTheory.ShaFiniteness.Jets
