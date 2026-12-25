-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Rebase.Bind
public import OAI.NumberTheory.RankCircuits.Rectangle.Fare

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

theorem Params.pass_power (z : Params) {x y} (hx : z.Width x) (hy : z.Width y)
    {p} {e : ℕˢ} (h : x + z.fare p e ≤ₐ[z.sharp.v] y) : z.Pass x y (z.powMat p e) :=
  ⟨hx,hy,z.ok_powMat p e,by (set_option backward.isDefEq.respectTransparency false in
                             let q2 := z.toSettings
                             let q3 := x + ht z (powMat z p (hnatCast e)) - y
                             let q4 := max q3 0
                             have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                             let q7 := Tropic.Op.sub q6 q4 (Tropic.Step.zero q6)
                             let q8 := Tropic.Step.one q6
                             let q9 : (Tropic.Basis q6) := { base := 31, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Tropic.Step.zero q6) (Tropic.fork q6 2 (fun h => q4) fun h => max
                                                               (x + fare z p (hnatCast e) - y) 0)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q8) fun h => x) (Tropic.fork q6 6 (fun h => ht z (powMat z p (hnatCast e))) fun h => x + ht z
                                                               (powMat z p (hnatCast e))))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q3) fun h => y) (Tropic.fork q6 10 (fun h => Tropic.Op.sub q6 q4 q3) fun h =>
                               hintCast (hnatCast e) * HPrime.log p / hnatCast q2.n)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => x + fare z p (hnatCast e)) fun h => x + fare z p (hnatCast e) - y) (Tropic.fork q6 14 (fun h =>
                               Tropic.Op.sub q6 (max (x + fare z p (hnatCast e) - y) 0) (x + fare z p (hnatCast e) - y)) fun h => Tropic.Op.sub q6 (ht z (powMat z p (hnatCast e))) (hintCast (hnatCast e) * HPrime.log p / hnatCast q2.n)))) }
                             have q10 := Tropic.spot_intro q6 q9 1 (Tropic.Step.zero q6) 31 rfl rfl
                             have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q9 0 q7 31 rfl rfl) _ _ q10 _ _ (Tropic.spot_intro q6 q9 2 q4 31 rfl rfl) (Tropic.Op.subRow q6 q4 (Tropic.Step.zero q6))
                             have q12 := Tropic.Lin.ofZero _ _ false q4 _ (Tropic.Lin.rzNeg _ _ _ q11)
                             let q14 := Tropic.Step.two q6
                             have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q9 x _ (@Tropic.spot_intro q6 q9 5 x 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q9 6 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q9 7 _ 31 rfl rfl) rfl) _
                               (@Tropic.Lin.rzNeg q6 q9 _ (@Tropic.Lin.radd q6 q9 q3 _ (@Tropic.spot_intro q6 q9 8 q3 31 rfl rfl) y _ (@Tropic.spot_intro q6 q9 9 y 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q9 7 _ 31 rfl rfl)
                               (@Tropic.Op.subRow q6 _ y)))
                             have q17 := Tropic.Lin.rzPlus _ _ _ q16 _ (@Tropic.Lin.rzPlus q6 q9 _ (@Tropic.Lin.radd q6 q9 _ _ (@Tropic.spot_intro q6 q9 10 _ 31 rfl rfl) q3 _ (@Tropic.spot_intro q6 q9 8 q3 31 rfl rfl) q4 _
                               (Tropic.spot_intro q6 q9 2 q4 31 rfl rfl) (@Tropic.Op.subRow q6 q4 q3)) _ (Tropic.Lin.rzNeg _ _ _ q11))
                             have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q9 _ (@Tropic.Lin.radd q6 q9 x _ (@Tropic.spot_intro q6 q9 5 x 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q9 11 _ 31 rfl rfl) _ _
                               (@Tropic.spot_intro q6 q9 12 _ 31 rfl rfl) rfl)) _ (@Tropic.Lin.radd q6 q9 _ _ (@Tropic.spot_intro q6 q9 13 _ 31 rfl rfl) y _ (@Tropic.spot_intro q6 q9 9 y 31 rfl rfl) _ _
                               (@Tropic.spot_intro q6 q9 12 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ y))
                             have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q9 _ (@Tropic.Lin.radd q6 q9 _ _ (@Tropic.spot_intro q6 q9 14 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q9 13 _ 31 rfl rfl) _ _
                               (@Tropic.spot_intro q6 q9 3 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.radd q6 q9 _ _ (@Tropic.spot_intro q6 q9 15 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q9 11 _ 31 rfl rfl) _ _
                               (@Tropic.spot_intro q6 q9 6 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ _))
                             have q20 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
                             have q21 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                             have q22 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ q10 (Tropic.Step.of_zero _ _ false q21)
                             have q29 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q2.bar q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                             have q30 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q8 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q29)
                             have q38 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q6 q9 14 _ 31 rfl rfl) (@Tropic.Op.maxX q6 _ _)
                             have q39 := Tropic.spot_intro q6 q9 15 (Tropic.Op.sub q6 (ht z (powMat z p (hnatCast e))) (hintCast (hnatCast e) * HPrime.log p / hnatCast q2.n)) 31 rfl rfl
                             have q40 := @Iff.mp (ht z (powMat z p (hnatCast e)) ≤ fare z p (hnatCast e)) (Tropic.Good q6 true true (Tropic.Op.sub q6 (ht z (powMat z p (hnatCast e))) (hintCast (hnatCast e) * HPrime.log p / hnatCast q2.n)))
                               (@Tropic.Op.leSub q6 _ _) (ht_powMat z p e)
                             have q41 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 14)) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q39 q40)
                             have q62 := fun (q1 : ¬AlmostLE (Scale.v q2.sharp) (x + ht z (powMat z p (hnatCast e))) y) => have q28 := (fun (q27 : ¬Tropic.Cmp q6 (Scale.v q2.sharp) q8 q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :);
                               have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q30 :); have q33 := (fun (q23 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q4 q3)) => have q24 := (Tropic.Op.maxComp q6 q3
                               (Tropic.Step.zero q6) q23 :); have q25 := (Tropic.Lin.ofGood _ _ false q4 false _ _ (Tropic.spot_intro q6 q9 0 q7 31 rfl rfl) q24 :); have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 1))
                               (Tropic.Lin.ofGood _ _ false q4 false _ _ q10 rfl) (Tropic.Pack.spot (Nat.pow 31 0)) q25 :); (Tropic.Lin.finish q6 q9 false q4 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q6 q9 2 q4 31 rfl rfl)
                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q26) 0 (@Tropic.checked q6 q9 _ 31 rfl rfl) q31 :) :);
                               have q34 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q33) :); have q35 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q6 q9 10 _ 31 rfl rfl) q34 :);
                               have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 1)) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _
                               (Tropic.Lin.ofZero _ _ true q7 _ q20) _ q36 :); have q48 := (fun (q43 : Tropic.Good q6 true true q7) => have q44 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxY q6 q3 (Tropic.Step.zero q6)) q43 :);
                               have q45 := (Tropic.Lin.ofGood _ _ false q4 false _ _ (Tropic.spot_intro q6 q9 0 q7 31 rfl rfl) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 1))
                               (Tropic.Lin.ofGood _ _ false q4 false _ _ q10 rfl) (Tropic.Pack.spot (Nat.pow 31 0)) q45 :); (Tropic.Lin.finish q6 q9 false q4 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q6 q9 2 q4 31 rfl rfl)
                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q46) 0 (@Tropic.checked q6 q9 _ 31 rfl rfl) q31 :) :); have q50 := (fun
                               (q15 : ¬Tropic.Promo q6 true q7 (max (x + fare z p (hnatCast e) - y) 0)) => have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) (@Tropic.Lin.ofNotPromo q6 q9 q7 _ _ _
                               (@Tropic.spot_intro q6 q9 3 _ 31 rfl rfl) q15) _ q41 :); (Tropic.Lin.finish q6 q9 true q7 true (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.spot_intro q6 q9 0 q7 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 31 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))))))
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.swap
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 31 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))))))
                               (Tropic.Lin.plus _ _ _ _ _ q37 _ q42) 0 (@Tropic.checked q6 q9 _ 31 rfl rfl) q48 :) :); have q51 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q50) :); have q54 := (fun
                               (q52 : Tropic.Good q6 false false q7) => Tropic.Lin.finish q6 q9 false q4 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q6 q9 2 q4 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1))
                               (Tropic.Pack.spot (Nat.pow 31 0)))) (@Tropic.Lin.plus q6 q9 _ q4 _ q12 _ (@Tropic.Lin.plus q6 q9 _ q4 _ (Tropic.Lin.ofGood _ _ false q4 false _ _ q10 rfl) _ (@Tropic.Lin.ofGood q6 q9 _ q4 _ q7 _
                               (Tropic.spot_intro q6 q9 0 q7 31 rfl rfl) q52))) 0 (@Tropic.checked q6 q9 _ 31 rfl rfl) q31 :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q9 4 q8 31 rfl rfl) _ _
                               (Tropic.spot_intro q6 q9 2 q4 31 rfl rfl) (Classical.byContradiction q28) q30 (Tropic.Mag.rootMark q6 (Scale.v q2.sharp)) :); have q58 := (fun (q13 : Tropic.Cmp q6 q14 q4 q7) =>
                               have q56 := (Tropic.Mag.plus _ _ _ _ q55 _ (@Tropic.Mag.plus q6 q9 _ _ (@Tropic.Mag.weak q6 q9 _ q14 q7 _ (Tropic.spot_intro q6 q9 0 q7 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q9 3 _ 31 rfl rfl) q51 q54
                               (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q9 _ q14 q4 _ (Tropic.spot_intro q6 q9 2 q4 31 rfl rfl) q7 _ (Tropic.spot_intro q6 q9 0 q7 31 rfl rfl) q13 q31 (@Tropic.Mag.twoMark q6 _))) :);
                               have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q9 3 _ 31 rfl rfl) _ _ (Tropic.spot_intro q6 q9 4 q8 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) (Tropic.Step.cmp_link _ q14 _ _ q51 q54) _ q56
                               (@Tropic.checked q6 q9 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q57 :) :); have q59 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q9 0 q7 31 rfl rfl) q58 :);
                               have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Lin.ofGood _ _ false q4 false _ _ q10 rfl) (Tropic.Pack.spot (Nat.pow 31 0)) q59 :);
                               (Tropic.Lin.finish q6 q9 false q4 false (Tropic.Pack.spot (Nat.pow 31 2)) (@Tropic.spot_intro _ _ 2 _ 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.spot (Nat.pow 31 0))))
                                  (Tropic.Lin.plus _ _ _ _ _ q12 _ q60) 0 (@Tropic.checked q6 q9 _ 31 rfl rfl) q31 :)
                             exact Classical.byContradiction q62)⟩

namespace Plates
variable {plain : Bool} (z : Plates plain) [SectionPage z]
variable {x y : ℝˢ} {p : HPrime} {e : ℕˢ}

theorem vx_power_inj (hx : z.Width x) (hy : z.Width y)
    (h : x + z.fare p e ≤ₐ[z.sharp.v] y) :
    (z.vx x y (z.powMat p e)).Injective := by
  rw [z.powMat_ofNat]
  refine z.vx_nat_inj hx hy ?_ (by rwa [z.logSize_power])
  (suffices q0 : ∀ {x11 : Nat.Primes}, ∀ {x12 : ℕ}, @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (x11.val ^ x12) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q7 := @instPowHy._proof_1 ℕ ℕ NPow.toPow (HPrime.nat p) e
      have q21 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q19 := (fun
        (q2 : ShelfModel.Sample → Nat.Primes) (q3 : Rep q1 p q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
        (HPrime.nat._proof_1 p) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q2 i).val) (@Transfer.Prog.models_empty q1) q9 :); have q17 := (fun (q4 : ShelfModel.Sample → ℕ)
        (q5 : Rep q1 e q4) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ e _ q4 q10 q5 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p ^ e :) _ (fun i => (q2 i).val ^ q4 i :) q6
        (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q11) :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q12 :); have q15 := (fun (q14 : ShelfModel.Sample) => @q0 (q2 q14) (q4 q14) :); (Transfer.doneBase q1 _
        (Transfer.finish _ _ q13 q15) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q19 :)
      exact Transfer.doneClose _ _ q21); clear p e vx_power_inj h; intro p e)
  exact pow_pos p.property.pos _

theorem vy_power_inj (hp : z.Has p) (hx : z.Width x) (hy : z.Width y)
    (h : x + z.fare p e ≤ₐ[z.sharp.v] y) :
    (z.vy p x y (z.powMat p e)).Injective :=
  z.vy_inj hp (z.pass_power hx hy h) (z.vx_power_inj hx hy h)

end Plates

open OAI.NumberTheory.RankCircuits.HX.Obj

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
variable {p : HPrime} (hp : z.Has p)
include u hp

theorem cut_split {x y w} (hx : z.Width x) (hy : z.Width y) (hw : z.Width w)
    (h : x + y =ₐ[z.sharp.v] w) {e : ℕˢ} (he : x =ₐ[z.sharp.v] z.fare p e) :
    (z.cut p w x).image (z.bind U p w) = z.bind U p x ∧
      z.bind U p w ⊓ (z.cut p w x).ker =
        (z.vy p y w (z.powMat p e)).image (z.bind U p y) := by
  have l : x ≤ₐ[z.sharp.v] w := by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 := z.toSettings
                                    let q3 := Scale.v q2.sharp
                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                    let q6 := max (x - w) 0
                                    let q7 := Tropic.Op.sub q5 q6 (x - w)
                                    let q8 := Tropic.Op.sub q5 q6 (Tropic.Step.zero q5)
                                    let q9 := x + y - w
                                    let q10 := Tropic.Step.one q5
                                    let q11 : (Tropic.Basis q5) := { base := 21, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => x - w) fun h => w) (Tropic.fork q5 2 (fun h => x) (Tropic.fork q5 3 (fun h => q7)
                                                                       fun h => q6))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q8) (Tropic.fork q5 6 (fun h => Tropic.Step.zero q5) fun h => y)) (Tropic.fork q5 8 (fun h => x + y)
                                      (Tropic.fork q5 9 (fun h => q9) fun h => q10))) }
                                    have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 0 (x - w) 21 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 w 21 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 x 21 rfl rfl) (Tropic.Op.subRow q5 x w)
                                    have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 3 q7 21 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 (x - w) 21 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 q6 21 rfl rfl) (Tropic.Op.subRow q5 q6
                                      (x - w))
                                    have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q13
                                    have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 9 q9 21 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 w 21 rfl rfl) _ _ (Tropic.spot_intro q5 q11 8 (x + y) 21 rfl rfl) (Tropic.Op.subRow q5
                                      (x + y) w)
                                    have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 x _ (Tropic.spot_intro q5 q11 2 x 21 rfl rfl) y _ (@Tropic.spot_intro q5 q11 7 y 21 rfl rfl) _ _
                                      (@Tropic.spot_intro q5 q11 8 _ 21 rfl rfl) rfl)) _ q15
                                    have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q8 _ (@Tropic.spot_intro q5 q11 5 q8 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 6 _ 21 rfl rfl) q6 _
                                      (Tropic.spot_intro q5 q11 4 q6 21 rfl rfl) (@Tropic.Op.subRow q5 q6 _))) _ q16
                                    have q18 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q17)
                                    have q19 := Tropic.spot_intro q5 q11 6 (Tropic.Step.zero q5) 21 rfl rfl
                                    have q20 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
                                    have q21 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ q19 (Tropic.Step.of_zero _ _ false q20)
                                    have q22 := Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.spot (Nat.pow 21 6)) q21
                                    have q24 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q8 _ (@Tropic.spot_intro q5 q11 5 q8 21 rfl rfl) _ _ q19 q6 _ (Tropic.spot_intro q5 q11 4 q6 21 rfl rfl)
                                      (@Tropic.Op.subRow q5 q6 _)))
                                    let q30 := q2.bar
                                    have q31 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q30 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                    have q32 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q30 q10 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q31)
                                    have q38 := Tropic.Lin.ofGood _ _ true q8 false _ _ (Tropic.spot_intro q5 q11 7 y 21 rfl rfl) (@And.left _ _ hy)
                                    let q43 := Tropic.Step.two q5
                                    have q44 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzPlus q5 q11 _ (@Tropic.Lin.rzPlus q5 q11 _ q12 _ (@Tropic.Lin.rzNeg q5 q11 _ q13)) _ (@Tropic.Lin.rzPlus q5 q11 _ (@Tropic.Lin.radd q5 q11 x _
                                      (Tropic.spot_intro q5 q11 2 x 21 rfl rfl) y _ (Tropic.spot_intro q5 q11 7 y 21 rfl rfl) _ _ (Tropic.spot_intro q5 q11 8 (x + y) 21 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg q5 q11 _ q15)))
                                    have q54 := Tropic.Lin.ofGood _ _ true y false _ _ (Tropic.spot_intro q5 q11 5 q8 21 rfl rfl) (Tropic.Op.maxY q5 (x - w) (Tropic.Step.zero q5))
                                    have q58 := Tropic.Lin.ofGood _ _ _ y _ _ _ q19 (Tropic.Step.of_zero _ _ false q20)
                                    have q59 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q11 _ y _ (Tropic.Lin.rzPlus _ _ _ q14 _ q17)) (Tropic.Pack.spot (Nat.pow 21 6)) q58
                                    have q89 := fun (q1 : ¬AlmostLE q3 x w) => have q29 := (fun (q28 : ¬Tropic.Cmp q5 q3 q10 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q28) :); have q33 := (Tropic.Step.cmp_link _ _ _ _
                                      (Classical.byContradiction q29) q32 :); have q35 := (fun (q23 : ¬Tropic.Good q5 false false q7) => have q25 := (Tropic.Op.maxComp q5 (x - w) (Tropic.Step.zero q5) q23 :);
                                      have q26 := (Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q5 q11 5 q8 21 rfl rfl) q25 :); have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 6))
                                      (Tropic.Lin.ofGood _ _ false q6 false _ _ q19 rfl) (Tropic.Pack.spot (Nat.pow 21 5)) q26 :); (Tropic.Lin.finish q5 q11 false q6 false (Tropic.Pack.spot (Nat.pow 21 4))
                                      (Tropic.spot_intro q5 q11 4 q6 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q27) 0
                                      (@Tropic.checked q5 q11 _ 21 rfl rfl) q33 :) :); have q36 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q35) :); have q37 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _
                                      (Tropic.spot_intro q5 q11 3 q7 21 rfl rfl) q36 :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 10 q10 21 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 q6 21 rfl rfl)
                                      (Classical.byContradiction q29) q32 (Tropic.Mag.rootMark q5 q3) :); have q47 := (fun (q45 : Tropic.Cmp q5 q43 q6 q7) => Tropic.Step.cmp_link _ _ _ _ q45 q33 (Classical.byContradiction q35) :);
                                      have q48 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q11 3 q7 21 rfl rfl) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ _ q44 (Tropic.Pack.spot (Nat.pow 21 3)) q48 :);
                                      have q53 := (Tropic.Lin.ofGood _ _ _ y _ _ _ (Tropic.spot_intro q5 q11 3 q7 21 rfl rfl) q36 :); have q76 := (fun (q40 : ¬Tropic.Good q5 false false q9) => have q68 := (fun
                                      (q50 : Tropic.Cmp q5 q43 q6 y) => have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 4 q6 21 rfl rfl) _ _ (Tropic.spot_intro q5 q11 7 y 21 rfl rfl) q50 q33 (Tropic.Mag.twoMark q5 q3) :);
                                      have q62 := (fun (q60 : Tropic.Good q5 true true y) => have q61 := (Tropic.Step.sign_zero q5 y (@And.left _ _ hy) q60 :); (Tropic.Step.cmp_link _ _ _ _ q50 q33 q61 :) :); have q64 := (fun
                                      (q52 : ¬Tropic.Cmp q5 q43 y q9) => have q55 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q11 9 q9 21 rfl rfl) q52 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                      (Nat.pow 21 5)) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q55 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q53 _ q56 :);
                                      (Tropic.Lin.finish q5 q11 true y true (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.spot_intro q5 q11 7 y 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))))) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 21 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q57) 0
                                      (@Tropic.checked q5 q11 _ 21 rfl rfl) q62 :) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 7 y 21 rfl rfl) _ _ (Tropic.spot_intro q5 q11 9 q9 21 rfl rfl)
                                      (Classical.byContradiction q64) (Tropic.Step.cmp_link _ _ _ _ q50 q33) (Tropic.Mag.twoMark q5 q3) :); have q66 := (Tropic.Mag.plus _ _ _ _ q41 _ (Tropic.Mag.plus _ _ _ _ q51 _ q65) :);
                                      have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 9 q9 21 rfl rfl) _ _ (Tropic.spot_intro q5 q11 10 q10 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q40 _ q66
                                      (@Tropic.checked q5 q11 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q67 :) :); have q69 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q11 7 y 21 rfl rfl) q68 :); have q73 := (fun
                                      (q42 : ¬Tropic.Cmp q5 q43 q6 q9) => have q70 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q11 9 q9 21 rfl rfl) q42 :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 21 7))) q69 (Tropic.Pack.spot (Nat.pow 21 9)) q70 :); (Tropic.Lin.finish q5 q11 false q6 false (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.spot_intro q5 q11 4 q6 21 rfl rfl)
                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 21 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))
                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))))) (Tropic.Pack.spot
                                      (Nat.pow 21 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q71) 0
                                      (@Tropic.checked q5 q11 _ 21 rfl rfl) q33 :) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 4 q6 21 rfl rfl) _ _ (Tropic.spot_intro q5 q11 9 q9 21 rfl rfl)
                                      (Classical.byContradiction q73) q33 (Tropic.Mag.twoMark q5 q3) :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 9 q9 21 rfl rfl) _ _
                                      (Tropic.spot_intro q5 q11 10 q10 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q40 _ (Tropic.Mag.plus _ _ _ _ q41 _ q74) (@Tropic.checked q5 q11 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q75 :) :);
                                      have q77 := (Tropic.Step.of_zero q5 q9 true (Classical.byContradiction q76) :); have q78 := (fun (q39 : Tropic.Promo q5 true q8 q9) => Tropic.Step.promo_sign _ _ _ _ q39 q77 :);
                                      have q79 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q11 9 q9 21 rfl rfl) q78 :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 7)) q38 (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 21 9))) q79 :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q37 _ q80 :); have q87 := (fun (q82 : Tropic.Good q5 true true q8) =>
                                      have q83 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q5 (x - w) (Tropic.Step.zero q5)) q82 :); have q84 := (Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q5 q11 5 q8 21 rfl rfl) q83 :);
                                      have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Lin.ofGood _ _ false q6 false _ _ q19 rfl) (Tropic.Pack.spot (Nat.pow 21 5)) q84 :);
                                      (Tropic.Lin.finish q5 q11 false q6 false (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.spot_intro q5 q11 4 q6 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot
                                      (Nat.pow 21 5)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q85) 0 (@Tropic.checked q5 q11 _ 21 rfl rfl) q33 :) :);
                                      (Tropic.Lin.finish q5 q11 true q8 true (Tropic.Pack.spot (Nat.pow 21 5)) (@Tropic.spot_intro _ _ 5 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9))
                                         (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))))) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q81) 0 (@Tropic.checked q5 q11 _ 21 rfl rfl) q87 :)
                                    exact Classical.byContradiction q89)
  have r : y + z.fare p e ≤ₐ[z.sharp.v] w := by (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 := z.toSettings
                                                 let q3 := Scale.v q2.sharp
                                                 let q4 := Params.fare z.toParams p (hnatCast e)
                                                 let q5 := y + q4
                                                 have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                 let q9 := Tropic.Step.two q8
                                                 let q10 := q5 - w
                                                 let q11 := max q10 0
                                                 let q12 := Tropic.Step.one q8
                                                 let q13 := Tropic.Op.sub q8 q11 q10
                                                 let q14 : (Tropic.Basis q8) := { base := 23, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => x + y - w) (Tropic.fork q8 1 (fun h => q12) fun h => q11)) (Tropic.fork q8 4
                                                                                    (Tropic.fork q8 3 (fun h => y) fun h => hintCast (hnatCast e) * HPrime.log p / hnatCast q2.n) (Tropic.fork q8 5 (fun h => q5) fun h => q10)))
                                                                                    (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => w) (Tropic.fork q8 8 (fun h => q13) fun h => x)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => x + y)
                                                   fun h => x - q4) (Tropic.fork q8 12 (fun h => Tropic.Op.sub q8 q11 (Tropic.Step.zero q8)) fun h => Tropic.Step.zero q8))) }
                                                 have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q14 6 q10 23 rfl rfl) _ _ (Tropic.spot_intro q8 q14 7 w 23 rfl rfl) _ _ (Tropic.spot_intro q8 q14 5 q5 23 rfl rfl)
                                                   (Tropic.Op.subRow q8 q5 w)
                                                 have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q14 8 q13 23 rfl rfl) _ _ (Tropic.spot_intro q8 q14 6 q10 23 rfl rfl) _ _ (Tropic.spot_intro q8 q14 2 q11 23 rfl rfl)
                                                   (Tropic.Op.subRow q8 q11 q10)
                                                 have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
                                                 have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 _ y _ (@Tropic.spot_intro q8 _ 3 y 23 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 4 _ 23 rfl rfl) q5 _
                                                   (@Tropic.spot_intro q8 _ 5 q5 23 rfl rfl) rfl) _ q17
                                                 have q19 := Tropic.spot_intro q8 q14 0 (x + y - w) 23 rfl rfl
                                                 have q20 := Tropic.Lin.radd _ _ _ _ q19 _ _ (Tropic.spot_intro q8 q14 7 w 23 rfl rfl) _ _ (Tropic.spot_intro q8 q14 10 (x + y) 23 rfl rfl) (Tropic.Op.subRow q8 (x + y) w)
                                                 have q21 := Tropic.Lin.rzPlus _ _ _ q20 _ (@Tropic.Lin.rzNeg q8 q14 _ (@Tropic.Lin.radd q8 q14 _ _ (@Tropic.spot_intro q8 q14 11 _ 23 rfl rfl) _ _
                                                   (@Tropic.spot_intro q8 q14 4 _ 23 rfl rfl) x _ (@Tropic.spot_intro q8 q14 9 x 23 rfl rfl) (@Tropic.Op.subRow q8 x _)))
                                                 have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q14 _ (@Tropic.Lin.radd q8 q14 x _ (@Tropic.spot_intro q8 q14 9 x 23 rfl rfl) y _ (@Tropic.spot_intro q8 q14 3 y 23 rfl rfl) _ _
                                                   (@Tropic.spot_intro q8 q14 10 _ 23 rfl rfl) rfl)) _ q21
                                                 have q23 := Tropic.Lin.ofZero _ _ false q11 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q22)
                                                 let q27 := q2.bar
                                                 have q28 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.u) q27 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                 have q29 := Tropic.Step.cmp_link q8 (Scale.v q2.r) q27 q12 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q28)
                                                 have q32 := Tropic.spot_intro q8 q14 13 (Tropic.Step.zero q8) 23 rfl rfl
                                                 have q51 := @Iff.mp _ (¬Tropic.Cmp q8 q3 q12 (x + y - w)) (@Iff.refl _) h
                                                 have q54 := Tropic.checked q8 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
                                                 have q56 := fun (q1 : ¬AlmostLE q3 q5 w) => have q26 := (fun (q25 : ¬Tropic.Cmp q8 q3 q12 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :); have q30 := (Tropic.Step.cmp_link _ _ _ _
                                                   (Classical.byContradiction q26) q29 :); have q38 := (fun (q31 : ¬Tropic.Good q8 false false q13) => have q33 := (Tropic.Op.maxComp q8 q10 (Tropic.Step.zero q8) q31 :);
                                                   have q34 := (Tropic.Lin.ofGood _ _ false q11 true _ _ (@Tropic.spot_intro q8 q14 12 _ 23 rfl rfl) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 23 13))) (Tropic.Lin.ofGood _ _ false q11 true _ _ q32 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _
                                                   (@Tropic.Lin.ofZero q8 q14 _ q11 _ (@Tropic.Lin.radd q8 q14 _ _ (@Tropic.spot_intro q8 q14 12 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q14 13 _ 23 rfl rfl) q11 _
                                                   (Tropic.spot_intro q8 q14 2 q11 23 rfl rfl) (@Tropic.Op.subRow q8 q11 _))) _ q35 :); (Tropic.Lin.finish q8 q14 false q11 true (Tropic.Pack.spot (Nat.pow 23 2))
                                                   (Tropic.spot_intro q8 q14 2 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))) q36 0
                                                   (@Tropic.checked q8 q14 _ 23 rfl rfl) q30 :) :); have q40 := (fun (q24 : Tropic.Cmp q8 q9 q11 q13) => Tropic.Step.cmp_link _ _ _ _ q24 q30 (Classical.byContradiction q38) :);
                                                   have q41 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q14 8 q13 23 rfl rfl) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 23 8))) q41 :); have q45 := (fun (q43 : Tropic.Cmp q8 q9 q11 (x - q4)) => have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 q14 11 _ 23 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q14 1 q12 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) he) (@Tropic.Step.cmp_link q8 q9 q11 _ q43 q30) _ (@Tropic.Mag.plus q8 q14 q3 _ (@Tropic.Mag.weak q8 q14 q3 q3 q12 _
                                                   (Tropic.spot_intro q8 q14 1 q12 23 rfl rfl) q11 _ (Tropic.spot_intro q8 q14 2 q11 23 rfl rfl) (Classical.byContradiction q26) q29 (@Tropic.Mag.rootMark q8 q3)) _
                                                   (@Tropic.Mag.weak q8 q14 q3 q9 q11 _ (Tropic.spot_intro q8 q14 2 q11 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q14 11 _ 23 rfl rfl) q43 q30 (@Tropic.Mag.twoMark q8 q3)))
                                                   (@Tropic.checked q8 q14 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q44 :) :); have q46 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q8 q14 11 _ 23 rfl rfl) q45 :);
                                                   have q49 := (fun (q6 : ¬Tropic.Cmp q8 q9 q11 (x + y - w)) => have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))
                                                   (Tropic.Lin.ofSmall _ _ false _ true _ _ q19 q6) (Tropic.Pack.spot (Nat.pow 23 11)) q46 :); (Tropic.Lin.finish q8 q14 false q11 true (Tropic.Pack.spot (Nat.pow 23 2))
                                                   (@Tropic.spot_intro q8 _ 2 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3))
                                                   (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8))
                                                   (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q47) 0 (@Tropic.checked q8 q14 _ 23 rfl rfl) q30 :) :);
                                                   have q50 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q30 :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q14 1 q12 23 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q14 2 q11 23 rfl rfl) (Classical.byContradiction q26) q29 (Tropic.Mag.rootMark q8 q3) :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q14 2 q11 23 rfl rfl) _ _ q19 (Classical.byContradiction q49) q30 (Tropic.Mag.twoMark q8 q3) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _
                                                   (Tropic.spot_intro q8 q14 1 q12 23 rfl rfl) q51 q50 _ (Tropic.Mag.plus _ _ _ _ q52 _ q53) q54 :); (Tropic.Mag.finish _ _ q55 :)
                                                 exact Classical.byContradiction q56)
  have j := (z.cut p w x).image_mono (u.vy hp (hx.pass hw l))
  rw [← Hom.image_comp,z.cut_vy hp hx hw l,image_identity] at j
  have k : (z.vy p y w (z.powMat p e)).image (z.bind U p y) ≤ z.bind U p w ⊓ (z.cut p w x).ker := by
    apply le_inf (u.vy hp (z.pass_power hy hw r))
    rw [Hom.image_le]
    intro _ b _
    rw [Hom.mem_preimage,Hom.mem_ker,← Hom.comp_apply,z.cut_shift_zero hp hy hw r hx (by (set_option backward.isDefEq.respectTransparency false in
                                                                                          let q2 := z.toSettings
                                                                                          let q3 := Scale.v q2.sharp
                                                                                          let q4 := Params.fare z.toParams p (hnatCast e)
                                                                                          let q5 := x - q4
                                                                                          let q6 := max q5 0
                                                                                          have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                          let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                                                          let q9 := Tropic.Step.one q8
                                                                                          have q10 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => Tropic.Op.sub q8 q6 (Tropic.Step.zero q8))
                                                                                                                                (Tropic.fork q8 1 (fun h => Tropic.Step.zero q8) fun h => q6)) (Tropic.fork q8 3 (fun h =>
                                                                                            Tropic.Op.sub q8 q6 q5) (Tropic.fork q8 4 (fun h => q5) fun h => q9)) }) 0 (Tropic.Op.sub q8 q6 (Tropic.Step.zero q8)) 7 rfl rfl
                                                                                          have q11 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => Tropic.Op.sub q8 q6 (Tropic.Step.zero q8))
                                                                                                                                (Tropic.fork q8 1 (fun h => Tropic.Step.zero q8) fun h => q6)) (Tropic.fork q8 3 (fun h =>
                                                                                            Tropic.Op.sub q8 q6 q5) (Tropic.fork q8 4 (fun h => q5) fun h => q9)) }) 1 (Tropic.Step.zero q8) 7 rfl rfl
                                                                                          have q12 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => Tropic.Op.sub q8 q6 (Tropic.Step.zero q8))
                                                                                                                                (Tropic.fork q8 1 (fun h => Tropic.Step.zero q8) fun h => q6)) (Tropic.fork q8 3 (fun h =>
                                                                                            Tropic.Op.sub q8 q6 q5) (Tropic.fork q8 4 (fun h => q5) fun h => q9)) }) 2 q6 7 rfl rfl
                                                                                          have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (Tropic.Op.subRow q8 q6 (Tropic.Step.zero q8))
                                                                                          have q14 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzNeg _ _ _ q13)
                                                                                          let q16 := Tropic.Step.two q8
                                                                                          have q17 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzNeg q8 _ _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 3 _ 7 rfl rfl) q5 _
                                                                                            (@Tropic.spot_intro q8 _ 4 q5 7 rfl rfl) q6 _ q12 (@Tropic.Op.subRow q8 q6 q5)))
                                                                                          let q21 := q2.bar
                                                                                          have q22 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.u) q21 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                          have q23 := Tropic.Step.cmp_link q8 (Scale.v q2.r) q21 q9 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q22)
                                                                                          have q27 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => Tropic.Op.sub q8 q6 (Tropic.Step.zero q8))
                                                                                                                                (Tropic.fork q8 1 (fun h => Tropic.Step.zero q8) fun h => q6)) (Tropic.fork q8 3 (fun h =>
                                                                                            Tropic.Op.sub q8 q6 q5) (Tropic.fork q8 4 (fun h => q5) fun h => q9)) }) 4 q5 7 rfl rfl
                                                                                          have q28 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => Tropic.Op.sub q8 q6 (Tropic.Step.zero q8))
                                                                                                                                (Tropic.fork q8 1 (fun h => Tropic.Step.zero q8) fun h => q6)) (Tropic.fork q8 3 (fun h =>
                                                                                            Tropic.Op.sub q8 q6 q5) (Tropic.fork q8 4 (fun h => q5) fun h => q9)) }) 3 (Tropic.Op.sub q8 q6 q5) 7 rfl rfl
                                                                                          have q36 := fun (q1 : ¬AlmostLE q3 x q4) => have q20 := (fun (q19 : ¬Tropic.Cmp q8 q3 q9 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q19) :);
                                                                                            have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q23 :); have q26 := (fun (q18 : Tropic.Cmp q8 q16 q6 q5) =>
                                                                                            have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 4 q5 7 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 5 q9 7 rfl rfl) (@Iff.mp _ _
                                                                                            (@Iff.refl _) he) (Tropic.Step.cmp_link _ _ _ _ q18 q24) _ (@Tropic.Mag.plus q8 _ q3 _ (@Tropic.Mag.weak q8 _ q3 q3 q9 _
                                                                                            (@Tropic.spot_intro q8 _ 5 q9 7 rfl rfl) q6 _ q12 (Classical.byContradiction q20) q23 (@Tropic.Mag.rootMark q8 q3)) _
                                                                                            (@Tropic.Mag.weak q8 _ q3 q16 q6 _ q12 q5 _ (@Tropic.spot_intro q8 _ 4 q5 7 rfl rfl) q18 q24 (@Tropic.Mag.twoMark q8 q3)))
                                                                                            (@Tropic.checked q8 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q25 :) :); have q31 := (fun (q15 : ¬Tropic.Cmp q8 q16 q6 (Tropic.Op.sub q8 q6 q5)) =>
                                                                                            have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q27 q26) (Tropic.Pack.spot
                                                                                            (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q28 q15) :); (Tropic.Lin.finish q8
                                                                                            ({ base := 7, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => Tropic.Op.sub q8 q6 (Tropic.Step.zero q8)) (Tropic.fork q8 1 (fun h =>
                                                                                                 Tropic.Step.zero q8) fun h => q6)) (Tropic.fork q8 3 (fun h => Tropic.Op.sub q8 q6 q5) (Tropic.fork q8 4 (fun h => q5) fun h =>
                                                                                            q9)) }) false q6 false (Tropic.Pack.spot (Nat.pow 7 2)) q12 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                            (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q29) 0
                                                                                            (@Tropic.checked q8 _ _ 7 rfl rfl) q24 :) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q24 :);
                                                                                            have q33 := (Tropic.Op.maxComp q8 q5 (Tropic.Step.zero q8) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 1))
                                                                                            (Tropic.Lin.ofGood _ _ false q6 false _ _ q11 rfl) (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofGood _ _ false q6 false _ _ q10 q33) :);
                                                                                            (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q14 _ q34) 0
                                                                                               (@Tropic.checked q8 _ _ 7 rfl rfl) q24 :)
                                                                                          exact Classical.byContradiction q36)),Hom.zero_apply]
  have eq :
      (z.bind U p w ⊓ (z.cut p w x).ker).dim + ((z.cut p w x).image (z.bind U p w)).dim =
        ((z.vy p y w (z.powMat p e)).image (z.bind U p y)).dim + (z.bind U p x).dim := by
    rw [Hom.dim_inf_ker_add_image, (z.vy_power_inj hp hy hw r).dim_image,
      (u.free_bind hp hw).dim,(u.free_bind hp hy).dim,(u.free_bind hp hx).dim,
      show z.G.res w = z.G.res x + z.G.res y by (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 := z.toSettings
                                                 let q3 := q2.G
                                                 let q4 := Scale.res q3 w
                                                 let q5 := Scale.res q3 x
                                                 let q6 := Scale.res q3 y
                                                 let q7 := q5 + q6
                                                 have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                                 let q11 := Scale.v q3
                                                 let q12 := Tropic.Step.one q10
                                                 let q13 := q2.bar
                                                 have q14 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q2.u) q13 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                 let q15 := Scale.v q2.r
                                                 have q16 := Tropic.Step.cmp_link q10 q15 q13 q12 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q14)
                                                 have q17 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Scale.v (Params.d z.toParams)) q15) (Scale.v q2.h)) q11)
                                                 have q18 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q17)
                                                 let q19 := Scale.R.val q6
                                                 let q20 := y - q19
                                                 let q21 := Scale.R.val q4
                                                 let q22 := Scale.R.val q5
                                                 let q23 := Tropic.Op.sub q10 q21 (q22 + q19)
                                                 let q24 := w - q21
                                                 let q25 := x - q22
                                                 have q26 := Tropic.spot_intro q10 ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h =>
                                                                                        q23) fun h => q13)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6
                                                                                        (fun h => q11) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q11) fun h => y)))) (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9
                                                   (fun h => q22) fun h => q19) (Tropic.fork q10 11 (fun h => q22 + q19) (Tropic.fork q10 12 (fun h => q21) fun h => x))) (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => x + y) fun h =>
                                                   x + y - w) (Tropic.fork q10 16 (fun h => w) (Tropic.fork q10 17 (fun h => q24) fun h => q25)))) }) 3 q13 27 rfl rfl
                                                 have q27 := Tropic.spot_intro q10 ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h =>
                                                                                        q23) fun h => q13)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6
                                                                                        (fun h => q11) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q11) fun h => y)))) (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9
                                                   (fun h => q22) fun h => q19) (Tropic.fork q10 11 (fun h => q22 + q19) (Tropic.fork q10 12 (fun h => q21) fun h => x))) (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => x + y) fun h =>
                                                   x + y - w) (Tropic.fork q10 16 (fun h => w) (Tropic.fork q10 17 (fun h => q24) fun h => q25)))) }) 1 q12 27 rfl rfl
                                                 have q28 := Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ q27 (And.right (Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.rightMark _ _ _ _ q18)
                                                 have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 1 q12 27 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 3 _ 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                   (@Params.gaps_d _))) q16 _ q28 (@Tropic.checked q10 _ _ 27 rfl rfl)
                                                 have q30 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                 have q31 := @Iff.mp _ (¬Tropic.Cmp q10 q15 (Scale.v q2.h) q12) (@Iff.refl _) (And.left (And.right q30))
                                                 have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofOne q10 _ _ q27)) _ (@Tropic.Mag.plus q10 _ _ _ (@Tropic.Mag.marked q10 _ _ _ _
                                                   (@Tropic.spot_intro q10 _ 5 _ 27 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q17))) _ (@Tropic.Mag.weak q10 _ _ _ _ _
                                                   (@Tropic.spot_intro q10 _ 4 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 5 _ 27 rfl rfl) (@Tropic.Step.cost_lb q10 _) (@Tropic.Step.cmp_z q10 q15 _ q12 q31) (@Tropic.Mag.twoMark q10 _)))
                                                 have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ (@Tropic.spot_intro q10 _ 4 _ 27 rfl rfl) q31 q16 _ q32 (@Tropic.checked q10 _ _ 27 rfl rfl)
                                                 let q34 := Tropic.Step.two q10
                                                 have q35 := Tropic.spot_intro q10 ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h =>
                                                                                        q23) fun h => q13)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6
                                                                                        (fun h => q11) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q11) fun h => y)))) (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9
                                                   (fun h => q22) fun h => q19) (Tropic.fork q10 11 (fun h => q22 + q19) (Tropic.fork q10 12 (fun h => q21) fun h => x))) (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => x + y) fun h =>
                                                   x + y - w) (Tropic.fork q10 16 (fun h => w) (Tropic.fork q10 17 (fun h => q24) fun h => q25)))) }) 6 q11 27 rfl rfl
                                                 have q36 := Tropic.spot_intro q10 ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h =>
                                                                                        q23) fun h => q13)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6
                                                                                        (fun h => q11) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q11) fun h => y)))) (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9
                                                   (fun h => q22) fun h => q19) (Tropic.fork q10 11 (fun h => q22 + q19) (Tropic.fork q10 12 (fun h => q21) fun h => x))) (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => x + y) fun h =>
                                                   x + y - w) (Tropic.fork q10 16 (fun h => w) (Tropic.fork q10 17 (fun h => q24) fun h => q25)))) }) 7 (Tropic.Step.cost q10 q11) 27 rfl rfl
                                                 have q37 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q2.h) q11 q12) (@Iff.refl _) (@And.right _ _ (And.right q30))
                                                 have q38 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Scale.v (Params.d z.toParams)) q15) (Scale.v q2.h)) q11)
                                                 have q39 := Tropic.Mag.weak _ _ _ q34 _ _ q35 _ _ q36 (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q37) q38
                                                 have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 _ _ q11 _ (@Tropic.spot_intro q10 _ 7 _ 27 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ q11 q17)) _ q39
                                                 have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofOne q10 _ _ q27)) _ q40
                                                 have q42 := Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ (@Tropic.spot_intro q10 _ 6 q11 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q30))) q16 _ q41
                                                   (@Tropic.checked q10 _ _ 27 rfl rfl)
                                                 have q43 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q33) q42
                                                 have q45 := fun (q8 : ¬Tropic.Cmp q10 q11 y q12) => have q44 := (Tropic.Mag.joinOut _ _ _ _ q43 (@Tropic.Mag.forceOut q10 _ _ q11 q12 _ q27 y _
                                                   (@Tropic.spot_intro q10 _ 8 y 27 rfl rfl) q8 q16 _ (@Tropic.Mag.weak q10 _ _ _ y _ (@Tropic.spot_intro q10 _ 8 y 27 rfl rfl) q12 _ q27 (@And.right _ _ hy)
                                                   (@Tropic.Step.cmp_z q10 q11 y q12 q8) (@Tropic.Mag.leftMark q10 _ _ q15 q18)) (@Tropic.checked q10 _ _ 27 rfl rfl)) :); (Tropic.Mag.finish _ _ q44 :)
                                                 have q46 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 y) (Classical.byContradiction q45)
                                                 have q47 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q20) (@Iff.refl _) q46
                                                 have q49 := Tropic.spot_intro q10 ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h =>
                                                                                        q23) fun h => q13)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6
                                                                                        (fun h => q11) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q11) fun h => y)))) (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9
                                                   (fun h => q22) fun h => q19) (Tropic.fork q10 11 (fun h => q22 + q19) (Tropic.fork q10 12 (fun h => q21) fun h => x))) (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => x + y) fun h =>
                                                   x + y - w) (Tropic.fork q10 16 (fun h => w) (Tropic.fork q10 17 (fun h => q24) fun h => q25)))) }) 2 q23 27 rfl rfl
                                                 have q50 := Tropic.spot_intro q10 ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h =>
                                                                                        q23) fun h => q13)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6
                                                                                        (fun h => q11) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q11) fun h => y)))) (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9
                                                   (fun h => q22) fun h => q19) (Tropic.fork q10 11 (fun h => q22 + q19) (Tropic.fork q10 12 (fun h => q21) fun h => x))) (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => x + y) fun h =>
                                                   x + y - w) (Tropic.fork q10 16 (fun h => w) (Tropic.fork q10 17 (fun h => q24) fun h => q25)))) }) 11 (q22 + q19) 27 rfl rfl
                                                 have q51 := Tropic.spot_intro q10 ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h =>
                                                                                        q23) fun h => q13)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6
                                                                                        (fun h => q11) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q11) fun h => y)))) (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9
                                                   (fun h => q22) fun h => q19) (Tropic.fork q10 11 (fun h => q22 + q19) (Tropic.fork q10 12 (fun h => q21) fun h => x))) (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => x + y) fun h =>
                                                   x + y - w) (Tropic.fork q10 16 (fun h => w) (Tropic.fork q10 17 (fun h => q24) fun h => q25)))) }) 12 q21 27 rfl rfl
                                                 have q52 := Tropic.Lin.radd _ _ _ _ q49 _ _ q50 _ _ q51 (Tropic.Op.subRow q10 q21 (q22 + q19))
                                                 have q53 := Tropic.spot_intro q10 ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h =>
                                                                                        q23) fun h => q13)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6
                                                                                        (fun h => q11) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q11) fun h => y)))) (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9
                                                   (fun h => q22) fun h => q19) (Tropic.fork q10 11 (fun h => q22 + q19) (Tropic.fork q10 12 (fun h => q21) fun h => x))) (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => x + y) fun h =>
                                                   x + y - w) (Tropic.fork q10 16 (fun h => w) (Tropic.fork q10 17 (fun h => q24) fun h => q25)))) }) 13 x 27 rfl rfl
                                                 have q54 := Tropic.spot_intro q10 ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h =>
                                                                                        q23) fun h => q13)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6
                                                                                        (fun h => q11) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q11) fun h => y)))) (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9
                                                   (fun h => q22) fun h => q19) (Tropic.fork q10 11 (fun h => q22 + q19) (Tropic.fork q10 12 (fun h => q21) fun h => x))) (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => x + y) fun h =>
                                                   x + y - w) (Tropic.fork q10 16 (fun h => w) (Tropic.fork q10 17 (fun h => q24) fun h => q25)))) }) 8 y 27 rfl rfl
                                                 have q55 := Tropic.spot_intro q10 ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h =>
                                                                                        q23) fun h => q13)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6
                                                                                        (fun h => q11) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q11) fun h => y)))) (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9
                                                   (fun h => q22) fun h => q19) (Tropic.fork q10 11 (fun h => q22 + q19) (Tropic.fork q10 12 (fun h => q21) fun h => x))) (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => x + y) fun h =>
                                                   x + y - w) (Tropic.fork q10 16 (fun h => w) (Tropic.fork q10 17 (fun h => q24) fun h => q25)))) }) 14 (x + y) 27 rfl rfl
                                                 have q56 := Tropic.Lin.radd _ _ _ _ q53 _ _ q54 _ _ q55 (@Eq.refl (Hy ℝ) (x + y))
                                                 have q57 := Tropic.Lin.rzPlus _ _ _ q52 _ (Tropic.Lin.rzNeg _ _ _ q56)
                                                 have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 _ q22 _ (@Tropic.spot_intro q10 _ 9 q22 27 rfl rfl) q19 _ (@Tropic.spot_intro q10 _ 10 q19 27 rfl rfl) _ _
                                                   (@Tropic.spot_intro q10 _ 11 _ 27 rfl rfl) rfl) _ q57
                                                 have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 _ _ (@Tropic.Lin.radd q10 _ q25 _ (@Tropic.spot_intro q10 _ 18 q25 27 rfl rfl) q22 _
                                                   (@Tropic.spot_intro q10 _ 9 q22 27 rfl rfl) x _ q53 (@Tropic.Op.subRow q10 x q22))) _ (@Tropic.Lin.rzNeg q10 _ _ (@Tropic.Lin.radd q10 _ q20 _
                                                   (@Tropic.spot_intro q10 _ 0 q20 27 rfl rfl) q19 _ (@Tropic.spot_intro q10 _ 10 q19 27 rfl rfl) y _ q54 (@Tropic.Op.subRow q10 y q19)))
                                                 have q60 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 _ _ (@Tropic.Lin.radd q10 _ _ _ (@Tropic.spot_intro q10 _ 15 _ 27 rfl rfl) w _ (@Tropic.spot_intro q10 _ 16 w 27 rfl rfl) _ _ q55
                                                   (@Tropic.Op.subRow q10 _ w)) _ (@Tropic.Lin.radd q10 _ q24 _ (@Tropic.spot_intro q10 _ 17 q24 27 rfl rfl) q21 _ q51 w _ (@Tropic.spot_intro q10 _ 16 w 27 rfl rfl)
                                                   (@Tropic.Op.subRow q10 w q21))) _ q59
                                                 have q61 := Tropic.Lin.ofZero _ _ false q23 _ (Tropic.Lin.rzPlus _ _ _ q58 _ q60)
                                                 let q68 := Scale.R.val q7
                                                 have q78 := @Iff.mp _ (¬Tropic.Cmp q10 q34 q11 q12) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                                                 have q79 := Tropic.checked q10 ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h => q23)
                                                                                     fun h => q13)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6 (fun h =>
                                                                                     q11) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q11) fun h => y)))) (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9 (fun h => q22)
                                                   fun h => q19) (Tropic.fork q10 11 (fun h => q22 + q19) (Tropic.fork q10 12 (fun h => q21) fun h => x))) (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => x + y) fun h => x + y - w)
                                                   (Tropic.fork q10 16 (fun h => w) (Tropic.fork q10 17 (fun h => q24) fun h => q25)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))))) 27 rfl rfl
                                                 have q81 := fun (q73 : Tropic.Cmp q10 q34 (Tropic.Step.cost q10 q11) q12) => have q74 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ q34 _ (@Tropic.Mag.negUnit q10 _ _
                                                   (@Tropic.Mag.ofOne q10 _ _ q27))) _ (@Tropic.Mag.weak q10 _ q34 q34 _ _ q36 q12 _ q27 q73 (@Tropic.Step.cmp_link q10 q34 q11 _ (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q37))
                                                   (@Tropic.Mag.rootMark q10 q34)) :); have q75 := (Tropic.Mag.forceMark _ _ _ _ _ q36 _ q74 (@Tropic.checked q10 _ _ 27 rfl rfl) :); have q76 := (Tropic.Mag.plus _ _ _ _
                                                   (Tropic.Mag.marked _ _ _ _ _ q36 q75) _ (@Tropic.Mag.weak q10 _ q34 q34 q11 _ q35 _ _ q36 (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q37) (@Tropic.Mag.rootMark q10 q34)) :);
                                                   have q77 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ q34 _ (@Tropic.Mag.ofOne q10 _ _ q27)) _ q76 :);
                                                   have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q35 q78 q16 _ q77 q79 :); (Tropic.Mag.finish _ _ q80 :)
                                                 have q82 := Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q37)
                                                 have q83 := Tropic.Mag.weak _ _ _ q34 _ _ q36 _ _ q35 (Tropic.Step.cost_ub _ _ q81) q82 (Tropic.Mag.twoMark q10 (Scale.v q2.sharp))
                                                 have q84 := Tropic.Mag.plus _ _ _ _ q83 _ (@Tropic.Mag.weak q10 _ _ _ q11 _ q35 q12 _ q27 (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q37)
                                                   (@Tropic.Mag.rootMark q10 _))
                                                 have q85 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.negUnit q10 _ _ (@Tropic.Mag.ofOne q10 _ _ q27))) _ q84
                                                 have q86 := Tropic.Mag.forceMark _ _ _ _ _ q36 _ q85 (@Tropic.checked q10 _ _ 27 rfl rfl)
                                                 have q91 := Tropic.spot_intro q10 ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h =>
                                                                                        q23) fun h => q13)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6
                                                                                        (fun h => q11) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q11) fun h => y)))) (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9
                                                   (fun h => q22) fun h => q19) (Tropic.fork q10 11 (fun h => q22 + q19) (Tropic.fork q10 12 (fun h => q21) fun h => x))) (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => x + y) fun h =>
                                                   x + y - w) (Tropic.fork q10 16 (fun h => w) (Tropic.fork q10 17 (fun h => q24) fun h => q25)))) }) 15 (x + y - w) 27 rfl rfl
                                                 have q96 := fun (q94 : ¬Tropic.Cmp q10 q11 w q12) => have q95 := (Tropic.Mag.joinOut _ _ _ _ q43 (@Tropic.Mag.forceOut q10 _ _ q11 q12 _ q27 w _
                                                   (@Tropic.spot_intro q10 _ 16 w 27 rfl rfl) q94 q16 _ (@Tropic.Mag.weak q10 _ _ _ w _ (@Tropic.spot_intro q10 _ 16 w 27 rfl rfl) q12 _ q27 (@And.right _ _ hw)
                                                   (@Tropic.Step.cmp_z q10 q11 w q12 q94) (@Tropic.Mag.leftMark q10 _ _ q15 q18)) (@Tropic.checked q10 _ _ 27 rfl rfl)) :); (Tropic.Mag.finish _ _ q95 :)
                                                 have q97 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 w) (Classical.byContradiction q96)
                                                 have q98 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q24) (@Iff.refl _) q97
                                                 have q101 := Tropic.spot_intro q10 ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h =>
                                                                                         q23) fun h => q13)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6
                                                                                         (fun h => q11) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q11) fun h => y)))) (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9
                                                   (fun h => q22) fun h => q19) (Tropic.fork q10 11 (fun h => q22 + q19) (Tropic.fork q10 12 (fun h => q21) fun h => x))) (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => x + y) fun h =>
                                                   x + y - w) (Tropic.fork q10 16 (fun h => w) (Tropic.fork q10 17 (fun h => q24) fun h => q25)))) }) 17 q24 27 rfl rfl
                                                 have q106 := fun (q104 : ¬Tropic.Cmp q10 q11 x q12) => have q105 := (Tropic.Mag.joinOut _ _ _ _ q43 (@Tropic.Mag.forceOut q10 _ _ q11 q12 _ q27 x _ q53 q104 q16 _
                                                   (@Tropic.Mag.weak q10 _ _ _ x _ q53 q12 _ q27 (@And.right _ _ hx) (@Tropic.Step.cmp_z q10 q11 x q12 q104) (@Tropic.Mag.leftMark q10 _ _ q15 q18)) (@Tropic.checked q10 _ _ 27 rfl rfl)) :);
                                                   (Tropic.Mag.finish _ _ q105 :)
                                                 have q107 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 x) (Classical.byContradiction q106)
                                                 have q108 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q25) (@Iff.refl _) q107
                                                 have q111 := Tropic.spot_intro q10 ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h =>
                                                                                         q23) fun h => q13)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6
                                                                                         (fun h => q11) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q11) fun h => y)))) (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9
                                                   (fun h => q22) fun h => q19) (Tropic.fork q10 11 (fun h => q22 + q19) (Tropic.fork q10 12 (fun h => q21) fun h => x))) (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => x + y) fun h =>
                                                   x + y - w) (Tropic.fork q10 16 (fun h => w) (Tropic.fork q10 17 (fun h => q24) fun h => q25)))) }) 18 q25 27 rfl rfl
                                                 have q113 := Tropic.spot_intro q10 ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h =>
                                                                                         q23) fun h => q13)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6
                                                                                         (fun h => q11) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q11) fun h => y)))) (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9
                                                   (fun h => q22) fun h => q19) (Tropic.fork q10 11 (fun h => q22 + q19) (Tropic.fork q10 12 (fun h => q21) fun h => x))) (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => x + y) fun h =>
                                                   x + y - w) (Tropic.fork q10 16 (fun h => w) (Tropic.fork q10 17 (fun h => q24) fun h => q25)))) }) 0 q20 27 rfl rfl
                                                 have q121 := fun (q1 : ¬q4 = q7) => have q65 := (fun (q63 : Tropic.Good q10 false false q23) => q1 (@Iff.mpr _ _ (@RTrop.eq q3 q4 q7) (@Iff.mpr _ _ (@Tropic.Op.eqSub q10 q21 _) q63)) :);
                                                   have q69 := (fun (q67 : q21 = q68) => q1 (@Iff.mpr _ _ (@RTrop.eq q3 q4 q7) q67) :); have q70 := (Tropic.Op.impApp _ _ (@Scale.R.gap q3 q4 q7) (Iff.mpr (@Iff.refl _) q69) :);
                                                   have q72 := (fun (q66 : ¬Tropic.Cmp q10 q11 q12 q23) => @Iff.mp _ (¬¬Grow q11 1 (q21 - q68)) (@Iff.refl _) q70 (@Iff.mpr _ _ (@Iff.refl _) q66) :);
                                                   have q87 := (Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ q49 (Classical.byContradiction q72) q16 q86 :); have q90 := (fun (q62 : Tropic.Cmp q10 q34 q23 (x + y - w)) =>
                                                   have q88 := (Tropic.Mag.plus _ _ _ _ q87 _ (@Tropic.Mag.weak q10 _ _ q34 q23 _ q49 _ _ (@Tropic.spot_intro q10 _ 15 _ 27 rfl rfl) q62 q65 (Tropic.Mag.twoMark q10 (Scale.v q2.sharp))) :);
                                                   have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 15 _ 27 rfl rfl) _ _ q27 (@Iff.mp _ _ (@Iff.refl _) h) (Tropic.Step.cmp_link _ _ _ _ q62 q65) _ q88
                                                   (@Tropic.checked q10 _ _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q89 :) :); have q92 := (Tropic.Lin.plus _ _ _ _ _ q61 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15)))
                                                   (Tropic.Lin.ofSmall _ _ false _ true _ _ q91 q90) :); have q100 := (fun (q93 : Tropic.Cmp q10 q34 q23 q24) => have q99 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (@Tropic.spot_intro q10 _ 17 q24 27 rfl rfl) _ _ q27 q98 (Tropic.Step.cmp_link _ _ _ _ q93 q65) _ (@Tropic.Mag.plus q10 _ q11 _ (@Tropic.Mag.weak q10 _ q11 q11 q12 _ q27 q23 _ q49
                                                   (Classical.byContradiction q72) q16 (@Tropic.Mag.rootMark q10 q11)) _ (@Tropic.Mag.weak q10 _ q11 q34 q23 _ q49 q24 _ (@Tropic.spot_intro q10 _ 17 q24 27 rfl rfl) q93 q65
                                                   (@Tropic.Mag.twoMark q10 q11))) (@Tropic.checked q10 _ _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q99 :) :); have q102 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q101 q100 :);
                                                   have q110 := (fun (q103 : Tropic.Cmp q10 q34 q23 q25) => have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 18 q25 27 rfl rfl) _ _ q27 q108
                                                   (Tropic.Step.cmp_link _ _ _ _ q103 q65) _ (@Tropic.Mag.plus q10 _ q11 _ (@Tropic.Mag.weak q10 _ q11 q11 q12 _ q27 q23 _ q49 (Classical.byContradiction q72) q16
                                                   (@Tropic.Mag.rootMark q10 q11)) _ (@Tropic.Mag.weak q10 _ q11 q34 q23 _ q49 q25 _ (@Tropic.spot_intro q10 _ 18 q25 27 rfl rfl) q103 q65 (@Tropic.Mag.twoMark q10 q11)))
                                                   (@Tropic.checked q10 _ _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q109 :) :); have q112 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q111 q110 :); have q118 := (fun
                                                   (q48 : ¬Tropic.Cmp q10 q34 q23 q20) => have q114 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q113 q48 :); have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 18)) q112
                                                   (Tropic.Pack.spot (Nat.pow 27 0)) q114 :); have q116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))) q102 _ q115 :); (Tropic.Lin.finish q10
                                                   ({ base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h => q23) fun h => q13))
                                                        (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 6 (fun h => q11) (Tropic.fork q10 7 (fun h =>
                                                        Tropic.Step.cost q10 q11) fun h => y)))) (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9 (fun h => q22) fun h => q19) (Tropic.fork q10 11 (fun h => q22 + q19)
                                                   (Tropic.fork q10 12 (fun h => q21) fun h => x))) (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => x + y) fun h => x + y - w) (Tropic.fork q10 16 (fun h => w) (Tropic.fork q10 17 (fun h =>
                                                   q24) fun h => q25)))) }) false q23 false (Tropic.Pack.spot (Nat.pow 27 2)) (@Tropic.spot_intro q10 _ 2 q23 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))))))
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 27 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16)))))
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 27 13))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 27 8)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 27 18)) (Tropic.Pack.spot (Nat.pow 27 0))))) (Tropic.Lin.plus _ _ _ _ _ q92 _ q116) 0 (@Tropic.checked q10 _ _ 27 rfl rfl) q65 :) :); have q119 := (Tropic.Step.cmp_link _ _ _ _
                                                   (Classical.byContradiction q118) q65 :); have q120 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) q47 q119 _
                                                   (@Tropic.Mag.plus q10 _ q11 _ (@Tropic.Mag.weak q10 _ q11 q11 q12 _ q27 q23 _ q49 (Classical.byContradiction q72) q16 (@Tropic.Mag.rootMark q10 q11)) _
                                                   (@Tropic.Mag.weak q10 _ q11 q34 q23 _ q49 q20 _ q113 (Classical.byContradiction q118) q65 (@Tropic.Mag.twoMark q10 q11))) (@Tropic.checked q10 _ _ 27 rfl rfl) :);
                                                   (Tropic.Mag.finish _ _ q120 :)
                                                 exact Classical.byContradiction q121)]
    ring
  exact ⟨(Sub.eq_of_le_of_dim_ge j (by linarith [Sub.dim_mono k])).symm,
    (Sub.eq_of_le_of_dim_ge k (by linarith [Sub.dim_mono j])).symm⟩

theorem cut {x y} (hx : z.Width x) (hy : z.Width y) (h : x ≤ₐ[z.sharp.v] y) :
    (z.cut p y x).image (z.bind U p y) = z.bind U p x :=
  (u.cut_split hp hx (show z.Width (max 0 (y-x)) by (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 := z.toParams
                                                     let q3 := max 0 (y - x)
                                                     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                     let q7 := Tropic.Step.two q6
                                                     let q8 := Tropic.Op.sub q6 q3 (Tropic.Step.zero q6)
                                                     let q10 := Tropic.Step.one q6
                                                     let q12 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => Tropic.Step.zero q6) (Tropic.fork q6 2 (fun h => q3)
                                                                                        fun h => y - x)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => x) fun h => y) (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 q3 (y - x)) fun h => q10)) }
                                                     have q13 := Tropic.spot_intro q6 q12 1 (Tropic.Step.zero q6) 11 rfl rfl
                                                     have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 0 q8 11 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro q6 q12 2 q3 11 rfl rfl) (Tropic.Op.subRow q6 q3 (Tropic.Step.zero q6))
                                                     have q15 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                     have q16 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                                                     have q17 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ q13 (Tropic.Step.of_zero _ _ false q16)
                                                     have q18 := Tropic.Lin.ofGood _ _ true q3 false _ _ (Tropic.spot_intro q6 q12 0 q8 11 rfl rfl) (Tropic.Op.maxX q6 (Tropic.Step.zero q6) (y - x))
                                                     have q19 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 1)) q17 (Tropic.Pack.spot (Nat.pow 11 0)) q18
                                                     have q21 := fun (q11 : ¬Tropic.Good q6 true false q3) => Tropic.Lin.finish q6 q12 true q3 false (Tropic.Pack.spot (Nat.pow 11 2)) (@Tropic.spot_intro q6 _ 2 q3 11 rfl rfl)
                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q19) 0
                                                       (@Tropic.checked q6 q12 _ 11 rfl rfl) q11
                                                     have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q12 _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 3 _ 11 rfl rfl) x _ (@Tropic.spot_intro q6 q12 4 x 11 rfl rfl) y _
                                                       (@Tropic.spot_intro q6 q12 5 y 11 rfl rfl) (@Tropic.Op.subRow q6 y x))) _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 6 _ 11 rfl rfl) _ _
                                                       (@Tropic.spot_intro q6 q12 3 _ 11 rfl rfl) q3 _ (Tropic.spot_intro q6 q12 2 q3 11 rfl rfl) (@Tropic.Op.subRow q6 q3 _))
                                                     let q27 := q2.toSettings
                                                     have q28 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q27.h) (Scale.v q27.G) q10) (@Iff.refl _) (@And.left _ _ (@Settings.on_h _))
                                                     have q29 := Tropic.Step.cmp_link q6 (Scale.v q27.sharp) (Scale.v q27.G) q10 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q28)
                                                     have q34 := Tropic.Lin.ofGood _ _ true q3 false _ _ (Tropic.spot_intro q6 q12 4 x 11 rfl rfl) (@And.left _ _ hx)
                                                     have q35 := Tropic.spot_intro q6 q12 6 (Tropic.Op.sub q6 q3 (y - x)) 11 rfl rfl
                                                     have q47 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ q13 (Tropic.Step.of_zero _ _ true q16)
                                                     have q50 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1)))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))
                                                       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) 1))) 11 rfl rfl
                                                     have q52 := fun (q1 : ¬Params.Width q2 q3) => have q23 := (fun (q9 : Tropic.Cmp q6 (Scale.v (Params.d q2)) q3 q10) => have q22 := (@And.intro (0 ≤ q3) (Scale.Mod (Params.d q2) q3)
                                                       (Classical.byContradiction q21) q9 :); (q1 q22 :) :); have q31 := (fun (q26 : Tropic.Cmp q6 q7 q3 y) => have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                       (Tropic.spot_intro q6 q12 7 q10 11 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 q3 11 rfl rfl) q23 q29 _ (@Tropic.Mag.plus q6 q12 _ _ (@Tropic.Mag.weak q6 q12 _ _ y _
                                                       (Tropic.spot_intro q6 q12 5 y 11 rfl rfl) q10 _ (Tropic.spot_intro q6 q12 7 q10 11 rfl rfl) (@And.right _ _ hy) (@Tropic.Step.cmp_link q6 q7 q3 y q26 (Tropic.Step.cmp_z _ _ _ _ q23))
                                                       (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 q12 _ q7 q3 _ (Tropic.spot_intro q6 q12 2 q3 11 rfl rfl) y _ (Tropic.spot_intro q6 q12 5 y 11 rfl rfl) q26
                                                       (Tropic.Step.cmp_z _ _ _ _ q23) (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q12 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q30 :) :);
                                                       have q32 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q12 5 y 11 rfl rfl) q31 :); have q33 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q25)
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q32 :); have q41 := (fun (q39 : Tropic.Good q6 true true q3) => have q40 := (Tropic.Step.sign_zero _ _
                                                       (Classical.byContradiction q21) q39 :); (Tropic.Step.cmp_z _ _ _ _ q23 q40 :) :); have q43 := (fun (q24 : ¬Tropic.Good q6 false false q8) => have q36 := (Tropic.Op.maxComp q6
                                                       (Tropic.Step.zero q6) (y - x) q24 :); have q37 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 q3 (y - x)) true q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                       (Nat.pow 11 4)) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q35 q37) :); (Tropic.Lin.finish q6 q12 true q3 true (Tropic.Pack.spot
                                                       (Nat.pow 11 2)) (Tropic.spot_intro q6 q12 2 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6))
                                                       (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q38) 0 (@Tropic.checked q6 q12 _ 11 rfl rfl) q41 :) :); have q45 := (fun
                                                       (q4 : Tropic.Cmp q6 q7 q3 q8) => Tropic.Step.cmp_link _ _ _ _ q4 (Tropic.Step.cmp_z _ _ _ _ q23) (Classical.byContradiction q43) :); have q46 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                       (Tropic.spot_intro q6 q12 0 q8 11 rfl rfl) q45 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q47 (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 11 0))) q46 :); have q49 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q14) _ q48 :);
                                                       (Tropic.Lin.finish q6 q12 true q3 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q6 q12 2 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) q49 0 q50 q41 :)
                                                     exact Classical.byContradiction q52)) hy (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                   let q2 := z.toSettings
                                                                                                   let q3 := Scale.v q2.sharp
                                                                                                   let q4 := max 0 (y - x)
                                                                                                   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                   let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                                   let q7 := Tropic.Op.sub q6 q4 (y - x)
                                                                                                   let q8 := x + q4 - y
                                                                                                   let q9 := Tropic.Step.zero q6
                                                                                                   let q10 := Tropic.Step.one q6
                                                                                                   let q11 : (Tropic.Basis q6) := { base := 21, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => y - x) (Tropic.fork q6 1
                                                                                                                                      (fun h => x) fun h => y)) (Tropic.fork q6 3 (fun h => q7) (Tropic.fork q6 4 (fun h => q4) fun h =>
                                                                                                                                      x + q4))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q8) (Tropic.fork q6 7 (fun h =>
                                                                                                     Tropic.Op.sub q6 q4 q9) fun h => q9)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => x - y) fun h => Tropic.Op.sub q6 (max (x - y) 0)
                                                                                                     (x - y)) (Tropic.fork q6 11 (fun h => max (x - y) 0) fun h => q10))) }
                                                                                                   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 0 (y - x) 21 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 x 21 rfl rfl) _ _
                                                                                                     (Tropic.spot_intro q6 q11 2 y 21 rfl rfl) (Tropic.Op.subRow q6 y x)
                                                                                                   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 3 q7 21 rfl rfl) _ _ (Tropic.spot_intro q6 q11 0 (y - x) 21 rfl rfl) _ _
                                                                                                     (Tropic.spot_intro q6 q11 4 q4 21 rfl rfl) (Tropic.Op.subRow q6 q4 (y - x))
                                                                                                   have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q13
                                                                                                   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 1 x 21 rfl rfl) _ _ (Tropic.spot_intro q6 q11 4 q4 21 rfl rfl) _ _
                                                                                                     (Tropic.spot_intro q6 q11 5 (x + q4) 21 rfl rfl) rfl
                                                                                                   have q16 := Tropic.Lin.rzPlus _ _ _ q15 _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 q8 _
                                                                                                     (@Tropic.spot_intro q6 q11 6 q8 21 rfl rfl) y _ (Tropic.spot_intro q6 q11 2 y 21 rfl rfl) _ _ (Tropic.spot_intro q6 q11 5
                                                                                                     (x + q4) 21 rfl rfl) (@Tropic.Op.subRow q6 _ y)))
                                                                                                   have q17 := Tropic.Lin.ofZero _ _ false q8 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q16)
                                                                                                   let q19 := Tropic.Step.two q6
                                                                                                   have q20 := Tropic.spot_intro q6 q11 11 (max (x - y) 0) 21 rfl rfl
                                                                                                   have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 9 (x - y) 21 rfl rfl) _ _ (Tropic.spot_intro q6 q11 2 y 21 rfl rfl) _ _
                                                                                                     (Tropic.spot_intro q6 q11 1 x 21 rfl rfl) (Tropic.Op.subRow q6 x y)
                                                                                                   have q23 := Tropic.Lin.rzPlus _ _ _ q22 _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 _ _
                                                                                                     (@Tropic.spot_intro q6 q11 10 _ 21 rfl rfl) _ _ (Tropic.spot_intro q6 q11 9 (x - y) 21 rfl rfl) _ _ q20 (@Tropic.Op.subRow q6 _ _)))
                                                                                                   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q11 _ q13) _ q23
                                                                                                   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q11 _ q12 _ (@Tropic.Lin.radd q6 q11 _ _
                                                                                                     (@Tropic.spot_intro q6 q11 7 _ 21 rfl rfl) q9 _ (@Tropic.spot_intro q6 q11 8 q9 21 rfl rfl) q4 _ (Tropic.spot_intro q6 q11 4 q4 21 rfl rfl)
                                                                                                     (@Tropic.Op.subRow q6 q4 q9))) _ q24
                                                                                                   have q26 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q9)
                                                                                                   have q27 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q11 8 q9 21 rfl rfl) q26
                                                                                                   have q28 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q25) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q27
                                                                                                   let q32 := q2.bar
                                                                                                   have q33 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q32 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                                   have q34 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q32 q10 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q33)
                                                                                                   have q40 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q6 q11 10 _ 21 rfl rfl) (Tropic.Op.maxX q6 (x - y) q9)
                                                                                                   have q57 := fun (q1 : ¬AlmostEq q3 (x + q4) y) => have q31 := (fun (q30 : ¬Tropic.Cmp q6 q3 q10 q8) => q1 (@Iff.mpr _ _
                                                                                                     (@Iff.refl _) q30) :); have q35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q34 :);
                                                                                                     have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q11 12 q10 21 rfl rfl) _ _ (Tropic.spot_intro q6 q11 6 q8 21 rfl rfl)
                                                                                                     (Classical.byContradiction q31) q34 (Tropic.Mag.rootMark q6 q3) :); have q53 := (fun (q18 : Tropic.Cmp q6 q19 q8 q7) => have q37 := (fun
                                                                                                     (q29 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q4 q9)) => Tropic.Step.cmp_link _ _ _ _ q18 q35 (Tropic.Op.maxComp q6 q9
                                                                                                     (y - x) q29) :); have q38 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q37) :);
                                                                                                     have q39 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q6 q11 7 _ 21 rfl rfl) q38 :); have q45 := (fun
                                                                                                     (q43 : Tropic.Good q6 true true q7) => have q44 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxY q6 q9 (y - x)) q43 :);
                                                                                                     (Tropic.Step.cmp_link _ _ _ _ q18 q35 q44 :) :); have q47 := (fun (q21 : ¬Tropic.Promo q6 true q7 (max (x - y) 0)) =>
                                                                                                     have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q20 q21)
                                                                                                     (Tropic.Pack.spot (Nat.pow 21 10)) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                     (Nat.pow 21 7))) q39 _ q41 :); (Tropic.Lin.finish q6 q11 true q7 true (Tropic.Pack.spot (Nat.pow 21 3))
                                                                                                     (Tropic.spot_intro q6 q11 3 q7 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                     (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 8)))
                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))
                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 2)))
                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                     (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11)))))))) (Tropic.Pack.swap
                                                                                                     (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.spot (Nat.pow 21 10))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q42) 0
                                                                                                     (@Tropic.checked q6 q11 _ 21 rfl rfl) q45 :) :); have q48 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q47) :);
                                                                                                     have q49 := (Tropic.Step.cmp_link _ q19 _ _ q48 (Tropic.Step.cmp_link _ _ _ _ q18 q35) :); have q51 := (Tropic.Mag.plus _ _ _ _ q50 _
                                                                                                     (@Tropic.Mag.plus q6 q11 q3 _ (@Tropic.Mag.weak q6 q11 q3 q19 q8 _ (Tropic.spot_intro q6 q11 6 q8 21 rfl rfl) q7 _
                                                                                                     (Tropic.spot_intro q6 q11 3 q7 21 rfl rfl) q18 q35 (@Tropic.Mag.twoMark q6 q3)) _ (@Tropic.Mag.weak q6 q11 q3 q19 q7 _
                                                                                                     (Tropic.spot_intro q6 q11 3 q7 21 rfl rfl) _ _ q20 q48 (Tropic.Step.cmp_link _ _ _ _ q18 q35) (@Tropic.Mag.twoMark q6 q3))) :);
                                                                                                     have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ (Tropic.spot_intro q6 q11 12 q10 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q49 _ q51
                                                                                                     (@Tropic.checked q6 q11 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q52 :) :); have q54 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                                                     (Tropic.spot_intro q6 q11 3 q7 21 rfl rfl) q53 :); have q55 := (Tropic.Lin.plus _ _ _ _ _ q17 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                     (Nat.pow 21 3))) q54 :); (Tropic.Lin.finish q6 q11 false q8 true (Tropic.Pack.spot (Nat.pow 21 6)) (@Tropic.spot_intro _ _ 6 _ 21 rfl rfl)
                                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                 (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                 (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot
                                                                                                                                 (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap
                                                                                                                                 (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                 (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))))))
                                                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) q55 0 (@Tropic.checked q6 q11 _ 21 rfl rfl) q35 :)
                                                                                                   exact Classical.byContradiction q57))
    (e := z.step p x) (by (set_option backward.isDefEq.respectTransparency false in
                           let q2 := z.toParams
                           let q3 := q2.toSettings
                           let q4 := Scale.v q3.sharp
                           let q5 : (Hy ℤ) := hnatCast (Params.step q2 p x)
                           let q6 := Params.fare q2 p q5
                           have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                           let q10 := Tropic.Step.one q9
                           have q11 := @Iff.mp _ (¬Tropic.Cmp q9 q4 (hnatCast q3.T) q10) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q3))
                           have q13 := fun (q7 : (Tropic.Good q9 false false (hnatCast q3.T ^ 4) :)) => have q12 := (@Iff.mp (Tropic.Good q9 false false (hnatCast q3.T ^ 4) :) (Tropic.Good q9 false false (hnatCast q3.T))
                             (@Tropic.Step.pow_zero_link q9 _ _ 3 rfl) q7 :); (Tropic.Step.cmp_z _ _ _ _ q11 q12 :)
                           let q14 := Scale.v q3.u
                           let q15 := Scale.v q3.r
                           let q16 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q4 q14) (Scale.v (Params.d q2))) q15) (Scale.v q3.h)
                           let q17 : (Hy ℝ) := hnatCast q3.n
                           let q18 := x - q6
                           let q19 := HPrime.log p / q17
                           let q20 := q3.bar
                           have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           let q22 := Tropic.Op.inv q9 2
                           let q23 := Tropic.Op.sub q9 (max x 0) x
                           let q24 := max x 0 + q19
                           let q25 : (Tropic.Basis q9) := { base := 31, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => hnatCast q3.T ^ 4) (Tropic.fork q9 1 (fun h => q17) fun h => q10))
                                                              (Tropic.fork q9 3 (fun h => Tropic.Op.inv q9 q17) (Tropic.fork q9 4 (fun h => q18) fun h => HPrime.log p))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => q19) (Tropic.fork q9 7
                                                              (fun h => hnatCast q3.T) fun h => Scale.v (Params.d q2))) (Tropic.fork q9 9 (fun h => Tropic.Step.cost q9 (Scale.v (Params.d q2))) (Tropic.fork q9 10 (fun h => q20) fun h =>
                                                              Scale.v q3.h)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => Tropic.Step.cost q9 (Scale.v q3.h)) (Tropic.fork q9 13 (fun h => Scale.v q3.G) fun h =>
                             1 / 2)) (Tropic.fork q9 15 (fun h => q22) (Tropic.fork q9 16 (fun h => Tropic.Op.sub q9 (1 / 2) (HPrime.log p)) fun h => hintCast q5 * HPrime.log p / q17))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => x)
                             (Tropic.fork q9 19 (fun h => q23) fun h => max x 0)) (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => q24) fun h => Tropic.Op.sub q9 (hintCast q5 * HPrime.log p / q17) q24) (Tropic.fork q9 23 (fun h =>
                             Tropic.Op.sub q9 (max x 0) (Tropic.Step.zero q9)) fun h => Tropic.Step.zero q9)))) }
                           have q26 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q25 2 q10 31 rfl rfl)
                           have q27 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q26) 4
                           have q28 := @Iff.mp _ (¬Tropic.Cmp q9 q4 q17 (hnatCast q3.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                           have q29 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q9 q25 1 q17 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q25 3 _ 31 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q28)
                           have q30 := Tropic.Mag.ofUnit _ _ q16 _ (Tropic.Mag.negUnit _ _ _ q29)
                           have q33 := @Iff.mp _ (¬Tropic.Cmp q9 q14 q20 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                           have q34 := Tropic.Step.cmp_link q9 q15 q20 q10 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q33)
                           have q35 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q9 q16 _ q15 (@Tropic.Mag.leftMark q9 q16 _ _ (@Tropic.Mag.rootMark q9 q16)))
                           have q37 := Tropic.spot_intro q9 q25 5 (HPrime.log p) 31 rfl rfl
                           have q39 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q9 q10 2) (Tropic.Op.oneRow q9)
                           have q40 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q25 14 (1 / 2) 31 rfl rfl) _ _ (Tropic.spot_intro q9 q25 15 q22 31 rfl rfl) _ _ q39
                           have q41 := Tropic.Lin.rzPlus _ _ _ q40 _ (@Tropic.Lin.radd q9 q25 _ _ (@Tropic.spot_intro q9 q25 16 _ 31 rfl rfl) _ _ q37 _ _ (Tropic.spot_intro q9 q25 14 (1 / 2) 31 rfl rfl) (@Tropic.Op.subRow q9 _ _))
                           have q42 := Tropic.spot_intro q9 q25 16 (Tropic.Op.sub q9 (1 / 2) (HPrime.log p)) 31 rfl rfl
                           have q43 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q9 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                           have q46 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
                           have q48 := fun (q38 : ¬Tropic.Promo q9 true q22 (HPrime.log p)) => have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q37 q38)
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q42 q43) :); have q45 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q41) _ q44 :);
                             (Tropic.Lin.finish q9 q25 true q22 true (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.spot_intro q9 q25 15 q22 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                (Nat.pow 31 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 15)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 5)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))))) q45 0
                                (@Tropic.checked q9 q25 _ 31 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q46) :)
                           have q49 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48)
                           have q52 := fun (q50 : Tropic.Good q9 false false q22) => Tropic.Op.scalePos _ _ _ _ q46 (Tropic.Step.of_zero _ _ true q50)
                           let q53 := Tropic.Step.two q9
                           have q56 := fun (q54 : Tropic.Good q9 false false (Tropic.Op.inv q9 q17)) => Tropic.Step.cmp_z _ _ _ _ q28 (@Iff.mp _ _ (@Tropic.Step.inv_good q9 q17 _ rfl _ _) q54)
                           have q57 := Tropic.Step.prod_nz q9 (HPrime.log p) (Tropic.Op.inv q9 q17) q19 (Tropic.Op.divRow q9 (HPrime.log p) q17) (Tropic.Step.cmp_link _ q53 _ _ q49 q52) q56
                           have q58 := Tropic.Mag.ofMul _ _ _ _ q37 _ _ (@Tropic.spot_intro q9 q25 3 _ 31 rfl rfl) _ _ (Tropic.spot_intro q9 q25 6 q19 31 rfl rfl) (Tropic.Op.divRow q9 (HPrime.log p) q17) q57
                           have q61 := Tropic.Mag.ofUnit _ _ q16 _ (@Tropic.Mag.negUnit q9 q25 _ (@Tropic.Mag.ofPow q9 q25 _ _ (@Tropic.spot_intro q9 q25 7 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q25 0 _ 31 rfl rfl) 4 rfl
                             (@Tropic.Step.cmp_z q9 q4 _ q10 q11)))
                           have q62 := Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ (Tropic.spot_intro q9 q25 2 q10 31 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q53 _ _ q49 q52)
                             (Tropic.Mag.rightMark _ _ _ _ q35)
                           have q64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q25 _ (@Tropic.Lin.radd q9 q25 q18 _ (Tropic.spot_intro q9 q25 4 q18 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q25 17 _ 31 rfl rfl) x _
                             (@Tropic.spot_intro q9 q25 18 x 31 rfl rfl) (@Tropic.Op.subRow q9 x _)) _ (@Tropic.Lin.radd q9 q25 q23 _ (@Tropic.spot_intro q9 q25 19 q23 31 rfl rfl) x _ (@Tropic.spot_intro q9 q25 18 x 31 rfl rfl) _ _
                             (@Tropic.spot_intro q9 q25 20 _ 31 rfl rfl) (@Tropic.Op.subRow q9 _ x))) _ (@Tropic.Lin.rzPlus q9 q25 _ (@Tropic.Lin.radd q9 q25 _ _ (@Tropic.spot_intro q9 q25 20 _ 31 rfl rfl) q19 _
                             (Tropic.spot_intro q9 q25 6 q19 31 rfl rfl) q24 _ (@Tropic.spot_intro q9 q25 21 q24 31 rfl rfl) rfl) _ (@Tropic.Lin.radd q9 q25 _ _ (@Tropic.spot_intro q9 q25 22 _ 31 rfl rfl) q24 _
                             (@Tropic.spot_intro q9 q25 21 q24 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q25 17 _ 31 rfl rfl) (@Tropic.Op.subRow q9 _ q24)))
                           have q68 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q25 _ (@Tropic.Lin.radd q9 q25 q23 _ (Tropic.spot_intro q9 q25 19 q23 31 rfl rfl) x _ (@Tropic.spot_intro q9 q25 18 x 31 rfl rfl) _ _
                             (@Tropic.spot_intro q9 q25 20 _ 31 rfl rfl) (@Tropic.Op.subRow q9 _ x))) _ (@Tropic.Lin.radd q9 q25 _ _ (@Tropic.spot_intro q9 q25 23 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q25 24 _ 31 rfl rfl) _ _
                             (@Tropic.spot_intro q9 q25 20 _ 31 rfl rfl) (@Tropic.Op.subRow q9 _ _))
                           have q69 := Tropic.spot_intro q9 q25 24 (Tropic.Step.zero q9) 31 rfl rfl
                           have q70 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q9)
                           have q71 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ q69 (Tropic.Step.of_zero _ _ true q70)
                           have q72 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q68) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 24))) q71
                           have q73 := Tropic.Lin.ofGood _ _ true q23 false _ _ (Tropic.spot_intro q9 q25 18 x 31 rfl rfl) (@And.left _ _ hx)
                           have q74 := Tropic.spot_intro q9 q25 23 (Tropic.Op.sub q9 (max x 0) (Tropic.Step.zero q9)) 31 rfl rfl
                           have q81 := fun (q67 : ¬Tropic.Good q9 false false q23) => have q75 := (Tropic.Step.of_zero _ (Tropic.Op.sub q9 (max x 0) (Tropic.Step.zero q9)) true (Tropic.Op.maxComp q9 x (Tropic.Step.zero q9) q67) :);
                             have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 18)) q73 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 23))) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q74 q75) :); have q79 := (fun
                             (q77 : Tropic.Good q9 true true q23) => have q78 := (Tropic.Step.sign_zero _ q23 (Tropic.Op.maxX q9 x (Tropic.Step.zero q9)) q77 :); (q67 q78 :) :);
                             (Tropic.Lin.finish q9 q25 true q23 true (Tropic.Pack.spot (Nat.pow 31 19)) (Tropic.spot_intro q9 q25 19 q23 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 19)) (Tropic.Pack.spot (Nat.pow 31 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 31 23)) (Tropic.Pack.spot (Nat.pow 31 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 24)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 31 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 23))))) (Tropic.Lin.plus _ _ _ _ _ q72 _ q76) 0 (@Tropic.checked q9 q25 _ 31 rfl rfl) q79 :)
                           have q87 := @Iff.mp (q6 ≤ q24) (Tropic.Good q9 true true (Tropic.Op.sub q9 (hintCast q5 * HPrime.log p / q17) q24)) (@Tropic.Op.leSub q9 _ q24) (@And.right _ _ (@And.right _ _ (@Params.fare_step_trigger q2 p x)))
                           have q88 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q9 q25 22 _ 31 rfl rfl) q87
                           have q91 := @Iff.mp (x ≤ q6) (Tropic.Good q9 true true q18) (@Tropic.Op.leSub q9 x _) (@And.left _ _ (@And.right _ _ (@Params.fare_step_trigger q2 p x)))
                           have q99 := Tropic.spot_intro q9 q25 0 ((hnatCast q3.T ^ 4 : (NSA.Obj.El (fixed ℝ))) :) 31 rfl rfl
                           have q100 := Tropic.checked q9 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 2)) 4) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.spot (Nat.pow 31 3))))) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 31 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 7)) 4) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 31 0))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 31 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))))))) 31 rfl rfl
                           have q102 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q9 q16 _ q15 (@Tropic.Mag.leftMark q9 q16 _ _ (@Tropic.Mag.rootMark q9 q16)))
                           have q103 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q25 9 _ 31 rfl rfl) q102
                           have q104 := @Iff.mp _ (¬Tropic.Cmp q9 q14 (Scale.v (Params.d q2)) q10) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                           have q105 := Tropic.Mag.weak _ _ _ q53 _ _ (@Tropic.spot_intro q9 q25 8 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q25 9 _ 31 rfl rfl) (@Tropic.Step.cost_lb q9 _) (Tropic.Step.cmp_z _ _ _ _ q104)
                             (Tropic.Mag.twoMark q9 q16)
                           have q106 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q26) _ (Tropic.Mag.plus _ _ _ _ q103 _ q105)
                           have q107 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q25 2 q10 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q25 8 _ 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))) q34 _ q106
                             (@Tropic.checked q9 q25 _ 31 rfl rfl)
                           have q108 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q25 10 q20 31 rfl rfl) _ _ (Tropic.spot_intro q9 q25 2 q10 31 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q33)
                             (@Tropic.Mag.rightMark q9 q16 _ q15 (@Tropic.Mag.leftMark q9 q16 _ _ (@Tropic.Mag.rootMark q9 q16)))
                           have q109 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q25 2 q10 31 rfl rfl) _ _ (Tropic.spot_intro q9 q25 10 q20 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q34 _ q108
                             (@Tropic.checked q9 q25 _ 31 rfl rfl)
                           have q111 := @Iff.mp _ (¬Tropic.Cmp q9 q15 (Scale.v q3.h) q10) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))
                           have q112 := Tropic.Mag.weak _ _ _ q53 _ _ (@Tropic.spot_intro q9 q25 11 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q25 12 _ 31 rfl rfl) (@Tropic.Step.cost_lb q9 _) (Tropic.Step.cmp_z _ _ _ _ q111)
                             (Tropic.Mag.twoMark q9 q16)
                           have q113 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q25 q16 _ _ (@Tropic.spot_intro q9 q25 12 _ 31 rfl rfl) (@Tropic.Mag.rightMark q9 q16 _ _ (@Tropic.Mag.rootMark q9 q16))) _ q112
                           have q114 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q26) _ q113
                           have q115 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q25 2 q10 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q25 11 _ 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))) q34 _ q114
                             (@Tropic.checked q9 q25 _ 31 rfl rfl)
                           have q116 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q3.h) (Scale.v q3.G) q10) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
                           have q117 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 q25 13 _ 31 rfl rfl) _ _ (Tropic.spot_intro q9 q25 2 q10 31 rfl rfl) (@And.right _ _ (@And.right _ _ (@Settings.on_G q3)))
                             (Tropic.Step.cmp_z _ _ _ _ q116) (Tropic.Mag.leftMark _ _ _ _ q35)
                           have q118 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q25 2 q10 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q25 13 _ 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))) q34 _ q117
                             (@Tropic.checked q9 q25 _ 31 rfl rfl)
                           have q120 := fun (q1 : ¬AlmostEq q4 x q6) => have q32 := (fun (q31 : ¬Tropic.Cmp q9 q4 q10 q18) => q1 (@Iff.mpr _ _ (@Iff.refl _) q31) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _
                             (Tropic.spot_intro q9 q25 2 q10 31 rfl rfl) _ _ (Tropic.spot_intro q9 q25 4 q18 31 rfl rfl) (Classical.byContradiction q32) q34 (Tropic.Mag.leftMark _ _ _ _ q35) :); have q59 := (Tropic.Mag.plus _ _ _ _ q36 _
                             (Tropic.Mag.ofUnit _ _ q16 _ q58) :); have q60 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q27 _ q30) _ q59 :); have q66 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q34 :);
                             have q83 := (fun (q65 : Tropic.Cmp q9 q53 q18 q23) => Tropic.Step.cmp_link _ _ _ _ q65 q66 (Classical.byContradiction q81) :); have q84 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                             (Tropic.spot_intro q9 q25 19 q23 31 rfl rfl) q83 :); have q85 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q64) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19))) q84 :); have q93 := (fun
                             (q90 : Tropic.Good q9 true false q18) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q34 (Tropic.Step.sign_zero _ _ q90 q91) :); have q95 := (fun (q63 : ¬Tropic.Cmp q9 q53 q18 q19) =>
                             have q86 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q25 6 q19 31 rfl rfl) q63 :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) q86
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 22))) q88 :); (Tropic.Lin.finish q9 q25 true q18 false (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro q9 q25 4 q18 31 rfl rfl) (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 31 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 19)) (Tropic.Pack.spot (Nat.pow 31 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20))))) (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 20)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21)))) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 31 22)) (Tropic.Pack.spot (Nat.pow 31 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19)))) (Tropic.Pack.plus
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 22))))) (Tropic.Lin.plus _ _ _ _ _ q85 _ q89) 0 (@Tropic.checked q9 q25 _ 31 rfl rfl) q93 :) :);
                             have q96 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q25 4 q18 31 rfl rfl) _ _ (Tropic.spot_intro q9 q25 6 q19 31 rfl rfl) (Classical.byContradiction q95) q66 (Tropic.Mag.twoMark q9 q16) :);
                             have q97 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 q25 q16 _ (@Tropic.Mag.strong q9 q25 q16 q4 q10 _ (Tropic.spot_intro q9 q25 2 q10 31 rfl rfl) _ _
                             (@Tropic.spot_intro q9 q25 7 _ 31 rfl rfl) q11 q34) 4) _ q96 :); have q98 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q61 _ q62) _ q97 :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ q99 _ _
                             (Tropic.spot_intro q9 q25 1 q17 31 rfl rfl) q28 q13 _ (Tropic.Mag.plus _ _ _ _ q60 _ q98) q100 :); have q110 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q101 q107) q109 :);
                             have q119 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q110 q115) q118 :); (Tropic.Mag.finish _ _ q119 :)
                           exact Classical.byContradiction q120))).1

end Sync

end OAI.NumberTheory.RankCircuits.Square
