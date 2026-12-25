-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.STA.Deck

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

open scoped CastFees

namespace Station.Ticket

variable {z : Station} {s t : Slot} {x y : ℝˢ} {i j : ℕˢ}
  (a : z.Ticket s x i) {p : HPrime} {M N : Swatch}

include a

private theorem root_via (b : z.Ticket s y j) {A} (h : z.Pass x y A)
    (f : z.X s ⟶ₕ z.X s)
    (sq : (z.ver s (z.powMat z.q (-j))).comp (z.ver s A) =
      f.comp (z.ver s (z.powMat z.q (-i)))) :
    a.root.label.Arrow b.root.label f (fun p => z.ver₂ s p A) := by
  have cold : (z.perron s y j).comp (z.vx x y A) = f.comp (z.perron s x i) := by
    rw [perron,perron,Hom.comp_assoc,z.ev_vx a.live h,← Hom.comp_assoc,sq,Hom.comp_assoc]
  exact ⟨z.track A,
    z.maps_vx (z.perron s x i) (z.perron s y j) (f := f) h cold,
    fun {p} hp => z.maps_vy (z.ey₂ s p x) (z.ey₂ s p y)
      (f := z.ver₂ s p A) h hp (z.ey₂_vy₂ a.live hp h)⟩

theorem arrow_ver (b : z.Ticket s y i) (hm : z.Worn M) (hn : z.Worn N)
    {A} (ha : z.OK A) (hxy : x + z.ht A ≤ₐ[z.sharp.v] y)
    (k : ∀ p, z.Has p → z.FliesV s p (M p) (N p) A) :
    (a.deck M).Arrow (b.deck N) (z.ver s A)
      (fun p => z.verY s p (M p) (N p) A) := by
  have h : z.Pass x y A := ⟨a.wide.width,b.wide.width,ha,hxy⟩
  exact a.arrow b _ (a.root_via b h _ (z.ver_scalar_comm a.live a.seat.cheapNeg h.cheap).symm)
    (fun p hp => z.pour_ver a.live hp a.seat (hm p hp) (hn p hp) ha (k p hp))

section
variable (b : z.Ticket s y j) (hij : i ≤ j) (hxy : x + (z.fare z.q j - z.fare z.q i) ≤ₐ[z.sharp.v] y)
include b hij hxy

private theorem root_ascend :
    a.root.label.Arrow b.root.label (Hom.id _)
      (fun p => z.ver₂ s p (z.powMat z.q (j-i))) := by
  have h : z.Pass x y (z.powMat z.q (j-i)) := by
    have e : ((j-i:ℕˢ) : ℤˢ) = j - i := by (suffices q0 : ∀ {i j : ℕ}, i ≤ j → Nat.cast (j - i) = HSub.hSub (α := ℤ) (Nat.cast j) (Nat.cast i) from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               have q16 := @instSubHy._proof_1 ℤ Int.instSub (hnatCast j) (hnatCast i)
                                               have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2
                                                 (@Transfer.Prog.models_empty q1) q3 :); have q26 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 j q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q4 q6 q5 :);
                                                 have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q25 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) =>
                                                 have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :);
                                                 have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q2 (q9.run i)) q11 (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
                                                 (@instSubHy._proof_1 ℕ instSubNat j i) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (j - i) _ (fun i => q4 (q9.run i) - q2 (q9.run i))
                                                 (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (j - i)) _ q14 :);
                                                 have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt j) _ q11 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast j) _ (fun i =>
                                                 Nat.cast (q4 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q2 (q9.run i))
                                                 (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt i) _ q19 :);
                                                 have q21 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast i) _ (fun i => Nat.cast (q2 (q9.run i))) q18 q20 :); have q22 := (Transfer.tr_eq _ _ (hnatCast (j - i)) _ _ _ q15
                                                 (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q21) :); have q24 := (Transfer.finish _ _ q22 (fun (q23 : ShelfModel.Sample) => q0 (q10 q23)) :); (Transfer.doneBase q9.stage _ q24 :) :);
                                                 (Transfer.dischargeProof _ _ _ hij _ q8 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q28 :)
                                               exact Transfer.doneClose _ _ q30); clear i j a b hij hxy root_ascend; intro i j hij); exact Int.ofNat_sub hij
    rw [← z.fare_sub_exp, ← e] at hxy
    rw [← e]
    exact ⟨a.wide.width,b.wide.width,z.ok_powMat ..,by (set_option backward.isDefEq.respectTransparency false in
                                                        let q2 := z.toParams
                                                        let q3 := q2.toSettings
                                                        let q4 := Scale.v q3.sharp
                                                        let q5 := q3.q
                                                        let q6 := Params.ht q2 (Params.powMat q2 q5 (hnatCast (j - i)))
                                                        let q7 := x + q6
                                                        have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                                        let q11 := q7 - y
                                                        let q12 := max q11 0
                                                        let q13 := Tropic.Step.zero q10
                                                        let q14 := Tropic.Op.sub q10 q12 q13
                                                        let q15 := Params.fare q2 q5 (hnatCast (j - i))
                                                        let q16 := max (x + q15 - y) 0
                                                        let q17 := Tropic.Step.one q10
                                                        let q18 := Tropic.Op.sub q10 q6 (hintCast (hnatCast (j - i)) * HPrime.log q5 / hnatCast q3.n)
                                                        let q19 : (Tropic.Basis q10) := { base := 31, env := Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q16) fun h => q17) (Tropic.fork q10 2
                                                                                            (fun h => q12) fun h => q14)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => x) fun h => q6) (Tropic.fork q10 6 (fun h => q7) fun h => q11)))
                                                                                            (Tropic.fork q10 11 (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => y) fun h => Tropic.Op.sub q10 q12 q11) (Tropic.fork q10 10 (fun h => q13)
                                                          fun h => hintCast (hnatCast (j - i)) * HPrime.log q5 / hnatCast q3.n)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => x + q15) fun h => x + q15 - y) (Tropic.fork q10 14 (fun h =>
                                                          Tropic.Op.sub q10 q16 (x + q15 - y)) fun h => q18))) }
                                                        have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q19 4 x 31 rfl rfl) _ _ (Tropic.spot_intro q10 q19 5 q6 31 rfl rfl) _ _ (Tropic.spot_intro q10 q19 6 q7 31 rfl rfl) (@Eq.refl
                                                          (NSA.Obj.El (fixed ℝ)) q7)
                                                        have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q19 7 q11 31 rfl rfl) _ _ (Tropic.spot_intro q10 q19 8 y 31 rfl rfl) _ _ (Tropic.spot_intro q10 q19 6 q7 31 rfl rfl)
                                                          (Tropic.Op.subRow q10 q7 y)
                                                        have q22 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzNeg _ _ _ q21)
                                                        have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q19 _ _ (@Tropic.spot_intro q10 q19 9 _ 31 rfl rfl) q11 _ (Tropic.spot_intro q10 q19 7 q11 31 rfl rfl) q12 _
                                                          (@Tropic.spot_intro q10 q19 2 q12 31 rfl rfl) (@Tropic.Op.subRow q10 q12 q11)) _ (@Tropic.Lin.rzNeg q10 q19 _ (@Tropic.Lin.radd q10 q19 q14 _
                                                          (@Tropic.spot_intro q10 q19 3 q14 31 rfl rfl) q13 _ (@Tropic.spot_intro q10 q19 10 q13 31 rfl rfl) q12 _ (@Tropic.spot_intro q10 q19 2 q12 31 rfl rfl)
                                                          (@Tropic.Op.subRow q10 q12 q13)))
                                                        have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q19 _ (@Tropic.Lin.radd q10 q19 x _ (Tropic.spot_intro q10 q19 4 x 31 rfl rfl) _ _
                                                          (@Tropic.spot_intro q10 q19 11 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q10 q19 12 _ 31 rfl rfl) rfl)) _ (@Tropic.Lin.radd q10 q19 _ _ (@Tropic.spot_intro q10 q19 13 _ 31 rfl rfl) y _
                                                          (Tropic.spot_intro q10 q19 8 y 31 rfl rfl) _ _ (@Tropic.spot_intro q10 q19 12 _ 31 rfl rfl) (@Tropic.Op.subRow q10 _ y))
                                                        have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q19 _ (@Tropic.Lin.radd q10 q19 _ _ (@Tropic.spot_intro q10 q19 14 _ 31 rfl rfl) _ _
                                                          (@Tropic.spot_intro q10 q19 13 _ 31 rfl rfl) q16 _ (@Tropic.spot_intro q10 q19 0 q16 31 rfl rfl) (@Tropic.Op.subRow q10 q16 _))) _ (@Tropic.Lin.radd q10 q19 q18 _
                                                          (@Tropic.spot_intro q10 q19 15 q18 31 rfl rfl) _ _ (@Tropic.spot_intro q10 q19 11 _ 31 rfl rfl) q6 _ (Tropic.spot_intro q10 q19 5 q6 31 rfl rfl) (@Tropic.Op.subRow q10 q6 _))
                                                        have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q22 _ q23) _ (Tropic.Lin.rzPlus _ _ _ q24 _ q25)
                                                        have q27 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13)
                                                        have q28 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q10 q19 10 q13 31 rfl rfl) q27
                                                        have q30 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q10 q19 _ (@Tropic.Lin.radd q10 q19 q14 _ (@Tropic.spot_intro q10 q19 3 q14 31 rfl rfl) q13 _
                                                          (Tropic.spot_intro q10 q19 10 q13 31 rfl rfl) q12 _ (Tropic.spot_intro q10 q19 2 q12 31 rfl rfl) (@Tropic.Op.subRow q10 q12 q13)))
                                                        have q31 := Tropic.Lin.ofGood _ _ false q12 false _ _ (Tropic.spot_intro q10 q19 10 q13 31 rfl rfl) rfl
                                                        let q36 := q3.bar
                                                        have q37 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q3.u) q36 q17) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                        have q38 := Tropic.Step.cmp_link q10 (Scale.v q3.r) q36 q17 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q37)
                                                        have q47 := @Iff.mp (q6 ≤ q15) (Tropic.Good q10 true true q18) (@Tropic.Op.leSub q10 q6 _) (Params.ht_powMat q2 q5 (j - i))
                                                        have q48 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q10 q19 15 q18 31 rfl rfl) q47
                                                        have q49 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q10 q19 14 _ 31 rfl rfl) (@Tropic.Op.maxX q10 _ q13)
                                                        have q50 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 14)) q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) q48
                                                        let q64 := Tropic.Step.two q10
                                                        have q70 := Tropic.checked q10 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot
                                                          (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.swap
                                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 2)) 1))) 31 rfl rfl
                                                        have q75 := @Iff.mp _ (¬Tropic.Cmp q10 q4 q17 q16) (@Iff.refl _) hxy
                                                        have q76 := Tropic.checked q10 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))))) 31 rfl rfl
                                                        have q78 := fun (q1 : ¬AlmostLE q4 q7 y) => have q35 := (fun (q34 : ¬Tropic.Cmp q10 q4 q17 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q39 := (Tropic.Step.cmp_link _ _ _ _
                                                          (Classical.byContradiction q35) q38 :); have q41 := (fun (q29 : ¬Tropic.Good q10 false false (Tropic.Op.sub q10 q12 q11)) => have q32 := (Tropic.Lin.ofGood _ _ false q12 false _ _
                                                          (Tropic.spot_intro q10 q19 3 q14 31 rfl rfl) (Tropic.Op.maxComp q10 q11 q13 q29) :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) q31 (Tropic.Pack.spot
                                                          (Nat.pow 31 3)) q32 :); (Tropic.Lin.finish q10 q19 false q12 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q10 q19 2 q12 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q33) 0 (@Tropic.checked q10 q19 _ 31 rfl rfl) q39 :) :);
                                                          have q42 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q41) :); have q43 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q10 q19 9 _ 31 rfl rfl) q42 :);
                                                          have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ _
                                                          (Tropic.Lin.ofZero _ _ true q14 _ q26) _ q44 :); have q57 := (fun (q52 : Tropic.Good q10 true true q14) => have q53 := (Tropic.Step.sign_zero _ q14
                                                          (Tropic.Op.maxY q10 q11 q13) q52 :); have q54 := (Tropic.Lin.ofGood _ _ false q12 false _ _ (Tropic.spot_intro q10 q19 3 q14 31 rfl rfl) q53 :); have q55 := (Tropic.Lin.plus _ _ _ _
                                                          (Tropic.Pack.spot (Nat.pow 31 10)) q31 (Tropic.Pack.spot (Nat.pow 31 3)) q54 :); (Tropic.Lin.finish q10 q19 false q12 false (Tropic.Pack.spot (Nat.pow 31 2))
                                                          (Tropic.spot_intro q10 q19 2 q12 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot
                                                          (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3))))
                                                          (Tropic.Lin.plus _ _ _ _ _ q30 _ q55) 0 (@Tropic.checked q10 q19 _ 31 rfl rfl) q39 :) :); have q59 := (fun (q8 : ¬Tropic.Promo q10 true q14 q16) =>
                                                          have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q19 0 q16 31 rfl rfl) q8 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 31 0))) q46 _ q50 :); (Tropic.Lin.finish q10 q19 true q14 true (Tropic.Pack.spot (Nat.pow 31 3)) (@Tropic.spot_intro q10 _ 3 q14 31 rfl rfl) (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 5)))
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 8)))
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 7)))
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10)))
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4))
                                                          (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot
                                                          (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14))
                                                          (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot
                                                          (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))))
                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))))))
                                                          (Tropic.Lin.plus _ _ _ _ _ q45 _ q51) 0 (@Tropic.checked q10 q19 _ 31 rfl rfl) q57 :) :); have q60 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59) :);
                                                          have q63 := (fun (q61 : Tropic.Good q10 false false q14) => Tropic.Lin.finish q10 q19 false q12 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q10 q19 2 q12 31 rfl rfl)
                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3)))) (@Tropic.Lin.plus q10 q19 _ q12 _ q30 _
                                                          (@Tropic.Lin.plus q10 q19 _ q12 _ q31 _ (@Tropic.Lin.ofGood q10 q19 _ q12 _ q14 _ (Tropic.spot_intro q10 q19 3 q14 31 rfl rfl) q61))) 0 (@Tropic.checked q10 q19 _ 31 rfl rfl) q39 :);
                                                          have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q19 1 q17 31 rfl rfl) _ _ (Tropic.spot_intro q10 q19 2 q12 31 rfl rfl) (Classical.byContradiction q35) q38
                                                          (Tropic.Mag.rootMark q10 q4) :); have q66 := (Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q10 q19 3 q14 31 rfl rfl) _ _ (Tropic.spot_intro q10 q19 0 q16 31 rfl rfl) q60 q63
                                                          (Tropic.Mag.twoMark q10 q4) :); have q72 := (fun (q67 : ¬Tropic.Cmp q10 q64 q12 q14) => have q68 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                          (Tropic.spot_intro q10 q19 3 q14 31 rfl rfl) q67 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) q31 (Tropic.Pack.spot (Nat.pow 31 3)) q68 :);
                                                          (Tropic.Lin.finish q10 q19 false q12 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q10 q19 2 q12 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                          (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q69) 0 q70 q39 :) :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _
                                                          (Tropic.spot_intro q10 q19 2 q12 31 rfl rfl) _ _ (Tropic.spot_intro q10 q19 3 q14 31 rfl rfl) (Classical.byContradiction q72) q39 (Tropic.Mag.twoMark q10 q4) :);
                                                          have q74 := (Tropic.Mag.plus _ _ _ _ q65 _ (Tropic.Mag.plus _ _ _ _ q66 _ q73) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q19 0 q16 31 rfl rfl) _ _
                                                          (Tropic.spot_intro q10 q19 1 q17 31 rfl rfl) q75 (Tropic.Step.cmp_link _ q64 _ _ q60 q63) _ q74 q76 :); (Tropic.Mag.finish _ _ q77 :)
                                                        exact Classical.byContradiction q78)⟩
  refine a.root_via b h _ ?_
  rw [← z.ver_mul a.live b.seat.cheapNeg h.cheap,
    ← z.powMat_add, ← add_sub_assoc, neg_add_cancel, zero_sub, Hom.id_comp]

theorem ascend (hm : z.Worn M) :
    (a.deck M).Arrow (b.deck M) (Hom.id _) (fun _ => Hom.id _) :=
  a.arrow b _ (a.root_ascend b hij hxy)
    (fun p hp => z.pour_more a.live hp a.seat b.seat (hm p hp) hij)

theorem spec_ascend (hp : z.Has p) (hm : z.Valid (M p)) :
    (a.deck M).Spec (b.deck M) p (Hom.id _) (Hom.id _) :=
  a.spec b hp _ (a.root_ascend b hij hxy) (z.pour_more a.live hp a.seat b.seat hm hij)
end

theorem arrow_ev (hy : z.Width y) (h : y + z.fare z.q i ≤ₐ[z.sharp.v] x) :
    (z.sec y).Arrow (a.deck .canon) (z.ev s y) (fun p => z.ey s p y) := by
  have ha : z.Pass y x (z.powMat z.q i) :=
    ⟨hy,a.wide.width,z.ok_powMat ..,by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 := z.toParams
                                        let q3 := q2.toSettings
                                        let q4 := Scale.v q3.sharp
                                        let q5 := q3.q
                                        let q6 := Params.ht q2 (Params.powMat q2 q5 (hnatCast i))
                                        let q7 := y + q6
                                        have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                        let q10 := q7 - x
                                        let q11 := max q10 0
                                        let q12 := Tropic.Step.zero q9
                                        let q13 := Tropic.Op.sub q9 q11 q12
                                        let q14 := Params.fare q2 q5 (hnatCast i)
                                        let q15 := Tropic.Step.one q9
                                        let q16 := Tropic.Op.sub q9 q6 (hintCast (hnatCast i) * HPrime.log q5 / hnatCast q3.n)
                                        let q17 : (Tropic.Basis q9) := { base := 31, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q13) fun h => q12) (Tropic.fork q9 2 (fun h => q11) fun h => max
                                                                           (y + q14 - x) 0)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => q15) fun h => y) (Tropic.fork q9 6 (fun h => q6) fun h => q7))) (Tropic.fork q9 11 (Tropic.fork q9 9
                                          (Tropic.fork q9 8 (fun h => q10) fun h => x) (Tropic.fork q9 10 (fun h => Tropic.Op.sub q9 q11 q10) fun h => hintCast (hnatCast i) * HPrime.log q5 / hnatCast q3.n)) (Tropic.fork q9 13
                                          (Tropic.fork q9 12 (fun h => y + q14) fun h => y + q14 - x) (Tropic.fork q9 14 (fun h => Tropic.Op.sub q9 (max (y + q14 - x) 0) (y + q14 - x)) fun h => q16))) }
                                        have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q17 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q12 31 rfl rfl) _ _ (Tropic.spot_intro q9 q17 2 q11 31 rfl rfl)
                                          (Tropic.Op.subRow q9 q11 q12)
                                        have q19 := Tropic.Lin.ofZero _ _ false q11 _ (Tropic.Lin.rzNeg _ _ _ q18)
                                        have q20 := Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q9 q17 1 q12 31 rfl rfl) rfl
                                        let q22 := Tropic.Step.two q9
                                        have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q17 5 y 31 rfl rfl) _ _ (Tropic.spot_intro q9 q17 6 q6 31 rfl rfl) _ _ (Tropic.spot_intro q9 q17 7 q7 31 rfl rfl) rfl
                                        have q25 := Tropic.Lin.rzPlus _ _ _ q24 _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 q10 _ (@Tropic.spot_intro q9 q17 8 q10 31 rfl rfl) x _ (@Tropic.spot_intro q9 q17 9 x 31 rfl rfl) q7 _
                                          (Tropic.spot_intro q9 q17 7 q7 31 rfl rfl) (@Tropic.Op.subRow q9 q7 x)))
                                        have q26 := Tropic.Lin.rzPlus _ _ _ q25 _ (@Tropic.Lin.rzPlus q9 q17 _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 10 _ 31 rfl rfl) q10 _ (@Tropic.spot_intro q9 q17 8 q10 31 rfl rfl) q11 _
                                          (Tropic.spot_intro q9 q17 2 q11 31 rfl rfl) (@Tropic.Op.subRow q9 q11 q10)) _ (Tropic.Lin.rzNeg _ _ _ q18))
                                        have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 y _ (Tropic.spot_intro q9 q17 5 y 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 11 _ 31 rfl rfl) _ _
                                          (@Tropic.spot_intro q9 q17 12 _ 31 rfl rfl) rfl)) _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 13 _ 31 rfl rfl) x _ (@Tropic.spot_intro q9 q17 9 x 31 rfl rfl) _ _
                                          (@Tropic.spot_intro q9 q17 12 _ 31 rfl rfl) (@Tropic.Op.subRow q9 _ x))
                                        have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 14 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 13 _ 31 rfl rfl) _ _
                                          (@Tropic.spot_intro q9 q17 3 _ 31 rfl rfl) (@Tropic.Op.subRow q9 _ _))) _ (@Tropic.Lin.radd q9 q17 q16 _ (@Tropic.spot_intro q9 q17 15 q16 31 rfl rfl) _ _
                                          (@Tropic.spot_intro q9 q17 11 _ 31 rfl rfl) q6 _ (Tropic.spot_intro q9 q17 6 q6 31 rfl rfl) (@Tropic.Op.subRow q9 q6 _))
                                        have q29 := Tropic.Lin.rzPlus _ _ _ q26 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q28)
                                        have q30 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q12)
                                        have q31 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q9 q17 1 q12 31 rfl rfl) q30
                                        let q37 := q3.bar
                                        have q38 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q3.u) q37 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                        have q39 := Tropic.Step.cmp_link q9 (Scale.v q3.r) q37 q15 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q38)
                                        have q47 := @Iff.mp (q6 ≤ q14) (Tropic.Good q9 true true q16) (@Tropic.Op.leSub q9 q6 _) (Params.ht_powMat q2 q5 i)
                                        have q48 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q9 q17 15 q16 31 rfl rfl) q47
                                        have q49 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q9 q17 14 _ 31 rfl rfl) (@Tropic.Op.maxX q9 _ q12)
                                        have q50 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 14)) q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) q48
                                        have q71 := fun (q1 : ¬AlmostLE q4 q7 x) => have q36 := (fun (q35 : ¬Tropic.Cmp q9 q4 q15 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q35) :); have q40 := (Tropic.Step.cmp_link _ _ _ _
                                          (Classical.byContradiction q36) q39 :); have q42 := (fun (q32 : ¬Tropic.Good q9 false false (Tropic.Op.sub q9 q11 q10)) => have q33 := (Tropic.Lin.ofGood _ _ false q11 false _ _
                                          (Tropic.spot_intro q9 q17 0 q13 31 rfl rfl) (Tropic.Op.maxComp q9 q10 q12 q32) :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 1)) q20 (Tropic.Pack.spot
                                          (Nat.pow 31 0)) q33 :); (Tropic.Lin.finish q9 q17 false q11 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q9 q17 2 q11 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1))
                                          (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q34) 0 (@Tropic.checked q9 q17 _ 31 rfl rfl) q40 :) :); have q43 := (Tropic.Step.of_zero _ _ true
                                          (Classical.byContradiction q42) :); have q44 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q9 q17 10 _ 31 rfl rfl) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                          (Nat.pow 31 1)) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q29) _ q45 :); have q57 := (fun
                                          (q52 : Tropic.Good q9 true true q13) => have q53 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxY q9 q10 q12) q52 :); have q54 := (Tropic.Lin.ofGood _ _ false q11 false _ _
                                          (Tropic.spot_intro q9 q17 0 q13 31 rfl rfl) q53 :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 1)) q20 (Tropic.Pack.spot (Nat.pow 31 0)) q54 :);
                                          (Tropic.Lin.finish q9 q17 false q11 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q9 q17 2 q11 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.spot
                                          (Nat.pow 31 0)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q55) 0 (@Tropic.checked q9 q17 _ 31 rfl rfl) q40 :) :); have q59 := (fun (q23 : ¬Tropic.Promo q9 true q13 (max (y + q14 - x) 0)) =>
                                          have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) (@Tropic.Lin.ofNotPromo q9 q17 q13 _ _ _ (@Tropic.spot_intro q9 q17 3 _ 31 rfl rfl) q23) _ q50 :);
                                          (Tropic.Lin.finish q9 q17 true q13 true (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.spot_intro q9 q17 0 q13 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))) (Tropic.Pack.swap
                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot
                                          (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))))
                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))))))
                                          (Tropic.Lin.plus _ _ _ _ _ q46 _ q51) 0 (@Tropic.checked q9 q17 _ 31 rfl rfl) q57 :) :); have q60 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59) :); have q63 := (fun
                                          (q61 : Tropic.Good q9 false false q13) => Tropic.Lin.finish q9 q17 false q11 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q9 q17 2 q11 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 31 1)) (Tropic.Pack.spot (Nat.pow 31 0)))) (@Tropic.Lin.plus q9 q17 _ q11 _ q19 _ (@Tropic.Lin.plus q9 q17 _ q11 _ q20 _ (@Tropic.Lin.ofGood q9 q17 _ q11 _ q13 _
                                          (Tropic.spot_intro q9 q17 0 q13 31 rfl rfl) q61))) 0 (@Tropic.checked q9 q17 _ 31 rfl rfl) q40 :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 4 q15 31 rfl rfl) _ _
                                          (Tropic.spot_intro q9 q17 2 q11 31 rfl rfl) (Classical.byContradiction q36) q39 (Tropic.Mag.rootMark q9 q4) :); have q67 := (fun (q21 : Tropic.Cmp q9 q22 q11 q13) =>
                                          have q65 := (Tropic.Mag.plus _ _ _ _ q64 _ (@Tropic.Mag.plus q9 q17 q4 _ (@Tropic.Mag.weak q9 q17 q4 q22 q13 _ (Tropic.spot_intro q9 q17 0 q13 31 rfl rfl) _ _
                                          (@Tropic.spot_intro q9 q17 3 _ 31 rfl rfl) q60 q63 (@Tropic.Mag.twoMark q9 q4)) _ (@Tropic.Mag.weak q9 q17 q4 q22 q11 _ (Tropic.spot_intro q9 q17 2 q11 31 rfl rfl) q13 _
                                          (Tropic.spot_intro q9 q17 0 q13 31 rfl rfl) q21 q40 (@Tropic.Mag.twoMark q9 q4))) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 q17 3 _ 31 rfl rfl) _ _
                                          (Tropic.spot_intro q9 q17 4 q15 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) (Tropic.Step.cmp_link _ q22 _ _ q60 q63) _ q65 (@Tropic.checked q9 q17 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :) :);
                                          have q68 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q17 0 q13 31 rfl rfl) q67 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 1)) q20 (Tropic.Pack.spot
                                          (Nat.pow 31 0)) q68 :); (Tropic.Lin.finish q9 q17 false q11 false (Tropic.Pack.spot (Nat.pow 31 2)) (@Tropic.spot_intro _ _ 2 _ 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q69) 0 (@Tropic.checked q9 q17 _ 31 rfl rfl) q40 :)
                                        exact Classical.byContradiction q71)⟩
  have cold : (z.perron s x i).comp (z.vx y x (z.powMat z.q i)) =
      (z.ev s y).comp (Hom.id _) := by
    rw [perron,Hom.comp_assoc,z.ev_vx a.live ha,← Hom.comp_assoc,
      ← z.ver_mul a.live a.seat.cheapNeg ha.cheap, ← z.powMat_add, neg_add_cancel,
      z.powMat_zero, z.ver_one a.live, Hom.id_comp, Hom.comp_id]
  refine ⟨fun p => (z.ver₂ s p (z.powMat z.q i)).comp (z.ey₂ s p y), ?_, ?_⟩
  · refine ⟨z.track (z.powMat z.q i),
      z.maps_vx (Hom.id (z.V y)) (z.perron s x i) (f := z.ev s y) ha cold, ?_⟩
    intro p hp
    exact z.maps_vy (Hom.id (z.V₂ y p)) (z.ey₂ s p x)
      (f := (z.ver₂ s p (z.powMat z.q i)).comp (z.ey₂ s p y)) ha hp
      (by rw [Hom.comp_id,z.ey₂_vy₂ a.live hp ha])
  · intro p hp
    exact (z.pour_ey a.live hp a.seat hy).maps

section
variable (b : z.Ticket t x i) (ht : t ≤ s)
include b ht

private theorem root_res :
    a.root.label.Arrow b.root.label (z.res s t) (fun p => z.res₂ s t p) := by
  have cold : z.perron t x i = (z.res s t).comp (z.perron s x i) := by
    rw [perron,perron,← Hom.comp_assoc,z.res_ver a.live ht a.seat.cheapNeg,
      Hom.comp_assoc,z.res_ev a.live ht a.wide.width]
  exact ⟨Knobs.id z.w, Stage.maps_via_id cold, fun {p} hp =>
    Stage.maps_via_id (z.res₂_ey₂ a.live ht hp a.wide.width).symm⟩

theorem arrow_res (hm : z.Worn M) :
    (a.deck M).Arrow (b.deck M) (z.res s t) (fun p => z.resY s t p (M p)) :=
  a.arrow b _ (a.root_res b ht) (fun p hp => z.pour_res a.live ht hp a.seat (hm p hp))

theorem spec_res' (hp : z.Has p) (hm : z.Valid (M p)) :
    (a.deck M).Spec (b.deck M) p (z.res s t) (z.resY s t p (M p)) :=
  a.spec b hp _ (a.root_res b ht) (z.pour_res a.live ht hp a.seat hm)
end

set_option maxHeartbeats 4000000 in
theorem spec_id (b : z.Ticket s y j) (hp : z.Has p) (hm : z.Valid (M p)) :
    (a.deck M).Spec (b.deck M) p (Hom.id _) (Hom.id _) := by
  obtain ⟨k,hk,hi,hj⟩ : ∃ k, z.Seat k ∧ i ≤ k ∧ j ≤ k := by
    rcases le_total i j with h|h
    · exact ⟨j,b.seat,h,le_rfl⟩
    · exact ⟨i,a.seat,le_rfl,h⟩
  have c : z.Ticket s (x+y+z.fare z.q k) k := ⟨a.live,by (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 := z.toParams
                                                          let q3 := q2.toSettings
                                                          let q4 := q3.q
                                                          let q5 := x + y + Params.fare q2 q4 (hnatCast k)
                                                          have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                          let q9 := Params.d q2
                                                          let q10 := Scale.v q9
                                                          let q11 := Tropic.Step.one q8
                                                          let q14 := Params.floorWide q2
                                                          let q15 := Tropic.Op.sub q8 q14 q11
                                                          have q16 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
                                                          let q17 := Tropic.Op.sub q8 q14 y
                                                          let q18 : (Hy ℝ) := hintCast (hnatCast k)
                                                          let q19 := HPrime.log q4
                                                          let q20 := q18 * q19
                                                          let q21 : (Hy ℝ) := hnatCast q3.n
                                                          let q22 := q20 / q21
                                                          have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                          let q24 := Tropic.Op.inv q8 2
                                                          let q25 := Tropic.Op.sub q8 q14 x
                                                          let q26 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                                          let q27 := Tropic.Op.sub q8 q26 q19
                                                          let q28 := Tropic.Op.sub q8 q14 q5
                                                          let q29 := Tropic.Op.inv q8 q21
                                                          let q30 : (Tropic.Basis q8) := { base := 35, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q5) fun h =>
                                                                                             Tropic.Step.cost q8 q14)) (Tropic.fork q8 3 (fun h => q14) (Tropic.fork q8 4 (fun h => q17) fun h => q10))) (Tropic.fork q8 8 (Tropic.fork q8 6
                                                                                             (fun h => Tropic.Step.cost q8 q10) (Tropic.fork q8 7 (fun h => x) fun h => y)) (Tropic.fork q8 9 (fun h => x + y) (Tropic.fork q8 10 (fun h => q22)
                                                                                             fun h => q24)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => q15) (Tropic.fork q8 13 (fun h => q25) fun h =>
                                                            Tropic.Op.sub q8 q18 (hnatCast k))) (Tropic.fork q8 15 (fun h => hnatCast k) (Tropic.fork q8 16 (fun h => q18) fun h => q26))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q27)
                                                            (Tropic.fork q8 19 (fun h => q19) fun h => q28)) (Tropic.fork q8 21 (fun h => q20) (Tropic.fork q8 22 (fun h => q29) fun h => q18 / q21)))) }
                                                          have q31 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q30 11 q24 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) _ _ q16
                                                          have q32 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q31) 2
                                                          have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 _ _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 9 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 10 _ 35 rfl rfl) q5 _
                                                            (@Tropic.spot_intro q8 _ 1 q5 35 rfl rfl) rfl)) _ q32
                                                          have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 _ _ (@Tropic.Lin.radd q8 _ x _ (@Tropic.spot_intro q8 _ 7 x 35 rfl rfl) y _ (@Tropic.spot_intro q8 _ 8 y 35 rfl rfl) _ _
                                                            (@Tropic.spot_intro q8 _ 9 _ 35 rfl rfl) rfl)) _ q33
                                                          have q35 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q30 _ (@Tropic.Lin.radd q8 q30 q15 _ (@Tropic.spot_intro q8 q30 12 q15 35 rfl rfl) q11 _
                                                            (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) q14 _ (@Tropic.spot_intro q8 q30 3 q14 35 rfl rfl) (@Tropic.Op.subRow q8 q14 q11))) 2
                                                          have q36 := Tropic.Lin.rzPlus _ _ _ q35 _ (@Tropic.Lin.rzPlus q8 q30 _ (@Tropic.Lin.radd q8 q30 q25 _ (@Tropic.spot_intro q8 q30 13 q25 35 rfl rfl) x _
                                                            (@Tropic.spot_intro q8 q30 7 x 35 rfl rfl) q14 _ (@Tropic.spot_intro q8 q30 3 q14 35 rfl rfl) (@Tropic.Op.subRow q8 q14 x)) _ (@Tropic.Lin.radd q8 q30 q17 _
                                                            (@Tropic.spot_intro q8 q30 4 q17 35 rfl rfl) y _ (@Tropic.spot_intro q8 q30 8 y 35 rfl rfl) q14 _ (@Tropic.spot_intro q8 q30 3 q14 35 rfl rfl) (@Tropic.Op.subRow q8 q14 y)))
                                                          have q37 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q34 _ q36)
                                                          have q40 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q8 q30 _ (@Tropic.Lin.radd q8 q30 _ _ (@Tropic.spot_intro q8 q30 14 _ 35 rfl rfl) _ _
                                                            (@Tropic.spot_intro q8 q30 15 _ 35 rfl rfl) q18 _ (Tropic.spot_intro q8 q30 16 q18 35 rfl rfl) (@Tropic.Op.subRow q8 q18 _)))
                                                          have q41 := Tropic.spot_intro q8 q30 15 (hnatCast k) 35 rfl rfl
                                                          have q42 := Tropic.Lin.ofGood _ _ true q18 false _ _ q41 (trop_hnatCast k)
                                                          have q43 := Tropic.spot_intro q8 q30 14 (Tropic.Op.sub q8 q18 (hnatCast k)) 35 rfl rfl
                                                          have q44 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q18 _) (@hintCast_hnatCast ℝ _ k))
                                                          have q45 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 15)) q42 (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q43 q44)
                                                          have q47 := fun (q39 : ¬Tropic.Good q8 true false q18) => Tropic.Lin.finish q8 q30 true q18 false (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.spot_intro q8 q30 16 q18 35 rfl rfl)
                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 35 16))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 14)))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q45) 0
                                                            (@Tropic.checked q8 q30 _ 35 rfl rfl) q39
                                                          have q50 := Tropic.Op.scaleMul _ _ _ q26 _ _ (Tropic.Op.divRow q8 q11 2) (Tropic.Op.oneRow q8)
                                                          have q51 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q30 17 q26 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 11 q24 35 rfl rfl) _ _ q50
                                                          have q52 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q30 18 q27 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 19 q19 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 17 q26 35 rfl rfl)
                                                            (Tropic.Op.subRow q8 q26 q19)
                                                          have q53 := Tropic.Lin.ofZero _ _ true q24 _ (Tropic.Lin.rzPlus _ _ _ q51 _ q52)
                                                          have q55 := @Iff.mp _ (Tropic.Good q8 true true q27) (Tropic.Op.leSub q8 q26 q19) (@And.left _ _ (@HPrime.log_bounds q4))
                                                          have q56 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q8 q30 18 q27 35 rfl rfl) q55
                                                          have q59 := fun (q49 : ¬Tropic.Promo q8 true q24 q19) => have q54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q30 19 q19 35 rfl rfl) q49 :);
                                                            have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))) q56 :);
                                                            (Tropic.Lin.finish q8 q30 true q24 true (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.spot_intro q8 q30 11 q24 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 11)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.Pack.spot (Nat.pow 35 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 35 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q57) 0 (@Tropic.checked q8 q30 _ 35 rfl rfl)
                                                               (Tropic.Op.scalePos _ _ _ _ q16) :)
                                                          have q61 := fun (q48 : ¬Tropic.Good q8 true false q19) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q59) (Tropic.Step.sign_cover _ _ q48)
                                                          have q62 := Tropic.Step.prod_sign q8 q18 q19 q20 rfl false false (Classical.byContradiction q47) (Classical.byContradiction q61)
                                                          have q65 := fun (q63 : ¬Tropic.Good q8 true false q29) => @Iff.mp (q21 > 0) (¬Tropic.Good q8 true true q21) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q21) (@And.left _ _
                                                            (@Settings.on_n q3)) (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q21 q29 rfl _ _) (@Tropic.Step.sign_cover q8 q29 q63))
                                                          have q66 := Tropic.Step.prod_sign q8 q20 q29 q22 (Tropic.Op.divRow q8 q20 q21) false false q62 (Classical.byContradiction q65)
                                                          have q67 := fun (q38 : Tropic.Promo q8 false q15 q22) => Tropic.Step.promo_sign _ _ _ _ q38 q66
                                                          have q68 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q30 10 q22 35 rfl rfl) q67
                                                          have q73 := fun (q71 : ¬Tropic.Good q8 true false q24) => Tropic.Op.scalePos _ _ _ _ q16 (Tropic.Step.sign_cover _ _ q71)
                                                          have q74 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q8 q30 11 q24 35 rfl rfl) (Classical.byContradiction q73)
                                                          have q75 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 11)) q74 4
                                                          have q76 := @Iff.mp _ (Tropic.Good q8 true true q25) (Tropic.Op.leSub q8 q14 x) (@And.right _ _ (@Tropic.Op.impApp _ _ (@wide z s x i) a))
                                                          have q77 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q8 q30 13 q25 35 rfl rfl) q76
                                                          have q78 := @Iff.mp _ (Tropic.Good q8 true true q17) (Tropic.Op.leSub q8 q14 y) (@And.right _ _ (@Tropic.Op.impApp _ _ (@wide z s y j) b))
                                                          have q79 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q8 q30 4 q17 35 rfl rfl) q78
                                                          have q80 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))) q77 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))) q79
                                                          have q84 := fun (q82 : Tropic.Good q8 true true q15) => @Iff.mp (1 < q14) _ (Tropic.Op.ltNot q8 q11 q14) (@And.left _ _ (@Params.gaps_floorWide q2)) (@Iff.mpr _ _
                                                            (@Tropic.Op.leSub q8 q14 q11) q82)
                                                          have q86 := fun (q13 : ¬Tropic.Promo q8 true q15 q5) => have q69 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q30 1 q5 35 rfl rfl) q13 :);
                                                            have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 10)) q68 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))) q69 :); have q81 := (Tropic.Lin.plus _ _ _ _ _
                                                            (Tropic.Lin.plus _ _ _ _ _ q37 _ q70) _ (Tropic.Lin.plus _ _ _ _ _ q75 _ q80) :);
                                                            (Tropic.Lin.finish q8 q30 true q15 true (Tropic.Pack.spot (Nat.pow 35 12)) (@Tropic.spot_intro q8 _ 12 q15 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 35 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 10)))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 11)) 2)
                                                               (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 1)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                               (Nat.pow 35 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 11)) 4) (Tropic.Pack.plus
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))))) q81 1 (@Tropic.checked q8 q30 _ 35 rfl rfl) q84 :)
                                                          have q88 := fun (q12 : ¬Tropic.Good q8 true false q5) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q86) (Tropic.Step.sign_cover _ _ q12)
                                                          have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q30 _ (@Tropic.Lin.radd q8 q30 _ _ (@Tropic.spot_intro q8 q30 9 _ 35 rfl rfl) q22 _
                                                            (Tropic.spot_intro q8 q30 10 q22 35 rfl rfl) q5 _ (Tropic.spot_intro q8 q30 1 q5 35 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q8 q30 _ (@Tropic.Lin.radd q8 q30 q28 _
                                                            (@Tropic.spot_intro q8 q30 20 q28 35 rfl rfl) q5 _ (Tropic.spot_intro q8 q30 1 q5 35 rfl rfl) q14 _ (@Tropic.spot_intro q8 q30 3 q14 35 rfl rfl) (@Tropic.Op.subRow q8 q14 q5)))
                                                          have q92 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q30 _ (@Tropic.Lin.radd q8 q30 x _ (@Tropic.spot_intro q8 q30 7 x 35 rfl rfl) y _
                                                            (@Tropic.spot_intro q8 q30 8 y 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 9 _ 35 rfl rfl) rfl)) _ q91
                                                          have q93 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q31) _ (@Tropic.Lin.rzNeg q8 q30 _ (@Tropic.Lin.radd q8 q30 q15 _ (Tropic.spot_intro q8 q30 12 q15 35 rfl rfl) q11 _
                                                            (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) q14 _ (@Tropic.spot_intro q8 q30 3 q14 35 rfl rfl) (@Tropic.Op.subRow q8 q14 q11)))
                                                          have q94 := Tropic.Lin.rzPlus _ _ _ q93 _ (@Tropic.Lin.rzPlus q8 q30 _ (@Tropic.Lin.radd q8 q30 q25 _ (Tropic.spot_intro q8 q30 13 q25 35 rfl rfl) x _
                                                            (@Tropic.spot_intro q8 q30 7 x 35 rfl rfl) q14 _ (@Tropic.spot_intro q8 q30 3 q14 35 rfl rfl) (@Tropic.Op.subRow q8 q14 x)) _ (@Tropic.Lin.radd q8 q30 q17 _
                                                            (Tropic.spot_intro q8 q30 4 q17 35 rfl rfl) y _ (@Tropic.spot_intro q8 q30 8 y 35 rfl rfl) q14 _ (@Tropic.spot_intro q8 q30 3 q14 35 rfl rfl) (@Tropic.Op.subRow q8 q14 y)))
                                                          have q95 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q92 _ q94)
                                                          have q96 := Tropic.Lin.ofGood _ _ _ q15 false _ _ (Tropic.spot_intro q8 q30 10 q22 35 rfl rfl) q66
                                                          have q99 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 11)) q74 2
                                                          have q102 := fun (q90 : ¬Tropic.Promo q8 false q15 q28) => have q97 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q30 20 q28 35 rfl rfl) q90 :);
                                                            have q98 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 10)) q96 (Tropic.Pack.spot (Nat.pow 35 20)) q97 :); have q100 := (Tropic.Lin.plus _ _ _ _ _
                                                            (Tropic.Lin.plus _ _ _ _ _ q95 _ q98) _ (Tropic.Lin.plus _ _ _ _ _ q99 _ q80) :);
                                                            (Tropic.Lin.finish q8 q30 true q15 true (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.spot_intro q8 q30 12 q15 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 35 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 10)))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 20)) (Tropic.Pack.spot
                                                               (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                               (Tropic.Pack.spot (Nat.pow 35 11)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                               (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 20)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 11)) 2) (Tropic.Pack.plus (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))))) q100 0 (@Tropic.checked q8 q30 _ 35 rfl rfl) q84 :)
                                                          have q103 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q102)
                                                          have q104 := @Iff.mpr _ (Tropic.Good q8 true true q28) (Tropic.Op.leSub q8 q14 q5) (Tropic.Step.sign_cover _ _ q103)
                                                          let q106 := Scale.v q3.G
                                                          have q107 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.h) q106 q11) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
                                                          let q108 := Scale.v q3.sharp
                                                          have q109 := Tropic.Step.cmp_link q8 q108 q106 q11 (@And.right _ _ (@And.right _ _ (@Settings.on_G q3))) (Tropic.Step.cmp_z _ _ _ _ q107)
                                                          have q110 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q30 _ _ (@Tropic.Mag.ofOne q8 q30 _ (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl))) _ (@Tropic.Mag.marked q8 q30 _ q14 _
                                                            (@Tropic.spot_intro q8 q30 2 _ 35 rfl rfl) (@Tropic.Mag.rightMark q8 _ q10 q14 (@Tropic.Mag.rootMark q8 _)))
                                                          have q111 := @Iff.mp _ (¬Tropic.Cmp q8 (Params.slotCap q2) q14 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                          have q112 := Tropic.spot_intro q8 q30 2 (Tropic.Step.cost q8 q14) 35 rfl rfl
                                                          have q113 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 q10 q14)
                                                          let q114 := Tropic.Step.two q8
                                                          have q115 := Tropic.Mag.weak _ _ _ q114 _ _ (Tropic.spot_intro q8 q30 3 q14 35 rfl rfl) _ _ q112 (Tropic.Step.cost_lb q8 q14) (Tropic.Step.cmp_z _ _ _ _ q111) q113
                                                          have q117 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q30 7 x 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 8 y 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 9 (x + y) 35 rfl rfl) rfl
                                                          have q118 := Tropic.Lin.rzPlus _ _ _ q117 _ (@Tropic.Lin.rzPlus q8 q30 _ (@Tropic.Lin.radd q8 q30 _ _ (Tropic.spot_intro q8 q30 9 (x + y) 35 rfl rfl) q22 _
                                                            (Tropic.spot_intro q8 q30 10 q22 35 rfl rfl) q5 _ (Tropic.spot_intro q8 q30 1 q5 35 rfl rfl) rfl) _ (@Tropic.Lin.rzTimes q8 q30 _ q31 2))
                                                          have q119 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q30 _ (@Tropic.Lin.radd q8 q30 q25 _ (Tropic.spot_intro q8 q30 13 q25 35 rfl rfl) x _
                                                            (Tropic.spot_intro q8 q30 7 x 35 rfl rfl) q14 _ (Tropic.spot_intro q8 q30 3 q14 35 rfl rfl) (@Tropic.Op.subRow q8 q14 x))) _ (@Tropic.Lin.rzNeg q8 q30 _
                                                            (@Tropic.Lin.radd q8 q30 q17 _ (Tropic.spot_intro q8 q30 4 q17 35 rfl rfl) y _ (Tropic.spot_intro q8 q30 8 y 35 rfl rfl) q14 _ (Tropic.spot_intro q8 q30 3 q14 35 rfl rfl)
                                                            (@Tropic.Op.subRow q8 q14 y)))
                                                          have q120 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q8 q30 _ (@Tropic.Lin.radd q8 q30 q15 _ (Tropic.spot_intro q8 q30 12 q15 35 rfl rfl) q11 _
                                                            (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) q14 _ (Tropic.spot_intro q8 q30 3 q14 35 rfl rfl) (@Tropic.Op.subRow q8 q14 q11)) 2) _ q119
                                                          have q121 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q118 _ q120)
                                                          have q124 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q86)
                                                          have q128 := fun (q125 : Tropic.Good q8 false false q15) => have q126 := (@Iff.mpr _ (Tropic.Good q8 true true q15) (Tropic.Op.leSub q8 q14 q11)
                                                            (Tropic.Step.of_zero _ _ true q125) :); (@Iff.mp (1 < q14) _ (Tropic.Op.ltNot q8 q11 q14) (And.left (Params.gaps_floorWide q2)) q126 :)
                                                          let q133 := Scale.v q3.u
                                                          let q134 := Tropic.Mag.join q8 q10 q133
                                                          have q142 := @Iff.mp _ (¬Tropic.Cmp q8 q108 q21 (hnatCast q3.T ^ 4)) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                                                          have q144 := fun (q141 : Tropic.Good q8 false false q29) => have q143 := (Iff.mp (Tropic.Step.inv_good q8 q21 q29 rfl false false) q141 :); (Tropic.Step.cmp_z _ _ _ _ q142 q143 :)
                                                          have q149 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59)
                                                          have q152 := fun (q150 : Tropic.Good q8 false false q24) => Tropic.Op.scalePos _ _ _ _ q16 (Tropic.Step.of_zero _ _ true q150)
                                                          have q153 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q134)
                                                          have q154 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 19 q19 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) (Settings.q_log q3)
                                                            (Tropic.Step.cmp_link _ q114 _ _ q149 q152) q153
                                                          have q158 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl)
                                                          have q159 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q134)
                                                          have q160 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q30 6 _ 35 rfl rfl) q159
                                                          have q161 := @Iff.mp _ (¬Tropic.Cmp q8 q14 q10 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (Params.gaps_floorWide q2)))
                                                          have q162 := Tropic.Mag.weak _ _ _ q114 _ _ (Tropic.spot_intro q8 q30 5 q10 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 6 _ 35 rfl rfl) (Tropic.Step.cost_lb q8 q10)
                                                            (Tropic.Step.cmp_z _ _ _ _ q161) (Tropic.Mag.twoMark q8 q134)
                                                          have q163 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q134 _ q158) _ (Tropic.Mag.plus _ _ _ _ q160 _ q162)
                                                          have q164 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 5 q10 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                            (@Params.gaps_d q2))) q109 _ q163 (@Tropic.checked q8 q30 _ 35 rfl rfl)
                                                          have q169 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q30 6 _ 35 rfl rfl) (Tropic.Mag.rootMark q8 q10)
                                                          have q170 := Tropic.Mag.ofUnit _ _ q10 _ q158
                                                          have q174 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q30 _ q14 _ q112 (@Tropic.Mag.leftMark q8 _ q14 q133 (@Tropic.Mag.rootMark q8 _))) _ (@Tropic.Mag.weak q8 q30 _ q114 q14 _
                                                            (Tropic.spot_intro q8 q30 3 q14 35 rfl rfl) _ _ q112 (Tropic.Step.cost_lb q8 q14) (Tropic.Step.cmp_z _ _ _ _ q111) (@Tropic.Mag.twoMark q8 _))
                                                          have q175 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q30 _ _ q158) _ q174
                                                          have q176 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 3 q14 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                            (@And.right _ _ (Params.gaps_floorWide q2)))) q109 _ q175 (@Tropic.checked q8 q30 _ 35 rfl rfl)
                                                          have q178 := fun (q171 : Tropic.Cmp q8 q114 q10 q24) => have q172 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 q30 _ q133 q19 _ (Tropic.spot_intro q8 q30 19 q19 35 rfl rfl) q11 _
                                                            (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) (Settings.q_log q3) (Tropic.Step.cmp_link _ q114 _ _ q149 q152) (@Tropic.Mag.rightMark q8 _ q14 q133 (@Tropic.Mag.rootMark q8 _))) _
                                                            (@Tropic.Mag.plus q8 q30 _ _ (@Tropic.Mag.weak q8 q30 _ q114 q24 _ (Tropic.spot_intro q8 q30 11 q24 35 rfl rfl) q19 _ (Tropic.spot_intro q8 q30 19 q19 35 rfl rfl) q149 q152
                                                            (@Tropic.Mag.twoMark q8 _)) _ (@Tropic.Mag.weak q8 q30 _ q114 q10 _ (Tropic.spot_intro q8 q30 5 q10 35 rfl rfl) q24 _ (Tropic.spot_intro q8 q30 11 q24 35 rfl rfl) q171
                                                            (Tropic.Step.cmp_z _ _ _ _ q161) (@Tropic.Mag.twoMark q8 _))) :); have q173 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) _ _
                                                            (Tropic.spot_intro q8 q30 5 q10 35 rfl rfl) q161 q109 _ q172 (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q173 q176) :)
                                                          have q179 := Tropic.Mag.strong _ _ q10 _ _ _ (Tropic.spot_intro q8 q30 11 q24 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 5 q10 35 rfl rfl) q178 q152
                                                          have q189 := And.right (@And.left _ _ (@Tropic.Op.impApp _ _ (@wide z s x i) a))
                                                          have q191 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q30 13 q25 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 7 x 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 3 q14 35 rfl rfl)
                                                            (Tropic.Op.subRow q8 q14 x)
                                                          have q192 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q30 _ (@Tropic.Lin.radd q8 q30 q15 _ (Tropic.spot_intro q8 q30 12 q15 35 rfl rfl) q11 _
                                                            (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) q14 _ (Tropic.spot_intro q8 q30 3 q14 35 rfl rfl) (@Tropic.Op.subRow q8 q14 q11))) _ q191
                                                          have q193 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q31) _ q192
                                                          have q198 := fun (q196 : ¬Tropic.Good q8 true false q15) => @Iff.mp (1 < q14) _ (Tropic.Op.ltNot q8 q11 q14) (And.left (Params.gaps_floorWide q2)) (@Iff.mpr _ _
                                                            (Tropic.Op.leSub q8 q14 q11) (@Tropic.Step.sign_cover q8 q15 q196))
                                                          have q199 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q8 q30 12 q15 35 rfl rfl) (Classical.byContradiction q198)
                                                          have q200 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q8 q30 13 q25 35 rfl rfl) q76
                                                          have q201 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 12)) q199 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))) q200
                                                          have q203 := fun (q190 : ¬Tropic.Cmp q8 q114 q24 x) => have q194 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q30 7 x 35 rfl rfl) q190 :);
                                                            have q195 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q193) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) q194 :);
                                                            (Tropic.Lin.finish q8 q30 true q24 true (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.spot_intro q8 q30 11 q24 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 11)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 1))))
                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 35 3)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 35 13))))) (Tropic.Lin.plus _ _ _ _ _ q195 _ q201) 1 (@Tropic.checked q8 q30 _ 35 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q16) :)
                                                          have q204 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q203) q152
                                                          have q205 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 7 x 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) q189 q204 (Tropic.Mag.rootMark q8 q10)
                                                          have q209 := fun (q207 : ¬Tropic.Good q8 true false q11) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q207)
                                                          have q210 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) (Classical.byContradiction q209)
                                                          have q211 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q30 _ q15 _ q192) (Tropic.Pack.spot (Nat.pow 35 0)) q210
                                                          have q215 := fun (q206 : ¬Tropic.Cmp q8 q114 q15 x) => have q212 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q30 7 x 35 rfl rfl) q206 :);
                                                            have q213 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) q212 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))) q77 :);
                                                            (Tropic.Lin.finish q8 q30 true q15 true (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.spot_intro q8 q30 12 q15 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 35 3))))) (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 35 13))))) (Tropic.Lin.plus _ _ _ _ _ q211 _ q213) 0 (@Tropic.checked q8 q30 _ 35 rfl rfl) q84 :)
                                                          have q216 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 12 q15 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 7 x 35 rfl rfl) (Classical.byContradiction q215) q128
                                                            (Tropic.Mag.twoMark q8 q10)
                                                          have q244 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q30 _ q10 _ (@Tropic.spot_intro q8 q30 6 _ 35 rfl rfl) (@Tropic.Mag.leftMark q8 _ q10 q14 (@Tropic.Mag.rootMark q8 _))) _
                                                            (@Tropic.Mag.weak q8 q30 _ q114 q10 _ (Tropic.spot_intro q8 q30 5 q10 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 6 _ 35 rfl rfl) (Tropic.Step.cost_lb q8 q10)
                                                            (Tropic.Step.cmp_z _ _ _ _ q161) q113)
                                                          have q245 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q30 _ _ q158) _ q244
                                                          have q246 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 5 q10 35 rfl rfl) q161 q109 _ q245
                                                            (@Tropic.checked q8 q30 _ 35 rfl rfl)
                                                          have q253 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q86)
                                                          have q259 := And.right (@And.left _ _ (@Tropic.Op.impApp _ _ (@wide z s y j) b))
                                                          have q261 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q30 4 q17 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 8 y 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 3 q14 35 rfl rfl)
                                                            (Tropic.Op.subRow q8 q14 y)
                                                          have q262 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q30 _ (@Tropic.Lin.radd q8 q30 q15 _ (Tropic.spot_intro q8 q30 12 q15 35 rfl rfl) q11 _
                                                            (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) q14 _ (Tropic.spot_intro q8 q30 3 q14 35 rfl rfl) (@Tropic.Op.subRow q8 q14 q11))) _ q261
                                                          have q263 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q31) _ q262
                                                          have q266 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q8 q30 4 q17 35 rfl rfl) q78
                                                          have q267 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 12)) q199 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))) q266
                                                          have q269 := fun (q260 : ¬Tropic.Cmp q8 q114 q24 y) => have q264 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q30 8 y 35 rfl rfl) q260 :);
                                                            have q265 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q263) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) q264 :);
                                                            (Tropic.Lin.finish q8 q30 true q24 true (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.spot_intro q8 q30 11 q24 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 11)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 1))))
                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 35 3)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 35 4))))) (Tropic.Lin.plus _ _ _ _ _ q265 _ q267) 1 (@Tropic.checked q8 q30 _ 35 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q16) :)
                                                          have q270 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q269) q152
                                                          have q271 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 8 y 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) q259 q270 (Tropic.Mag.rootMark q8 q10)
                                                          have q290 := fun (q1 : ¬Params.Wide q2 q5) => have q105 := (fun (q6 : Tropic.Cmp q8 q10 q5 q11) => have q89 := (@And.intro (0 ≤ q5) (Scale.Mod q9 q5)
                                                            (Classical.byContradiction q88) q6 :); (q1 (@And.intro (Params.Width q2 q5) _ q89 q104) :) :); have q166 := (fun (q122 : Tropic.Cmp q8 q114 q5 q22) => have q131 := (fun
                                                            (q123 : Tropic.Good q8 false false q20) => have q129 := (Tropic.Step.prod_left q8 q20 q29 q22 (Tropic.Op.divRow q8 q20 q21) q123 :); (Tropic.Step.cmp_link _ _ _ _ q122
                                                            (Tropic.Step.cmp_link _ q114 _ _ q124 q128) q129 :) :); have q132 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q30 16 q18 35 rfl rfl) _ _
                                                            (Tropic.spot_intro q8 q30 19 q19 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 21 q20 35 rfl rfl) rfl q131 :); have q135 := (Tropic.Mag.plus _ _ _ _
                                                            (Tropic.Mag.ofUnit _ _ q134 _ q132) _ (@Tropic.Mag.ofUnit q8 q30 q134 _ (@Tropic.Mag.ofMul q8 q30 q20 _ (Tropic.spot_intro q8 q30 21 q20 35 rfl rfl) q29 _
                                                            (@Tropic.spot_intro q8 q30 22 q29 35 rfl rfl) q22 _ (Tropic.spot_intro q8 q30 10 q22 35 rfl rfl) (Tropic.Op.divRow q8 q20 q21) (@Tropic.Step.cmp_link q8 q114 q5 q22 q122
                                                            (Tropic.Step.cmp_link _ q114 _ _ q124 q128)))) :); have q136 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q30 _ _ (@Tropic.Mag.negUnit q8 q30 _ (@Tropic.Mag.ofOne q8 q30 _
                                                            (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl)))) _ q135 :); have q140 := (fun (q137 : Tropic.Good q8 false false q18) => have q138 := (Tropic.Step.prod_left q8 q20 q29 q22
                                                            (Tropic.Op.divRow q8 q20 q21) (Tropic.Step.prod_left q8 q18 q19 q20 rfl q137) :); (Tropic.Step.cmp_link _ _ _ _ q122 (Tropic.Step.cmp_link _ q114 _ _ q124 q128) q138 :) :);
                                                            have q145 := (Tropic.Step.prod_nz q8 q18 q29 (q18 / q21) (Tropic.Op.divRow q8 q18 q21) q140 q144 :); have q146 := (Tropic.Mag.ofMul _ _ _ _
                                                            (Tropic.spot_intro q8 q30 16 q18 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 22 q29 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 23 _ 35 rfl rfl) (Tropic.Op.divRow q8 q18 q21) q145 :);
                                                            have q147 := (Tropic.Mag.ofUnit _ _ q134 _ (Tropic.Mag.negUnit _ _ _ q146) :); have q148 := (Tropic.Mag.plus _ _ _ _ q147 _ (@Tropic.Mag.weak q8 q30 q134 q10 _ _
                                                            (@Tropic.spot_intro q8 q30 23 _ 35 rfl rfl) q11 _ (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) hk q145 (@Tropic.Mag.leftMark q8 q134 q10 q133 (@Tropic.Mag.rootMark q8 q134))) :);
                                                            have q155 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 1 q5 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 10 q22 35 rfl rfl) q122
                                                            (Tropic.Step.cmp_link _ q114 _ _ q124 q128) (Tropic.Mag.twoMark q8 q134) :); have q156 := (Tropic.Mag.plus _ _ _ _ q148 _ (Tropic.Mag.plus _ _ _ _ q154 _ q155) :);
                                                            have q157 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 1 q5 35 rfl rfl) q105 q109 _
                                                            (Tropic.Mag.plus _ _ _ _ q136 _ q156) (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q157 q164) :) :);
                                                            have q167 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q30 10 q22 35 rfl rfl) q166 :); have q184 := (fun (q168 : Tropic.Cmp q8 q114 q5 q24) =>
                                                            have q180 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 1 q5 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 11 q24 35 rfl rfl) q168
                                                            (Tropic.Step.cmp_link _ q114 _ _ q124 q128) (Tropic.Mag.twoMark q8 q10) :); have q181 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 q30 q10 q114 q10 _
                                                            (Tropic.spot_intro q8 q30 5 q10 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 6 _ 35 rfl rfl) (Tropic.Step.cost_lb q8 q10) (Tropic.Step.cmp_z _ _ _ _ q161)
                                                            (@Tropic.Mag.twoMark q8 q10)) _ (Tropic.Mag.plus _ _ _ _ q179 _ q180) :); have q182 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q170 _ q169) _ q181 :);
                                                            have q183 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 1 q5 35 rfl rfl) q105 q109 _ q182
                                                            (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q183 :) :); have q185 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                            (Tropic.spot_intro q8 q30 11 q24 35 rfl rfl) q184 :); have q186 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) q185 4 :);
                                                            have q187 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))) q167 _ q186 :); have q220 := (fun (q188 : Tropic.Cmp q8 q114 q5 q15) =>
                                                            have q217 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 1 q5 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 12 q15 35 rfl rfl) q188
                                                            (Tropic.Step.cmp_link _ q114 _ _ q124 q128) (Tropic.Mag.twoMark q8 q10) :); have q218 := (Tropic.Mag.plus _ _ _ _ q205 _ (Tropic.Mag.plus _ _ _ _ q216 _ q217) :);
                                                            have q219 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 1 q5 35 rfl rfl) q105 q109 _ q218
                                                            (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q219 :) :); have q221 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                            (Tropic.spot_intro q8 q30 12 q15 35 rfl rfl) q220 :); have q222 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))) q221 2 :); have q248 := (fun
                                                            (q223 : Tropic.Cmp q8 q114 q5 q25) => have q228 := (fun (q225 : Tropic.Cmp q8 q114 q25 x) => have q226 := (Tropic.Mag.plus _ _ _ _ q205 _ (@Tropic.Mag.plus q8 q30 q10 _
                                                            (@Tropic.Mag.weak q8 q30 q10 q114 q5 _ (Tropic.spot_intro q8 q30 1 q5 35 rfl rfl) q25 _ (Tropic.spot_intro q8 q30 13 q25 35 rfl rfl) q223
                                                            (Tropic.Step.cmp_link _ q114 _ _ q124 q128) (Tropic.Mag.twoMark q8 q10)) _ (@Tropic.Mag.weak q8 q30 q10 q114 q25 _ (Tropic.spot_intro q8 q30 13 q25 35 rfl rfl) x _
                                                            (Tropic.spot_intro q8 q30 7 x 35 rfl rfl) q225 (@Tropic.Step.cmp_link q8 q114 q5 q25 q223 (Tropic.Step.cmp_link _ q114 _ _ q124 q128)) (Tropic.Mag.twoMark q8 q10))) :);
                                                            have q227 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 1 q5 35 rfl rfl) q105 q109 _ q226
                                                            (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q227 :) :); have q229 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q30 7 x 35 rfl rfl) q228 :);
                                                            have q235 := (fun (q233 : Tropic.Good q8 true false q25) => Tropic.Step.cmp_link _ _ _ _ q223 (Tropic.Step.cmp_link _ q114 _ _ q124 q128) (Tropic.Step.sign_zero _ _ q233 q76) :);
                                                            have q237 := (fun (q224 : ¬Tropic.Promo q8 false q25 q14) => have q230 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q30 3 q14 35 rfl rfl) q224 :);
                                                            have q231 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) q229 (Tropic.Pack.spot (Nat.pow 35 3)) q230 :); have q232 := (Tropic.Lin.plus _ _ _ _ _
                                                            (@Tropic.Lin.ofZero q8 q30 _ q25 _ q191) _ q231 :); (Tropic.Lin.finish q8 q30 true q25 false (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.spot_intro q8 q30 13 q25 35 rfl rfl)
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))
                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.spot (Nat.pow 35 3)))) q232 0 (@Tropic.checked q8 q30 _ 35 rfl rfl) q235 :) :);
                                                            have q238 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q237) :); have q239 := (Tropic.Step.cmp_link _ _ _ _ q223 (Tropic.Step.cmp_link _ q114 _ _ q124 q128) :);
                                                            have q240 := (Tropic.Mag.weak _ _ _ q114 _ _ (Tropic.spot_intro q8 q30 13 q25 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 3 q14 35 rfl rfl) q238 q239 q113 :);
                                                            have q241 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 q30 _ q114 q5 _ (Tropic.spot_intro q8 q30 1 q5 35 rfl rfl) q25 _ (Tropic.spot_intro q8 q30 13 q25 35 rfl rfl) q223
                                                            (Tropic.Step.cmp_link _ q114 _ _ q124 q128) q113) _ q240 :); have q242 := (Tropic.Mag.plus _ _ _ _ q110 _ (Tropic.Mag.plus _ _ _ _ q115 _ q241) :);
                                                            have q243 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 1 q5 35 rfl rfl) q105 q109 _ q242
                                                            (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q243 q246) :) :); have q249 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                                                            (Tropic.spot_intro q8 q30 13 q25 35 rfl rfl) q248 :); have q255 := (fun (q116 : ¬Tropic.Cmp q8 q114 q5 q17) => have q250 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                                                            (Tropic.spot_intro q8 q30 4 q17 35 rfl rfl) q116 :); have q251 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 13)) q249 (Tropic.Pack.spot (Nat.pow 35 4)) q250 :);
                                                            have q252 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q121 _ q187) _ (Tropic.Lin.plus _ _ _ _ _ q222 _ q251) :); (Tropic.Lin.finish q8 q30 true q5 true
                                                            (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.spot_intro q8 q30 1 q5 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.times (Tropic.Pack.plus
                                                            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 11)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 1))) 2))) (Tropic.Pack.plus (Tropic.Pack.times
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) 2) (Tropic.Pack.plus
                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))))
                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))))))
                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) 4))) (Tropic.Pack.plus
                                                            (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 4))))) q252 0
                                                            (@Tropic.checked q8 q30 _ 35 rfl rfl) q253 :) :); have q256 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 1 q5 35 rfl rfl) _ _
                                                            (Tropic.spot_intro q8 q30 4 q17 35 rfl rfl) (Classical.byContradiction q255) (Tropic.Step.cmp_link _ q114 _ _ q124 q128) q113 :); have q274 := (fun
                                                            (q258 : Tropic.Cmp q8 q114 q17 y) => have q272 := (Tropic.Mag.plus _ _ _ _ q271 _ (@Tropic.Mag.plus q8 q30 q10 _ (@Tropic.Mag.weak q8 q30 q10 q114 q5 _
                                                            (Tropic.spot_intro q8 q30 1 q5 35 rfl rfl) q17 _ (Tropic.spot_intro q8 q30 4 q17 35 rfl rfl) (Classical.byContradiction q255) (Tropic.Step.cmp_link _ q114 _ _ q124 q128)
                                                            (Tropic.Mag.twoMark q8 q10)) _ (@Tropic.Mag.weak q8 q30 q10 q114 q17 _ (Tropic.spot_intro q8 q30 4 q17 35 rfl rfl) y _ (Tropic.spot_intro q8 q30 8 y 35 rfl rfl) q258
                                                            (@Tropic.Step.cmp_link q8 q114 q5 q17 (Classical.byContradiction q255) (Tropic.Step.cmp_link _ q114 _ _ q124 q128)) (Tropic.Mag.twoMark q8 q10))) :);
                                                            have q273 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q11 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 1 q5 35 rfl rfl) q105 q109 _ q272
                                                            (@Tropic.checked q8 q30 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q273 :) :); have q275 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q30 8 y 35 rfl rfl) q274 :);
                                                            have q281 := (fun (q279 : Tropic.Good q8 true false q17) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q255) (Tropic.Step.cmp_link _ q114 _ _ q124 q128)
                                                            (Tropic.Step.sign_zero _ _ q279 q78) :); have q283 := (fun (q257 : ¬Tropic.Promo q8 false q17 q14) => have q276 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                            (Tropic.spot_intro q8 q30 3 q14 35 rfl rfl) q257 :); have q277 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) q275 (Tropic.Pack.spot
                                                            (Nat.pow 35 3)) q276 :); have q278 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q30 _ q17 _ (@Tropic.Lin.radd q8 q30 q17 _ (Tropic.spot_intro q8 q30 4 q17 35 rfl rfl) y _
                                                            (Tropic.spot_intro q8 q30 8 y 35 rfl rfl) q14 _ (Tropic.spot_intro q8 q30 3 q14 35 rfl rfl) (@Tropic.Op.subRow q8 q14 y))) _ q277 :); (Tropic.Lin.finish q8 q30 true q17 false
                                                            (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.spot_intro q8 q30 4 q17 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4))
                                                            (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.spot
                                                            (Nat.pow 35 3)))) q278 0 (@Tropic.checked q8 q30 _ 35 rfl rfl) q281 :) :); have q284 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q283) :);
                                                            have q285 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q255) (Tropic.Step.cmp_link _ q114 _ _ q124 q128) :); have q286 := (Tropic.Mag.weak _ _ _ q114 _ _
                                                            (Tropic.spot_intro q8 q30 4 q17 35 rfl rfl) _ _ (Tropic.spot_intro q8 q30 3 q14 35 rfl rfl) q284 q285 q113 :); have q287 := (Tropic.Mag.plus _ _ _ _ q115 _
                                                            (Tropic.Mag.plus _ _ _ _ q256 _ q286) :); have q288 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 35 rfl rfl) _ _
                                                            (@Tropic.spot_intro _ _ 1 q5 35 rfl rfl) q105 q109 _ (Tropic.Mag.plus _ _ _ _ q110 _ q287) (@Tropic.checked q8 q30 _ 35 rfl rfl) :);
                                                            (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q288 q246) :)
                                                          exact Classical.byContradiction q290),hk⟩
  apply (b.spec_ascend c hj (by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := z.toParams
                                 let q3 := q2.toSettings
                                 let q4 := Scale.v q3.sharp
                                 let q5 := q3.q
                                 let q6 := Params.fare q2 q5 (hnatCast k)
                                 let q7 := q6 - Params.fare q2 q5 (hnatCast j)
                                 let q8 := y + q7
                                 let q9 := x + y + q6
                                 have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q12 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q11 }
                                 let q13 := Params.floorWide q2
                                 let q14 := Tropic.Step.one q12
                                 let q15 := Tropic.Op.sub q12 q13 q14
                                 let q16 := q8 - q9
                                 let q17 := max q16 0
                                 let q18 := Tropic.Step.zero q12
                                 let q19 := Tropic.Op.sub q12 q17 q18
                                 let q20 : (Hy ℝ) := hintCast (hnatCast j)
                                 let q21 := HPrime.log q5
                                 let q22 := q20 * q21
                                 let q23 : (Hy ℝ) := hnatCast q3.n
                                 let q24 := q22 / q23
                                 let q25 := hintCast (hnatCast k) * q21 / q23
                                 have q26 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 let q27 := Tropic.Op.inv q12 2
                                 let q28 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                 let q29 := Tropic.Op.sub q12 q28 q21
                                 let q30 : (Tropic.Basis q12) := { base := 35, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q19) (Tropic.fork q12 1 (fun h => q18) fun h => q17))
                                                                     (Tropic.fork q12 3 (fun h => q7) (Tropic.fork q12 4 (fun h => q24) fun h => q25))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => y) (Tropic.fork q12 7 (fun h => q8)
                                                                     fun h => x)) (Tropic.fork q12 9 (fun h => x + y) (Tropic.fork q12 10 (fun h => q9) fun h => q16)))) (Tropic.fork q12 17 (Tropic.fork q12 14 (Tropic.fork q12 12 (fun h =>
                                   Tropic.Op.sub q12 q17 q16) (Tropic.fork q12 13 (fun h => q27) fun h => q14)) (Tropic.fork q12 15 (fun h => Tropic.Op.sub q12 q13 x) (Tropic.fork q12 16 (fun h => q13) fun h => q15))) (Tropic.fork q12 20
                                   (Tropic.fork q12 18 (fun h => Tropic.Op.sub q12 q20 (hnatCast j)) (Tropic.fork q12 19 (fun h => hnatCast j) fun h => q20)) (Tropic.fork q12 21 (fun h => q28) (Tropic.fork q12 22 (fun h => q29) fun h =>
                                   q21)))) }
                                 have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q30 3 q7 35 rfl rfl) _ _ (Tropic.spot_intro q12 q30 4 q24 35 rfl rfl) _ _ (Tropic.spot_intro q12 q30 5 q25 35 rfl rfl)
                                   (Tropic.Op.subRow q12 q25 q24)
                                 have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q30 6 y 35 rfl rfl) _ _ (Tropic.spot_intro q12 q30 3 q7 35 rfl rfl) _ _ (Tropic.spot_intro q12 q30 7 q8 35 rfl rfl) rfl
                                 have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q31) _ q32
                                 have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q30 _ (@Tropic.Lin.radd q12 q30 x _ (@Tropic.spot_intro q12 q30 8 x 35 rfl rfl) y _ (Tropic.spot_intro q12 q30 6 y 35 rfl rfl) _ _
                                   (@Tropic.spot_intro q12 q30 9 _ 35 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q12 q30 _ (@Tropic.Lin.radd q12 q30 _ _ (@Tropic.spot_intro q12 q30 9 _ 35 rfl rfl) q25 _
                                   (Tropic.spot_intro q12 q30 5 q25 35 rfl rfl) q9 _ (@Tropic.spot_intro q12 q30 10 q9 35 rfl rfl) rfl))
                                 have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q30 _ (@Tropic.Lin.radd q12 q30 q16 _ (@Tropic.spot_intro q12 q30 11 q16 35 rfl rfl) q9 _ (@Tropic.spot_intro q12 q30 10 q9 35 rfl rfl) q8 _
                                   (Tropic.spot_intro q12 q30 7 q8 35 rfl rfl) (@Tropic.Op.subRow q12 q8 q9))) _ (@Tropic.Lin.radd q12 q30 _ _ (@Tropic.spot_intro q12 q30 12 _ 35 rfl rfl) q16 _
                                   (@Tropic.spot_intro q12 q30 11 q16 35 rfl rfl) q17 _ (@Tropic.spot_intro q12 q30 2 q17 35 rfl rfl) (@Tropic.Op.subRow q12 q17 q16))
                                 have q36 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q12 2)
                                 have q37 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q30 13 q27 35 rfl rfl) _ _ (Tropic.spot_intro q12 q30 14 q14 35 rfl rfl) _ _ q36
                                 have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q30 _ _ (@Tropic.spot_intro q12 q30 15 _ 35 rfl rfl) x _ (@Tropic.spot_intro q12 q30 8 x 35 rfl rfl) q13 _
                                   (@Tropic.spot_intro q12 q30 16 q13 35 rfl rfl) (@Tropic.Op.subRow q12 q13 x)) _ (@Tropic.Lin.rzNeg q12 q30 _ (@Tropic.Lin.radd q12 q30 q15 _ (@Tropic.spot_intro q12 q30 17 q15 35 rfl rfl) q14 _
                                   (Tropic.spot_intro q12 q30 14 q14 35 rfl rfl) q13 _ (@Tropic.spot_intro q12 q30 16 q13 35 rfl rfl) (@Tropic.Op.subRow q12 q13 q14)))
                                 have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q37) _ q38
                                 have q40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q33 _ q34) _ (Tropic.Lin.rzPlus _ _ _ q35 _ q39)
                                 have q43 := Tropic.Lin.ofZero _ _ true q20 _ (@Tropic.Lin.rzNeg q12 q30 _ (@Tropic.Lin.radd q12 q30 _ _ (@Tropic.spot_intro q12 q30 18 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q12 q30 19 _ 35 rfl rfl) q20 _
                                   (Tropic.spot_intro q12 q30 20 q20 35 rfl rfl) (@Tropic.Op.subRow q12 q20 _)))
                                 have q44 := Tropic.spot_intro q12 q30 19 (hnatCast j) 35 rfl rfl
                                 have q45 := Tropic.Lin.ofGood _ _ true q20 false _ _ q44 (trop_hnatCast j)
                                 have q46 := Tropic.spot_intro q12 q30 18 (Tropic.Op.sub q12 q20 (hnatCast j)) 35 rfl rfl
                                 have q47 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q12 q20 _) (@hintCast_hnatCast ℝ _ j))
                                 have q48 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 19)) q45 (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q46 q47)
                                 have q50 := fun (q42 : ¬Tropic.Good q12 true false q20) => Tropic.Lin.finish q12 q30 true q20 false (Tropic.Pack.spot (Nat.pow 35 20)) (Tropic.spot_intro q12 q30 20 q20 35 rfl rfl) (Tropic.Pack.plus
                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.Pack.spot (Nat.pow 35 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 20))))) (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 18)))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q48) 0 (@Tropic.checked q12 q30 _ 35 rfl rfl) q42
                                 have q53 := Tropic.Op.scaleMul _ _ _ q28 _ _ (Tropic.Op.divRow q12 q14 2) (Tropic.Op.oneRow q12)
                                 have q54 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q30 21 q28 35 rfl rfl) _ _ (Tropic.spot_intro q12 q30 13 q27 35 rfl rfl) _ _ q53
                                 have q55 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q30 22 q29 35 rfl rfl) _ _ (Tropic.spot_intro q12 q30 23 q21 35 rfl rfl) _ _ (Tropic.spot_intro q12 q30 21 q28 35 rfl rfl)
                                   (Tropic.Op.subRow q12 q28 q21)
                                 have q56 := Tropic.Lin.ofZero _ _ true q27 _ (Tropic.Lin.rzPlus _ _ _ q54 _ q55)
                                 have q58 := @Iff.mp _ (Tropic.Good q12 true true q29) (Tropic.Op.leSub q12 q28 q21) (@And.left _ _ (@HPrime.log_bounds q5))
                                 have q59 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q12 q30 22 q29 35 rfl rfl) q58
                                 have q62 := fun (q52 : ¬Tropic.Promo q12 true q27 q21) => have q57 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q30 23 q21 35 rfl rfl) q52 :); have q60 := (Tropic.Lin.plus _ _ _ _
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))) q57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22))) q59 :);
                                   (Tropic.Lin.finish q12 q30 true q27 true (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.spot_intro q12 q30 13 q27 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                      (Tropic.Pack.spot (Nat.pow 35 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 13)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 22))
                                      (Tropic.Pack.spot (Nat.pow 35 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 35 22))))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q60) 0 (@Tropic.checked q12 q30 _ 35 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q36) :)
                                 have q64 := fun (q51 : ¬Tropic.Good q12 true false q21) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q62) (Tropic.Step.sign_cover _ _ q51)
                                 have q65 := Tropic.Step.prod_sign q12 q20 q21 q22 rfl false false (Classical.byContradiction q50) (Classical.byContradiction q64)
                                 let q67 := Tropic.Op.inv q12 q23
                                 have q69 := fun (q66 : ¬Tropic.Good q12 true false q67) => @Iff.mp (q23 > 0) (¬Tropic.Good q12 true true q23) (Tropic.Op.ltNot q12 q18 q23) (@And.left _ _ (@Settings.on_n q3)) (@Iff.mp _ _
                                   (@Tropic.Step.inv_good q12 q23 q67 rfl _ _) (@Tropic.Step.sign_cover q12 q67 q66))
                                 have q70 := Tropic.Step.prod_sign q12 q22 q67 q24 (Tropic.Op.divRow q12 q22 q23) false false q65 (Classical.byContradiction q69)
                                 have q71 := fun (q41 : Tropic.Promo q12 false q15 q24) => Tropic.Step.promo_sign _ _ _ _ q41 q70
                                 have q72 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q30 4 q24 35 rfl rfl) q71
                                 have q75 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q12 q30 _ (@Tropic.Lin.radd q12 q30 q19 _ (@Tropic.spot_intro q12 q30 0 q19 35 rfl rfl) q18 _
                                   (@Tropic.spot_intro q12 q30 1 q18 35 rfl rfl) q17 _ (Tropic.spot_intro q12 q30 2 q17 35 rfl rfl) (@Tropic.Op.subRow q12 q17 q18)))
                                 have q76 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q18)
                                 have q77 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q12 q30 1 q18 35 rfl rfl) q76
                                 have q78 := Tropic.Lin.ofGood _ _ true q17 false _ _ (Tropic.spot_intro q12 q30 0 q19 35 rfl rfl) (Tropic.Op.maxY q12 q16 q18)
                                 have q79 := Tropic.Lin.plus q12 q30 true q17 (Tropic.Pack.spot (Nat.pow 35 1)) q77 (Tropic.Pack.spot (Nat.pow 35 0)) q78
                                 have q81 := fun (q74 : ¬Tropic.Good q12 true false q17) => Tropic.Lin.finish q12 q30 true q17 false (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q12 q30 2 q17 35 rfl rfl) (Tropic.Pack.plus
                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Lin.plus _ _ _ _ _ q75 _ q79) 0 (@Tropic.checked q12 q30 _ 35 rfl rfl) q74
                                 have q83 := fun (q73 : Tropic.Promo q12 false q15 q17) => Tropic.Step.promo_sign _ _ _ _ q73 (Classical.byContradiction q81)
                                 have q84 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q30 2 q17 35 rfl rfl) q83
                                 have q85 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 4)) q72 (Tropic.Pack.spot (Nat.pow 35 2)) q84
                                 have q86 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q40) _ q85
                                 have q89 := fun (q87 : ¬Tropic.Good q12 true false q27) => Tropic.Op.scalePos _ _ _ _ q36 (Tropic.Step.sign_cover _ _ q87)
                                 have q90 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q12 q30 13 q27 35 rfl rfl) (Classical.byContradiction q89)
                                 have q91 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 13)) q90 2
                                 have q92 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 q13 x)) (Tropic.Op.leSub q12 q13 x) (@And.right _ _ (@Tropic.Op.impApp _ _ (@wide z s x i) a))
                                 have q93 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q12 q30 15 _ 35 rfl rfl) q92
                                 have q94 := Tropic.Lin.plus _ _ _ _ _ q91 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))) q93
                                 have q99 := fun (q97 : Tropic.Good q12 true true q15) => @Iff.mp (1 < q13) _ (Tropic.Op.ltNot q12 q14 q13) (@And.left _ _ (@Params.gaps_floorWide q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q12 q13 q14) q97)
                                 have q101 := fun (q10 : ¬Tropic.Cmp q12 (Tropic.Step.two q12) q15 (Tropic.Op.sub q12 q17 q16)) => have q95 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q12 q30 12 _ 35 rfl rfl) q10 :);
                                   have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))) q95 _ q94 :);
                                   (Tropic.Lin.finish q12 q30 true q15 true (Tropic.Pack.spot (Nat.pow 35 17)) (@Tropic.spot_intro q12 _ 17 q15 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))))
                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                      (Tropic.Pack.spot (Nat.pow 35 13)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 14)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 17))
                                      (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 13)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))))))
                                      (Tropic.Lin.plus _ _ _ _ _ q86 _ q96) 0 (@Tropic.checked q12 q30 _ 35 rfl rfl) q99 :)
                                 have q105 := fun (q102 : Tropic.Good q12 false false q15) => have q103 := (@Iff.mpr _ (Tropic.Good q12 true true q15) (Tropic.Op.leSub q12 q13 q14) (Tropic.Step.of_zero _ _ true q102) :);
                                   (@Iff.mp (1 < q13) _ (Tropic.Op.ltNot q12 q14 q13) (And.left (Params.gaps_floorWide q2)) q103 :)
                                 have q106 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q101) q105
                                 have q107 := Tropic.Step.of_zero _ q19 true (Tropic.Op.maxComp q12 q16 q18 q106)
                                 have q108 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q12 q30 0 q19 35 rfl rfl) q107
                                 have q109 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q18)
                                 have q110 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q12 q30 1 q18 35 rfl rfl) q109
                                 have q111 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))) q110 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) q108
                                 have q112 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q30 0 q19 35 rfl rfl) _ _ (Tropic.spot_intro q12 q30 1 q18 35 rfl rfl) _ _ (Tropic.spot_intro q12 q30 2 q17 35 rfl rfl)
                                   (Tropic.Op.subRow q12 q17 q18)
                                 have q113 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q112) _ q111
                                 let q117 := q3.bar
                                 have q118 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q3.u) q117 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                 have q119 := Tropic.Step.cmp_link q12 (Scale.v q3.r) q117 q14 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q118)
                                 have q124 := fun (q1 : ¬AlmostLE q4 q8 q9) => have q116 := (fun (q115 : ¬Tropic.Cmp q12 q4 q14 q17) => q1 (@Iff.mpr _ _ (@Iff.refl _) q115) :); have q122 := (fun (q114 : Tropic.Good q12 true true q17) =>
                                   have q120 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q81) q114 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q116) q119 q120 :) :);
                                   (Tropic.Lin.finish q12 q30 true q17 true (Tropic.Pack.spot (Nat.pow 35 2)) (@Tropic.spot_intro _ _ 2 _ 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0))
                                      (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 35 0))))) q113 0 (@Tropic.checked q12 q30 _ 35 rfl rfl) q122 :)
                                 exact Classical.byContradiction q124)) hp hm).via_mono
  · intro _ _ _; simp
  · rw [Hom.id_comp,Hom.id_comp]
    exact a.spec_ascend c hi (by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := z.toParams
                                  let q3 := q2.toSettings
                                  let q4 := Scale.v q3.sharp
                                  let q5 := q3.q
                                  let q6 := Params.fare q2 q5 (hnatCast k)
                                  let q7 := q6 - Params.fare q2 q5 (hnatCast i)
                                  let q8 := x + q7
                                  let q9 := x + y + q6
                                  have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q12 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q11 }
                                  let q13 := Params.floorWide q2
                                  let q14 := Tropic.Step.one q12
                                  let q15 := Tropic.Op.sub q12 q13 q14
                                  let q16 := q8 - q9
                                  let q17 := max q16 0
                                  let q18 := Tropic.Step.zero q12
                                  let q19 := Tropic.Op.sub q12 q17 q18
                                  let q20 : (Hy ℝ) := hintCast (hnatCast i)
                                  let q21 := HPrime.log q5
                                  let q22 := q20 * q21
                                  let q23 : (Hy ℝ) := hnatCast q3.n
                                  let q24 := q22 / q23
                                  let q25 := hintCast (hnatCast k) * q21 / q23
                                  have q26 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  let q27 := Tropic.Op.inv q12 2
                                  let q28 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                  let q29 := Tropic.Op.sub q12 q28 q21
                                  let q30 : (Tropic.Basis q12) := { base := 35, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q19) (Tropic.fork q12 1 (fun h => q18) fun h => q17))
                                                                      (Tropic.fork q12 3 (fun h => q7) (Tropic.fork q12 4 (fun h => q24) fun h => q25))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => x) (Tropic.fork q12 7 (fun h => q8)
                                                                      fun h => y)) (Tropic.fork q12 9 (fun h => x + y) (Tropic.fork q12 10 (fun h => q9) fun h => q16)))) (Tropic.fork q12 17 (Tropic.fork q12 14 (Tropic.fork q12 12 (fun h =>
                                    Tropic.Op.sub q12 q17 q16) (Tropic.fork q12 13 (fun h => q27) fun h => q14)) (Tropic.fork q12 15 (fun h => Tropic.Op.sub q12 q13 y) (Tropic.fork q12 16 (fun h => q13) fun h => q15))) (Tropic.fork q12 20
                                    (Tropic.fork q12 18 (fun h => Tropic.Op.sub q12 q20 (hnatCast i)) (Tropic.fork q12 19 (fun h => hnatCast i) fun h => q20)) (Tropic.fork q12 21 (fun h => q28) (Tropic.fork q12 22 (fun h => q29) fun h =>
                                    q21)))) }
                                  have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q30 3 q7 35 rfl rfl) _ _ (Tropic.spot_intro q12 q30 4 q24 35 rfl rfl) _ _ (Tropic.spot_intro q12 q30 5 q25 35 rfl rfl)
                                    (Tropic.Op.subRow q12 q25 q24)
                                  have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q30 6 x 35 rfl rfl) _ _ (Tropic.spot_intro q12 q30 3 q7 35 rfl rfl) _ _ (Tropic.spot_intro q12 q30 7 q8 35 rfl rfl) rfl
                                  have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q31) _ q32
                                  have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q30 _ (@Tropic.Lin.radd q12 q30 x _ (Tropic.spot_intro q12 q30 6 x 35 rfl rfl) y _ (@Tropic.spot_intro q12 q30 8 y 35 rfl rfl) _ _
                                    (@Tropic.spot_intro q12 q30 9 _ 35 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q12 q30 _ (@Tropic.Lin.radd q12 q30 _ _ (@Tropic.spot_intro q12 q30 9 _ 35 rfl rfl) q25 _
                                    (Tropic.spot_intro q12 q30 5 q25 35 rfl rfl) q9 _ (@Tropic.spot_intro q12 q30 10 q9 35 rfl rfl) rfl))
                                  have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q30 _ (@Tropic.Lin.radd q12 q30 q16 _ (@Tropic.spot_intro q12 q30 11 q16 35 rfl rfl) q9 _ (@Tropic.spot_intro q12 q30 10 q9 35 rfl rfl) q8 _
                                    (Tropic.spot_intro q12 q30 7 q8 35 rfl rfl) (@Tropic.Op.subRow q12 q8 q9))) _ (@Tropic.Lin.radd q12 q30 _ _ (@Tropic.spot_intro q12 q30 12 _ 35 rfl rfl) q16 _
                                    (@Tropic.spot_intro q12 q30 11 q16 35 rfl rfl) q17 _ (@Tropic.spot_intro q12 q30 2 q17 35 rfl rfl) (@Tropic.Op.subRow q12 q17 q16))
                                  have q36 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q12 2)
                                  have q37 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q30 13 q27 35 rfl rfl) _ _ (Tropic.spot_intro q12 q30 14 q14 35 rfl rfl) _ _ q36
                                  have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q30 _ _ (@Tropic.spot_intro q12 q30 15 _ 35 rfl rfl) y _ (@Tropic.spot_intro q12 q30 8 y 35 rfl rfl) q13 _
                                    (@Tropic.spot_intro q12 q30 16 q13 35 rfl rfl) (@Tropic.Op.subRow q12 q13 y)) _ (@Tropic.Lin.rzNeg q12 q30 _ (@Tropic.Lin.radd q12 q30 q15 _ (@Tropic.spot_intro q12 q30 17 q15 35 rfl rfl) q14 _
                                    (Tropic.spot_intro q12 q30 14 q14 35 rfl rfl) q13 _ (@Tropic.spot_intro q12 q30 16 q13 35 rfl rfl) (@Tropic.Op.subRow q12 q13 q14)))
                                  have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q37) _ q38
                                  have q40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q33 _ q34) _ (Tropic.Lin.rzPlus _ _ _ q35 _ q39)
                                  have q43 := Tropic.Lin.ofZero _ _ true q20 _ (@Tropic.Lin.rzNeg q12 q30 _ (@Tropic.Lin.radd q12 q30 _ _ (@Tropic.spot_intro q12 q30 18 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q12 q30 19 _ 35 rfl rfl) q20 _
                                    (Tropic.spot_intro q12 q30 20 q20 35 rfl rfl) (@Tropic.Op.subRow q12 q20 _)))
                                  have q44 := Tropic.spot_intro q12 q30 19 (hnatCast i) 35 rfl rfl
                                  have q45 := Tropic.Lin.ofGood _ _ true q20 false _ _ q44 (trop_hnatCast i)
                                  have q46 := Tropic.spot_intro q12 q30 18 (Tropic.Op.sub q12 q20 (hnatCast i)) 35 rfl rfl
                                  have q47 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q12 q20 _) (@hintCast_hnatCast ℝ _ i))
                                  have q48 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 19)) q45 (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q46 q47)
                                  have q50 := fun (q42 : ¬Tropic.Good q12 true false q20) => Tropic.Lin.finish q12 q30 true q20 false (Tropic.Pack.spot (Nat.pow 35 20)) (Tropic.spot_intro q12 q30 20 q20 35 rfl rfl) (Tropic.Pack.plus
                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.Pack.spot (Nat.pow 35 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 20))))) (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 18)))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q48) 0 (@Tropic.checked q12 q30 _ 35 rfl rfl) q42
                                  have q53 := Tropic.Op.scaleMul _ _ _ q28 _ _ (Tropic.Op.divRow q12 q14 2) (Tropic.Op.oneRow q12)
                                  have q54 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q30 21 q28 35 rfl rfl) _ _ (Tropic.spot_intro q12 q30 13 q27 35 rfl rfl) _ _ q53
                                  have q55 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q30 22 q29 35 rfl rfl) _ _ (Tropic.spot_intro q12 q30 23 q21 35 rfl rfl) _ _ (Tropic.spot_intro q12 q30 21 q28 35 rfl rfl)
                                    (Tropic.Op.subRow q12 q28 q21)
                                  have q56 := Tropic.Lin.ofZero _ _ true q27 _ (Tropic.Lin.rzPlus _ _ _ q54 _ q55)
                                  have q58 := @Iff.mp _ (Tropic.Good q12 true true q29) (Tropic.Op.leSub q12 q28 q21) (@And.left _ _ (@HPrime.log_bounds q5))
                                  have q59 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q12 q30 22 q29 35 rfl rfl) q58
                                  have q62 := fun (q52 : ¬Tropic.Promo q12 true q27 q21) => have q57 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q30 23 q21 35 rfl rfl) q52 :); have q60 := (Tropic.Lin.plus _ _ _ _
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))) q57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22))) q59 :);
                                    (Tropic.Lin.finish q12 q30 true q27 true (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.spot_intro q12 q30 13 q27 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                       (Tropic.Pack.spot (Nat.pow 35 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 13)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 22))
                                       (Tropic.Pack.spot (Nat.pow 35 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 35 22))))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q60) 0 (@Tropic.checked q12 q30 _ 35 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q36) :)
                                  have q64 := fun (q51 : ¬Tropic.Good q12 true false q21) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q62) (Tropic.Step.sign_cover _ _ q51)
                                  have q65 := Tropic.Step.prod_sign q12 q20 q21 q22 rfl false false (Classical.byContradiction q50) (Classical.byContradiction q64)
                                  let q67 := Tropic.Op.inv q12 q23
                                  have q69 := fun (q66 : ¬Tropic.Good q12 true false q67) => @Iff.mp (q23 > 0) (¬Tropic.Good q12 true true q23) (Tropic.Op.ltNot q12 q18 q23) (@And.left _ _ (@Settings.on_n q3)) (@Iff.mp _ _
                                    (@Tropic.Step.inv_good q12 q23 q67 rfl _ _) (@Tropic.Step.sign_cover q12 q67 q66))
                                  have q70 := Tropic.Step.prod_sign q12 q22 q67 q24 (Tropic.Op.divRow q12 q22 q23) false false q65 (Classical.byContradiction q69)
                                  have q71 := fun (q41 : Tropic.Promo q12 false q15 q24) => Tropic.Step.promo_sign _ _ _ _ q41 q70
                                  have q72 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q30 4 q24 35 rfl rfl) q71
                                  have q75 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q12 q30 _ (@Tropic.Lin.radd q12 q30 q19 _ (@Tropic.spot_intro q12 q30 0 q19 35 rfl rfl) q18 _
                                    (@Tropic.spot_intro q12 q30 1 q18 35 rfl rfl) q17 _ (Tropic.spot_intro q12 q30 2 q17 35 rfl rfl) (@Tropic.Op.subRow q12 q17 q18)))
                                  have q76 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q18)
                                  have q77 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q12 q30 1 q18 35 rfl rfl) q76
                                  have q78 := Tropic.Lin.ofGood _ _ true q17 false _ _ (Tropic.spot_intro q12 q30 0 q19 35 rfl rfl) (Tropic.Op.maxY q12 q16 q18)
                                  have q79 := Tropic.Lin.plus q12 q30 true q17 (Tropic.Pack.spot (Nat.pow 35 1)) q77 (Tropic.Pack.spot (Nat.pow 35 0)) q78
                                  have q81 := fun (q74 : ¬Tropic.Good q12 true false q17) => Tropic.Lin.finish q12 q30 true q17 false (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q12 q30 2 q17 35 rfl rfl) (Tropic.Pack.plus
                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Lin.plus _ _ _ _ _ q75 _ q79) 0 (@Tropic.checked q12 q30 _ 35 rfl rfl) q74
                                  have q83 := fun (q73 : Tropic.Promo q12 false q15 q17) => Tropic.Step.promo_sign _ _ _ _ q73 (Classical.byContradiction q81)
                                  have q84 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q30 2 q17 35 rfl rfl) q83
                                  have q85 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 4)) q72 (Tropic.Pack.spot (Nat.pow 35 2)) q84
                                  have q86 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q40) _ q85
                                  have q89 := fun (q87 : ¬Tropic.Good q12 true false q27) => Tropic.Op.scalePos _ _ _ _ q36 (Tropic.Step.sign_cover _ _ q87)
                                  have q90 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q12 q30 13 q27 35 rfl rfl) (Classical.byContradiction q89)
                                  have q91 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 13)) q90 2
                                  have q92 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 q13 y)) (Tropic.Op.leSub q12 q13 y) (@And.right _ _ (@Tropic.Op.impApp _ _ (@wide z s y j) b))
                                  have q93 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q12 q30 15 _ 35 rfl rfl) q92
                                  have q94 := Tropic.Lin.plus _ _ _ _ _ q91 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))) q93
                                  have q99 := fun (q97 : Tropic.Good q12 true true q15) => @Iff.mp (1 < q13) _ (Tropic.Op.ltNot q12 q14 q13) (@And.left _ _ (@Params.gaps_floorWide q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q12 q13 q14) q97)
                                  have q101 := fun (q10 : ¬Tropic.Cmp q12 (Tropic.Step.two q12) q15 (Tropic.Op.sub q12 q17 q16)) => have q95 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q12 q30 12 _ 35 rfl rfl) q10 :);
                                    have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))) q95 _ q94 :);
                                    (Tropic.Lin.finish q12 q30 true q15 true (Tropic.Pack.spot (Nat.pow 35 17)) (@Tropic.spot_intro q12 _ 17 q15 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))))
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                       (Tropic.Pack.spot (Nat.pow 35 13)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 14)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 17))
                                       (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 13)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))))))
                                       (Tropic.Lin.plus _ _ _ _ _ q86 _ q96) 0 (@Tropic.checked q12 q30 _ 35 rfl rfl) q99 :)
                                  have q105 := fun (q102 : Tropic.Good q12 false false q15) => have q103 := (@Iff.mpr _ (Tropic.Good q12 true true q15) (Tropic.Op.leSub q12 q13 q14) (Tropic.Step.of_zero _ _ true q102) :);
                                    (@Iff.mp (1 < q13) _ (Tropic.Op.ltNot q12 q14 q13) (And.left (Params.gaps_floorWide q2)) q103 :)
                                  have q106 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q101) q105
                                  have q107 := Tropic.Step.of_zero _ q19 true (Tropic.Op.maxComp q12 q16 q18 q106)
                                  have q108 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q12 q30 0 q19 35 rfl rfl) q107
                                  have q109 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q18)
                                  have q110 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q12 q30 1 q18 35 rfl rfl) q109
                                  have q111 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))) q110 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) q108
                                  have q112 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q30 0 q19 35 rfl rfl) _ _ (Tropic.spot_intro q12 q30 1 q18 35 rfl rfl) _ _ (Tropic.spot_intro q12 q30 2 q17 35 rfl rfl)
                                    (Tropic.Op.subRow q12 q17 q18)
                                  have q113 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q112) _ q111
                                  let q117 := q3.bar
                                  have q118 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q3.u) q117 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                  have q119 := Tropic.Step.cmp_link q12 (Scale.v q3.r) q117 q14 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q118)
                                  have q124 := fun (q1 : ¬AlmostLE q4 q8 q9) => have q116 := (fun (q115 : ¬Tropic.Cmp q12 q4 q14 q17) => q1 (@Iff.mpr _ _ (@Iff.refl _) q115) :); have q122 := (fun (q114 : Tropic.Good q12 true true q17) =>
                                    have q120 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q81) q114 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q116) q119 q120 :) :);
                                    (Tropic.Lin.finish q12 q30 true q17 true (Tropic.Pack.spot (Nat.pow 35 2)) (@Tropic.spot_intro _ _ 2 _ 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0))
                                       (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 35 0))))) q113 0 (@Tropic.checked q12 q30 _ 35 rfl rfl) q122 :)
                                  exact Classical.byContradiction q124)) hp hm

theorem spec_res (b : z.Ticket t y j) (ht : t ≤ s) (hp : z.Has p) (hm : z.Valid (M p)) :
    (a.deck M).Spec (b.deck M) p (z.res s t) (z.resY s t p (M p)) := by
  have c : z.Ticket t x i := ⟨b.live,a.wide,a.seat⟩
  simpa only [Hom.id_comp] using (c.spec_id b hp hm).comp (a.spec_res' c ht hp hm)

set_option maxHeartbeats 4000000 in
theorem spec_ev (hy : z.Width y) (hp : z.Has p) :
    (z.sec y).Spec (a.deck .canon) p (z.ev s y) (z.ey s p y) := by
  have b : z.Ticket s (x+y+z.fare z.q i) i := ⟨a.live,by (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 := z.toParams
                                                          let q3 := q2.toSettings
                                                          let q4 := q3.q
                                                          let q5 := x + y + Params.fare q2 q4 (hnatCast i)
                                                          have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                          let q8 : (Hy ℝ) := hintCast (hnatCast i)
                                                          let q9 := HPrime.log q4
                                                          let q10 := q8 * q9
                                                          let q11 : (Hy ℝ) := hnatCast q3.n
                                                          let q12 := q10 / q11
                                                          let q13 := Params.floorWide q2
                                                          let q14 := Tropic.Op.sub q7 q13 q5
                                                          let q15 := Tropic.Op.sub q7 q13 x
                                                          have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                          let q17 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                                          let q18 := Tropic.Op.inv q7 2
                                                          let q19 := Tropic.Op.sub q7 q17 q9
                                                          let q20 := Tropic.Step.one q7
                                                          let q21 := Tropic.Op.sub q7 q13 q20
                                                          let q22 := Tropic.Op.inv q7 q11
                                                          let q23 := Params.d q2
                                                          let q24 := Scale.v q23
                                                          let q25 := Tropic.Op.sub q7 q17 (HPrime.log p)
                                                          let q26 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => x) (Tropic.fork q7 1 (fun h => y) fun h =>
                                                                                             x + y)) (Tropic.fork q7 3 (fun h => q12) (Tropic.fork q7 4 (fun h => q5) fun h => q14))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q13)
                                                                                             (Tropic.fork q7 7 (fun h => q15) fun h => Tropic.Op.sub q7 q8 (hnatCast i))) (Tropic.fork q7 9 (fun h => hnatCast i) (Tropic.fork q7 10 (fun h =>
                                                                                             q8) fun h => q17)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h => q18) (Tropic.fork q7 13 (fun h => q19) fun h => q9))
                                                            (Tropic.fork q7 15 (fun h => q20) (Tropic.fork q7 16 (fun h => q21) fun h => q10))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q22) (Tropic.fork q7 19 (fun h => q8 / q11)
                                                            fun h => q24)) (Tropic.fork q7 22 (Tropic.fork q7 21 (fun h => Tropic.Step.cost q7 q24) fun h => HPrime.log p) (Tropic.fork q7 23 (fun h => q25) fun h =>
                                                            Tropic.Step.cost q7 q13)))) }
                                                          have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q26 0 x 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 1 y 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 2 (x + y) 23 rfl rfl)
                                                            (@Eq.refl (NSA.Obj.El (fixed ℝ)) (x + y))
                                                          have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q26 2 (x + y) 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 3 q12 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 4 q5 23 rfl rfl) rfl
                                                          have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q27) _ (Tropic.Lin.rzNeg _ _ _ q28)
                                                          have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q26 7 q15 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 0 x 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 6 q13 23 rfl rfl)
                                                            (Tropic.Op.subRow q7 q13 x)
                                                          have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q26 _ (@Tropic.Lin.radd q7 q26 q14 _ (@Tropic.spot_intro q7 q26 5 q14 23 rfl rfl) q5 _
                                                            (Tropic.spot_intro q7 q26 4 q5 23 rfl rfl) q13 _ (@Tropic.spot_intro q7 q26 6 q13 23 rfl rfl) (@Tropic.Op.subRow q7 q13 q5))) _ q30
                                                          have q32 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q31)
                                                          have q33 := Tropic.Lin.ofGood _ _ true q14 false _ _ (Tropic.spot_intro q7 q26 1 y 23 rfl rfl) (@And.left _ _ hy)
                                                          have q34 := Tropic.Lin.plus _ _ _ _ _ q32 (Tropic.Pack.spot (Nat.pow 23 1)) q33
                                                          have q36 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzNeg q7 q26 _ (@Tropic.Lin.radd q7 q26 _ _ (@Tropic.spot_intro q7 q26 8 _ 23 rfl rfl) _ _
                                                            (@Tropic.spot_intro q7 q26 9 _ 23 rfl rfl) q8 _ (Tropic.spot_intro q7 q26 10 q8 23 rfl rfl) (@Tropic.Op.subRow q7 q8 _)))
                                                          have q37 := Tropic.spot_intro q7 q26 9 (hnatCast i) 23 rfl rfl
                                                          have q38 := Tropic.Lin.ofGood _ _ true q8 false _ _ q37 (trop_hnatCast i)
                                                          have q39 := Tropic.spot_intro q7 q26 8 (Tropic.Op.sub q7 q8 (hnatCast i)) 23 rfl rfl
                                                          have q40 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q8 _) (@hintCast_hnatCast ℝ _ i))
                                                          have q41 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q38 (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q39 q40)
                                                          have q43 := fun (q35 : ¬Tropic.Good q7 true false q8) => Tropic.Lin.finish q7 q26 true q8 false (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q7 q26 10 q8 23 rfl rfl)
                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q41) 0
                                                            (@Tropic.checked q7 q26 _ 23 rfl rfl) q35
                                                          have q46 := Tropic.Op.scaleMul _ _ _ q17 _ _ (Tropic.Op.divRow q7 q20 2) (Tropic.Op.oneRow q7)
                                                          have q47 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q26 11 q17 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 12 q18 23 rfl rfl) _ _ q46
                                                          have q48 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q26 13 q19 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 14 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 11 q17 23 rfl rfl)
                                                            (Tropic.Op.subRow q7 q17 q9)
                                                          have q49 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q47 _ q48)
                                                          have q51 := @Iff.mp _ (Tropic.Good q7 true true q19) (Tropic.Op.leSub q7 q17 q9) (@And.left _ _ (@HPrime.log_bounds q4))
                                                          have q52 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q7 q26 13 q19 23 rfl rfl) q51
                                                          have q54 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                                                          have q56 := fun (q45 : ¬Tropic.Promo q7 true q18 q9) => have q50 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q26 14 q9 23 rfl rfl) q45 :);
                                                            have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q52 :);
                                                            (Tropic.Lin.finish q7 q26 true q18 true (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.spot_intro q7 q26 12 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 12)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q53) 0 (@Tropic.checked q7 q26 _ 23 rfl rfl)
                                                               (Tropic.Op.scalePos _ _ _ _ q54) :)
                                                          have q58 := fun (q44 : ¬Tropic.Good q7 true false q9) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q56) (Tropic.Step.sign_cover _ _ q44)
                                                          have q59 := Tropic.Step.prod_sign q7 q8 q9 q10 rfl false false (Classical.byContradiction q43) (Classical.byContradiction q58)
                                                          have q62 := fun (q60 : ¬Tropic.Good q7 true false q22) => @Iff.mp (q11 > 0) (¬Tropic.Good q7 true true q11) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q11) (@And.left _ _
                                                            (@Settings.on_n q3)) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q11 q22 rfl _ _) (@Tropic.Step.sign_cover q7 q22 q60))
                                                          have q63 := Tropic.Step.prod_sign q7 q10 q22 q12 (Tropic.Op.divRow q7 q10 q11) false false q59 (Classical.byContradiction q62)
                                                          have q64 := Tropic.Lin.ofGood _ _ _ q14 false _ _ (Tropic.spot_intro q7 q26 3 q12 23 rfl rfl) q63
                                                          have q65 := @Iff.mp _ (Tropic.Good q7 true true q15) (Tropic.Op.leSub q7 q13 x) (@And.right _ _ (@Tropic.Op.impApp _ _ (@wide z s x i) a))
                                                          have q66 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q7 q26 7 q15 23 rfl rfl) q65
                                                          have q67 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) q64 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q66
                                                          have q71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q26 _ (@Tropic.Lin.radd q7 q26 q21 _ (Tropic.spot_intro q7 q26 16 q21 23 rfl rfl) q20 _
                                                            (@Tropic.spot_intro q7 q26 15 q20 23 rfl rfl) q13 _ (Tropic.spot_intro q7 q26 6 q13 23 rfl rfl) (@Tropic.Op.subRow q7 q13 q20))) _ q30
                                                          have q72 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q26 _ (@Tropic.Lin.rscale q7 q26 q18 _ (Tropic.spot_intro q7 q26 12 q18 23 rfl rfl) q20 _
                                                            (@Tropic.spot_intro q7 q26 15 q20 23 rfl rfl) 2 1 q54)) _ q71
                                                          have q73 := Tropic.Lin.ofZero _ _ true q21 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q72)
                                                          have q74 := Tropic.Lin.ofGood _ _ true q21 false _ _ (Tropic.spot_intro q7 q26 1 y 23 rfl rfl) (@And.left _ _ hy)
                                                          have q76 := fun (q75 : Tropic.Promo q7 false q21 q12) => Tropic.Step.promo_sign _ _ _ _ q75 q63
                                                          have q77 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q26 3 q12 23 rfl rfl) q76
                                                          have q78 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 1)) q74 (Tropic.Pack.spot (Nat.pow 23 3)) q77
                                                          have q82 := fun (q80 : ¬Tropic.Good q7 true false q18) => Tropic.Op.scalePos _ _ _ _ q54 (Tropic.Step.sign_cover _ _ q80)
                                                          have q83 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q7 q26 12 q18 23 rfl rfl) (Classical.byContradiction q82)
                                                          have q84 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 12)) q83 2
                                                          have q85 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q7 q26 7 q15 23 rfl rfl) q65
                                                          have q86 := Tropic.Lin.plus _ _ _ _ _ q84 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q85
                                                          have q91 := fun (q89 : Tropic.Good q7 true true q21) => @Iff.mp (1 < q13) _ (Tropic.Op.ltNot q7 q20 q13) (@And.left _ _ (@Params.gaps_floorWide q2)) (@Iff.mpr _ _
                                                            (@Tropic.Op.leSub q7 q13 q20) q89)
                                                          have q93 := fun (q70 : ¬Tropic.Promo q7 true q21 q5) => have q79 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q26 4 q5 23 rfl rfl) q70 :);
                                                            have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q79 _ q86 :); have q88 := (Tropic.Lin.plus _ _ _ _ _
                                                            (Tropic.Lin.plus _ _ _ _ _ q73 _ q78) _ q87 :); (Tropic.Lin.finish q7 q26 true q21 true (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.spot_intro q7 q26 16 q21 23 rfl rfl)
                                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                               (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))
                                                                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3)))
                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                               (Tropic.Pack.spot (Nat.pow 23 12)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 15)) 1))))
                                                                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot
                                                                                                               (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                               (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))))) (Tropic.Pack.plus
                                                                                                               (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                               (Nat.pow 23 4))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 12)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                               (Nat.pow 23 7)))))) q88 0 (@Tropic.checked q7 q26 _ 23 rfl rfl) q91 :)
                                                          have q95 := fun (q69 : ¬Tropic.Good q7 true false q5) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q93) (Tropic.Step.sign_cover _ _ q69)
                                                          let q97 := Scale.v q3.G
                                                          have q98 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.h) q97 q20) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
                                                          let q99 := Scale.v q3.sharp
                                                          have q100 := Tropic.Step.cmp_link q7 q99 q97 q20 (@And.right _ _ (@And.right _ _ (@Settings.on_G q3))) (Tropic.Step.cmp_z _ _ _ _ q98)
                                                          have q101 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q26 _ _ (@Tropic.Mag.ofOne q7 q26 _ (Tropic.spot_intro q7 q26 15 q20 23 rfl rfl))) _ (@Tropic.Mag.marked q7 q26 _ q13 _
                                                            (@Tropic.spot_intro q7 q26 24 _ 23 rfl rfl) (@Tropic.Mag.rightMark q7 _ q24 q13 (@Tropic.Mag.rootMark q7 _)))
                                                          have q102 := @Iff.mp _ (¬Tropic.Cmp q7 (Params.slotCap q2) q13 q20) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                          have q103 := Tropic.spot_intro q7 q26 24 (Tropic.Step.cost q7 q13) 23 rfl rfl
                                                          have q104 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q24 q13)
                                                          let q105 := Tropic.Step.two q7
                                                          have q106 := Tropic.Mag.weak _ _ _ q105 _ _ (Tropic.spot_intro q7 q26 6 q13 23 rfl rfl) _ _ q103 (Tropic.Step.cost_lb q7 q13) (Tropic.Step.cmp_z _ _ _ _ q102) q104
                                                          have q108 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q26 12 q18 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 15 q20 23 rfl rfl) _ _ q54
                                                          have q109 := Tropic.Lin.rzPlus _ _ _ q108 _ (@Tropic.Lin.rzPlus q7 q26 _ (@Tropic.Lin.radd q7 q26 q21 _ (Tropic.spot_intro q7 q26 16 q21 23 rfl rfl) q20 _
                                                            (Tropic.spot_intro q7 q26 15 q20 23 rfl rfl) q13 _ (Tropic.spot_intro q7 q26 6 q13 23 rfl rfl) (@Tropic.Op.subRow q7 q13 q20)) _ (@Tropic.Lin.rzNeg q7 q26 _ q30))
                                                          have q110 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q26 _ q27 _ q28) _ q109
                                                          have q112 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q93)
                                                          have q116 := fun (q113 : Tropic.Good q7 false false q21) => have q114 := (@Iff.mpr _ (Tropic.Good q7 true true q21) (Tropic.Op.leSub q7 q13 q20)
                                                            (Tropic.Step.of_zero _ _ true q113) :); (@Iff.mp (1 < q13) _ (Tropic.Op.ltNot q7 q20 q13) (And.left (Params.gaps_floorWide q2)) q114 :)
                                                          let q129 := Tropic.Mag.join q7 q24 (Scale.v q3.u)
                                                          have q132 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56)
                                                          have q135 := fun (q133 : Tropic.Good q7 false false q18) => Tropic.Op.scalePos _ _ _ _ q54 (Tropic.Step.of_zero _ _ true q133)
                                                          have q136 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 14 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 15 q20 23 rfl rfl) (Settings.q_log q3)
                                                            (Tropic.Step.cmp_link _ q105 _ _ q132 q135) (@Tropic.Mag.rightMark q7 q129 q24 _ (@Tropic.Mag.rootMark q7 q129))
                                                          have q142 := @Iff.mp _ (¬Tropic.Cmp q7 q99 q11 (hnatCast q3.T ^ 4)) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                                                          have q144 := fun (q141 : Tropic.Good q7 false false q22) => have q143 := (Iff.mp (Tropic.Step.inv_good q7 q11 q22 rfl false false) q141 :); (Tropic.Step.cmp_z _ _ _ _ q142 q143 :)
                                                          have q152 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q26 15 q20 23 rfl rfl)
                                                          have q153 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q26 21 _ 23 rfl rfl) (@Tropic.Mag.leftMark q7 q129 q24 _ (@Tropic.Mag.rootMark q7 q129))
                                                          have q154 := @Iff.mp _ (¬Tropic.Cmp q7 q13 q24 q20) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (Params.gaps_floorWide q2)))
                                                          have q155 := Tropic.Mag.weak _ _ _ q105 _ _ (Tropic.spot_intro q7 q26 20 q24 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q26 21 _ 23 rfl rfl) (Tropic.Step.cost_lb q7 q24)
                                                            (Tropic.Step.cmp_z _ _ _ _ q154) (Tropic.Mag.twoMark q7 q129)
                                                          have q156 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q129 _ q152) _ (Tropic.Mag.plus _ _ _ _ q153 _ q155)
                                                          have q157 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 15 q20 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 20 q24 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                            (@Params.gaps_d q2))) q100 _ q156 (@Tropic.checked q7 q26 _ 23 rfl rfl)
                                                          have q164 := Tropic.spot_intro q7 q26 22 (HPrime.log p) 23 rfl rfl
                                                          have q166 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzPlus q7 q26 _ q47 _ (@Tropic.Lin.radd q7 q26 q25 _ (@Tropic.spot_intro q7 q26 23 q25 23 rfl rfl) _ _ q164 q17 _
                                                            (Tropic.spot_intro q7 q26 11 q17 23 rfl rfl) (@Tropic.Op.subRow q7 q17 _)))
                                                          have q167 := @Iff.mp _ (Tropic.Good q7 true true q25) (Tropic.Op.leSub q7 q17 (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                                          have q168 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q7 q26 23 q25 23 rfl rfl) q167
                                                          have q171 := fun (q165 : ¬Tropic.Promo q7 true q18 (HPrime.log p)) => have q169 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 22)))
                                                            (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q164 q165) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 23))) q168 :);
                                                            (Tropic.Lin.finish q7 q26 true q18 true (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.spot_intro q7 q26 12 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 12)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 23 23)) (Tropic.Pack.spot (Nat.pow 23 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 23 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 23))))) (Tropic.Lin.plus _ _ _ _ _ q166 _ q169) 0 (@Tropic.checked q7 q26 _ 23 rfl rfl)
                                                               (Tropic.Op.scalePos _ _ _ _ q54) :)
                                                          have q172 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q171)
                                                          have q173 := Tropic.Mag.weak _ _ _ _ _ _ q164 _ _ (Tropic.spot_intro q7 q26 15 q20 23 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp)
                                                            (Tropic.Step.cmp_link _ q105 _ _ q172 q135) (@Tropic.Mag.rightMark q7 q129 q24 _ (@Tropic.Mag.rootMark q7 q129))
                                                          have q181 := And.right (@And.left _ _ (@Tropic.Op.impApp _ _ (@wide z s x i) a))
                                                          have q185 := fun (q183 : ¬Tropic.Good q7 true false q21) => @Iff.mp (1 < q13) _ (Tropic.Op.ltNot q7 q20 q13) (And.left (Params.gaps_floorWide q2)) (@Iff.mpr _ _
                                                            (Tropic.Op.leSub q7 q13 q20) (@Tropic.Step.sign_cover q7 q21 q183))
                                                          have q186 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q7 q26 16 q21 23 rfl rfl) (Classical.byContradiction q185)
                                                          have q187 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q7 q26 7 q15 23 rfl rfl) q65
                                                          have q188 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 16)) q186 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q187
                                                          have q192 := fun (q182 : ¬Tropic.Cmp q7 q105 q18 x) => have q189 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q26 0 x 23 rfl rfl) q182 :);
                                                            have q190 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q26 _ q18 _ q72) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q189 :);
                                                            (Tropic.Lin.finish q7 q26 true q18 true (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.spot_intro q7 q26 12 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 12)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 15)) 1))))
                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 23 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 23 7))))) (Tropic.Lin.plus _ _ _ _ _ q190 _ q188) 1 (@Tropic.checked q7 q26 _ 23 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q54) :)
                                                          have q193 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q192) q135
                                                          have q194 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 0 x 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 15 q20 23 rfl rfl) q181 q193 (Tropic.Mag.rootMark q7 q24)
                                                          have q198 := fun (q196 : ¬Tropic.Good q7 true false q20) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q196)
                                                          have q199 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q7 q26 15 q20 23 rfl rfl) (Classical.byContradiction q198)
                                                          have q200 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q26 _ q21 _ q71) (Tropic.Pack.spot (Nat.pow 23 15)) q199
                                                          have q204 := fun (q195 : ¬Tropic.Cmp q7 q105 q21 x) => have q201 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q26 0 x 23 rfl rfl) q195 :);
                                                            have q202 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q201 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q85 :);
                                                            (Tropic.Lin.finish q7 q26 true q21 true (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.spot_intro q7 q26 16 q21 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 23 6))))) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 23 7))))) (Tropic.Lin.plus _ _ _ _ _ q200 _ q202) 0 (@Tropic.checked q7 q26 _ 23 rfl rfl) q91 :)
                                                          have q205 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 16 q21 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 0 x 23 rfl rfl) (Classical.byContradiction q204) q116
                                                            (Tropic.Mag.twoMark q7 q24)
                                                          have q214 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q93)
                                                          have q237 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q26 _ q24 _ (@Tropic.spot_intro q7 q26 21 _ 23 rfl rfl) (@Tropic.Mag.leftMark q7 _ q24 q13 (@Tropic.Mag.rootMark q7 _))) _
                                                            (@Tropic.Mag.weak q7 q26 _ q105 q24 _ (Tropic.spot_intro q7 q26 20 q24 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q26 21 _ 23 rfl rfl) (Tropic.Step.cost_lb q7 q24)
                                                            (Tropic.Step.cmp_z _ _ _ _ q154) q104)
                                                          have q238 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q26 _ _ q152) _ q237
                                                          have q239 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 15 q20 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 20 q24 23 rfl rfl) q154 q100 _ q238
                                                            (@Tropic.checked q7 q26 _ 23 rfl rfl)
                                                          have q241 := fun (q96 : ¬Tropic.Cmp q7 q24 q5 q20) => have q121 := (fun (q111 : Tropic.Cmp q7 q105 q5 y) => have q117 := (Tropic.Step.cmp_link _ _ _ _ q111
                                                            (Tropic.Step.cmp_link _ q105 _ _ q112 q116) :); have q118 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 1 y 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 15 q20 23 rfl rfl)
                                                            (@And.right _ _ hy) q117 (Tropic.Mag.rootMark q7 q24) :); have q119 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 4 q5 23 rfl rfl) _ _
                                                            (Tropic.spot_intro q7 q26 1 y 23 rfl rfl) q111 (Tropic.Step.cmp_link _ q105 _ _ q112 q116) (Tropic.Mag.twoMark q7 q24) :); have q120 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                            (Tropic.spot_intro q7 q26 15 q20 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 4 q5 23 rfl rfl) q96 q100 _ (Tropic.Mag.plus _ _ _ _ q118 _ q119)
                                                            (@Tropic.checked q7 q26 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q120 :) :); have q122 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q26 1 y 23 rfl rfl) q121 :);
                                                            have q159 := (fun (q123 : Tropic.Cmp q7 q105 q5 q12) => have q127 := (fun (q124 : Tropic.Good q7 false false q10) => have q125 := (Tropic.Step.prod_left q7 q10 q22 q12
                                                            (Tropic.Op.divRow q7 q10 q11) q124 :); (Tropic.Step.cmp_link _ _ _ _ q123 (Tropic.Step.cmp_link _ q105 _ _ q112 q116) q125 :) :); have q128 := (Tropic.Mag.ofMul _ _ _ _
                                                            (Tropic.spot_intro q7 q26 10 q8 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 14 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 17 q10 23 rfl rfl) rfl q127 :);
                                                            have q130 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q129 _ q128) _ (@Tropic.Mag.ofUnit q7 q26 q129 _ (@Tropic.Mag.ofMul q7 q26 q10 _
                                                            (Tropic.spot_intro q7 q26 17 q10 23 rfl rfl) q22 _ (@Tropic.spot_intro q7 q26 18 q22 23 rfl rfl) q12 _ (Tropic.spot_intro q7 q26 3 q12 23 rfl rfl) (Tropic.Op.divRow q7 q10 q11)
                                                            (@Tropic.Step.cmp_link q7 q105 q5 q12 q123 (Tropic.Step.cmp_link _ q105 _ _ q112 q116)))) :); have q131 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q26 _ _
                                                            (@Tropic.Mag.negUnit q7 q26 _ (@Tropic.Mag.ofOne q7 q26 _ (Tropic.spot_intro q7 q26 15 q20 23 rfl rfl)))) _ q130 :); have q140 := (fun (q137 : Tropic.Good q7 false false q8) =>
                                                            have q138 := (Tropic.Step.prod_left q7 q10 q22 q12 (Tropic.Op.divRow q7 q10 q11) (Tropic.Step.prod_left q7 q8 q9 q10 rfl q137) :); (Tropic.Step.cmp_link _ _ _ _ q123
                                                            (Tropic.Step.cmp_link _ q105 _ _ q112 q116) q138 :) :); have q145 := (Tropic.Step.prod_nz q7 q8 q22 (q8 / q11) (Tropic.Op.divRow q7 q8 q11) q140 q144 :);
                                                            have q146 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q26 10 q8 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 18 q22 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q26 19 _ 23 rfl rfl)
                                                            (Tropic.Op.divRow q7 q8 q11) q145 :); have q147 := (Tropic.Mag.ofUnit _ _ q129 _ (Tropic.Mag.negUnit _ _ _ q146) :); have q148 := (Tropic.Mag.weak _ _ _ _ _ _
                                                            (Tropic.spot_intro q7 q26 4 q5 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 3 q12 23 rfl rfl) q123 (Tropic.Step.cmp_link _ q105 _ _ q112 q116) (Tropic.Mag.twoMark q7 q129) :);
                                                            have q149 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q26 q129 q24 _ _ (@Tropic.spot_intro q7 q26 19 _ 23 rfl rfl) q20 _ (Tropic.spot_intro q7 q26 15 q20 23 rfl rfl)
                                                            (@Tropic.Op.impApp _ _ (@seat z s x i) a) q145 (@Tropic.Mag.leftMark q7 q129 q24 _ (@Tropic.Mag.rootMark q7 q129))) _ q148 :); have q150 := (Tropic.Mag.plus _ _ _ _
                                                            (Tropic.Mag.plus _ _ _ _ q136 _ q147) _ q149 :); have q151 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 15 q20 23 rfl rfl) _ _
                                                            (Tropic.spot_intro q7 q26 4 q5 23 rfl rfl) q96 q100 _ (Tropic.Mag.plus _ _ _ _ q131 _ q150) (@Tropic.checked q7 q26 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _
                                                            (Tropic.Mag.joinOut _ _ _ _ q151 q157) :) :); have q160 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q26 3 q12 23 rfl rfl) q159 :);
                                                            have q161 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q122 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q160 :);
                                                            have q162 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q110) _ q161 :); have q177 := (fun (q163 : Tropic.Cmp q7 q105 q5 q18) =>
                                                            have q174 := (Tropic.Mag.plus _ _ _ _ q173 _ (@Tropic.Mag.plus q7 q26 q129 _ (@Tropic.Mag.weak q7 q26 q129 q105 q18 _
                                                            (Tropic.spot_intro q7 q26 12 q18 23 rfl rfl) _ _ q164 q172 q135 (Tropic.Mag.twoMark q7 q129)) _ (@Tropic.Mag.weak q7 q26 q129 q105 q5 _
                                                            (Tropic.spot_intro q7 q26 4 q5 23 rfl rfl) q18 _ (Tropic.spot_intro q7 q26 12 q18 23 rfl rfl) q163 (Tropic.Step.cmp_link _ q105 _ _ q112 q116) (Tropic.Mag.twoMark q7 q129))) :);
                                                            have q175 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 15 q20 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 4 q5 23 rfl rfl) q96 q100 _ q174
                                                            (@Tropic.checked q7 q26 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q175 q157) :) :); have q178 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                            (Tropic.spot_intro q7 q26 12 q18 23 rfl rfl) q177 :); have q179 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) q178 2 :); have q209 := (fun
                                                            (q180 : Tropic.Cmp q7 q105 q5 q21) => have q206 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 4 q5 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 16 q21 23 rfl rfl) q180
                                                            (Tropic.Step.cmp_link _ q105 _ _ q112 q116) (Tropic.Mag.twoMark q7 q24) :); have q207 := (Tropic.Mag.plus _ _ _ _ q194 _ (Tropic.Mag.plus _ _ _ _ q205 _ q206) :);
                                                            have q208 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 15 q20 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 4 q5 23 rfl rfl) q96 q100 _ q207
                                                            (@Tropic.checked q7 q26 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q208 :) :); have q210 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                            (Tropic.spot_intro q7 q26 16 q21 23 rfl rfl) q209 :); have q216 := (fun (q107 : ¬Tropic.Cmp q7 q105 q5 q15) => have q211 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                                                            (Tropic.spot_intro q7 q26 7 q15 23 rfl rfl) q107 :); have q212 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) q210 (Tropic.Pack.spot
                                                            (Nat.pow 23 7)) q211 :); have q213 := (Tropic.Lin.plus _ _ _ _ _ q162 _ (Tropic.Lin.plus _ _ _ _ _ q179 _ q212) :); (Tropic.Lin.finish q7 q26 true q5 true (Tropic.Pack.spot
                                                            (Nat.pow 23 4)) (Tropic.spot_intro q7 q26 4 q5 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                            (Nat.pow 23 12)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 15)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) 2) (Tropic.Pack.plus
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.spot (Nat.pow 23 7))))) q213 0 (@Tropic.checked q7 q26 _ 23 rfl rfl) q214 :) :);
                                                            have q217 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 4 q5 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 7 q15 23 rfl rfl) (Classical.byContradiction q216)
                                                            (Tropic.Step.cmp_link _ q105 _ _ q112 q116) q104 :); have q222 := (fun (q219 : Tropic.Cmp q7 q105 q15 x) => have q220 := (Tropic.Mag.plus _ _ _ _ q194 _
                                                            (@Tropic.Mag.plus q7 q26 q24 _ (@Tropic.Mag.weak q7 q26 q24 q105 q5 _ (Tropic.spot_intro q7 q26 4 q5 23 rfl rfl) q15 _ (Tropic.spot_intro q7 q26 7 q15 23 rfl rfl)
                                                            (Classical.byContradiction q216) (Tropic.Step.cmp_link _ q105 _ _ q112 q116) (Tropic.Mag.twoMark q7 q24)) _ (@Tropic.Mag.weak q7 q26 q24 q105 q15 _
                                                            (Tropic.spot_intro q7 q26 7 q15 23 rfl rfl) x _ (Tropic.spot_intro q7 q26 0 x 23 rfl rfl) q219 (@Tropic.Step.cmp_link q7 q105 q5 q15 (Classical.byContradiction q216)
                                                            (Tropic.Step.cmp_link _ q105 _ _ q112 q116)) (Tropic.Mag.twoMark q7 q24))) :); have q221 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 15 q20 23 rfl rfl) _ _
                                                            (Tropic.spot_intro q7 q26 4 q5 23 rfl rfl) q96 q100 _ q220 (@Tropic.checked q7 q26 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q221 :) :);
                                                            have q223 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q26 0 x 23 rfl rfl) q222 :); have q229 := (fun (q227 : Tropic.Good q7 true false q15) =>
                                                            Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q216) (Tropic.Step.cmp_link _ q105 _ _ q112 q116) (Tropic.Step.sign_zero _ _ q227 q65) :); have q231 := (fun
                                                            (q218 : ¬Tropic.Promo q7 false q15 q13) => have q224 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q26 6 q13 23 rfl rfl) q218 :);
                                                            have q225 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q223 (Tropic.Pack.spot (Nat.pow 23 6)) q224 :); have q226 := (Tropic.Lin.plus _ _ _ _ _
                                                            (@Tropic.Lin.ofZero q7 q26 _ q15 _ q30) _ q225 :); (Tropic.Lin.finish q7 q26 true q15 false (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q7 q26 7 q15 23 rfl rfl)
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))
                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.spot (Nat.pow 23 6)))) q226 0 (@Tropic.checked q7 q26 _ 23 rfl rfl) q229 :) :);
                                                            have q232 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q231) :); have q233 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q216)
                                                            (Tropic.Step.cmp_link _ q105 _ _ q112 q116) :); have q234 := (Tropic.Mag.weak _ _ _ q105 _ _ (Tropic.spot_intro q7 q26 7 q15 23 rfl rfl) _ _
                                                            (Tropic.spot_intro q7 q26 6 q13 23 rfl rfl) q232 q233 q104 :); have q235 := (Tropic.Mag.plus _ _ _ _ q106 _ (Tropic.Mag.plus _ _ _ _ q217 _ q234) :);
                                                            have q236 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 15 q20 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 4 q5 23 rfl rfl) q96 q100 _
                                                            (Tropic.Mag.plus _ _ _ _ q101 _ q235) (@Tropic.checked q7 q26 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q236 q239) :)
                                                          have q242 := @And.intro (0 ≤ q5) (Scale.Mod q23 q5) (Classical.byContradiction q95) (Classical.byContradiction q241)
                                                          have q246 := fun (q1 : ¬Params.Wide q2 q5) => have q244 := (fun (q68 : Tropic.Good q7 true true q14) => have q243 := (@And.intro (Params.Width q2 q5) _ q242 (@Iff.mpr _ _
                                                            (@Tropic.Op.leSub q7 q13 q5) q68) :); (q1 q243 :) :); (Tropic.Lin.finish q7 q26 true q14 true (Tropic.Pack.spot (Nat.pow 23 5)) (@Tropic.spot_intro _ _ 5 _ 23 rfl rfl)
                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                     (Nat.pow 23 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
                                                                                                                     (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))) (Tropic.Pack.plus
                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4)))
                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                     (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))))
                                                                                                                     (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                     (Nat.pow 23 7))))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q67) 0 (@Tropic.checked q7 q26 _ 23 rfl rfl) q244 :)
                                                          exact Classical.byContradiction q246),a.seat⟩
  have h := (b.arrow_ev hy (by (set_option backward.isDefEq.respectTransparency false in
                                let q2 := z.toParams
                                let q3 := q2.toSettings
                                let q4 := Scale.v q3.sharp
                                let q5 := Params.fare q2 q3.q (hnatCast i)
                                let q6 := y + q5
                                let q7 := x + y + q5
                                have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                let q11 := Params.floorWide q2
                                let q12 := Tropic.Step.one q10
                                let q13 := Tropic.Op.sub q10 q11 q12
                                let q14 := q6 - q7
                                let q15 := max q14 0
                                let q16 := Tropic.Step.zero q10
                                have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                let q18 : (Tropic.Basis q10) := { base := 31, env := Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => Tropic.Op.sub q10 q15 q16) fun h => q16) (Tropic.fork q10 2 (fun h =>
                                                                    q15) fun h => y)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => hintCast (hnatCast i) * HPrime.log q3.q / hnatCast q3.n) fun h => q6) (Tropic.fork q10 6 (fun h => x)
                                                                    fun h => x + y))) (Tropic.fork q10 11 (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => q7) fun h => q14) (Tropic.fork q10 10 (fun h => Tropic.Op.sub q10 q15 q14) fun h =>
                                  Tropic.Op.inv q10 2)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q12) fun h => Tropic.Op.sub q10 q11 x) (Tropic.fork q10 14 (fun h => q11) fun h => q13))) }
                                have q19 := Tropic.spot_intro q10 q18 4 (hintCast (hnatCast i) * HPrime.log q3.q / hnatCast q3.n) 31 rfl rfl
                                have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q18 3 y 31 rfl rfl) _ _ q19 _ _ (Tropic.spot_intro q10 q18 5 q6 31 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q6)
                                have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q18 6 x 31 rfl rfl) _ _ (Tropic.spot_intro q10 q18 3 y 31 rfl rfl) _ _ (Tropic.spot_intro q10 q18 7 (x + y) 31 rfl rfl) rfl
                                have q22 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzNeg _ _ _ q21)
                                have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q18 _ (@Tropic.Lin.radd q10 q18 _ _ (Tropic.spot_intro q10 q18 7 (x + y) 31 rfl rfl) _ _ q19 q7 _
                                  (@Tropic.spot_intro q10 q18 8 q7 31 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q10 q18 _ (@Tropic.Lin.radd q10 q18 q14 _ (@Tropic.spot_intro q10 q18 9 q14 31 rfl rfl) q7 _
                                  (@Tropic.spot_intro q10 q18 8 q7 31 rfl rfl) q6 _ (Tropic.spot_intro q10 q18 5 q6 31 rfl rfl) (@Tropic.Op.subRow q10 q6 q7)))
                                have q24 := Tropic.spot_intro q10 q18 11 (Tropic.Op.inv q10 2) 31 rfl rfl
                                have q25 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q10 2)
                                have q26 := Tropic.Lin.rscale _ _ _ _ q24 _ _ (Tropic.spot_intro q10 q18 12 q12 31 rfl rfl) _ _ q25
                                have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q18 _ _ (@Tropic.spot_intro q10 q18 10 _ 31 rfl rfl) q14 _ (@Tropic.spot_intro q10 q18 9 q14 31 rfl rfl) q15 _
                                  (@Tropic.spot_intro q10 q18 2 q15 31 rfl rfl) (@Tropic.Op.subRow q10 q15 q14)) _ (Tropic.Lin.rzNeg _ _ _ q26)
                                have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q18 _ _ (@Tropic.spot_intro q10 q18 13 _ 31 rfl rfl) x _ (Tropic.spot_intro q10 q18 6 x 31 rfl rfl) q11 _
                                  (@Tropic.spot_intro q10 q18 14 q11 31 rfl rfl) (@Tropic.Op.subRow q10 q11 x)) _ (@Tropic.Lin.rzNeg q10 q18 _ (@Tropic.Lin.radd q10 q18 q13 _ (@Tropic.spot_intro q10 q18 15 q13 31 rfl rfl) q12 _
                                  (Tropic.spot_intro q10 q18 12 q12 31 rfl rfl) q11 _ (@Tropic.spot_intro q10 q18 14 q11 31 rfl rfl) (@Tropic.Op.subRow q10 q11 q12)))
                                have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q22 _ q23) _ (Tropic.Lin.rzPlus _ _ _ q27 _ q28)
                                have q32 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q10 q18 _ (@Tropic.Lin.radd q10 q18 _ _ (@Tropic.spot_intro q10 q18 0 _ 31 rfl rfl) q16 _ (@Tropic.spot_intro q10 q18 1 q16 31 rfl rfl) q15 _
                                  (Tropic.spot_intro q10 q18 2 q15 31 rfl rfl) (@Tropic.Op.subRow q10 q15 q16)))
                                have q33 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q16)
                                have q34 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q10 q18 1 q16 31 rfl rfl) q33
                                have q35 := Tropic.Lin.ofGood _ _ true q15 false _ _ (@Tropic.spot_intro q10 q18 0 _ 31 rfl rfl) (Tropic.Op.maxY q10 q14 q16)
                                have q36 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 1)) q34 (Tropic.Pack.spot (Nat.pow 31 0)) q35
                                have q38 := fun (q31 : ¬Tropic.Good q10 true false q15) => Tropic.Lin.finish q10 q18 true q15 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q10 q18 2 q15 31 rfl rfl) (Tropic.Pack.plus
                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q36) 0 (@Tropic.checked q10 q18 _ 31 rfl rfl) q31
                                have q40 := fun (q30 : Tropic.Promo q10 false q13 q15) => Tropic.Step.promo_sign _ _ _ _ q30 (Classical.byContradiction q38)
                                have q41 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q18 2 q15 31 rfl rfl) q40
                                have q42 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q29) (Tropic.Pack.spot (Nat.pow 31 2)) q41
                                have q45 := fun (q43 : ¬Tropic.Good q10 true false (Tropic.Op.inv q10 2)) => Tropic.Op.scalePos _ _ _ _ q25 (Tropic.Step.sign_cover _ _ q43)
                                have q46 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ q24 (Classical.byContradiction q45)
                                have q47 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 11)) q46 2
                                have q48 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q11 x)) (Tropic.Op.leSub q10 q11 x) (@And.right _ _ (@Tropic.Op.impApp _ _ (@wide z s x i) a))
                                have q49 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q10 q18 13 _ 31 rfl rfl) q48
                                have q50 := Tropic.Lin.plus _ _ _ _ _ q47 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) q49
                                have q55 := fun (q53 : Tropic.Good q10 true true q13) => @Iff.mp (1 < q11) _ (Tropic.Op.ltNot q10 q12 q11) (@And.left _ _ (@Params.gaps_floorWide q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q10 q11 q12) q53)
                                have q57 := fun (q8 : ¬Tropic.Cmp q10 (Tropic.Step.two q10) q13 (Tropic.Op.sub q10 q15 q14)) => have q51 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q10 q18 10 _ 31 rfl rfl) q8 :);
                                  have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) q51 _ q50 :);
                                  (Tropic.Lin.finish q10 q18 true q13 true (Tropic.Pack.spot (Nat.pow 31 15)) (@Tropic.spot_intro q10 _ 15 q13 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Pack.swap
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                     (Tropic.Pack.spot (Nat.pow 31 11)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 12)) 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15))
                                     (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))))))) (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))
                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 11)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13)))))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q52) 0
                                     (@Tropic.checked q10 q18 _ 31 rfl rfl) q55 :)
                                have q61 := fun (q58 : Tropic.Good q10 false false q13) => have q59 := (@Iff.mpr _ (Tropic.Good q10 true true q13) (Tropic.Op.leSub q10 q11 q12) (Tropic.Step.of_zero _ _ true q58) :);
                                  (@Iff.mp (1 < q11) _ (Tropic.Op.ltNot q10 q12 q11) (And.left (Params.gaps_floorWide q2)) q59 :)
                                have q62 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) q61
                                have q63 := Tropic.Step.of_zero _ (Tropic.Op.sub q10 q15 q16) true (Tropic.Op.maxComp q10 q14 q16 q62)
                                have q64 := Tropic.spot_intro q10 q18 0 (Tropic.Op.sub q10 q15 q16) 31 rfl rfl
                                have q65 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q16)
                                have q66 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q10 q18 1 q16 31 rfl rfl) q65
                                have q67 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))) q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q64 q63)
                                have q68 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.radd q10 q18 _ _ q64 q16 _ (Tropic.spot_intro q10 q18 1 q16 31 rfl rfl) q15 _ (Tropic.spot_intro q10 q18 2 q15 31 rfl rfl)
                                  (@Tropic.Op.subRow q10 q15 q16))
                                let q72 := q3.bar
                                have q73 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q3.u) q72 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                have q74 := Tropic.Step.cmp_link q10 (Scale.v q3.r) q72 q12 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q73)
                                have q79 := fun (q1 : ¬AlmostLE q4 q6 q7) => have q71 := (fun (q70 : ¬Tropic.Cmp q10 q4 q12 q15) => q1 (@Iff.mpr _ _ (@Iff.refl _) q70) :); have q77 := (fun (q69 : Tropic.Good q10 true true q15) =>
                                  have q75 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q38) q69 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) q74 q75 :) :);
                                  (Tropic.Lin.finish q10 q18 true q15 true (Tropic.Pack.spot (Nat.pow 31 2)) (@Tropic.spot_intro _ _ 2 _ 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
                                     (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 31 0))))) (Tropic.Lin.plus _ _ _ _ _ q68 _ q67) 0 (@Tropic.checked q10 q18 _ 31 rfl rfl) q77 :)
                                exact Classical.byContradiction q79))).spec hp
  simpa only [Hom.id_comp] using
    (b.spec_id a hp (z.worn_canon p hp)).comp h

end Station.Ticket
end OAI.NumberTheory.RankCircuits.Square
