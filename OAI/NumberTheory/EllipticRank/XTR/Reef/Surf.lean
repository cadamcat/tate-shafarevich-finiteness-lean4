-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Means
public import OAI.NumberTheory.EllipticRank.XTR.FirstSpec
public import OAI.NumberTheory.EllipticRank.XTR.Grade

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

abbrev water := QS 509999990
abbrev wave := QS 509999960
abbrev beach := QS 509999930
abbrev pebble := QS 5
def grain := 1/Q 509999970

abbrev bank := Current.base

def extent : ℕˢ := (SlackN 700000001) * bank ^ 2

theorem extent_cast :
    (extent : ℝˢ) = (Slack 700000001) * (bank:ℝˢ)^2 := by
  unfold extent; push_cast; rfl

abbrev Sheet := HFin extent

theorem Sheet_card : (hcard Sheet:ℝˢ) = extent := by
  unfold Sheet; rw [hcard_hFin]

instance : root.Small Sheet := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 : (Hy ℝ) := hnatCast extent
                                                     have q3 := @Nat.le_of_ble_eq_true (Nat.succ 700000000) 700000001 rfl
                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                     let q6 := Slack 700000001
                                                     let q7 := Slack 700000000
                                                     let q8 := Tropic.Step.one q5
                                                     have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q7 q8) (@Iff.refl _) (Slack_gap q3)
                                                     have q10 := Tropic.Step.cmp_link q5 (Scale.v root) q7 q8 (@And.right _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                     let q11 : (Hy ℝ) := hnatCast bank ^ 2
                                                     let q12 := q6 * q11
                                                     let q13 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q7) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3
                                                                                        (fun h => hnatCast Current.base) fun h => q11))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => q6) fun h => q12) (Tropic.fork q5 7 (fun h =>
                                                       Tropic.Step.cost q5 q6) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (hnatCast Current.base) q7) fun h => Tropic.Op.sub q5 q2 q12))) }
                                                     have q14 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q7 19 rfl rfl) _ _ (Tropic.spot_intro q5 q13 0 q8 19 rfl rfl) (@And.right _ _ (@SlackS_cmp _))
                                                       (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q5 _ q6 _ (@Tropic.Mag.rootMark q5 _))
                                                     have q15 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) 19 rfl rfl
                                                     have q16 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q7 19 rfl rfl) q9 q10 _ q14 q15
                                                     have q17 := Tropic.spot_intro q5 q13 3 (hnatCast Current.base) 19 rfl rfl
                                                     let q19 := Tropic.Step.two q5
                                                     have q20 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 8 _ 19 rfl rfl) q7 _
                                                       (Tropic.spot_intro q5 q13 1 q7 19 rfl rfl) _ _ q17 (@Tropic.Op.subRow q5 _ q7)))
                                                     have q21 := Tropic.spot_intro q5 q13 8 (Tropic.Op.sub q5 (hnatCast Current.base) q7) 19 rfl rfl
                                                     have q22 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q7) base_cast)
                                                     have q25 := fun (q18 : ¬Tropic.Cmp q5 q19 q7 (hnatCast Current.base)) => have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))
                                                       (Tropic.Lin.ofSmall _ _ true _ true _ _ q17 q18) (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q21 q22) :);
                                                       (Tropic.Lin.finish q5 q13 true q7 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q5 q13 1 q7 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q23) 0 (@Tropic.checked q5 q13 _ 19 rfl rfl) (@Iff.mp _ _
                                                       (@Tropic.Op.ltNot q5 _ q7) (@And.left _ _ (@Slack_growth _))) :)
                                                     have q26 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                     have q27 := Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ (Tropic.spot_intro q5 q13 0 q8 19 rfl rfl) (@And.right _ _ root_cmp) q26 (@Tropic.Mag.rightMark q5 _ q6 _ (@Tropic.Mag.rootMark q5 _))
                                                     have q28 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q27 2) _ (@Tropic.Mag.ofUnit q5 q13 _ _ (@Tropic.Mag.ofPow q5 q13 _ _ q17 q11 _
                                                       (@Tropic.spot_intro q5 q13 4 q11 19 rfl rfl) 2 rfl q26))
                                                     have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q13 _ _ (@Tropic.Mag.negUnit q5 q13 _ (@Tropic.Mag.ofOne q5 q13 _ (Tropic.spot_intro q5 q13 0 q8 19 rfl rfl)))) _ q28
                                                     have q32 := fun (q30 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _))
                                                       (Tropic.Step.of_zero q5 q6 true q30)
                                                     have q35 := fun (q33 : Tropic.Good q5 false false q11) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) (Tropic.Step.cmp_z _ _ _ _ q9) (@Iff.mp _ _
                                                       (@Tropic.Step.pow_zero_link q5 _ q11 1 rfl) q33)
                                                     have q36 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q13 5 q6 19 rfl rfl) _ _ (Tropic.spot_intro q5 q13 4 q11 19 rfl rfl) _ _ (Tropic.spot_intro q5 q13 6 q12 19 rfl rfl) rfl
                                                       (Tropic.Step.prod_nz q5 q6 q11 q12 rfl q32 q35)
                                                     let q37 := Tropic.Mag.join q5 q6 (Scale.v root)
                                                     have q38 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q37)
                                                     have q39 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q13 7 _ 19 rfl rfl) q38
                                                     have q40 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q37 _ q36) _ q39
                                                     have q43 := Tropic.spot_intro q5 q13 9 (Tropic.Op.sub q5 q2 q12) 19 rfl rfl
                                                     have q44 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q12) extent_cast)
                                                     have q57 := fun (q1 : ¬Scale.Mod root q2) => have q49 := (fun (q47 : Tropic.Good q5 true true q2) => have q48 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast extent) q47 :);
                                                       (Tropic.Step.cmp_z q5 (Scale.v root) q2 q8 q1 q48 :) :); have q51 := (fun (q41 : ¬Tropic.Cmp q5 q19 q2 q12) => have q42 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                       (Tropic.spot_intro q5 q13 6 q12 19 rfl rfl) q41 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q42 (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 19 9))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q43 q44) :); have q46 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q13 _ q2 _ (@Tropic.Lin.radd q5 q13 _ _
                                                       (@Tropic.spot_intro q5 q13 9 _ 19 rfl rfl) q12 _ (Tropic.spot_intro q5 q13 6 q12 19 rfl rfl) q2 _ (Tropic.spot_intro q5 q13 2 q2 19 rfl rfl) (@Tropic.Op.subRow q5 q2 q12))) _ q45 :);
                                                       (Tropic.Lin.finish q5 q13 true q2 true (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q5 q13 2 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) q46 0 (@Tropic.checked q5 q13 _ 19 rfl rfl) q49 :) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _
                                                       (Tropic.spot_intro q5 q13 2 q2 19 rfl rfl) _ _ (Tropic.spot_intro q5 q13 6 q12 19 rfl rfl) (Classical.byContradiction q51) (Tropic.Step.cmp_z q5 (Scale.v root) q2 q8 q1)
                                                       (Tropic.Mag.twoMark q5 q37) :); have q53 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q13 q37 q19 q6 _ (Tropic.spot_intro q5 q13 5 q6 19 rfl rfl) _ _
                                                       (@Tropic.spot_intro q5 q13 7 _ 19 rfl rfl) (@Tropic.Step.cost_lb q5 q6) q32 (@Tropic.Mag.twoMark q5 q37)) _ q52 :); have q54 := (Tropic.Mag.plus _ _ _ _ q29 _
                                                       (Tropic.Mag.plus _ _ _ _ q40 _ q53) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q8 19 rfl rfl) _ _
                                                       (Tropic.spot_intro q5 q13 2 q2 19 rfl rfl) q1 q10 _ q54 (@Tropic.checked q5 q13 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q16 q55) :)
                                                     exact Classical.byContradiction q57))

abbrev Reed := Row ×ᵢ Sheet

theorem reed_card : (hcard Reed : ℝˢ) ≤ rowCap := by
  rw [show hcard Reed = hcard Piece * hcard Depth * hcard Sheet by
    unfold Reed Row; (suffices q0 : ∀ (capture capture_1 capture_2 : ℕ), Nat.card ((Fin capture × Fin capture_1) × Fin capture_2) = Nat.card (Fin capture) * Nat.card (Fin capture_1) * Nat.card (Fin capture_2) from (by
                         set_option backward.isDefEq.respectTransparency false in
                         let q8 := ProdObj (ProdObj Current.Piece Depth) Sheet
                         have q23 := @instMulHy._proof_1 ℕ instMulNat (hcard Current.Piece * hcard Depth) (hcard Sheet)
                         have q24 := @instMulHy._proof_1 ℕ instMulNat (hcard Current.Piece) (hcard Depth)
                         have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 chunks q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ q2
                           (@Transfer.Prog.models_empty q1) q3 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Current.Piece _
                           (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q10 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Current.Piece) _ q11 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                           (fixed ℕ) _ (hcard Current.Piece) _ (fun i => Nat.card (Fin (q2 i))) (@Transfer.Prog.models_empty q1) q25 :); have q40 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 height q4) =>
                           have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :);
                           have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Depth _ (fun i => Fin (q4 i)) q11 q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q14 :);
                           have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj Current.Piece Depth) _ (fun i => Fin (q2 i) × Fin (q4 i)) (@Transfer.Prog.models_empty q1) q15 :);
                           have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Depth _ (fun i => Fin (q4 i)) (@Transfer.Prog.models_empty q1) q13 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _
                           (hcard._proof_1 Depth) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard Depth) _ (fun i => Nat.card (Fin (q4 i))) q26 q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                           (fixed ℕ) _ (hcard Current.Piece * hcard Depth) _ (fun i => Nat.card (Fin (q2 i)) * Nat.card (Fin (q4 i))) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q29) :); have q38 := (fun
                           (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 extent q6) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ q6 (@Transfer.Prog.models_empty q1) q7 :);
                           have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Sheet _ (fun i => Fin (q6 i)) q16 q18 :);
                           have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => (Fin (q2 i) × Fin (q4 i)) × Fin
                           (q6 i)) (@Transfer.Prog.models_empty q1) q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q8) _ q21 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type)
                           (GermKit.U.standard Type) _ Sheet _ (fun i => Fin (q6 i)) (@Transfer.Prog.models_empty q1) q18 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Sheet) _ q31 :);
                           have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard Sheet) _ (fun i => Nat.card (Fin (q6 i))) q30 q32 :); have q34 := (Transfer.tr_eq _ _ (hcard q8) _ _ _ q22
                           (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q33) :); have q36 := (fun (q35 : ShelfModel.Sample) => q0 (q2 q35) (q4 q35) (q6 q35) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q34 q36) :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q40 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q42 :)
                         exact Transfer.doneClose _ _ q44); intro capture capture capture); simp]
  unfold rowCap; push_cast
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (hcard Current.Piece)
   let q3 : (Hy ℝ) := hnatCast (hcard Depth)
   let q4 := q2 * q3
   let q5 : (Hy ℝ) := hnatCast (hcard Sheet)
   let q6 := q4 * q5
   let q7 := Slack 695000000
   have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
   let q11 := Tropic.Step.one q10
   have q13 := fun (q8 : Tropic.Good q10 false false q11) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
   let q14 := Slack 700000001
   let q15 := Tropic.Mag.join q10 (Slack 700000000) q14
   have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q17 : (Hy ℝ) := hnatCast cols
   let q18 := q17 ^ 10
   let q19 := 2 ^ 60 * q18
   let q20 := q17 ^ 5
   let q21 : (Hy ℝ) := hnatCast bank
   let q22 := q14 * q21 ^ 2
   let q23 : (Tropic.Basis q10) := { base := 9341, env := Tropic.fork q10 15 (Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q11) fun h => q7) (Tropic.fork q10 2 (fun h => q2) fun h => q3))
                                       (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => q4) fun h => q5) (Tropic.fork q10 6 (fun h => q6) fun h => 2))) (Tropic.fork q10 11 (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => 2 ^ 60) fun h => q17)
                                       (Tropic.fork q10 10 (fun h => q18) fun h => q19)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q20) fun h => q21) (Tropic.fork q10 14 (fun h => q21 ^ 2) fun h => q14)))) (Tropic.fork q10 23
     (Tropic.fork q10 19 (Tropic.fork q10 17 (Tropic.fork q10 16 (fun h => q22) fun h => hnatCast Current.base ^ 100) (Tropic.fork q10 18 (fun h => Tropic.Step.cost q10 (Slack 700000000)) fun h => Slack 700000000)) (Tropic.fork q10 21
     (Tropic.fork q10 20 (fun h => Tropic.Step.cost q10 q14) fun h => Tropic.Op.sub q10 q6 q7) (Tropic.fork q10 22 (fun h => Tropic.Op.sub q10 q2 (hnatCast chunks)) fun h => hnatCast chunks))) (Tropic.fork q10 27 (Tropic.fork q10 25
     (Tropic.fork q10 24 (fun h => Tropic.Op.sub q10 (hnatCast chunks) q19) fun h => Tropic.Op.sub q10 q5 (hnatCast extent)) (Tropic.fork q10 26 (fun h => hnatCast extent) fun h => Tropic.Op.sub q10 (hnatCast extent) q22))
     (Tropic.fork q10 29 (Tropic.fork q10 28 (fun h => Tropic.Op.sub q10 q3 (hnatCast height)) fun h => hnatCast height) (Tropic.fork q10 30 (fun h => Tropic.Op.sub q10 (hnatCast height) q20) (Tropic.fork q10 31 (fun h =>
     Tropic.Op.sub q10 q17 (hnatCast Current.base ^ 100)) fun h => Tropic.Op.sub q10 q21 (Slack 700000000)))))) }
   have q24 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q23 0 q11 9341 rfl rfl)
   have q25 := Tropic.Mag.ofUnit _ _ q15 _ (Tropic.Mag.negUnit _ _ _ q24)
   let q28 := Tropic.Step.two q10
   have q29 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzNeg q10 q23 _ (@Tropic.Lin.radd q10 q23 _ _ (@Tropic.spot_intro q10 q23 21 _ 9341 rfl rfl) q7 _ (Tropic.spot_intro q10 q23 1 q7 9341 rfl rfl) q6 _
     (@Tropic.spot_intro q10 q23 6 q6 9341 rfl rfl) (@Tropic.Op.subRow q10 q6 q7)))
   have q38 := @Nat.le_of_ble_eq_true (Nat.succ 695000000) 700000000 rfl
   have q39 := @Iff.mp _ (¬Tropic.Cmp q10 (Slack 700000000) q7 q11) (@Iff.refl _) (Slack_gap q38)
   have q44 := Tropic.spot_intro q10 q23 8 ((2 ^ 60 : (Hy ℝ)) :) 9341 rfl rfl
   have q47 := fun (q45 : Tropic.Good q10 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q10 2) (Tropic.Step.of_zero _ _ true q45)
   have q48 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q10 q23 7 2 9341 rfl rfl) _ _ q44 _ rfl q47
   have q51 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q10 q23 _ (@Tropic.Lin.radd q10 q23 _ _ (@Tropic.spot_intro q10 q23 22 _ 9341 rfl rfl) _ _ (@Tropic.spot_intro q10 q23 23 _ 9341 rfl rfl) q2 _
     (Tropic.spot_intro q10 q23 2 q2 9341 rfl rfl) (@Tropic.Op.subRow q10 q2 _)) _ (@Tropic.Lin.radd q10 q23 _ _ (@Tropic.spot_intro q10 q23 24 _ 9341 rfl rfl) q19 _ (@Tropic.spot_intro q10 q23 11 q19 9341 rfl rfl) _ _
     (@Tropic.spot_intro q10 q23 23 _ 9341 rfl rfl) (@Tropic.Op.subRow q10 _ q19)))
   have q52 := Tropic.spot_intro q10 q23 22 (Tropic.Op.sub q10 q2 (hnatCast chunks)) 9341 rfl rfl
   have q53 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q2 _) Piece_card)
   have q54 := Tropic.Lin.plus _ _ _ _ _ q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 22))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q52 q53)
   have q56 := Tropic.spot_intro q10 q23 24 (Tropic.Op.sub q10 (hnatCast chunks) q19) 9341 rfl rfl
   have q57 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q10 _ q19) chunks_cast)
   have q77 := Tropic.spot_intro q10 q23 14 (q21 ^ 2 :) 9341 rfl rfl
   have q80 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q10 q23 _ (@Tropic.Lin.radd q10 q23 _ _ (@Tropic.spot_intro q10 q23 25 _ 9341 rfl rfl) _ _ (@Tropic.spot_intro q10 q23 26 _ 9341 rfl rfl) q5 _
     (Tropic.spot_intro q10 q23 5 q5 9341 rfl rfl) (@Tropic.Op.subRow q10 q5 _)) _ (@Tropic.Lin.radd q10 q23 _ _ (@Tropic.spot_intro q10 q23 27 _ 9341 rfl rfl) q22 _ (@Tropic.spot_intro q10 q23 16 q22 9341 rfl rfl) _ _
     (@Tropic.spot_intro q10 q23 26 _ 9341 rfl rfl) (@Tropic.Op.subRow q10 _ q22)))
   have q81 := Tropic.spot_intro q10 q23 25 (Tropic.Op.sub q10 q5 (hnatCast extent)) 9341 rfl rfl
   have q82 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q5 _) Sheet_card)
   have q83 := Tropic.Lin.plus _ _ _ _ _ q80 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 25))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q81 q82)
   have q85 := Tropic.spot_intro q10 q23 27 (Tropic.Op.sub q10 (hnatCast extent) q22) 9341 rfl rfl
   have q86 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q10 _ q22) extent_cast)
   have q105 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q10 q15)
   have q106 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q23 18 _ 9341 rfl rfl) q105
   have q107 := Tropic.spot_intro q10 q23 19 (Slack 700000000) 9341 rfl rfl
   have q108 := @Nat.le_of_ble_eq_true (Nat.succ 700000000) 700000001 rfl
   have q109 := @Iff.mp _ (¬Tropic.Cmp q10 q14 (Slack 700000000) q11) (@Iff.refl _) (Slack_gap q108)
   have q110 := Tropic.Mag.weak _ _ _ q28 _ _ q107 _ _ (@Tropic.spot_intro q10 q23 18 _ 9341 rfl rfl) (Tropic.Step.cost_lb q10 (Slack 700000000)) (Tropic.Step.cmp_z _ _ _ _ q109) (Tropic.Mag.twoMark q10 q15)
   have q111 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q106 1502) _ (Tropic.Mag.times _ _ _ _ q110 1502)
   have q112 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q10 q15)
   have q113 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q23 20 _ 9341 rfl rfl) q112
   have q116 := fun (q114 : Tropic.Good q10 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q10 true true q14) (Tropic.Op.ltNot q10 (Tropic.Step.zero q10) q14) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q10 q14 true q114)
   have q117 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q10 q23 15 q14 9341 rfl rfl) _ _ (@Tropic.spot_intro q10 q23 20 _ 9341 rfl rfl) (Tropic.Step.cost_lb q10 q14) q116 (Tropic.Mag.twoMark q10 q15)
   have q122 := Tropic.Lin.ofZero _ _ true q3 _ (@Tropic.Lin.rzPlus q10 q23 _ (@Tropic.Lin.radd q10 q23 _ _ (@Tropic.spot_intro q10 q23 28 _ 9341 rfl rfl) _ _ (@Tropic.spot_intro q10 q23 29 _ 9341 rfl rfl) q3 _
     (Tropic.spot_intro q10 q23 3 q3 9341 rfl rfl) (@Tropic.Op.subRow q10 q3 _)) _ (@Tropic.Lin.radd q10 q23 _ _ (@Tropic.spot_intro q10 q23 30 _ 9341 rfl rfl) q20 _ (Tropic.spot_intro q10 q23 12 q20 9341 rfl rfl) _ _
     (@Tropic.spot_intro q10 q23 29 _ 9341 rfl rfl) (@Tropic.Op.subRow q10 _ q20)))
   have q123 := Tropic.spot_intro q10 q23 28 (Tropic.Op.sub q10 q3 (hnatCast height)) 9341 rfl rfl
   have q124 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q3 _) Depth_card)
   have q125 := Tropic.Lin.plus _ _ _ _ _ q122 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 28))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q123 q124)
   have q127 := Tropic.spot_intro q10 q23 30 (Tropic.Op.sub q10 (hnatCast height) q20) 9341 rfl rfl
   have q128 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q10 _ q20) height_cast)
   have q148 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q10 2)
   have q150 := fun (q144 : ¬Tropic.Cmp q10 q28 2 q11) => have q145 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q23 0 q11 9341 rfl rfl) q144 :); have q146 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9341 0))) q145 2 :); have q147 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q23 _ _ _ (@Tropic.Lin.rzNeg q10 q23 _ (@Tropic.Lin.rscale q10 q23 _ _ (Tropic.spot_intro q10 q23 7 2 9341 rfl rfl) q11 _
     (Tropic.spot_intro q10 q23 0 q11 9341 rfl rfl) 1 2 (Tropic.Op.castRow q10 2)))) _ q146 :);
     (Tropic.Lin.finish q10 q23 true 2 true (Tropic.Pack.spot (Nat.pow 9341 7)) (Tropic.spot_intro q10 q23 7 2 9341 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9341 7)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9341 0)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 0))) 2)) q147 0 (@Tropic.checked q10 q23 _ 9341 rfl rfl) q148 :)
   have q151 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q23 7 2 9341 rfl rfl) _ _ (Tropic.spot_intro q10 q23 0 q11 9341 rfl rfl) (Classical.byContradiction q150) q47 (Tropic.Mag.twoMark q10 q15)
   have q152 := Tropic.spot_intro q10 q23 17 ((hnatCast Current.base ^ 100 : (Hy ℝ)) :) 9341 rfl rfl
   have q154 := Tropic.spot_intro q10 q23 31 (Tropic.Op.sub q10 q17 (hnatCast Current.base ^ 100) :) 9341 rfl rfl
   have q155 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q17 _) cols_cast)
   have q159 := Iff.mpr (Tropic.Step.pow_odd q10 q17 q20 2 rfl false) (trop_hnatCast cols)
   have q170 := Tropic.spot_intro q10 q23 32 (Tropic.Op.sub q10 q21 (Slack 700000000)) 9341 rfl rfl
   have q171 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q21 _) base_cast)
   have q184 := Tropic.checked q10 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9341 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 0))) 59) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9341 2)) (Tropic.Pack.spot (Nat.pow 9341 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9341 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9341 4)) (Tropic.Pack.spot (Nat.pow 9341 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 6)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9341 7)) 60) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 8)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9341 9)) 10) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9341 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9341 8)) (Tropic.Pack.spot (Nat.pow 9341 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9341 11)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9341 9)) 5) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 9341 13)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9341 15)) (Tropic.Pack.spot (Nat.pow 9341 14))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9341 16)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9341 13)) 100) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 17)))) 15))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 18))) 1502) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9341 18)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9341 19)))) 1502)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 20))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9341 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 15))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9341 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 1))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9341 11)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9341 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9341 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9341 16))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 5)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9341 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 7)))) 60) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9341 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 9)))) 15) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9341 19)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9341 13)))) 1502))))))) 9341 rfl rfl
   have q187 := fun (q1 : ¬q6 ≤ q7) => have q33 := (fun (q31 : ¬Tropic.Good q10 true false (Tropic.Op.sub q10 q6 q7)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q10 q6 q7) (@Tropic.Step.sign_cover q10 _ q31)) :);
     have q34 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q10 q23 21 _ 9341 rfl rfl) (Classical.byContradiction q33) :); have q37 := (fun (q27 : ¬Tropic.Cmp q10 q28 q7 q6) => have q30 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q10 q23 6 q6 9341 rfl rfl) q27 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 6))) q30 (Tropic.Pack.spot (Nat.pow 9341 21)) q34 :); (Tropic.Lin.finish q10 q23 true q7 true
     (Tropic.Pack.spot (Nat.pow 9341 1)) (Tropic.spot_intro q10 q23 1 q7 9341 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9341 21)) (Tropic.Pack.spot (Nat.pow 9341 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 6))) (Tropic.Pack.spot (Nat.pow 9341 21)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q35) 0
     (@Tropic.checked q10 q23 _ 9341 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q10 _ q7) (@And.left _ _ (@Slack_growth _))) :) :); have q41 := (fun (q26 : Tropic.Good q10 false false q4) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Step.prod_left q10 q4 q5 q6 rfl q26) :); have q42 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q23 2 q2 9341 rfl rfl) _ _
     (Tropic.spot_intro q10 q23 3 q3 9341 rfl rfl) _ _ (Tropic.spot_intro q10 q23 4 q4 9341 rfl rfl) rfl q41 :); have q43 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q25 59) _ (Tropic.Mag.ofUnit _ _ q15 _ q42) :); have q63 := (fun
     (q59 : Tropic.Good q10 true true q2) => have q60 := (Tropic.Step.sign_zero q10 q2 (trop_hnatCast (hcard Current.Piece)) q59 :); have q61 := (Tropic.Step.prod_left q10 q4 q5 q6 rfl (Tropic.Step.prod_left q10 q2 q3 q4 rfl q60) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q39) q61 :) :); have q65 := (fun (q50 : ¬Tropic.Cmp q10 q28 q2 q19) => have q55 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q10 q23 11 q19 9341 rfl rfl) q50 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 11))) q55 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 24)))
     (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q56 q57) :); (Tropic.Lin.finish q10 q23 true q2 true (Tropic.Pack.spot (Nat.pow 9341 2)) (Tropic.spot_intro q10 q23 2 q2 9341 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9341 22)) (Tropic.Pack.spot (Nat.pow 9341 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 9341 24)) (Tropic.Pack.spot (Nat.pow 9341 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 23))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 22)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9341 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 24))))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q58) 0 (@Tropic.checked q10 q23 _ 9341 rfl rfl) q63 :) :); have q69 := (fun (q66 : Tropic.Good q10 false false q2) =>
     have q67 := (Tropic.Step.prod_left q10 q4 q5 q6 rfl (Tropic.Step.prod_left q10 q2 q3 q4 rfl q66) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q39) q67 :) :); have q72 := (fun
     (q49 : Tropic.Good q10 false false q17) => have q70 := (Tropic.Step.prod_right q10 ((2 ^ 60 : (Hy ℝ)) :) q18 q19 rfl (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q10 q17 q18 9 rfl) q49) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q65) q69 q70 :) :); have q73 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q10 q23 9 q17 9341 rfl rfl) _ _ (Tropic.spot_intro q10 q23 10 q18 9341 rfl rfl) _ rfl q72 :); have q74 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.ofUnit _ _ q15 _ q48) _ (Tropic.Mag.ofUnit _ _ q15 _ q73) :); have q75 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q23 q15 _ (@Tropic.Mag.ofMul q10 q23 q4 _ (Tropic.spot_intro q10 q23 4 q4 9341 rfl rfl) q5 _
     (@Tropic.spot_intro q10 q23 5 q5 9341 rfl rfl) q6 _ (Tropic.spot_intro q10 q23 6 q6 9341 rfl rfl) rfl (@Tropic.Step.cmp_link q10 q28 q7 q6 (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q39)))) _ q74 :);
     have q76 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q23 q15 _ (@Tropic.Mag.ofMul q10 q23 _ _ q44 q18 _ (Tropic.spot_intro q10 q23 10 q18 9341 rfl rfl) q19 _ (Tropic.spot_intro q10 q23 11 q19 9341 rfl rfl) rfl
     (@Tropic.Step.cmp_link q10 q28 q2 q19 (Classical.byContradiction q65) q69))) _ (@Tropic.Mag.ofUnit q10 q23 q15 _ (@Tropic.Mag.ofPow q10 q23 q17 _ (Tropic.spot_intro q10 q23 9 q17 9341 rfl rfl) q20 _
     (@Tropic.spot_intro q10 q23 12 q20 9341 rfl rfl) 5 rfl q72)) :); have q91 := (fun (q88 : Tropic.Good q10 true true q5) => have q89 := (Tropic.Step.sign_zero q10 q5 (trop_hnatCast (hcard Sheet)) q88 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Step.prod_right q10 q4 q5 q6 rfl q89) :) :); have q93 := (fun (q79 : ¬Tropic.Cmp q10 q28 q5 q22) => have q84 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q10 q23 16 q22 9341 rfl rfl) q79 :); have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 16))) q84 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 27)))
     (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q85 q86) :); (Tropic.Lin.finish q10 q23 true q5 true (Tropic.Pack.spot (Nat.pow 9341 5)) (Tropic.spot_intro q10 q23 5 q5 9341 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9341 25)) (Tropic.Pack.spot (Nat.pow 9341 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 9341 27)) (Tropic.Pack.spot (Nat.pow 9341 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 26))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9341 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 27))))) (Tropic.Lin.plus _ _ _ _ _ q83 _ q87) 0 (@Tropic.checked q10 q23 _ 9341 rfl rfl) q91 :) :); have q96 := (fun (q94 : Tropic.Good q10 false false q5) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Step.prod_right q10 q4 q5 q6 rfl q94) :); have q99 := (fun (q78 : Tropic.Good q10 false false q21) =>
     have q97 := (Tropic.Step.prod_right q10 q14 (q21 ^ 2 :) q22 rfl (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q10 q21 _ 1 rfl) q78) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q93) q96 q97 :) :);
     have q100 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q10 q23 13 q21 9341 rfl rfl) _ _ q77 _ rfl q99 :); have q101 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q10 q23 q15 _ (@Tropic.Mag.ofPow q10 q23 q21 _
     (Tropic.spot_intro q10 q23 13 q21 9341 rfl rfl) _ _ (@Tropic.spot_intro q10 q23 17 _ 9341 rfl rfl) 100 rfl q99)) 15 :); have q102 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q23 q15 _ (@Tropic.Mag.ofMul q10 q23 q14 _
     (@Tropic.spot_intro q10 q23 15 q14 9341 rfl rfl) _ _ q77 q22 _ (Tropic.spot_intro q10 q23 16 q22 9341 rfl rfl) rfl (@Tropic.Step.cmp_link q10 q28 q5 q22 (Classical.byContradiction q93) q96))) _ q101 :);
     have q103 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q15 _ q100) _ q102 :); have q104 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q75) _ (Tropic.Mag.plus _ _ _ _ q76 _ q103) :);
     have q118 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q23 1 q7 9341 rfl rfl) _ _ (Tropic.spot_intro q10 q23 6 q6 9341 rfl rfl) (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.twoMark q10 q15) :);
     have q119 := (Tropic.Mag.plus _ _ _ _ q113 _ (Tropic.Mag.plus _ _ _ _ q117 _ q118) :); have q120 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q23 2 q2 9341 rfl rfl) _ _ (Tropic.spot_intro q10 q23 11 q19 9341 rfl rfl)
     (Classical.byContradiction q65) q69 (Tropic.Mag.twoMark q10 q15) :); have q134 := (fun (q130 : Tropic.Good q10 true true q3) => have q131 := (Tropic.Step.sign_zero q10 q3 (trop_hnatCast (hcard Depth)) q130 :);
     have q132 := (Tropic.Step.prod_left q10 q4 q5 q6 rfl (Tropic.Step.prod_right q10 q2 q3 q4 rfl q131) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q39) q132 :) :); have q136 := (fun
     (q121 : ¬Tropic.Cmp q10 q28 q3 q20) => have q126 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q23 12 q20 9341 rfl rfl) q121 :); have q129 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9341 12))) q126 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 30))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q127 q128) :); (Tropic.Lin.finish q10 q23 true q3 true (Tropic.Pack.spot (Nat.pow 9341 3))
     (Tropic.spot_intro q10 q23 3 q3 9341 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9341 28)) (Tropic.Pack.spot (Nat.pow 9341 29))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9341 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9341 30)) (Tropic.Pack.spot (Nat.pow 9341 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 29))))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9341 28)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 30))))) (Tropic.Lin.plus _ _ _ _ _ q125 _ q129) 0
     (@Tropic.checked q10 q23 _ 9341 rfl rfl) q134 :) :); have q140 := (fun (q137 : Tropic.Good q10 false false q3) => have q138 := (Tropic.Step.prod_left q10 q4 q5 q6 rfl (Tropic.Step.prod_right q10 q2 q3 q4 rfl q137) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q39) q138 :) :); have q141 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q23 3 q3 9341 rfl rfl) _ _
     (Tropic.spot_intro q10 q23 12 q20 9341 rfl rfl) (Classical.byContradiction q136) q140 (Tropic.Mag.twoMark q10 q15) :); have q142 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q23 5 q5 9341 rfl rfl) _ _
     (Tropic.spot_intro q10 q23 16 q22 9341 rfl rfl) (Classical.byContradiction q93) q96 (Tropic.Mag.twoMark q10 q15) :); have q143 := (Tropic.Mag.plus _ _ _ _ q120 _ (Tropic.Mag.plus _ _ _ _ q141 _ q142) :); have q165 := (fun
     (q158 : Tropic.Good q10 true true q17) => have q160 := (Iff.mpr (Tropic.Step.pow_odd q10 q17 q20 2 rfl true) q158 :); have q161 := (@Iff.mp (Tropic.Good q10 false false q20) (Tropic.Good q10 false false q17)
     (Tropic.Step.pow_zero_link q10 q17 q20 4 rfl) (Tropic.Step.sign_zero _ _ q159 q160) :); have q162 := (@Iff.mpr (Tropic.Good q10 false false q18) (Tropic.Good q10 false false q17) (Tropic.Step.pow_zero_link q10 q17 q18 9 rfl) q161 :);
     have q163 := (Tropic.Step.prod_right q10 ((2 ^ 60 : (Hy ℝ)) :) q18 q19 rfl q162 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q65) q69 q163 :) :); have q167 := (fun (q153 : (¬Tropic.Cmp q10 q28 q17
     (hnatCast Current.base ^ 100) :)) => have q156 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 17))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q152 q153) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9341 31))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q154 q155) :); have q157 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q23 _ q17 _ (@Tropic.Lin.radd q10 q23 _ _
     (@Tropic.spot_intro q10 q23 31 _ 9341 rfl rfl) _ _ q152 q17 _ (Tropic.spot_intro q10 q23 9 q17 9341 rfl rfl) (@Tropic.Op.subRow q10 q17 _))) _ q156 :); (Tropic.Lin.finish q10 q23 true q17 true (Tropic.Pack.spot (Nat.pow 9341 9))
     (Tropic.spot_intro q10 q23 9 q17 9341 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9341 31)) (Tropic.Pack.spot (Nat.pow 9341 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 9))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 31))))) q157 0 (@Tropic.checked q10 q23 _ 9341 rfl rfl) q165 :) :); have q168 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q10 q23 9 q17 9341 rfl rfl) _ _ q152 (Classical.byContradiction q167) q72 (Tropic.Mag.twoMark q10 q15) :); have q177 := (fun (q174 : Tropic.Good q10 true true q21) => have q175 := (Tropic.Step.prod_right q10 q14
     (q21 ^ 2 :) q22 rfl (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q10 q21 _ 1 rfl) (@Tropic.Step.sign_zero q10 q21 (@trop_hnatCast _) q174)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q93) q96 q175 :) :);
     have q179 := (fun (q169 : ¬Tropic.Cmp q10 q28 q21 (Slack 700000000)) => have q172 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 19))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q107 q169) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9341 32))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q170 q171) :); have q173 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q23 _ q21 _ (@Tropic.Lin.radd q10 q23 _ _
     (@Tropic.spot_intro q10 q23 32 _ 9341 rfl rfl) _ _ q107 q21 _ (Tropic.spot_intro q10 q23 13 q21 9341 rfl rfl) (@Tropic.Op.subRow q10 q21 _))) _ q172 :); (Tropic.Lin.finish q10 q23 true q21 true (Tropic.Pack.spot (Nat.pow 9341 13))
     (Tropic.spot_intro q10 q23 13 q21 9341 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9341 32)) (Tropic.Pack.spot (Nat.pow 9341 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 13))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9341 32))))) q173 0 (@Tropic.checked q10 q23 _ 9341 rfl rfl) q177 :) :); have q180 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q10 q23 13 q21 9341 rfl rfl) _ _ q107 (Classical.byContradiction q179) q99 (Tropic.Mag.twoMark q10 q15) :); have q181 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q168 15) _
     (Tropic.Mag.times _ _ _ _ q180 1502) :); have q182 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q151 60) _ q181 :); have q183 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q111 _ q119) _
     (Tropic.Mag.plus _ _ _ _ q143 _ q182) :); have q185 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q23 0 q11 9341 rfl rfl) _ _ (Tropic.spot_intro q10 q23 1 q7 9341 rfl rfl) q39 q13 _
     (Tropic.Mag.plus _ _ _ _ q104 _ q183) q184 :); have q186 := (Tropic.Mag.joinOut _ _ _ _ q185 (@Tropic.Mag.forceOut q10 q23 q15 q14 q11 _ (Tropic.spot_intro q10 q23 0 q11 9341 rfl rfl) _ _ q107 q109 q13 _ (@Tropic.Mag.plus q10 q23 q15 _
     (@Tropic.Mag.ofUnit q10 q23 q15 _ q24) _ (@Tropic.Mag.plus q10 q23 q15 _ q106 _ q110)) (@Tropic.checked q10 q23 _ 9341 rfl rfl)) :); (Tropic.Mag.finish _ _ q186 :)
   exact Classical.byContradiction q187)

abbrev Sea (A) := Tape A Reed
/-- Cube of flags indexed by column subsets, with randomness Sea. -/
abbrev Board (A) (V : C.Obj) := HFinset A → Sea A → V.Flag

scoped instance (priority := 5) (A : NSA.Obj.{0}) [locTier.Small A] : root.Small A :=
  ⟨inferInstance,(locTier.small_mod A).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                 let q5 := Q 509999900
                                                 let q6 := Tropic.Step.zero q4
                                                 have q8 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q6 q5) (@And.left _ _ (@Q_large _))
                                                   (Tropic.Step.of_zero q4 q5 true q2)
                                                 let q9 := Tropic.Step.one q4
                                                 have q10 := Tropic.Step.cmp_link q4 (Scale.v locTier) q5 q9 (@And.right _ _ (@QS_cmp _)) q8
                                                 let q11 := Slack 700000000
                                                 have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => Q 509999999) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Q 509999999))
                                                   (Tropic.fork q4 3 (fun h => q11) fun h => Scale.v locTier)) }) 2 (Tropic.Step.cost q4 (Q 509999999)) 7 rfl rfl
                                                 have q13 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q5 (Q 509999999)) (Scale.v root))
                                                 have q14 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13)
                                                 have q15 := @Nat.le_of_ble_eq_true (Nat.succ 509999900) 509999999 rfl
                                                 have q16 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 509999999) q9) (@Iff.refl _) (Q_gap q15)
                                                 have q17 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => Q 509999999) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Q 509999999))
                                                   (Tropic.fork q4 3 (fun h => q11) fun h => Scale.v locTier)) }) 1 (Q 509999999) 7 rfl rfl
                                                 have q18 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q5 (Q 509999999)) (Scale.v root))
                                                 have q19 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q17 _ _ q12 (Tropic.Step.cost_lb q4 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q16) q18
                                                 have q20 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q12 q14) _ q19
                                                 have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q9 7 rfl rfl))) _ q20
                                                 have q22 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => Q 509999999) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Q 509999999))
                                                   (Tropic.fork q4 3 (fun h => q11) fun h => Scale.v locTier)) }) 0 q9 7 rfl rfl
                                                 have q23 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => Q 509999999) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Q 509999999))
                                                   (Tropic.fork q4 3 (fun h => q11) fun h => Scale.v locTier)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                                 have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q17 q16 q10 _ q21 q23
                                                 have q25 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 509999999) q11 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                 have q28 := fun (q26 : Tropic.Good q4 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 q6 q11) (@And.left _ _ (@Slack_growth _))
                                                   (Tropic.Step.of_zero q4 q11 true q26)
                                                 have q29 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 q11 7 rfl rfl) _ _ q22 (@And.right _ _ (@SlackS_cmp _)) q28 (@Tropic.Mag.rightMark q4 _ _ _ q13)
                                                 have q30 := Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ (@Tropic.spot_intro q4 _ 3 q11 7 rfl rfl) q25 q10 _ q29 (@Tropic.checked q4 _ _ 7 rfl rfl)
                                                 have q33 := fun (q1 : ¬locTier ≤ root) => have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) q1 q10 _ (@Tropic.Mag.weak q4 _ _ q5 _ _
                                                   (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) q9 _ q22 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_z q4 _ _ q9 q1) (@Tropic.Mag.leftMark q4 _ q5 _ (Tropic.Mag.leftMark _ _ _ _ q13)))
                                                   (@Tropic.checked q4 _ _ 7 rfl rfl) :); have q32 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q24 q30) q31 :); (Tropic.Mag.finish _ _ q32 :)
                                                 exact Classical.byContradiction q33))⟩

section
variable {I : NSA.Obj.{0}} [HFinite I] [Nonempty I]
def ex (X Y : I → V.Flag) (r : G.R) := ravg (fun i => (X i).excess (Y i) r)

end

abbrev Small (T : Scale) (m x : G.R) := T.Tiny (x/m).val
abbrev Mild (T : Scale) (m x : G.R) := T.Mod (x/m).val

variable {A : NSA.Obj.{0}} [locTier.Small A]

/-- Intermediate estimates normalized by m (not necessarily by dim).
Displacement excess control instead of full growth. T for recoding errors;
tail estimates at a range of precisions. -/
structure Surf (T : Scale) (f : Menu A) (X : Board A V) (m : G.R) : Prop where
  coarse : ledgerD ≤ G
  mass : ledgerD.Mod V.dim.val
  pos : 0 < m
  size : ledgerD.Mod m.val
  big : ¬ ledgerD.Tiny m.val
  legal : Legal X
  bounded : ∃ b : ℝˢ, ledgerD.Mod b ∧ 1 ≤ b ∧ ∀ S x, (X S x).Within (-b) b
  reads : ∀ S x x', (∀ r i, i ∈ S → x r i = x' r i) → X S x = X S x'
  escape : ∀ S, (ex (X S) (X ∅) (1/1000000) / m).val ^ 2
    ≼ₐ[pebble.v] ((HFinset.card S:ℝˢ)+1)^3
  tail : ∀ S i, i ≤ 509999990 → (QS i).Mod (HFinset.card S) →
    Small (QS i) m (ex (X S) (X ∅) (G.res (Q (i+2))/2))
  gate : ∀ S g, g ∈ f → Pure g S → Small T m (cost (X S) (align g))
  perm : ∀ S p, Small T m (d2 (X S) (fun x => X (himage p S) (align (sew p) x)))

/-- Flatness (also normalized by m). -/
def Smooth (T : Scale) (X : Board A V) (m : G.R) :=
  ∀ a b c d, Rect a b c d → Small T m (gap (X a) (X b) (X c) (X d))

/-- Singleton excess signal. -/
def Loud (X : Board A V) (m : G.R) :=
  ∀ i : A, ¬ Small (QS 0) m (ex (X {i}) (X ∅) 1)

/-- Empty nearly centered in score range. -/
def Ground (X : Board A V) :=
  ∀ x, (X ∅ x).Within (-grain) grain
