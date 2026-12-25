-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Rebase.Budget
public import OAI.NumberTheory.EllipticRank.Rebase.Contract

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

namespace Quote

def mk (s : Slot) (x y : ℝˢ) : Quote := Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × Stamp) × ℝ) × ℝ) (fun ρ => QuoteData) (fun ρ => { s := (delta% (delta% (delta% ρ.1).1).2), x := (delta% (delta% ρ.1).2), y := (delta% ρ.2) })
  (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Stamp) × ℝ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Stamp) (fixed Stamp) Transfer.Prog.empty s) x) y)
  (fixed QuoteData) (by
                                            (set_option backward.isDefEq.respectTransparency false in
                                             have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q2
                                               (@Transfer.Prog.models_empty q1) q3 :); have q14 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 x q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q4 q8 q5 :);
                                               have q12 := (fun (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q1 y q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q6 q9 q7 :); have q11 := (Transfer.Prog.fits _
                                               (fun ρ => QuoteData) (fun ρ => { s := ρ.1.1.2, x := ρ.1.2, y := ρ.2 }) _ (fixed QuoteData) _ q10 (@Transfer.tr_std q1 Type QuoteData) :); (Transfer.doneBase q1 _ q11 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q14 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q16 :)
                                             exact Transfer.doneClose _ _ q18))

@[simp] theorem s_mk (s : Slot) (x y : ℝˢ) : (mk s x y).s = s := by (suffices q0 : ∀ (s : Stamp) (x y : ℝ), { s := s, x := x, y := y : QuoteData }.s = s from (by
                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                        have q8 := _root_.OAI.NumberTheory.RankCircuits.Square.Quote.s._proof_1 (mk s x y)
                                                                        have q26 := fun (q9 : ShelfModel.Stage) => have q24 := (fun (q10 : ShelfModel.Sample → Stamp) (q11 : Rep q9 s q10) => have q16 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          Stamp) (fixed Stamp) _ s _ q10 (@Transfer.Prog.models_empty q9) q11 :); have q22 := (fun (q12 : ShelfModel.Sample → ℝ) (q13 : Rep q9 x q12) =>
                                                                          have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q12 q16 q13 :); have q20 := (fun (q14 : ShelfModel.Sample → ℝ) (q15 : Rep q9 y q14) =>
                                                                          have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q14 q17 q15 :); have q19 := (Transfer.Prog.fits _ (fun ρ => QuoteData) (fun ρ =>
                                                                          { s := ρ.1.1.2, x := ρ.1.2, y := ρ.2 }) _ (fixed QuoteData) _ q18 (@Transfer.tr_std q9 Type QuoteData) :); (Transfer.doneBase q9 _ q19 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type ℝ) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type ℝ) q22 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type Stamp) q24 :)
                                                                        have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q35 := (fun (q4 : ShelfModel.Sample → ℝ)
                                                                          (q5 : Rep q1 x q4) => have q33 := (fun (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q1 y q6) => have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _
                                                                          (@Transfer.Prog.models_push q1 _ _ _ _ y _ q6 (@Transfer.Prog.models_push q1 _ _ _ _ x _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
                                                                          (@Transfer.Prog.models_empty q1) q3) q5) q7) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => QuoteData) (fixed QuoteData) _ (mk s x y) _ (fun i =>
                                                                          { s := q2 i, x := q4 i, y := q6 i }) (@Transfer.Prog.models_empty q1) q27 :); have q29 := (Transfer.tr_eq _ _ (Quote.s (mk s x y)) _ _ _
                                                                          (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q28) q3 :); have q31 := (fun (q30 : ShelfModel.Sample) => q0 (q2 q30) (q4 q30) (q6 q30) :); (Transfer.doneBase q1 _
                                                                          (Transfer.finish _ _ q29 q31) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                          (@Transfer.tr_std q1 Type ℝ) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q37 :)
                                                                        exact Transfer.doneClose _ _ q39); clear s x y; intro s x y); rfl
@[simp] theorem x_mk (s : Slot) (x y : ℝˢ) : (mk s x y).x = x := by (suffices q0 : ∀ (s : Stamp) (x y : ℝ), { s := s, x := x, y := y : QuoteData }.x = x from (by
                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                        have q8 := _root_.OAI.NumberTheory.RankCircuits.Square.Quote.x._proof_1 (mk s x y)
                                                                        have q26 := fun (q9 : ShelfModel.Stage) => have q24 := (fun (q10 : ShelfModel.Sample → Stamp) (q11 : Rep q9 s q10) => have q16 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          Stamp) (fixed Stamp) _ s _ q10 (@Transfer.Prog.models_empty q9) q11 :); have q22 := (fun (q12 : ShelfModel.Sample → ℝ) (q13 : Rep q9 x q12) =>
                                                                          have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q12 q16 q13 :); have q20 := (fun (q14 : ShelfModel.Sample → ℝ) (q15 : Rep q9 y q14) =>
                                                                          have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q14 q17 q15 :); have q19 := (Transfer.Prog.fits _ (fun ρ => QuoteData) (fun ρ =>
                                                                          { s := ρ.1.1.2, x := ρ.1.2, y := ρ.2 }) _ (fixed QuoteData) _ q18 (@Transfer.tr_std q9 Type QuoteData) :); (Transfer.doneBase q9 _ q19 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type ℝ) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type ℝ) q22 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type Stamp) q24 :)
                                                                        have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q35 := (fun (q4 : ShelfModel.Sample → ℝ)
                                                                          (q5 : Rep q1 x q4) => have q33 := (fun (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q1 y q6) => have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _
                                                                          (@Transfer.Prog.models_push q1 _ _ _ _ y _ q6 (@Transfer.Prog.models_push q1 _ _ _ _ x _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
                                                                          (@Transfer.Prog.models_empty q1) q3) q5) q7) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => QuoteData) (fixed QuoteData) _ (mk s x y) _ (fun i =>
                                                                          { s := q2 i, x := q4 i, y := q6 i }) (@Transfer.Prog.models_empty q1) q27 :); have q29 := (Transfer.tr_eq _ _ (Quote.x (mk s x y)) _ _ _
                                                                          (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q28) q5 :); have q31 := (fun (q30 : ShelfModel.Sample) => q0 (q2 q30) (q4 q30) (q6 q30) :); (Transfer.doneBase q1 _
                                                                          (Transfer.finish _ _ q29 q31) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                          (@Transfer.tr_std q1 Type ℝ) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q37 :)
                                                                        exact Transfer.doneClose _ _ q39); clear s x y; intro s x y); rfl
@[simp] theorem y_mk (s : Slot) (x y : ℝˢ) : (mk s x y).y = y := by (suffices q0 : ∀ (s : Stamp) (x y : ℝ), { s := s, x := x, y := y : QuoteData }.y = y from (by
                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                        have q8 := _root_.OAI.NumberTheory.RankCircuits.Square.Quote.y._proof_1 (mk s x y)
                                                                        have q26 := fun (q9 : ShelfModel.Stage) => have q24 := (fun (q10 : ShelfModel.Sample → Stamp) (q11 : Rep q9 s q10) => have q16 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          Stamp) (fixed Stamp) _ s _ q10 (@Transfer.Prog.models_empty q9) q11 :); have q22 := (fun (q12 : ShelfModel.Sample → ℝ) (q13 : Rep q9 x q12) =>
                                                                          have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q12 q16 q13 :); have q20 := (fun (q14 : ShelfModel.Sample → ℝ) (q15 : Rep q9 y q14) =>
                                                                          have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q14 q17 q15 :); have q19 := (Transfer.Prog.fits _ (fun ρ => QuoteData) (fun ρ =>
                                                                          { s := ρ.1.1.2, x := ρ.1.2, y := ρ.2 }) _ (fixed QuoteData) _ q18 (@Transfer.tr_std q9 Type QuoteData) :); (Transfer.doneBase q9 _ q19 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type ℝ) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type ℝ) q22 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type Stamp) q24 :)
                                                                        have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q35 := (fun (q4 : ShelfModel.Sample → ℝ)
                                                                          (q5 : Rep q1 x q4) => have q33 := (fun (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q1 y q6) => have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _
                                                                          (@Transfer.Prog.models_push q1 _ _ _ _ y _ q6 (@Transfer.Prog.models_push q1 _ _ _ _ x _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
                                                                          (@Transfer.Prog.models_empty q1) q3) q5) q7) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => QuoteData) (fixed QuoteData) _ (mk s x y) _ (fun i =>
                                                                          { s := q2 i, x := q4 i, y := q6 i }) (@Transfer.Prog.models_empty q1) q27 :); have q29 := (Transfer.tr_eq _ _ (Quote.y (mk s x y)) _ _ _
                                                                          (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q28) q7 :); have q31 := (fun (q30 : ShelfModel.Sample) => q0 (q2 q30) (q4 q30) (q6 q30) :); (Transfer.doneBase q1 _
                                                                          (Transfer.finish _ _ q29 q31) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                          (@Transfer.tr_std q1 Type ℝ) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q37 :)
                                                                        exact Transfer.doneClose _ _ q39); clear s x y; intro s x y); rfl

end Quote

namespace Params


variable (z : Params)

set_option maxHeartbeats 4000000 in
theorem client_exists : ∃ c, z.Client c := by
  let s : Slot := std default
  have k : s.b = 2 ∧ s.a = 1 ∧ s.t = 1 ∧ s.ell = hlog 2 := by
    (suffices q0 : (Stamp.toBand default).b = Nat.cast (nat_lit 2) ∧ (Stamp.toBand default).a = OfNat.ofNat (nat_lit 1) ∧ Stamp.t default = OfNat.ofNat (nat_lit 1) ∧ Band.ell (Stamp.toBand default) = Real.log (Nat.cast (nat_lit 2)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
        have q2 := @Transfer.tr_std ShelfModel.Stage.first Stamp default
        have q3 := Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => default) q1 q2
        have q4 := Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 s) _ q3
        have q5 := Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I s) _ (fun (i : ShelfModel.Sample) => Stamp.toBand default) q1 q4
        have q6 := Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I s)) _ q5
        have q7 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast 2)
        have q8 := Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I s)) _ q5
        have q9 := Transfer.tr_eq _ _ (Slot.a s) _ _ _ q8 (@Transfer.tr_std ShelfModel.Stage.first ℝ 1)
        have q10 := Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 s) _ q3
        have q11 := Transfer.tr_eq _ _ (Slot.t s) _ _ _ q10 (@Transfer.tr_std ShelfModel.Stage.first ℝ 1)
        have q12 := Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 (Slot.I s)) _ q5
        have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q14 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) q1 q7
        have q15 := Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q14
        have q16 := Transfer.tr_eq _ _ (Slot.ell s) (hlog 2) _ _ q12 q15
        have q17 := Transfer.tr_and _ _ _ _ q9 (Transfer.tr_and _ _ _ _ q11 q16)
        have q18 := Transfer.tr_and _ _ _ _ (Transfer.tr_eq _ _ (Slot.b s) _ _ _ q6 q7) q17
        exact Transfer.finish _ _ q18 (fun (q19 : ShelfModel.Sample) => q0)))
    refine ⟨rfl,rfl,rfl,?_⟩
    exact show Real.log (2/1) = Real.log 2 by rw [div_one]
  refine ⟨Quote.mk s z.floorWide z.floorWide, ?_⟩
  rw [Client, Quote.s_mk, Quote.x_mk, Quote.y_mk]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := quoteMesh⁻¹
   let q3 := floorWide z
   let q4 := ledge z
   have q5 := And.left (@And.right _ _ (@And.right _ _ (@ledge_gaps z)))
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Scale.v (basic z)
   let q9 := Tropic.Step.one q7
   have q10 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q4 q9) (@Iff.refl _) q5
   let q11 := Tropic.Step.two q7
   have q12 := @Iff.mp _ (¬Tropic.Cmp q7 q11 (Scale.v z.G) q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
   have q13 := Tropic.Step.cmp_link q7 (Scale.v z.sharp) (Scale.v z.G) q9 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q12)
   let q14 := Scale.v z.u
   have q15 := @Iff.mp _ (¬Tropic.Cmp q7 q14 q3 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
   let q16 := Tropic.Op.sub q7 q4 q9
   let q17 := Tropic.Op.sub q7 q3 q9
   let q18 := HB.ell (Slot.I s)
   let q19 := Tropic.Op.sub q7 q9 q18
   let q20 := Scale.v (Scale.of 2 Scale.instBot._proof_1)
   have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q22 := Tropic.Op.sub q7 (Scale.v ⊥) q20
   let q23 := Tropic.Op.sub q7 q3 q4
   let q24 := Tropic.Op.sub q7 q3 q3
   let q25 := Slot.t s * Slot.ell s
   let q26 := Tropic.Op.sub q7 q2 q25
   let q27 := Tropic.Op.sub q7 (Slot.t s) q9
   let q28 := Tropic.Op.inv q7 2
   let q29 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
   let q30 := Tropic.Op.sub q7 q29 (hlog 2)
   let q31 := Slack 590000000
   let q32 := slotCap z
   let q33 := Tropic.Op.sub q7 (HB.b (Slot.I s)) q32
   let q34 := Tropic.Op.sub q7 q32 q9
   let q35 := (Slot.a s)⁻¹
   let q36 := Tropic.Op.sub q7 q35 q32
   let q37 := HB.a (Slot.I s)
   let q38 := Tropic.Op.sub q7 (Slot.t s) q32
   let q39 : (Tropic.Basis q7) := { base := 27, env := Tropic.fork q7 18 (Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q4) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q3) fun h => q3))
                                      (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q16) fun h => q17) (Tropic.fork q7 6 (fun h => q8) (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 q8) fun h => q19)))) (Tropic.fork q7 13
                                      (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q18) fun h => q20) (Tropic.fork q7 11 (fun h => 2) (Tropic.fork q7 12 (fun h => Tropic.Op.sub q7 (Scale.v ⊥) 2) fun h => Scale.v ⊥))) (Tropic.fork q7 15
                                      (Tropic.fork q7 14 (fun h => q22) fun h => q23) (Tropic.fork q7 16 (fun h => q24) (Tropic.fork q7 17 (fun h => q26) fun h => q25))))) (Tropic.fork q7 27 (Tropic.fork q7 22 (Tropic.fork q7 20
     (Tropic.fork q7 19 (fun h => q2) fun h => q27) (Tropic.fork q7 21 (fun h => Slot.t s) fun h => q28)) (Tropic.fork q7 24 (Tropic.fork q7 23 (fun h => q29) fun h => q30) (Tropic.fork q7 25 (fun h => hlog 2) (Tropic.fork q7 26 (fun h =>
     Tropic.Op.sub q7 q18 (hlog 2)) fun h => q31)))) (Tropic.fork q7 32 (Tropic.fork q7 29 (Tropic.fork q7 28 (fun h => q33) fun h => q32) (Tropic.fork q7 30 (fun h => HB.b (Slot.I s)) (Tropic.fork q7 31 (fun h => Tropic.Op.sub q7 (HB.b
     (Slot.I s)) 2) fun h => q34))) (Tropic.fork q7 34 (Tropic.fork q7 33 (fun h => q36) fun h => q35) (Tropic.fork q7 35 (fun h => q37) (Tropic.fork q7 36 (fun h => Tropic.Op.sub q7 q37 q9) fun h => q38))))) }
   have q40 := Tropic.spot_intro q7 q39 2 (Tropic.Step.cost q7 q3) 27 rfl rfl
   have q41 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q7 q39 3 q3 27 rfl rfl) _ _ q40 (Tropic.Step.cost_lb q7 q3) (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q8 q3))
   have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ q3 _ (@Tropic.spot_intro q7 _ 2 _ 27 rfl rfl) (@Tropic.Mag.rightMark q7 _ q8 q3 (@Tropic.Mag.rootMark q7 _))) _ q41
   have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q9 27 rfl rfl))) _ q42
   have q45 := Tropic.Lin.ofZero _ _ false q4 _ (@Tropic.Lin.rzPlus q7 q39 _ (@Tropic.Lin.radd q7 q39 q19 _ (@Tropic.spot_intro q7 q39 8 q19 27 rfl rfl) q18 _ (@Tropic.spot_intro q7 q39 9 q18 27 rfl rfl) q9 _
     (@Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) (@Tropic.Op.subRow q7 q9 q18)) _ (@Tropic.Lin.radd q7 q39 q16 _ (Tropic.spot_intro q7 q39 4 q16 27 rfl rfl) q9 _ (@Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) q4 _
     (Tropic.spot_intro q7 q39 1 q4 27 rfl rfl) (@Tropic.Op.subRow q7 q4 q9)))
   have q48 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q39 11 2 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) _ _ (Tropic.Op.castRow q7 2)
   have q49 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q39 _ (@Tropic.Lin.radd q7 q39 q19 _ (@Tropic.spot_intro q7 q39 8 q19 27 rfl rfl) q18 _ (Tropic.spot_intro q7 q39 9 q18 27 rfl rfl) q9 _
     (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) (@Tropic.Op.subRow q7 q9 q18))) 2
   have q50 := Tropic.spot_intro q7 q39 13 (Scale.v ⊥) 27 rfl rfl
   have q51 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q39 14 q22 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 10 q20 27 rfl rfl) _ _ q50 (Tropic.Op.subRow q7 (Scale.v ⊥) q20)
   have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q39 _ (@Tropic.Lin.radd q7 q39 _ _ (@Tropic.spot_intro q7 q39 12 _ 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 11 2 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q39 13 _ 27 rfl rfl)
     (@Tropic.Op.subRow q7 _ _))) _ q51
   have q53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q48 _ q49) _ q52
   have q56 := fun (q54 : ¬Tropic.Good q7 true false q19) => @Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q7 q18 q9) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q9 q18) (@Tropic.Step.sign_cover q7 q19 q54))
   have q57 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q7 q39 8 q19 27 rfl rfl) (Classical.byContradiction q56)
   have q58 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 8)) q57 2
   have q59 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q53) _ q58
   have q60 := Tropic.spot_intro q7 q39 12 (Tropic.Op.sub q7 (Scale.v ⊥) 2) 27 rfl rfl
   have q61 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ _) Scale.v_bot)
   have q63 := @Iff.mp _ (Tropic.Good q7 false false q22) (Tropic.Op.eqSub q7 (Scale.v ⊥) q20) rfl
   have q64 := Tropic.Lin.ofGood q7 q39 true q18 true q22 (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.spot_intro q7 q39 14 q22 27 rfl rfl) (Tropic.Step.of_zero _ _ true q63)
   have q68 := fun (q47 : ¬Tropic.Promo q7 true q18 q20) => have q62 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q39 10 q20 27 rfl rfl) q47 :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 10))) q62 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q60 q61) _ q65 :);
     (Tropic.Lin.finish q7 q39 true q18 true (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.spot_intro q7 q39 9 q18 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 27 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8))
        (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot
        (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 27 13)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 8)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 27 14)))))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q66) 1 (@Tropic.checked q7 q39 _ 27 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ q18) (@HB.ell_pos _)) :)
   have q69 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q68)
   let q71 := Tropic.Step.zero q7
   have q73 := fun (q70 : Tropic.Good q7 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 q71 q18) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q7 q18 true q70)
   have q74 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q7 q39 10 q20 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q11 _ _ q69 q73)
     (Tropic.Mag.twoMark q7 q8)
   have q77 := fun (q46 : Tropic.Cmp q7 q11 q4 q18) => have q75 := (Tropic.Mag.plus _ _ _ _ q74 _ (@Tropic.Mag.plus q7 q39 q8 _ (@Tropic.Mag.weak q7 q39 q8 q11 q18 _ (Tropic.spot_intro q7 q39 9 q18 27 rfl rfl) q20 _
     (Tropic.spot_intro q7 q39 10 q20 27 rfl rfl) q69 q73 (Tropic.Mag.twoMark q7 q8)) _ (@Tropic.Mag.weak q7 q39 q8 q11 q4 _ (Tropic.spot_intro q7 q39 1 q4 27 rfl rfl) q18 _ (Tropic.spot_intro q7 q39 9 q18 27 rfl rfl) q46
     (@Tropic.Step.cmp_z q7 q8 q4 q9 q10) (Tropic.Mag.twoMark q7 q8))) :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 1 q4 27 rfl rfl) q10 q13 _ q75
     (@Tropic.checked q7 q39 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q76 :)
   have q78 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q39 9 q18 27 rfl rfl) q77
   have q79 := Tropic.Lin.plus _ _ _ _ _ q45 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) q78
   have q82 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q7 q39 _ (@Tropic.Lin.radd q7 q39 q19 _ (Tropic.spot_intro q7 q39 8 q19 27 rfl rfl) q18 _ (Tropic.spot_intro q7 q39 9 q18 27 rfl rfl) q9 _
     (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) (@Tropic.Op.subRow q7 q9 q18)))
   have q86 := fun (q84 : ¬Tropic.Good q7 true false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 q71 q18) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q84)
   have q87 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q7 q39 9 q18 27 rfl rfl) (Classical.byContradiction q86)
   have q91 := fun (q89 : Tropic.Good q7 true true q19) => @Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q7 q18 q9) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q9 q18) q89)
   have q93 := fun (q81 : ¬Tropic.Cmp q7 q11 q19 q9) => have q83 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) q81 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 0))) q83 (Tropic.Pack.spot (Nat.pow 27 9)) q87 :); (Tropic.Lin.finish q7 q39 true q19 true (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.spot_intro q7 q39 8 q19 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) (Tropic.Pack.plus
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.spot (Nat.pow 27 9)))) (Tropic.Lin.plus _ _ _ _ _ q82 _ q88) 0
                                                                       (@Tropic.checked q7 q39 _ 27 rfl rfl) q91 :)
   have q97 := fun (q94 : Tropic.Good q7 false false q19) => have q95 := (@Iff.mpr _ (Tropic.Good q7 true true q19) (Tropic.Op.leSub q7 q9 q18) (Tropic.Step.of_zero _ _ true q94) :);
     (@Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q7 q18 q9) (Slot.ell_lt s) q95 :)
   have q98 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q39 8 q19 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) (Classical.byContradiction q93) q97 (Tropic.Mag.twoMark q7 q8)
   have q101 := fun (q80 : Tropic.Cmp q7 q11 q4 q19) => have q99 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q39 1 q4 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 8 q19 27 rfl rfl) q80 (Tropic.Step.cmp_z _ _ _ _ q10)
     (Tropic.Mag.twoMark q7 q8) :); have q100 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 1 q4 27 rfl rfl) q10 q13 _ (Tropic.Mag.plus _ _ _ _ q98 _ q99)
     (@Tropic.checked q7 q39 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q100 :)
   have q102 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q39 8 q19 27 rfl rfl) q101
   have q106 := fun (q44 : ¬Tropic.Cmp q7 q11 q4 q16) => have q103 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q39 4 q16 27 rfl rfl) q44 :); have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 8))) q102 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))) q103 :); (Tropic.Lin.finish q7 q39 false q4 true (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.spot_intro q7 q39 1 q4 27 rfl rfl) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 9)))
                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot
                                                                                            (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Lin.plus _ _ _ _ _ q79 _ q104) 0
                                                                                            (@Tropic.checked q7 q39 _ 27 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q10) :)
   have q107 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q39 1 q4 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 4 q16 27 rfl rfl) (Classical.byContradiction q106) (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.twoMark q7
     (Tropic.Mag.join q7 q8 q3))
   have q109 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q39 5 q17 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 3 q3 27 rfl rfl) (Tropic.Op.subRow q7 q3 q9)
   have q110 := Tropic.Lin.rzPlus _ _ _ q109 _ (@Tropic.Lin.rzNeg q7 q39 _ (@Tropic.Lin.radd q7 q39 q16 _ (Tropic.spot_intro q7 q39 4 q16 27 rfl rfl) q9 _ (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) q4 _
     (Tropic.spot_intro q7 q39 1 q4 27 rfl rfl) (@Tropic.Op.subRow q7 q4 q9)))
   have q111 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q39 _ (@Tropic.Lin.radd q7 q39 q23 _ (@Tropic.spot_intro q7 q39 15 q23 27 rfl rfl) q4 _ (Tropic.spot_intro q7 q39 1 q4 27 rfl rfl) q3 _ (Tropic.spot_intro q7 q39 3 q3 27 rfl rfl)
     (@Tropic.Op.subRow q7 q3 q4))) _ q110
   have q115 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q39 _ (@Tropic.Lin.radd q7 q39 q33 _ (@Tropic.spot_intro q7 q39 28 q33 27 rfl rfl) q32 _ (@Tropic.spot_intro q7 q39 29 q32 27 rfl rfl) _ _
     (@Tropic.spot_intro q7 q39 30 _ 27 rfl rfl) (@Tropic.Op.subRow q7 _ q32))) _ (@Tropic.Lin.rzNeg q7 q39 _ q48)
   have q116 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
   have q117 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q39 22 q28 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) _ _ q116
   have q118 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q39 _ _ (@Tropic.spot_intro q7 q39 31 _ 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 11 2 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q39 30 _ 27 rfl rfl) (@Tropic.Op.subRow q7 _ _)) _
     (@Tropic.Lin.rzNeg q7 q39 _ (@Tropic.Lin.radd q7 q39 q34 _ (Tropic.spot_intro q7 q39 32 q34 27 rfl rfl) q9 _ (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) q32 _ (@Tropic.spot_intro q7 q39 29 q32 27 rfl rfl) (@Tropic.Op.subRow q7 q32 q9)))
   have q119 := Tropic.Lin.rzPlus _ _ _ q115 _ (Tropic.Lin.rzPlus _ _ _ q117 _ q118)
   have q123 := @Iff.mp _ (¬Tropic.Cmp q7 q14 q32 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
   have q124 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q7 q39 10 q20 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q11 _ _ q69 q73)
     (Tropic.Mag.twoMark q7 q14)
   have q125 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q7 q39 9 q18 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 10 q20 27 rfl rfl) q69 q73 (Tropic.Mag.twoMark q7 q14)
   have q127 := Tropic.Lin.ofZero _ _ false q32 _ (@Tropic.Lin.rzPlus q7 q39 _ (@Tropic.Lin.radd q7 q39 q34 _ (Tropic.spot_intro q7 q39 32 q34 27 rfl rfl) q9 _ (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) q32 _
     (Tropic.spot_intro q7 q39 29 q32 27 rfl rfl) (@Tropic.Op.subRow q7 q32 q9)) _ (@Tropic.Lin.radd q7 q39 q19 _ (Tropic.spot_intro q7 q39 8 q19 27 rfl rfl) q18 _ (Tropic.spot_intro q7 q39 9 q18 27 rfl rfl) q9 _
     (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) (@Tropic.Op.subRow q7 q9 q18)))
   have q131 := fun (q128 : Tropic.Cmp q7 q11 q32 q18) => have q129 := (Tropic.Mag.plus _ _ _ _ q124 _ (@Tropic.Mag.plus q7 q39 q14 _ q125 _ (@Tropic.Mag.weak q7 q39 q14 q11 q32 _ (Tropic.spot_intro q7 q39 29 q32 27 rfl rfl) q18 _
     (Tropic.spot_intro q7 q39 9 q18 27 rfl rfl) q128 (@Tropic.Step.cmp_z q7 q14 q32 q9 q123) (Tropic.Mag.twoMark q7 q14))) :); have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) _ _
     (Tropic.spot_intro q7 q39 29 q32 27 rfl rfl) q123 q13 _ q129 (@Tropic.checked q7 q39 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q130 :)
   have q132 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q39 9 q18 27 rfl rfl) q131
   have q133 := Tropic.Lin.plus _ _ _ _ _ q127 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) q132
   have q137 := fun (q135 : Tropic.Cmp q7 q11 q32 q19) => have q136 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 29 q32 27 rfl rfl) q123 q13 _ (@Tropic.Mag.plus q7 q39 q14 _
     (@Tropic.Mag.weak q7 q39 q14 q11 q19 _ (Tropic.spot_intro q7 q39 8 q19 27 rfl rfl) q9 _ (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) (Classical.byContradiction q93) q97 (Tropic.Mag.twoMark q7 q14)) _
     (@Tropic.Mag.weak q7 q39 q14 q11 q32 _ (Tropic.spot_intro q7 q39 29 q32 27 rfl rfl) q19 _ (Tropic.spot_intro q7 q39 8 q19 27 rfl rfl) q135 (@Tropic.Step.cmp_z q7 q14 q32 q9 q123) (Tropic.Mag.twoMark q7 q14)))
     (@Tropic.checked q7 q39 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q136 :)
   have q138 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q39 8 q19 27 rfl rfl) q137
   have q141 := fun (q126 : ¬Tropic.Cmp q7 q11 q32 q34) => have q134 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q39 32 q34 27 rfl rfl) q126 :); have q139 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 32))) q134 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) q138 :); (Tropic.Lin.finish q7 q39 false q32 true (Tropic.Pack.spot (Nat.pow 27 29)) (Tropic.spot_intro q7 q39 29 q32 27 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 32)) (Tropic.Pack.spot (Nat.pow 27 0)))
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 29)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot
                                                                                             (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))
                                                                                             (Tropic.Lin.plus _ _ _ _ _ q133 _ q139) 0 (@Tropic.checked q7 q39 _ 27 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q123) :)
   have q142 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q39 29 q32 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 32 q34 27 rfl rfl) (Classical.byContradiction q141) (Tropic.Step.cmp_z _ _ _ _ q123) (Tropic.Mag.twoMark q7 q14)
   have q144 := Tropic.Op.scaleMul _ _ _ q29 _ _ (Tropic.Op.divRow q7 q9 2) (Tropic.Op.oneRow q7)
   have q145 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q39 23 q29 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 22 q28 27 rfl rfl) _ _ q144
   have q146 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q39 24 q30 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 25 (hlog 2) 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 23 q29 27 rfl rfl) (Tropic.Op.subRow q7 q29 (hlog 2))
   have q147 := Tropic.Lin.rzPlus _ _ _ q146 _ (@Tropic.Lin.rzNeg q7 q39 _ (@Tropic.Lin.radd q7 q39 _ _ (@Tropic.spot_intro q7 q39 26 _ 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 25 (hlog 2) 27 rfl rfl) q18 _
     (Tropic.spot_intro q7 q39 9 q18 27 rfl rfl) (@Tropic.Op.subRow q7 q18 _)))
   have q148 := Tropic.Lin.ofZero _ _ true q28 _ (Tropic.Lin.rzPlus _ _ _ q145 _ q147)
   have q151 := @Iff.mp _ (Tropic.Good q7 true true q30) (Tropic.Op.leSub q7 q29 (hlog 2)) (@And.left _ _ hlog_two)
   have q152 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q7 q39 24 q30 27 rfl rfl) q151
   have q153 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q18 (hlog 2))) (Tropic.Op.eqSub q7 q18 (hlog 2)) (And.right (@And.right _ _ (@And.right _ _ k)))
   have q154 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (@Tropic.spot_intro q7 q39 26 _ 27 rfl rfl) (Tropic.Step.of_zero _ _ false q153)
   have q155 := Tropic.Lin.plus q7 q39 true q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 24))) q152 (Tropic.Pack.spot (Nat.pow 27 26)) q154
   have q157 := fun (q143 : ¬Tropic.Cmp q7 q11 q28 q18) => have q149 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q39 9 q18 27 rfl rfl) q143 :); have q150 := (Tropic.Lin.plus _ _ _ _ _ q148 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 9))) q149 :); (Tropic.Lin.finish q7 q39 true q28 true (Tropic.Pack.spot (Nat.pow 27 22)) (Tropic.spot_intro q7 q39 22 q28 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 22)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 27 24)) (Tropic.Pack.spot (Nat.pow 27 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 23)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 27 26)) (Tropic.Pack.spot (Nat.pow 27 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))
                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 24))) (Tropic.Pack.spot (Nat.pow 27 26)))) (Tropic.Lin.plus _ _ _ _ _ q150 _ q155) 0 (@Tropic.checked q7 q39 _ 27 rfl rfl)
                                                    (Tropic.Op.scalePos _ _ _ _ q116) :)
   have q160 := fun (q158 : Tropic.Good q7 false false q28) => Tropic.Op.scalePos _ _ _ _ q116 (Tropic.Step.of_zero _ _ true q158)
   have q161 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q39 22 q28 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 9 q18 27 rfl rfl) (Classical.byContradiction q157) q160 (Tropic.Mag.twoMark q7 q14)
   have q165 := fun (q162 : Tropic.Good q7 false false q34) => have q163 := (@Iff.mpr _ (Tropic.Good q7 true true q34) (Tropic.Op.leSub q7 q32 q9) (Tropic.Step.of_zero _ _ true q162) :);
     (@Iff.mp (1 < q32) _ (Tropic.Op.ltNot q7 q9 q32) (And.left (gaps_slotCap z)) q163 :)
   have q170 := fun (q122 : Tropic.Cmp q7 q11 q34 q28) => have q166 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q39 32 q34 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 22 q28 27 rfl rfl) q122 q165 (Tropic.Mag.twoMark q7 q14) :);
     have q167 := (Tropic.Mag.plus _ _ _ _ q142 _ (Tropic.Mag.plus _ _ _ _ q161 _ q166) :); have q168 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q124 _ q125) _ q167 :); have q169 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 29 q32 27 rfl rfl) q123 q13 _ q168 (@Tropic.checked q7 q39 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q169 :)
   have q171 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q39 22 q28 27 rfl rfl) q170
   have q172 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 22))) q171 2
   have q173 := Tropic.spot_intro q7 q39 31 (Tropic.Op.sub q7 (HB.b (Slot.I s)) 2) 27 rfl rfl
   have q174 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ _) (@And.left _ _ k))
   have q175 := Tropic.Lin.plus _ _ _ _ _ q172 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 31))) (Tropic.Lin.ofGood _ _ _ q34 _ _ _ q173 q174)
   have q178 := fun (q176 : Tropic.Good q7 true true q34) => @Iff.mp (1 < q32) _ (Tropic.Op.ltNot q7 q9 q32) (And.left (gaps_slotCap z)) (@Iff.mpr _ _ (Tropic.Op.leSub q7 q32 q9) q176)
   have q180 := fun (q114 : ¬Tropic.Promo q7 false q34 q33) => have q120 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q39 28 q33 27 rfl rfl) q114 :); have q121 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q34 _ q119) (Tropic.Pack.spot (Nat.pow 27 28)) q120 :); (Tropic.Lin.finish q7 q39 true q34 true (Tropic.Pack.spot (Nat.pow 27 32)) (Tropic.spot_intro q7 q39 32 q34 27 rfl rfl) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 28))
                                                                                            (Tropic.Pack.spot (Nat.pow 27 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 30))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                            (Tropic.Pack.spot (Nat.pow 27 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 2))))) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 22)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                            (Nat.pow 27 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 31)) (Tropic.Pack.spot (Nat.pow 27 11)))
                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 30)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 32))
                                                                                            (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 29)))))))) (Tropic.Pack.spot (Nat.pow 27 28))) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 22))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 31)))))
                                                                                            (Tropic.Lin.plus _ _ _ _ _ q121 _ q175) 0 (@Tropic.checked q7 q39 _ 27 rfl rfl) q178 :)
   have q181 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q180)
   have q182 := @Iff.mpr _ (Tropic.Good q7 true true q33) (Tropic.Op.leSub q7 (HB.b (Slot.I s)) q32) (Tropic.Step.sign_cover _ _ q181)
   have q184 := Tropic.spot_intro q7 q39 30 (HB.b (Slot.I s)) 27 rfl rfl
   have q185 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q39 28 q33 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 29 q32 27 rfl rfl) _ _ q184 (Tropic.Op.subRow q7 (HB.b (Slot.I s)) q32)
   have q186 := Tropic.Lin.rzPlus _ _ _ q185 _ (@Tropic.Lin.rzNeg q7 q39 _ (@Tropic.Lin.radd q7 q39 q36 _ (@Tropic.spot_intro q7 q39 33 q36 27 rfl rfl) q32 _ (Tropic.spot_intro q7 q39 29 q32 27 rfl rfl) q35 _
     (@Tropic.spot_intro q7 q39 34 q35 27 rfl rfl) (@Tropic.Op.subRow q7 q35 q32)))
   have q187 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q39 _ (@Tropic.Lin.radd q7 q39 _ _ q173 _ _ (Tropic.spot_intro q7 q39 11 2 27 rfl rfl) _ _ q184 (@Tropic.Op.subRow q7 _ _))) _ q49
   have q188 := Tropic.Lin.rzPlus _ _ _ q186 _ (Tropic.Lin.rzPlus _ _ _ q48 _ q187)
   have q190 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl)
   have q191 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q190) 2
   have q196 := fun (q192 : Tropic.Good q7 false false q37) => have q193 := (Iff.mpr (Tropic.Step.inv_good q7 q37 q35 rfl false false) q192 :); have q194 := (Iff.mp (Tropic.Step.inv_good q7 q37 q35 rfl true true)
     (Tropic.Step.of_zero q7 q35 true q193) :); (@Iff.mp (0 < q37) (¬Tropic.Good q7 true true q37) (Tropic.Op.ltNot q7 q71 q37) (HB.a_pos (Slot.I s)) q194 :)
   have q197 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q39 35 q37 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 34 q35 27 rfl rfl) rfl q196
   have q198 := Tropic.Mag.ofUnit _ _ q14 _ (Tropic.Mag.negUnit _ _ _ q197)
   have q199 := Tropic.Mag.plus _ _ _ _ q191 _ (Tropic.Mag.plus _ _ _ _ q198 _ q142)
   have q200 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q180)
   have q201 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q7 q39 32 q34 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 28 q33 27 rfl rfl) q200 q165 (Tropic.Mag.twoMark q7 q14)
   have q204 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzNeg q7 q39 _ (@Tropic.Lin.radd q7 q39 _ _ (@Tropic.spot_intro q7 q39 36 _ 27 rfl rfl) q9 _ (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) q37 _
     (Tropic.spot_intro q7 q39 35 q37 27 rfl rfl) (@Tropic.Op.subRow q7 q37 q9)))
   have q206 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q37 q9) (@And.left _ _ (@And.right _ _ k)))
   have q207 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q7 q39 36 _ 27 rfl rfl) q206
   have q210 := fun (q203 : ¬Tropic.Cmp q7 q11 q9 q37) => have q205 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q39 35 q37 27 rfl rfl) q203 :); have q208 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 35))) q205 (Tropic.Pack.spot (Nat.pow 27 36)) q207 :); (Tropic.Lin.finish q7 q39 true q9 true (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 36)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 35)))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 35))) (Tropic.Pack.spot (Nat.pow 27 36)))) (Tropic.Lin.plus _ _ _ _ _ q204 _ q208) 0
                                                                           (@Tropic.checked q7 q39 _ 27 rfl rfl) (Tropic.Step.pos_one q7) :)
   have q211 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 35 q37 27 rfl rfl) (Classical.byContradiction q210) q13 (Tropic.Mag.twoMark q7 q14)
   have q214 := fun (q189 : Tropic.Cmp q7 q11 q33 q35) => have q202 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q39 28 q33 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 34 q35 27 rfl rfl) q189
     (Tropic.Step.cmp_link _ q11 _ _ q200 q165) (Tropic.Mag.twoMark q7 q14) :); have q212 := (Tropic.Mag.plus _ _ _ _ q201 _ (Tropic.Mag.plus _ _ _ _ q202 _ q211) :); have q213 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 29 q32 27 rfl rfl) q123 q13 _ (Tropic.Mag.plus _ _ _ _ q199 _ q212) (@Tropic.checked q7 q39 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q213 :)
   have q215 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q39 34 q35 27 rfl rfl) q214
   have q219 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro q7 q39 9 q18 27 rfl rfl) (Classical.byContradiction q86)
   have q220 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9)) q219 2
   have q221 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ _) (@And.left _ _ k))
   have q222 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro q7 q39 8 q19 27 rfl rfl) (Classical.byContradiction q56)
   have q223 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 8)) q222 2
   have q224 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 31)) (Tropic.Lin.ofGood _ _ _ q33 _ _ _ q173 q221) _ q223
   have q227 := fun (q183 : ¬Tropic.Promo q7 false q33 q36) => have q216 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q39 33 q36 27 rfl rfl) q183 :); have q217 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 34))) q215 (Tropic.Pack.spot (Nat.pow 27 33)) q216 :); have q218 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q33 _ q188) _ q217 :); have q225 := (Tropic.Lin.plus _ _ _ _ _ q218 _
     (Tropic.Lin.plus _ _ _ _ _ q220 _ q224) :); (Tropic.Lin.finish q7 q39 true q33 false (Tropic.Pack.spot (Nat.pow 27 28)) (Tropic.spot_intro q7 q39 28 q33 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 28)) (Tropic.Pack.spot (Nat.pow 27 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 30))))
                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 33)) (Tropic.Pack.spot (Nat.pow 27 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 34))))))
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 2))) (Tropic.Pack.plus
                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 31)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 30)))))
                                                    (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 27 0))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 34))) (Tropic.Pack.spot (Nat.pow 27 33)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                    (Nat.pow 27 9)) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 31)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 8)) 2)))) q225 0 (@Tropic.checked q7 q39 _ 27 rfl rfl) q181 :)
   have q228 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q227)
   have q229 := @Iff.mpr _ (Tropic.Good q7 true true q36) (Tropic.Op.leSub q7 q35 q32) (Tropic.Step.sign_cover _ _ q228)
   have q231 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q39 _ (@Tropic.Lin.radd q7 q39 q38 _ (@Tropic.spot_intro q7 q39 37 q38 27 rfl rfl) q32 _ (Tropic.spot_intro q7 q39 29 q32 27 rfl rfl) _ _
     (@Tropic.spot_intro q7 q39 21 _ 27 rfl rfl) (@Tropic.Op.subRow q7 _ q32))) _ q48
   have q232 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q39 _ (@Tropic.Lin.radd q7 q39 _ _ q173 _ _ (Tropic.spot_intro q7 q39 11 2 27 rfl rfl) _ _ q184 (@Tropic.Op.subRow q7 _ _))) _ (@Tropic.Lin.rzPlus q7 q39 _
     (@Tropic.Lin.radd q7 q39 _ _ (@Tropic.spot_intro q7 q39 36 _ 27 rfl rfl) q9 _ (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) q37 _ (Tropic.spot_intro q7 q39 35 q37 27 rfl rfl) (@Tropic.Op.subRow q7 q37 q9)) _ (@Tropic.Lin.radd q7 q39 q27 _
     (@Tropic.spot_intro q7 q39 20 q27 27 rfl rfl) q9 _ (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q39 21 _ 27 rfl rfl) (@Tropic.Op.subRow q7 _ q9)))
   have q233 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q185 _ q231) _ q232
   have q236 := fun (q234 : ¬Tropic.Good q7 true false q35) => @Iff.mp (0 < q37) (¬Tropic.Good q7 true true q37) (Tropic.Op.ltNot q7 q71 q37) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (Tropic.Step.inv_good q7 q37 q35 rfl true true)
     (@Tropic.Step.sign_cover q7 q35 q234))
   have q237 := Iff.mp (Tropic.Step.inv_good q7 q37 q35 rfl true false) (Classical.byContradiction q236)
   have q238 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro q7 q39 35 q37 27 rfl rfl) q237
   have q242 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q37 q9) (@And.left _ _ (@And.right _ _ k)))
   have q243 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ (@Tropic.spot_intro q7 q39 36 _ 27 rfl rfl) q242
   have q244 := @Iff.mp (Slot.t s = 1) (Tropic.Good q7 false false q27) (Tropic.Op.eqSub q7 (Slot.t s) q9) (And.left (@And.right _ _ (@And.right _ _ k)))
   have q245 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro q7 q39 20 q27 27 rfl rfl) (Tropic.Step.of_zero _ _ true q244)
   have q246 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 36))) q243 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20))) q245
   have q247 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 31)) (Tropic.Lin.ofGood _ _ _ q33 _ _ _ q173 q221) _ q246
   have q249 := fun (q230 : ¬Tropic.Promo q7 false q33 q38) => have q239 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q39 37 q38 27 rfl rfl) q230 :); have q240 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 27 35)) q238 (Tropic.Pack.spot (Nat.pow 27 37)) q239 :); have q241 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q33 _ q233) _ q240 :);
     (Tropic.Lin.finish q7 q39 true q33 false (Tropic.Pack.spot (Nat.pow 27 28)) (Tropic.spot_intro q7 q39 28 q33 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 27 28)) (Tropic.Pack.spot (Nat.pow 27 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 30)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 37))
        (Tropic.Pack.spot (Nat.pow 27 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 27 0)) 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 31)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 30)))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 36)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 35)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 27 20)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 35)) (Tropic.Pack.spot (Nat.pow 27 37)))) (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 27 31)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20)))))) (Tropic.Lin.plus _ _ _ _ _ q241 _ q247) 0
        (@Tropic.checked q7 q39 _ 27 rfl rfl) q181 :)
   have q250 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q249)
   have q251 := @Iff.mpr _ (Tropic.Good q7 true true q38) (Tropic.Op.leSub q7 (Slot.t s) q32) (Tropic.Step.sign_cover _ _ q250)
   have q253 := Tropic.Lin.ofZero _ _ true q25 _ (@Tropic.Lin.rzNeg q7 q39 _ (@Tropic.Lin.radd q7 q39 q26 _ (@Tropic.spot_intro q7 q39 17 q26 27 rfl rfl) q25 _ (Tropic.spot_intro q7 q39 18 q25 27 rfl rfl) q2 _
     (@Tropic.spot_intro q7 q39 19 q2 27 rfl rfl) (@Tropic.Op.subRow q7 q2 q25)))
   let q255 := Q 509999999
   have q256 := @Iff.mp _ (¬Tropic.Cmp q7 q255 q31 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
   have q257 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q255 _ q190) 3
   have q262 := fun (q258 : Tropic.Good q7 false false q31) => have q259 := (Iff.mpr (Tropic.Step.inv_good q7 q31 q2 rfl false false) q258 :); have q260 := (Iff.mp (Tropic.Step.inv_good q7 q31 q2 rfl true true)
     (Tropic.Step.of_zero q7 q2 true q259) :); (@Iff.mp (0 < q31) (¬Tropic.Good q7 true true q31) (Tropic.Op.ltNot q7 q71 q31) (@And.left _ _ (@Slack_growth _)) q260 :)
   have q263 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q39 27 q31 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 19 q2 27 rfl rfl) rfl q262
   have q264 := Tropic.Mag.ofUnit _ _ q255 _ (Tropic.Mag.negUnit _ _ _ q263)
   have q265 := Tropic.spot_intro q7 q39 21 (Slot.t s) 27 rfl rfl
   have q268 := fun (q266 : Tropic.Good q7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q71 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q7 (Slot.t s) true q266)
   have q269 := Tropic.Step.prod_nz q7 (Slot.t s) q18 q25 rfl q268 q73
   have q270 := Tropic.Mag.ofMul _ _ _ _ q265 _ _ (Tropic.spot_intro q7 q39 9 q18 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 18 q25 27 rfl rfl) rfl q269
   have q271 := Tropic.Mag.ofUnit _ _ q255 _ (Tropic.Mag.negUnit _ _ _ q270)
   have q272 := Tropic.Mag.plus _ _ _ _ q257 _ (Tropic.Mag.plus _ _ _ _ q264 _ q271)
   have q275 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzNeg q7 q39 _ (@Tropic.Lin.radd q7 q39 q27 _ (Tropic.spot_intro q7 q39 20 q27 27 rfl rfl) q9 _ (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) _ _ q265 (@Tropic.Op.subRow q7 _ q9)))
   have q276 := Tropic.Lin.ofGood q7 q39 true q9 false q27 (Tropic.Pack.spot (Nat.pow 27 20)) (Tropic.spot_intro q7 q39 20 q27 27 rfl rfl) (Tropic.Step.of_zero _ _ false q244)
   have q279 := fun (q274 : ¬Tropic.Cmp q7 q11 q9 (Slot.t s)) => have q277 := (Tropic.Lin.plus q7 q39 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q265 q274) (Tropic.Pack.spot
     (Nat.pow 27 20)) q276 :); (Tropic.Lin.finish q7 q39 true q9 true (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 27 20)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21))) (Tropic.Pack.spot
                                  (Nat.pow 27 20)))) (Tropic.Lin.plus _ _ _ _ _ q275 _ q277) 0 (@Tropic.checked q7 q39 _ 27 rfl rfl) (Tropic.Step.pos_one q7) :)
   have q280 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) _ _ q265 (Classical.byContradiction q279) q13 (Tropic.Mag.twoMark q7 q255)
   have q282 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q39 _ (@Tropic.Lin.radd q7 q39 _ _ (@Tropic.spot_intro q7 q39 26 _ 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 25 (hlog 2) 27 rfl rfl) q18 _
     (Tropic.spot_intro q7 q39 9 q18 27 rfl rfl) (@Tropic.Op.subRow q7 q18 _))) 2
   have q283 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q7 q39 _ q146 2) _ q282
   have q284 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q39 _ q117 _ (@Tropic.Lin.rzTimes q7 q39 _ q145 2)) _ q283
   have q288 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q7 q39 24 q30 27 rfl rfl) q151
   have q289 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 24))) q288 2
   have q290 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 26)) (@Tropic.Lin.ofGood q7 q39 _ q9 _ _ _ (@Tropic.spot_intro q7 q39 26 _ 27 rfl rfl) (Tropic.Step.of_zero _ _ false q153)) 2
   have q293 := fun (q281 : ¬Tropic.Cmp q7 q11 q9 q18) => have q285 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q39 9 q18 27 rfl rfl) q281 :); have q286 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 9))) q285 2 :); have q287 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q284) _ q286 :); have q291 := (Tropic.Lin.plus _ _ _ _ _ q287 _ (Tropic.Lin.plus _ _ _ _ _ q289 _ q290) :);
     (Tropic.Lin.finish q7 q39 true q9 true (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 27 22)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 23)) 1) (Tropic.Pack.swap
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 22)) 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 24)) (Tropic.Pack.spot (Nat.pow 27 25))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 27 23)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 26)) (Tropic.Pack.spot (Nat.pow 27 25))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 27 9))))) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 24))) 2) (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 27 26)) 2))) q291 0 (@Tropic.checked q7 q39 _ 27 rfl rfl) (Tropic.Step.pos_one q7) :)
   have q294 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 9 q18 27 rfl rfl) (Classical.byContradiction q293) q13 (Tropic.Mag.twoMark q7 q255)
   have q297 := fun (q254 : Tropic.Cmp q7 q11 q25 q2) => have q273 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q39 18 q25 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 19 q2 27 rfl rfl) q254 q269 (Tropic.Mag.twoMark q7 q255) :);
     have q295 := (Tropic.Mag.plus _ _ _ _ q273 _ (Tropic.Mag.plus _ _ _ _ q280 _ q294) :); have q296 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 27 q31 27 rfl rfl) q256 q13 _
     (Tropic.Mag.plus _ _ _ _ q272 _ q295) (@Tropic.checked q7 q39 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q296 :)
   have q298 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q39 19 q2 27 rfl rfl) q297
   have q304 := fun (q302 : ¬Tropic.Good q7 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q71 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q302)
   have q305 := Tropic.Step.prod_sign q7 (Slot.t s) q18 q25 rfl false false (Classical.byContradiction q304) (Classical.byContradiction q86)
   have q307 := fun (q301 : Tropic.Good q7 true true q25) => Tropic.Step.prod_nz q7 (Slot.t s) q18 q25 rfl q268 q73 (Tropic.Step.sign_zero _ _ q305 q301)
   have q309 := fun (q252 : ¬Tropic.Promo q7 false q25 q26) => have q299 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q39 17 q26 27 rfl rfl) q252 :); have q300 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 19))) q298 (Tropic.Pack.spot (Nat.pow 27 17)) q299 :); (Tropic.Lin.finish q7 q39 true q25 true (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.spot_intro q7 q39 18 q25 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Pack.spot (Nat.pow 27 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 19)))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Pack.spot (Nat.pow 27 17)))) (Tropic.Lin.plus _ _ _ _ _ q253 _ q300) 0
                                                                           (@Tropic.checked q7 q39 _ 27 rfl rfl) q307 :)
   have q310 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q309)
   have q311 := @Iff.mpr (q2 ≤ Slot.mu s) (Tropic.Good q7 true true q26) (Tropic.Op.leSub q7 q2 q25) (Tropic.Step.sign_cover _ _ q310)
   have q313 := Tropic.Lin.ofZero _ _ true q24 _ (@Tropic.Lin.rzNeg q7 q39 _ (@Tropic.Lin.radd q7 q39 q24 _ (Tropic.spot_intro q7 q39 16 q24 27 rfl rfl) q3 _ (Tropic.spot_intro q7 q39 3 q3 27 rfl rfl) q3 _
     (Tropic.spot_intro q7 q39 3 q3 27 rfl rfl) (@Tropic.Op.subRow q7 q3 q3)))
   have q315 := fun (q312 : ¬Tropic.Good q7 true true q24) => Tropic.Lin.finish q7 q39 true q24 true (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.spot_intro q7 q39 16 q24 27 rfl rfl) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))) q313 0 (@Tropic.checked q7 q39 _ 27 rfl rfl) q312
   have q316 := @Iff.mpr _ (Tropic.Good q7 true true q24) (Tropic.Op.leSub q7 q3 q3) (Classical.byContradiction q315)
   have q329 := fun (q327 : Tropic.Good q7 true true q16) => @Iff.mp (1 < q4) _ (Tropic.Op.ltNot q7 q9 q4) (@And.left _ _ (@ledge_gaps z)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q4 q9) q327)
   have q335 := fun (q332 : Tropic.Good q7 false false q16) => have q333 := (@Iff.mpr _ (Tropic.Good q7 true true q16) (Tropic.Op.leSub q7 q4 q9) (Tropic.Step.of_zero _ _ true q332) :);
     (@Iff.mp (1 < q4) _ (Tropic.Op.ltNot q7 q9 q4) (And.left (ledge_gaps z)) q333 :)
   have q340 := fun (q338 : ¬Tropic.Good q7 true false q9) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q338)
   have q341 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) (Classical.byContradiction q340)
   have q347 := fun (q345 : Tropic.Good q7 true true q17) => @Iff.mp (1 < q3) _ (Tropic.Op.ltNot q7 q9 q3) (@And.left _ _ (@gaps_floorWide z)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q3 q9) q345)
   have q349 := fun (q337 : ¬Tropic.Promo q7 true q17 q3) => have q342 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q39 3 q3 27 rfl rfl) q337 :); have q343 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 0)) q341
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) q342 :); have q344 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q39 _ q17 _ (@Tropic.Lin.rzNeg q7 q39 _ q109)) _ q343 :);
     (Tropic.Lin.finish q7 q39 true q17 true (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.spot_intro q7 q39 5 q17 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5))
        (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))) q344 0
        (@Tropic.checked q7 q39 _ 27 rfl rfl) q347 :)
   have q350 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q349)
   have q354 := fun (q351 : Tropic.Good q7 false false q17) => have q352 := (@Iff.mpr _ (Tropic.Good q7 true true q17) (Tropic.Op.leSub q7 q3 q9) (Tropic.Step.of_zero _ _ true q351) :);
     (@Iff.mp (1 < q3) _ (Tropic.Op.ltNot q7 q9 q3) (And.left (gaps_floorWide z)) q352 :)
   have q355 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q7 q39 5 q17 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 3 q3 27 rfl rfl) q350 q354 (Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q8 q3))
   have q358 := @Iff.mp _ (¬Tropic.Cmp q7 q14 q8 q9) (@Iff.refl _) (@And.left _ _ (@gaps_basic z))
   have q359 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q7 q39 6 q8 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q39 7 _ 27 rfl rfl) (Tropic.Step.cost_lb q7 q8) (Tropic.Step.cmp_z _ _ _ _ q358) (Tropic.Mag.twoMark q7
     (Tropic.Mag.join q7 q8 q3))
   have q360 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q39 _ q8 _ (@Tropic.spot_intro q7 q39 7 _ 27 rfl rfl) (@Tropic.Mag.leftMark q7 _ q8 q3 (@Tropic.Mag.rootMark q7 _))) _ q359
   have q361 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q39 _ _ q190) _ q360
   have q362 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q39 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 6 q8 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ (ledge_gaps z)))) q13 _ q361
     (@Tropic.checked q7 q39 _ 27 rfl rfl)
   have q364 := fun (q1 : ¬(Live z s ∧ q2 ≤ Slot.mu s ∧ q3 ≤ q3 ∧ q3 ≤ q4 ∧ q3 ≤ q3 ∧ q3 ≤ q4)) => have q320 := (fun (q113 : ¬Tropic.Good q7 true false q23) => have q317 := (And.intro q316 (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q3 q4)
     (@Tropic.Step.sign_cover q7 q23 q113)) :); have q318 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q3 q4) (@Tropic.Step.sign_cover q7 q23 q113)) q317 :); have q319 := (@And.intro (Live z s) _ (And.intro q182 (And.intro q229 q251))
     (And.intro q311 (And.intro q316 q318)) :); (q1 q319 :) :); have q322 := (fun (q112 : Tropic.Promo q7 false q16 q23) => Tropic.Step.promo_sign _ _ _ _ q112 (Classical.byContradiction q320) :);
     have q323 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q39 15 q23 27 rfl rfl) q322 :); have q331 := (fun (q108 : ¬Tropic.Cmp q7 q11 q16 q17) => have q324 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q7 q39 5 q17 27 rfl rfl) q108 :); have q325 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 15)) q323 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q324 :); have q326 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q16 _ q111) _ q325 :); (Tropic.Lin.finish q7 q39 true q16 true (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.spot_intro q7 q39 4 q16 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 0)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) q326 0 (@Tropic.checked q7 q39 _ 27 rfl rfl) q329 :) :);
     have q336 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q39 4 q16 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 5 q17 27 rfl rfl) (Classical.byContradiction q331) q335 (Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q8 q3)) :);
     have q356 := (Tropic.Mag.plus _ _ _ _ q107 _ (Tropic.Mag.plus _ _ _ _ q336 _ q355) :); have q357 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q4 27 rfl rfl) q10 q13 _
     (Tropic.Mag.plus _ _ _ _ q43 _ q356) (@Tropic.checked q7 q39 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q357 q362) :)
   exact Classical.byContradiction q364)

abbrev Raster := HFin ((SlackN 590000000)^2+1)

private def pixel (x : ℝˢ) : Raster :=
  Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => Fin ((delta% (delta% ρ.1).2) ^ 2 + 1)) (fun ρ => ⟨⌊(delta% ρ.2) * Nat.cast (delta% (delta% ρ.1).2)⌋₊ % ((delta% (delta% ρ.1).2) ^ 2 + 1), ((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact Nat.mod_lt (⌊hpb0.snd * Nat.cast hpb0.fst.snd⌋₊) (Nat.succ_pos
         (hpb0.fst.snd ^ 2 :))))) : ∀ (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ), ⌊(delta% ρ.2) * Nat.cast (delta% (delta% ρ.1).2)⌋₊ % ((delta% (delta% ρ.1).2) ^ 2 + 1) < (delta% (delta% ρ.1).2) ^ 2 + 1) ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (SlackN 590000000)) x) Raster (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := SlackN 590000000
       let q7 := q4 ^ 2
       have q8 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 2 q4
       have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q2 i ^ 2 :) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q9) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ 1 _ (fun i => 1) q10 (@Transfer.tr_std q1 ℕ 1) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q7 1) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
         (q7 + 1) _ (fun i => q2 i ^ 2 + 1 :) (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q17 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 x q5) =>
         have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q5 q9 q6 :); have q16 := (Transfer.Prog.fits _ ((fun ρ => Fin (ρ.1.2 ^ 2 + 1) : ((_ : (_ : PUnit.{1}) × ℕ) × ℝ → Type)) :) ((fun ρ =>
         ⟨⌊ρ.2 * Nat.cast ρ.1.2⌋₊ % (ρ.1.2 ^ 2 + 1), Nat.mod_lt ⌊ρ.2 * Nat.cast ρ.1.2⌋₊ (Nat.succ_pos (ρ.1.2 ^ 2))⟩ : ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) → Fin (ρ.1.2 ^ 2 + 1) :)) :) _ Raster _ q15 q14 :);
         (Transfer.doneBase q1 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
       exact Transfer.doneClose _ _ q21))

private theorem prox_std {n : ℕ} (p : 0 < (n : ℝ)) {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ n) (hy : 0 ≤ y ∧ y ≤ n)
    (h : ⌊x*n⌋₊ % (n^2+1) = ⌊y*n⌋₊ % (n^2+1)) :
    |x-y| ≤ (n : ℝ)⁻¹ := by
  have g (a : ℝ) (e : 0 ≤ a ∧ a ≤ n) :
      (⌊a*n⌋₊ : ℝ) ≤ a*n ∧ ⌊a*n⌋₊ < n^2+1 := by
    have h := Nat.floor_le (mul_nonneg e.1 p.le)
    refine ⟨h, Nat.lt_succ_iff.mpr ?_⟩
    have k := h.trans (mul_le_mul_of_nonneg_right e.2 p.le)
    rw [← sq] at k
    exact_mod_cast k
  obtain ⟨x₀,x₁⟩ := g _ hx
  obtain ⟨y₀,y₁⟩ := g _ hy
  rw [Nat.mod_eq_of_lt x₁, Nat.mod_eq_of_lt y₁] at h
  have x₂ := Nat.lt_floor_add_one (x*n)
  rw [h] at x₀ x₂
  rw [← one_div, le_div_iff₀ p, ← abs_of_pos p, ← abs_mul, abs_le]
  constructor <;> linarith [Nat.lt_floor_add_one (y*n)]

private theorem prox {x y : ℝˢ}
    (hx : 0 ≤ x ∧ x ≤ quoteMesh) (hy : 0 ≤ y ∧ y ≤ quoteMesh)
    (h : pixel x = pixel y) :
    |x-y| ≤ quoteMesh⁻¹ := by
  have p : 0 < quoteMesh := by (set_option backward.isDefEq.respectTransparency false in
                                have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                have q4 := Tropic.Op.ltNot q3 (Tropic.Step.zero q3) (Slack 590000000)
                                have q5 := @Iff.mpr (0 < quoteMesh) (¬Tropic.Good q3 true true (Slack 590000000)) q4 (@Iff.mp _ _ q4 (@And.left _ _ (@Slack_growth _)))
                                exact Classical.byContradiction (fun (q1 : ¬0 < quoteMesh) => q1 q5))
  unfold quoteMesh Slack at p hx hy ⊢
  (suffices q0 : ∀ (capture : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast capture) → ∀ {x : Real}, And (@LE.le Real Real.instLE (@OfNat.ofNat Real
     (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) x) (@LE.le Real Real.instLE x (@Nat.cast Real Real.instNatCast capture)) → ∀ {y : Real}, And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0)
     (@Zero.toOfNat0 Real Real.instZero)) y) (@LE.le Real Real.instLE y (@Nat.cast Real Real.instNatCast capture)) → @Eq (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat
     (@Monoid.toNPow Nat Nat.instMonoid))) capture (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (@Fin.mk (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
     (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) capture (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
     (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod) (@Nat.floor Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (@HMul.hMul Real Real Real
     (@instHMul Real Real.instMul) x (@Nat.cast Real Real.instNatCast capture))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) capture
     (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (pixel._proof_1 (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun
     (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit capture) x))) (@Fin.mk (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat
     (@Monoid.toNPow Nat Nat.instMonoid))) capture (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod)
     (@Nat.floor Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) y (@Nat.cast Real Real.instNatCast capture)))
     (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) capture (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@OfNat.ofNat Nat
     (nat_lit 1) (instOfNatNat (nat_lit 1))))) (pixel._proof_1 (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
     Nat) PUnit.unit capture) y))) → @LE.le Real Real.instLE (@abs Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)) Real.instAddGroup (@HSub.hSub Real Real Real
     (@instHSub Real Real.instSub) x y)) (@Inv.inv Real Real.instInv (@Nat.cast Real Real.instNatCast capture)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := SlackN 590000000
      let q5 := fixed ℝ
      let q9 : (Hy ℝ) := hnatCast q4
      let q41 := q4 ^ 2
      have q42 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 2 q4
      let q47 := q41 + 1
      let q51 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4
      have q57 := fun (q36 : ShelfModel.Stage) => have q55 := (fun (q37 : ShelfModel.Sample → ℕ) (q38 : Rep q36 q4 q37) => have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q37 (@Transfer.Prog.models_empty q36) q38 :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q41 _ (fun i => q37 i ^ 2) (@Transfer.Prog.models_empty q36) (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q43) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ 1 _ (fun i => 1) q44 (@Transfer.tr_std q36 ℕ 1) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q41 1) _ q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q47 _
        (fun i => q37 i ^ 2 + 1) (@Transfer.Prog.models_empty q36) q46 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q48 :); have q53 := (fun (q39 : ShelfModel.Sample → ℝ) (q40 : Rep q36 x q39) =>
        have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ x _ q39 q43 q40 :); have q52 := (@Transfer.Prog.fits q36 ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => Fin (ρ.1.2 ^ 2 + 1)) (fun ρ =>
        ⟨⌊ρ.2 * Nat.cast ρ.1.2⌋₊ % (ρ.1.2 ^ 2 + 1), Nat.mod_lt ⌊ρ.2 * Nat.cast ρ.1.2⌋₊ (Nat.succ_pos (ρ.1.2 ^ 2))⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) q5 q51 x) Raster (fun i => ⟨⟨PUnit.unit, q37 i⟩, q39 i⟩) q50 q49 :);
        (Transfer.doneBase q36 _ q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 Type ℝ) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 Type ℕ) q55 :)
      have q74 := fun (q59 : ShelfModel.Stage) => have q72 := (fun (q60 : ShelfModel.Sample → ℕ) (q61 : Rep q59 q4 q60) => have q64 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q60 (@Transfer.Prog.models_empty q59) q61 :);
        have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q41 1) _ (@Transfer.Prog.models_push q59 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q59 (PUnit.{1}) _ _ _ q41 _ _ (@Transfer.Prog.models_empty q59)
        (@Transfer.Prog.rep_read q59 _ _ _ q51 _ q42 _ q64)) (@Transfer.tr_std q59 ℕ _)) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q47 _ (fun i => q60 i ^ 2 + 1) (@Transfer.Prog.models_empty q59) q66 :);
        have q68 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q67 :); have q70 := (fun (q62 : ShelfModel.Sample → ℝ) (q63 : Rep q59 y q62) => have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ y _ q62 q64 q63 :);
        have q69 := (@Transfer.Prog.fits.{0, 0} q59 ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => Fin (ρ.1.2 ^ 2 + 1)) (fun ρ => ⟨⌊ρ.2 * Nat.cast ρ.1.2⌋₊ % (ρ.1.2 ^ 2 + 1), Nat.mod_lt ⌊ρ.2 * Nat.cast ρ.1.2⌋₊ (Nat.succ_pos (ρ.1.2 ^ 2))⟩)
        (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) q5 q51 y) Raster (fun i => ⟨⟨PUnit.unit, q60 i⟩, q62 i⟩) q65 q68 :); (Transfer.doneBase q59 _ q69 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q59 Type ℝ) q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 Type ℕ) q72 :)
      have q79 := @internal_abs ℝ Real.linearOrder Real.instAddGroup (x - y)
      have q87 := fun (q80 : ShelfModel.Stage) => have q85 := (fun (q81 : ShelfModel.Sample → ℝ) (q82 : Rep q80 (x - y) q81) => have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (x - y) _ q81
        (@Transfer.Prog.models_empty q80) q82 :); have q84 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q5 _ q83 (@Transfer.tr_std q80 Type ℝ) :); (Transfer.doneBase q80 _ q84 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q80 Type ℝ) q85 :)
      have q116 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q114 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 q4 q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q7 :);
        have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ q9 _ (fun i => Nat.cast (q2 i)) q6 q8 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q10 :); have q113 := (fun (q12 : Reidx q1)
        (q13 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (q2 (q12.run i)))) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std q12.stage ℝ 0) :);
        have q111 := (fun (q14 : ShelfModel.Sample → ℝ) (q15 : Rep q12.stage x q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ x _ q14 q16 q15 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ x _ q14 (@Transfer.Prog.models_empty q12.stage) q15 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ q9 _ (fun i => Nat.cast (q2
        (q12.run i))) q19 (@Transfer.Prog.rep_read _ _ _ _ _ q5 (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q12.stage)
        (@Rep.reidx q1 _ _ q4 q2 q3 q12))) :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q20 :); have q109 := (fun (q22 : Reidx q12.stage) (q23 : ∀ (i : ShelfModel.Sample), 0 ≤ q14 (q22.run i) ∧ q14
        (q22.run i) ≤ Nat.cast (q2 (q12.run (q22.run i)))) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q22.stage) (@Transfer.tr_std q22.stage ℝ 0) :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q12.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q3 q12) q22) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q30 :); have q107 := (fun (q24 : ShelfModel.Sample → ℝ) (q25 : Rep q22.stage y q24) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ y _ q24 q26 q25 :);
        have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ y _ q24 (@Transfer.Prog.models_empty q22.stage) q25 :); have q32 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q5 _ q9 _ (fun i => Nat.cast (q2 (q12.run (q22.run i)))) q29 q31 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q32 :); have q105 := (fun (q34 : Reidx q22.stage)
        (q35 : ∀ (i : ShelfModel.Sample), 0 ≤ q24 (q34.run i) ∧ q24 (q34.run i) ≤ Nat.cast (q2 (q12.run (q22.run (q34.run i))))) => have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _
        (@Transfer.Prog.models_push _ _ _ q5 q51 x _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ q4 _ (Rep.reidx (Rep.reidx q3 q12) q22) q34)) (@Rep.reidx _ q5 _ x _
        (@Rep.reidx _ q5 _ x q14 q15 q22) q34)) :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q74) _ (@Transfer.Prog.models_push _ _ _ q5 q51 y _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ q4 _ (Rep.reidx (Rep.reidx q3 q12) q22) q34)) (@Rep.reidx _ q5 _ y q24 q25 q34)) :); have q76 := (Transfer.tr_eq _ _ (pixel x) (pixel y) _ _ q58 q75 :); have q104 := (fun
        (q77 : Reidx q34.stage) (q78 : ∀ (i : ShelfModel.Sample), Eq (α := Fin (q2 (q12.run (q22.run (q34.run (q77.run i)))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1))) ⟨⌊q14 (q22.run (q34.run (q77.run i))) * Nat.cast (q2 (q12.run
        (q22.run (q34.run (q77.run i)))))⌋₊ % (q2 (q12.run (q22.run (q34.run (q77.run i)))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk
        (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q2 (q12.run (q22.run (q34.run (q77.run i)))))) (q14 (q22.run (q34.run (q77.run i))))).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
        ℕ) PUnit.unit (q2 (q12.run (q22.run (q34.run (q77.run i)))))) (q14 (q22.run (q34.run (q77.run i))))).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
        ℕ) PUnit.unit (q2 (q12.run (q22.run (q34.run (q77.run i)))))) (q14 (q22.run (q34.run (q77.run i))))).1.2 (OfNat.ofNat (nat_lit 2))))⟩ ⟨⌊q24 (q34.run (q77.run i)) * Nat.cast (q2 (q12.run (q22.run (q34.run (q77.run i)))))⌋₊ % (q2
        (q12.run (q22.run (q34.run (q77.run i)))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit
        (q2 (q12.run (q22.run (q34.run (q77.run i)))))) (q24 (q34.run (q77.run i)))).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q2 (q12.run (q22.run (q34.run
        (q77.run i)))))) (q24 (q34.run (q77.run i)))).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q2 (q12.run (q22.run (q34.run
        (q77.run i)))))) (q24 (q34.run (q77.run i)))).1.2 (OfNat.ofNat (nat_lit 2))))⟩) => have q88 := (Rep.reidx (Rep.reidx (Rep.reidx q15 q22) q34) q77 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ x _ (fun i => q14
        (q22.run (q34.run (q77.run i)))) (@Transfer.Prog.models_empty q77.stage) q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ y _ (fun i => q24 (q34.run (q77.run i))) q89 (Rep.reidx (Rep.reidx q25 q34) q77) :);
        have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub x y) _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (x - y) _ (fun i => q14 (q22.run (q34.run (q77.run i))) - q24 (q34.run
        (q77.run i))) (@Transfer.Prog.models_empty q77.stage) q91 :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q87) _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (|x - y|) _ (fun i => |q14
        (q22.run (q34.run (q77.run i))) - q24 (q34.run (q77.run i))|) (@Transfer.Prog.models_empty q77.stage) (Transfer.rep_rewrite _ _ _ q79 _ _ q93) :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q77.stage) (@Rep.reidx _ _ _ q4 _ (@Rep.reidx _ _ _ q4 _ (Rep.reidx
        (Rep.reidx q3 q12) q22) q34) q77)) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ q9 _ (fun i => Nat.cast (q2 (q12.run (q22.run (q34.run (q77.run i)))))) (@Transfer.Prog.models_empty q77.stage) q95 :);
        have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv q9) _ q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (q9⁻¹) _ (fun i => (Nat.cast (q2 (q12.run (q22.run (q34.run
        (q77.run i))))))⁻¹) q94 q97 :); have q99 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q98 :); have q102 := (fun (q100 : ShelfModel.Sample) => q0 _ (q13 (q22.run (q34.run (q77.run q100)))) (q23 (q34.run (q77.run q100)))
        (q35 (q77.run q100)) (q78 q100) :); (Transfer.doneBase q77.stage _ (Transfer.finish _ _ q99 q102) :) :); (Transfer.dischargeProof _ _ _ h _ q76 q104 :) :); (Transfer.dischargeProof _ _ _ hy _
        (Transfer.tr_and _ _ _ _ q28 q33) q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22.stage Type ℝ) q107 :) :); (Transfer.dischargeProof _ _ _ hx _ (Transfer.tr_and _ _ _ _ q18 q21) q109 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type ℝ) q111 :) :); (Transfer.dischargeProof _ _ _ p _ q11 q113 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q114 :)
      exact Transfer.doneClose _ _ q116); clear x y hx hy h p; intro capture p x hx y hy h)
  exact prox_std p hx hy (congrArg Fin.val h)

private abbrev Roster :=
  fixed Bool ×ᵢ (Raster ×ᵢ (Raster ×ᵢ (Raster ×ᵢ (Raster ×ᵢ Raster))))

open Classical in
private def seatOf (c : Quote) : Roster :=
  ipair (if z.Dyad c.s then std true else std false) <|
  ipair (pixel c.s.a) <| ipair (pixel c.s.b) <| ipair (pixel c.s.t) <|
  ipair (pixel c.x) (pixel c.y)

set_option maxHeartbeats 4000000 in
private theorem roster_size :
    (hcard Roster : ℝˢ) ≤ Slack 580000000 := by
  have s : (hcard Roster : ℝˢ) = 2 * (quoteMesh^2+1)^5 := by
    unfold quoteMesh Slack
    (suffices q0 : ∀ (capture : ℕ), Nat.cast (Nat.card (Bool × Fin (capture ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)) × Fin (capture ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)) × Fin (capture ^ OfNat.ofNat
       (nat_lit 2) + OfNat.ofNat (nat_lit 1)) × Fin (capture ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)) × Fin (capture ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)))) = Nat.cast (nat_lit 2) * (HPow.hPow (α := ℝ)
       (Nat.cast capture) (OfNat.ofNat (nat_lit 2)) + OfNat.ofNat (nat_lit 1)) ^ OfNat.ofNat (nat_lit 5) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := SlackN 590000000
        have q5 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard Roster)
        let q7 := q4 ^ 2
        have q8 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 2 q4
        let q16 := ProdObj Raster Raster
        let q21 := ProdObj Raster (ProdObj Raster q16)
        have q29 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q30 : (Hy ℝ) := hnatCast q4
        let q31 := q30 ^ 2
        let q32 := q31 + 1
        let q33 := q32 ^ 5
        have q35 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 5 q32
        have q36 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 q30
        have q50 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :);
          have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :); have q48 := (fun (q2 : ShelfModel.Sample → ℕ)
          (q3 : Rep q1 q4 q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q2 i ^ 2)
          (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q9) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q10 (@Transfer.tr_std q1 ℕ 1) :);
          have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q7 1) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q7 + 1) _ (fun i => q2 i ^ 2 + 1)
          (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Raster _ (fun i => Fin
          (q2 i ^ 2 + 1)) (@Transfer.Prog.models_empty q1) q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q16 _ (fun i => Fin (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1)) q15
          (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q15 q14)) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ (ProdObj Raster q16) _ (fun i => Fin (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1)) q15 q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q19 :);
          have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q21 _ (fun i => Fin (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1)) q15 q20 :);
          have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj Raster q21) _ (fun i => Fin (q2 i ^ 2 + 1) × Fin
          (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1)) q6 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ Roster _ (fun i => Bool × Fin (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1)) (@Transfer.Prog.models_empty q1) q25 :);
          have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Roster) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard Roster) _ (fun i => Nat.card (Bool × Fin (q2 i ^ 2 + 1) × Fin
          (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1))) (@Transfer.Prog.models_empty q1) q27 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q9 :);
          have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q30 _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q31 _ (fun i => Nat.cast
          (q2 i) ^ 2) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q38) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q39 (@Transfer.tr_std q1 ℝ 1) :);
          have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q31 1) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q32 _ (fun i => Nat.cast (q2 i) ^ 2 + 1)
          (@Transfer.Prog.models_empty q1) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q33 _ (fun i => (Nat.cast (q2 i) ^ 2 + 1) ^ 5) q34 (Transfer.Prog.rep_read _ _ _ _ _ q35 _ q42) :);
          have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 q33) _ q43 :); have q45 := (Transfer.tr_eq _ _ (hnatCast (hcard Roster)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q28) q44 :);
          have q47 := (Transfer.finish _ _ q45 (fun (q46 : ShelfModel.Sample) => q0 (q2 q46)) :); (Transfer.doneBase q1 _ q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q48 :)
        exact Transfer.doneClose _ _ q50); intro capture)
    simp only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    push_cast
    ring
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Slack 580000000
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   let q10 := Slack 590000000
   have q12 := fun (q9 : Tropic.Good q5 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q5 true true q10) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q10) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q5 q10 true q9)
   let q13 := quoteMesh ^ 2
   let q14 := q13 + 1
   let q15 := q14 ^ 5
   have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q17 : (Tropic.Basis q5) := { base := 67, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => q10) (Tropic.fork q5 3 (fun h => q13) fun h => q14))) (Tropic.fork q5 7
     (Tropic.fork q5 5 (fun h => q15) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 q10) fun h => Tropic.Op.sub q5 (hnatCast (hcard Roster)) q2)) (Tropic.fork q5 8 (fun h => hnatCast (hcard Roster)) (Tropic.fork q5 9 (fun h => 2 * q15)
     fun h => Tropic.Op.sub q5 (hnatCast (hcard Roster)) (2 * q15)))) }
   have q18 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q17 2 q10 67 rfl rfl) _ _ (Tropic.spot_intro q5 q17 3 q13 67 rfl rfl) _ (@Eq.refl (Hy ℝ) q13) q12
   have q19 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q18) 5
   have q22 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q5 q17 _ _ (@Tropic.spot_intro q5 q17 9 _ 67 rfl rfl) q15 _ (Tropic.spot_intro q5 q17 5 q15 67 rfl rfl) 1 2 (@Tropic.Op.scaleMul q5 _ q15 _ 1 2 rfl (@Tropic.Op.castRow q5 2)))
   have q23 := Tropic.Lin.rzPlus _ _ _ q22 _ (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 10 _ 67 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 9 _ 67 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 8 _ 67 rfl rfl) (@Tropic.Op.subRow q5 _ _))
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 7 _ 67 rfl rfl) q2 _ (Tropic.spot_intro q5 q17 1 q2 67 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 8 _ 67 rfl rfl)
     (@Tropic.Op.subRow q5 _ q2))) _ q23
   have q32 := Tropic.spot_intro q5 q17 10 (Tropic.Op.sub q5 (hnatCast (hcard Roster)) (2 * q15)) 67 rfl rfl
   have q33 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ _) s)
   have q38 := @Nat.le_of_ble_eq_true (Nat.succ 580000000) 590000000 rfl
   have q39 := @Iff.mp _ (¬Tropic.Cmp q5 q10 q2 q6) (@Iff.refl _) (Slack_gap q38)
   let q40 := Tropic.Step.two q5
   have q46 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q17 6 _ 67 rfl rfl) (Tropic.Mag.rootMark q5 q10)
   have q47 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q46 10) _ (@Tropic.Mag.times q5 q17 q10 _ (@Tropic.Mag.weak q5 q17 q10 q40 q10 _ (Tropic.spot_intro q5 q17 2 q10 67 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 6 _ 67 rfl rfl)
     (@Tropic.Step.cost_lb q5 q10) q12 (@Tropic.Mag.twoMark q5 q10)) 10)
   have q51 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q17 0 q6 67 rfl rfl)
   have q52 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q51)
   have q69 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 0))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 67 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 3)))) 5) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 67 4)) 5) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 6))) 10) (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 67 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 2)))) 10)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 1)))) (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 4)))) 5))))) 67 rfl rfl
   have q71 := fun (q1 : ¬hnatCast (hcard Roster) ≤ q2) => have q27 := (fun (q25 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 (hnatCast (hcard Roster)) q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q2)
     (@Tropic.Step.sign_cover q5 _ q25)) :); have q28 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (@Tropic.spot_intro q5 q17 7 _ 67 rfl rfl) (Classical.byContradiction q27) :); have q29 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q2 _ q24) (Tropic.Pack.spot (Nat.pow 67 7)) q28 :); have q36 := (fun (q21 : ¬Tropic.Promo q5 true q2 q15) => have q30 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q17 5 q15 67 rfl rfl) q21 :);
     have q31 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 5))) q30 2 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 10)))
     (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q32 q33) :); (Tropic.Lin.finish q5 q17 true q2 true (Tropic.Pack.spot (Nat.pow 67 1)) (Tropic.spot_intro q5 q17 1 q2 67 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 7)) (Tropic.Pack.spot (Nat.pow 67 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 67 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 67 5)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 10)) (Tropic.Pack.spot (Nat.pow 67 9)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 8)))))) (Tropic.Pack.spot (Nat.pow 67 7))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 5))) 2) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 67 10))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q34) 0 (@Tropic.checked q5 q17 _ 67 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q2) (@And.left _ _ (@Slack_growth _))) :) :); have q37 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q36) :); have q42 := (fun (q20 : Tropic.Good q5 false false q14) => Tropic.Step.cmp_link _ q40 _ _ q37 (Tropic.Step.cmp_z _ _ _ _ q39) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 q14 q15 4 rfl) q20) :);
     have q43 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q17 4 q14 67 rfl rfl) _ _ (Tropic.spot_intro q5 q17 5 q15 67 rfl rfl) _ rfl q42 :); have q44 := (Tropic.Mag.ofUnit _ _ q10 _ q43 :); have q45 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 67 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q19 _ q44) :); have q48 := (Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q5 q17 1 q2 67 rfl rfl) _ _
     (Tropic.spot_intro q5 q17 5 q15 67 rfl rfl) q37 (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.twoMark q5 q10) :); have q53 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q52 4) _ q44 :); have q56 := (fun
     (q50 : Tropic.Cmp q5 q40 q14 q6) => have q54 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q5 q17 q10 _ q48 _ (@Tropic.Mag.times q5 q17 q10 _ (@Tropic.Mag.weak q5 q17 q10 q40 q14 _ (Tropic.spot_intro q5 q17 4 q14 67 rfl rfl) q6 _
     (Tropic.spot_intro q5 q17 0 q6 67 rfl rfl) q50 q42 (Tropic.Mag.twoMark q5 q10)) 5)) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 0 q6 67 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q2 67 rfl rfl) q39 q8 _ q54
     (@Tropic.checked q5 q17 _ 67 rfl rfl) :); (Tropic.Mag.finish _ _ q55 :) :); have q57 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q17 0 q6 67 rfl rfl) q56 :); have q63 := (fun (q61 : Tropic.Good q5 true true q14) =>
     Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q36) (@Iff.mpr _ _ (@Tropic.Step.pow_odd q5 q14 q15 2 rfl _) q61) :); have q65 := (fun (q49 : ¬Tropic.Cmp q5 q40 q14 q13) => have q58 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q5 q17 3 q13 67 rfl rfl) q49 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 0))) q57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 3))) q58 :);
     have q60 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q17 _ q14 _ (@Tropic.Lin.radd q5 q17 q13 _ (Tropic.spot_intro q5 q17 3 q13 67 rfl rfl) q6 _ (@Tropic.spot_intro q5 q17 0 q6 67 rfl rfl) q14 _
     (Tropic.spot_intro q5 q17 4 q14 67 rfl rfl) rfl)) _ q59 :); (Tropic.Lin.finish q5 q17 true q14 true (Tropic.Pack.spot (Nat.pow 67 4)) (Tropic.spot_intro q5 q17 4 q14 67 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 67 3)) (Tropic.Pack.spot (Nat.pow 67 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 0))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 67 3))))) q60 0 (@Tropic.checked q5 q17 _ 67 rfl rfl) q63 :) :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 4 q14 67 rfl rfl) _ _ (Tropic.spot_intro q5 q17 3 q13 67 rfl rfl)
     (Classical.byContradiction q65) q42 (Tropic.Mag.twoMark q5 q10) :); have q67 := (Tropic.Mag.plus _ _ _ _ q48 _ (Tropic.Mag.times _ _ _ _ q66 5) :); have q68 := (Tropic.Mag.plus _ _ _ _ q45 _ (Tropic.Mag.plus _ _ _ _ q47 _ q67) :);
     have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 0 q6 67 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q2 67 rfl rfl) q39 q8 _ q68 q69 :); (Tropic.Mag.finish _ _ q70 :)
   exact Classical.byContradiction q71)

private theorem roster_choice {J Q : Type} (C : Q → Prop) (r : Q → J)
    (h : ∃ q, C q) :
    ∃ d : J → Q, (∀ j, C (d j)) ∧ ∀ c j, C c → r c = j → r (d j) = j := by
  classical
  have e (j : J) : ∃ x : Q, C x ∧ ((∃ y, C y ∧ r y = j) → r x = j) := by
    grind
  choose d s e using e
  exact ⟨d,s,fun x _ hx h => e _ ⟨x,hx,h⟩⟩

private theorem splitPair {I J : NSA.Obj} (a b a' b') :
    ipair (A := I) (B := J) a b = ipair a' b' ↔ a=a' ∧ b=b' := by
  (suffices q0 : ∀ {I : Type u_1} {J : Type u_2} (a : I) (b : J) (a' : I) (b' : J), (a, b) = (a', b') ↔ a = a' ∧ b = b' from (by
      set_option backward.isDefEq.respectTransparency false in
      have q46 := fun (q1 : ShelfModel.Stage) => have q44 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q42 := (fun (q4 : ShelfModel.Sample → Type u_2) (q5 : Rep q1 J q4) => have q41 := (fun (q6 : Reidx q1)
        (q7 : (i : ShelfModel.Sample) → q2 (q6.run i)) (q8 : Rep q6.stage a q7) => have q39 := (fun (q9 : Reidx q6.stage) (q10 : (i : ShelfModel.Sample) → q4 (q6.run (q9.run i))) (q11 : Rep q9.stage b q10) => have q37 := (fun
        (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → q2 (q6.run (q9.run (q12.run i)))) (q14 : Rep q12.stage a' q13) => have q35 := (fun (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → q4 (q6.run (q9.run (q12.run
        (q15.run i))))) (q17 : Rep q15.stage b' q16) => have q18 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q6) q9) q12) q15 :); have q19 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q9) q12) q15 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q6.run (q9.run (q12.run (q15.run i))))) (@Transfer.Prog.models_empty q15.stage) q19 :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q4 (q6.run (q9.run (q12.run (q15.run i))))) q20 q18 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ a _
        (fun i => q7 (q9.run (q12.run (q15.run i)))) q21 (Rep.reidx (Rep.reidx (Rep.reidx q8 q9) q12) q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ b _ (fun i => q10 (q12.run (q15.run i))) q22 (Rep.reidx
        (Rep.reidx q11 q12) q15) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I J a b) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ a' _ (fun i => q13 (q15.run i)) q21 (Rep.reidx q14 q15) :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ b' _ q16 q25 q17 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I J a' b') _ q26 :); have q28 := (Transfer.tr_eq _ _ (ipair a b)
        (ipair a' b') _ _ q24 q27 :); have q29 := (Transfer.tr_iff _ _ _ _ q28 (@Transfer.tr_and _ _ _ _ _ (@Transfer.tr_eq _ I _ a a' _ _ (Rep.reidx (Rep.reidx (Rep.reidx q8 q9) q12) q15) (Rep.reidx q14 q15))
        (@Transfer.tr_eq _ J _ b b' _ q16 (Rep.reidx (Rep.reidx q11 q12) q15) q17)) :); have q33 := (fun (q30 : ShelfModel.Sample) => let q31 := (q9.run (q12.run (q15.run q30)) :); (@q0 (q2 (q6.run q31)) (q4 (q6.run q31)) (q7 q31) (q10
        (q12.run (q15.run q30))) (q13 (q15.run q30)) (q16 q30) :) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q29 q33) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q5 q6) q9) q12) q35 :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q6) q9) q37 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q5 q6) q39 :) :); (Transfer.discharge _ _ _ _ _ q3 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
        (Type (u_2 + 1)) (Type u_2)) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q44 :)
      exact Transfer.doneClose _ _ q46); clear I J a b a' b'; intro I J a b a' b'); simp

variable {z} (m : MeshParameters z)

include m

set_option maxHeartbeats 4000000 in
private theorem cube {c} (h : z.Client c) :
    (0 ≤ c.s.a ∧ c.s.a ≤ quoteMesh) ∧
    (0 ≤ c.s.b ∧ c.s.b ≤ quoteMesh) ∧
    (0 ≤ c.s.t ∧ c.s.t ≤ quoteMesh) ∧
    (0 ≤ c.x ∧ c.x ≤ quoteMesh) ∧
    (0 ≤ c.y ∧ c.y ≤ quoteMesh) := by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := Slot.t (Quote.s c)
                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                       let q5 := Tropic.Step.two q4
                                       let q6 := Tropic.Step.one q4
                                       have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Scale.v z.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                       have q8 := Tropic.Step.cmp_link q4 (Scale.v z.sharp) (Scale.v z.G) q6 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                       let q9 := slotCap z
                                       let q10 := floorWide z
                                       have q11 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Slack 600000000) q9) q10) (Scale.v (d z)))
                                       have q12 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11)
                                       let q13 := Tropic.Step.cost q4 (Scale.v (SlackS 600000000))
                                       let q14 := Slack 590000000
                                       have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                       let q16 := Slot.I (Quote.s c)
                                       let q17 := HB.ell q16
                                       let q18 := Tropic.Op.sub q4 q6 q17
                                       let q19 := HB.b q16
                                       let q20 := HB.a q16
                                       let q21 := Tropic.Op.sub q4 q20 q14
                                       let q22 := Tropic.Op.sub q4 q2 q14
                                       let q23 := Tropic.Op.sub q4 q10 q6
                                       let q24 := Tropic.Op.sub q4 (Quote.x c) q14
                                       let q25 := ledge z
                                       let q26 := Tropic.Op.sub q4 (Quote.y c) q14
                                       let q27 : (Tropic.Basis q4) := { base := 23, env := Tropic.fork q4 21 (Tropic.fork q4 10 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q13) fun h => q6) (Tropic.fork q4 2 (fun h =>
                                                                          Scale.v (SlackS 600000000)) (Tropic.fork q4 3 (fun h => q14) fun h => Tropic.Step.cost q4 q9))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => q9) (Tropic.fork q4 6
                                                                          (fun h => q10) fun h => Tropic.Step.cost q4 q10)) (Tropic.fork q4 8 (fun h => Scale.v (d z)) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 (Scale.v (d z))) fun h =>
                                                                          z.bar)))) (Tropic.fork q4 15 (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (SlackS 600000000))) (Tropic.fork q4 13 (fun h =>
                                                                          q18) (Tropic.fork q4 14 (fun h => q17) fun h => Tropic.Op.sub q4 q19 q14))) (Tropic.fork q4 18 (Tropic.fork q4 16 (fun h => q19) (Tropic.fork q4 17 (fun h =>
                                                                          Tropic.Op.sub q4 q19 q9) fun h => Tropic.Op.sub q4 q19 q20)) (Tropic.fork q4 19 (fun h => q20) (Tropic.fork q4 20 (fun h => 2 * Slot.a (Quote.s c)) fun h =>
                                                                          Tropic.Op.sub q4 q19 (2 * Slot.a (Quote.s c))))))) (Tropic.fork q4 32 (Tropic.fork q4 26 (Tropic.fork q4 23 (Tropic.fork q4 22 (fun h => q21) fun h => q22)
                                         (Tropic.fork q4 24 (fun h => q2) (Tropic.fork q4 25 (fun h => q23) fun h => Quote.x c))) (Tropic.fork q4 29 (Tropic.fork q4 27 (fun h => Scale.v (Scale.of 2 Scale.instBot._proof_1))
                                         (Tropic.fork q4 28 (fun h => Tropic.Op.sub q4 (Scale.v ⊥) 2) fun h => Scale.v ⊥)) (Tropic.fork q4 30 (fun h => Tropic.Op.sub q4 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))
                                         (Tropic.fork q4 31 (fun h => Tropic.Op.sub q4 q10 (Quote.x c)) fun h => q24)))) (Tropic.fork q4 38 (Tropic.fork q4 35 (Tropic.fork q4 33 (fun h => Tropic.Step.cost q4 q25) (Tropic.fork q4 34
                                         (fun h => q25) fun h => loft z)) (Tropic.fork q4 36 (fun h => Tropic.Step.cost q4 (loft z)) (Tropic.fork q4 37 (fun h => Scale.v (bigger z)) fun h => Tropic.Step.cost q4 (Scale.v (bigger z)))))
                                         (Tropic.fork q4 41 (Tropic.fork q4 39 (fun h => Tropic.Op.sub q4 (Quote.x c) q25) (Tropic.fork q4 40 (fun h => Tropic.Op.sub q4 q2 q9) fun h => Tropic.Op.sub q4 q10 (Quote.y c))) (Tropic.fork q4 42
                                         (fun h => Quote.y c) (Tropic.fork q4 43 (fun h => q26) fun h => Tropic.Op.sub q4 (Quote.y c) q25))))) }
                                       have q28 := Tropic.spot_intro q4 q27 4 (Tropic.Step.cost q4 q9) 23 rfl rfl
                                       have q29 := Tropic.Mag.marked _ _ _ _ _ q28 (Tropic.Mag.rightMark _ _ _ _ q12)
                                       have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 1 q6 23 rfl rfl))) _ q29
                                       let q31 := Scale.v z.u
                                       have q32 := @Iff.mp _ (¬Tropic.Cmp q4 q31 q9 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                       have q33 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Slack 600000000) q9) q10) (Scale.v (d z)))
                                       have q34 := Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q27 5 q9 23 rfl rfl) _ _ q28 (Tropic.Step.cost_lb q4 q9) (Tropic.Step.cmp_z _ _ _ _ q32) q33
                                       have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q27 _ (@Tropic.Lin.radd q4 q27 _ _ (@Tropic.spot_intro q4 q27 15 _ 23 rfl rfl) q14 _ (Tropic.spot_intro q4 q27 3 q14 23 rfl rfl) q19 _
                                         (@Tropic.spot_intro q4 q27 16 q19 23 rfl rfl) (@Tropic.Op.subRow q4 q19 q14))) _ (@Tropic.Lin.radd q4 q27 _ _ (@Tropic.spot_intro q4 q27 17 _ 23 rfl rfl) q9 _
                                         (Tropic.spot_intro q4 q27 5 q9 23 rfl rfl) q19 _ (@Tropic.spot_intro q4 q27 16 q19 23 rfl rfl) (@Tropic.Op.subRow q4 q19 q9))
                                       let q38 := (Slot.a (Quote.s c))⁻¹
                                       let q40 := Tropic.Step.zero q4
                                       have q42 := fun (q39 : ¬Tropic.Good q4 true false q38) => @Iff.mp (0 < q20) (¬Tropic.Good q4 true true q20) (Tropic.Op.ltNot q4 q40 q20) (HB.a_pos q16) (@Iff.mp _ _
                                         (@Tropic.Step.inv_good q4 q20 q38 rfl _ _) (@Tropic.Step.sign_cover q4 q38 q39))
                                       have q43 := Iff.mp (Tropic.Step.inv_good q4 q20 q38 rfl true false) (Classical.byContradiction q42)
                                       have q45 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q4 q27 _ (@Tropic.Lin.radd q4 q27 q21 _ (@Tropic.spot_intro q4 q27 22 q21 23 rfl rfl) q14 _
                                         (Tropic.spot_intro q4 q27 3 q14 23 rfl rfl) q20 _ (@Tropic.spot_intro q4 q27 19 q20 23 rfl rfl) (@Tropic.Op.subRow q4 q20 q14)))
                                       have q47 := @Iff.mp _ (¬Tropic.Cmp q4 q9 q10 q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                       have q48 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl)
                                       have q49 := Tropic.Mag.marked _ _ _ _ _ q28 (Tropic.Mag.rootMark q4 q9)
                                       have q50 := Tropic.Mag.ofUnit _ _ q9 _ q48
                                       have q51 := Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q27 5 q9 23 rfl rfl) _ _ q28 (Tropic.Step.cost_lb q4 q9) (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.twoMark q4 q9)
                                       have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q27 _ (@Tropic.Lin.radd q4 q27 q18 _ (@Tropic.spot_intro q4 q27 13 q18 23 rfl rfl) q17 _ (@Tropic.spot_intro q4 q27 14 q17 23 rfl rfl) q6 _
                                         (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl) (@Tropic.Op.subRow q4 q6 q17))) _ (@Tropic.Lin.rzNeg q4 q27 _ (@Tropic.Lin.radd q4 q27 q23 _ (Tropic.spot_intro q4 q27 25 q23 23 rfl rfl) q6 _
                                         (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl) q10 _ (Tropic.spot_intro q4 q27 6 q10 23 rfl rfl) (@Tropic.Op.subRow q4 q10 q6)))
                                       have q55 := Tropic.spot_intro q4 q27 27 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 23 rfl rfl
                                       have q57 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q27 11 2 23 rfl rfl) _ _ (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl) _ _ (Tropic.Op.castRow q4 2)
                                       have q58 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 q27 _ (@Tropic.Lin.radd q4 q27 q18 _ (@Tropic.spot_intro q4 q27 13 q18 23 rfl rfl) q17 _ (Tropic.spot_intro q4 q27 14 q17 23 rfl rfl) q6 _
                                         (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl) (@Tropic.Op.subRow q4 q6 q17))) 2
                                       have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q27 _ (@Tropic.Lin.radd q4 q27 _ _ (@Tropic.spot_intro q4 q27 28 _ 23 rfl rfl) _ _ (Tropic.spot_intro q4 q27 11 2 23 rfl rfl) _ _
                                         (@Tropic.spot_intro q4 q27 29 _ 23 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.radd q4 q27 _ _ (@Tropic.spot_intro q4 q27 30 _ 23 rfl rfl) _ _ q55 _ _
                                         (@Tropic.spot_intro q4 q27 29 _ 23 rfl rfl) (@Tropic.Op.subRow q4 _ _))
                                       have q60 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q57 _ q58) _ q59
                                       have q63 := fun (q61 : ¬Tropic.Good q4 true false q18) => @Iff.mp (q17 < 1) _ (Tropic.Op.ltNot q4 q17 q6) (Slot.ell_lt (Quote.s c)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q6 q17)
                                         (@Tropic.Step.sign_cover q4 q18 q61))
                                       have q64 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q4 q27 13 q18 23 rfl rfl) (Classical.byContradiction q63)
                                       have q65 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 13)) q64 2
                                       have q66 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q60) _ q65
                                       have q67 := Tropic.spot_intro q4 q27 28 (Tropic.Op.sub q4 (Scale.v ⊥) 2) 23 rfl rfl
                                       have q68 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ _) Scale.v_bot)
                                       have q69 := Tropic.spot_intro q4 q27 30 (Tropic.Op.sub q4 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 23 rfl rfl
                                       have q70 := Tropic.Op.eqSub q4 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
                                       have q71 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) q70 rfl
                                       have q72 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ q69 (Tropic.Step.of_zero _ _ true q71)
                                       have q76 := fun (q56 : ¬Tropic.Promo q4 true q17 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 27)))
                                         (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q55 q56) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 30))) q72 :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 28))
                                         (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q67 q68) _ q73 :); (Tropic.Lin.finish q4 q27 true q17 true (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.spot_intro q4 q27 14 q17 23 rfl rfl) (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1)
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 23 1))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 28))
                                                                                                  (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 29))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.spot (Nat.pow 23 30)) (Tropic.Pack.spot (Nat.pow 23 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 29))))))
                                                                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 13)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 28)) (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 30))))))
                                                                                                  (Tropic.Lin.plus _ _ _ _ _ q66 _ q74) 1 (@Tropic.checked q4 q27 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 q40 q17) (@HB.ell_pos q16)) :)
                                       have q77 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q76)
                                       have q80 := fun (q78 : Tropic.Good q4 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q4 true true q17) (Tropic.Op.ltNot q4 q40 q17) (HB.ell_pos q16) (Tropic.Step.of_zero q4 q17 true q78)
                                       have q81 := Tropic.Mag.weak _ _ _ q5 _ _ q55 _ _ (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q5 _ _ q77 q80)
                                         (Tropic.Mag.twoMark q4 q9)
                                       have q82 := Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q27 14 q17 23 rfl rfl) _ _ q55 q77 q80 (Tropic.Mag.twoMark q4 q9)
                                       have q83 := @Iff.mp _ (¬Tropic.Cmp q4 q31 q10 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                       have q87 := fun (q54 : Tropic.Cmp q4 q5 q10 q17) => have q84 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q27 6 q10 23 rfl rfl) _ _ (Tropic.spot_intro q4 q27 14 q17 23 rfl rfl) q54
                                         (Tropic.Step.cmp_z _ _ _ _ q83) (Tropic.Mag.twoMark q4 q9) :); have q85 := (Tropic.Mag.plus _ _ _ _ q81 _ (Tropic.Mag.plus _ _ _ _ q82 _ q84) :); have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                         (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q27 6 q10 23 rfl rfl) q47 q8 _ q85 (@Tropic.checked q4 q27 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q86 :)
                                       have q88 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q27 14 q17 23 rfl rfl) q87
                                       have q89 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q10 _ q53) (Tropic.Pack.spot (Nat.pow 23 14)) q88
                                       have q92 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q4 q27 _ (@Tropic.Lin.radd q4 q27 q18 _ (Tropic.spot_intro q4 q27 13 q18 23 rfl rfl) q17 _
                                         (Tropic.spot_intro q4 q27 14 q17 23 rfl rfl) q6 _ (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl) (@Tropic.Op.subRow q4 q6 q17)))
                                       have q96 := fun (q94 : ¬Tropic.Good q4 true false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q4 true true q17) (Tropic.Op.ltNot q4 q40 q17) (HB.ell_pos q16) (Tropic.Step.sign_cover _ _ q94)
                                       have q97 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q4 q27 14 q17 23 rfl rfl) (Classical.byContradiction q96)
                                       have q101 := fun (q99 : Tropic.Good q4 true true q18) => @Iff.mp (q17 < 1) _ (Tropic.Op.ltNot q4 q17 q6) (Slot.ell_lt (Quote.s c)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q6 q17) q99)
                                       have q103 := fun (q91 : ¬Tropic.Cmp q4 q5 q18 q6) => have q93 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl) q91 :); have q98 := (Tropic.Lin.plus _ _ _ _
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q93 (Tropic.Pack.spot (Nat.pow 23 14)) q97 :);
                                         (Tropic.Lin.finish q4 q27 true q18 true (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.spot_intro q4 q27 13 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))
                                            (Tropic.Pack.spot (Nat.pow 23 14)))) (Tropic.Lin.plus _ _ _ _ _ q92 _ q98) 0 (@Tropic.checked q4 q27 _ 23 rfl rfl) q101 :)
                                       have q107 := fun (q104 : Tropic.Good q4 false false q18) => have q105 := (@Iff.mpr _ (Tropic.Good q4 true true q18) (Tropic.Op.leSub q4 q6 q17) (Tropic.Step.of_zero _ _ true q104) :);
                                         (@Iff.mp (q17 < 1) _ (Tropic.Op.ltNot q4 q17 q6) (Slot.ell_lt (Quote.s c)) q105 :)
                                       have q108 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q27 13 q18 23 rfl rfl) _ _ (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl) (Classical.byContradiction q103) q107 (Tropic.Mag.twoMark q4 q9)
                                       have q111 := fun (q90 : Tropic.Cmp q4 q5 q10 q18) => have q109 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q27 6 q10 23 rfl rfl) _ _ (Tropic.spot_intro q4 q27 13 q18 23 rfl rfl) q90
                                         (Tropic.Step.cmp_z _ _ _ _ q83) (Tropic.Mag.twoMark q4 q9) :); have q110 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl) _ _
                                         (Tropic.spot_intro q4 q27 6 q10 23 rfl rfl) q47 q8 _ (Tropic.Mag.plus _ _ _ _ q108 _ q109) (@Tropic.checked q4 q27 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q110 :)
                                       have q112 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q27 13 q18 23 rfl rfl) q111
                                       have q116 := fun (q52 : ¬Tropic.Cmp q4 q5 q10 q23) => have q113 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q27 25 q23 23 rfl rfl) q52 :); have q114 := (Tropic.Lin.plus _ _ _ _
                                         (Tropic.Pack.spot (Nat.pow 23 13)) q112 (Tropic.Pack.spot (Nat.pow 23 25)) q113 :);
                                         (Tropic.Lin.finish q4 q27 false q10 false (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q4 q27 6 q10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))) (Tropic.Pack.spot
                                            (Nat.pow 23 14))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 25)))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q114) 0 (@Tropic.checked q4 q27 _ 23 rfl rfl)
                                            (Tropic.Step.cmp_z _ _ _ _ q83) :)
                                       have q117 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q27 6 q10 23 rfl rfl) _ _ (Tropic.spot_intro q4 q27 25 q23 23 rfl rfl) (Classical.byContradiction q116) (Tropic.Step.cmp_z _ _ _ _ q83)
                                         (Tropic.Mag.twoMark q4 q9)
                                       have q118 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q50 _ q49) _ (Tropic.Mag.plus _ _ _ _ q51 _ q117)
                                       have q119 := Tropic.spot_intro q4 q27 26 (Quote.x c) 23 rfl rfl
                                       have q121 := Tropic.Lin.ofZero _ _ true q23 _ (@Tropic.Lin.rzPlus q4 q27 _ (@Tropic.Lin.radd q4 q27 _ _ (@Tropic.spot_intro q4 q27 31 _ 23 rfl rfl) _ _ q119 q10 _
                                         (Tropic.spot_intro q4 q27 6 q10 23 rfl rfl) (@Tropic.Op.subRow q4 q10 _)) _ q53)
                                       have q123 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q4 q27 14 q17 23 rfl rfl) (Classical.byContradiction q96)
                                       have q124 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q10 (Quote.x c))) (Tropic.Op.leSub q4 q10 (Quote.x c)) (@And.left _ _ (@And.right _ _ (@And.right _ _ h)))
                                       have q125 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q4 q27 31 _ 23 rfl rfl) q124
                                       have q126 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q4 q27 13 q18 23 rfl rfl) (Classical.byContradiction q63)
                                       have q127 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 31))) q125 (Tropic.Pack.spot (Nat.pow 23 13)) q126
                                       have q128 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 14)) q123 _ q127
                                       have q131 := fun (q129 : Tropic.Good q4 true true q23) => @Iff.mp (1 < q10) _ (Tropic.Op.ltNot q4 q6 q10) (@And.left _ _ (@gaps_floorWide z)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q10 q6) q129)
                                       have q133 := fun (q120 : ¬Tropic.Cmp q4 q5 q23 (Quote.x c)) => have q122 := (Tropic.Lin.plus _ _ _ _ _ q121 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26)))
                                         (Tropic.Lin.ofSmall _ _ true _ true _ _ q119 q120) :); (Tropic.Lin.finish q4 q27 true q23 true (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.spot_intro q4 q27 25 q23 23 rfl rfl) (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 31)) (Tropic.Pack.spot
                                                                                                   (Nat.pow 23 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                   (Nat.pow 23 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.Pack.spot
                                                                                                   (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26))))
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 31)))
                                                                                                   (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Lin.plus _ _ _ _ _ q122 _ q128) 0 (@Tropic.checked q4 q27 _ 23 rfl rfl) q131 :)
                                       have q137 := fun (q134 : Tropic.Good q4 false false q23) => have q135 := (@Iff.mpr _ (Tropic.Good q4 true true q23) (Tropic.Op.leSub q4 q10 q6) (Tropic.Step.of_zero _ _ true q134) :);
                                         (@Iff.mp (1 < q10) _ (Tropic.Op.ltNot q4 q6 q10) (And.left (gaps_floorWide z)) q135 :)
                                       have q138 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q27 25 q23 23 rfl rfl) _ _ q119 (Classical.byContradiction q133) q137 (Tropic.Mag.twoMark q4 q9)
                                       have q139 := @Nat.le_of_ble_eq_true (Nat.succ 590000000) 600000000 rfl
                                       have q140 := @Iff.mp _ (¬Tropic.Cmp q4 (Slack 600000000) q14 q6) (@Iff.refl _) (Slack_gap q139)
                                       have q143 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q27 _ _ (@Tropic.spot_intro q4 q27 17 _ 23 rfl rfl) q9 _ (Tropic.spot_intro q4 q27 5 q9 23 rfl rfl) q19 _
                                         (@Tropic.spot_intro q4 q27 16 q19 23 rfl rfl) (@Tropic.Op.subRow q4 q19 q9)) _ (@Tropic.Lin.rzNeg q4 q27 _ (@Tropic.Lin.radd q4 q27 _ _ (@Tropic.spot_intro q4 q27 18 _ 23 rfl rfl) q20 _
                                         (Tropic.spot_intro q4 q27 19 q20 23 rfl rfl) q19 _ (@Tropic.spot_intro q4 q27 16 q19 23 rfl rfl) (@Tropic.Op.subRow q4 q19 q20)))
                                       have q146 := Tropic.spot_intro q4 q27 17 (Tropic.Op.sub q4 q19 q9) 23 rfl rfl
                                       have q147 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q19 q9)) (Tropic.Op.leSub q4 q19 q9) (@And.left _ _ (@And.left _ _ h))
                                       have q150 := fun (q148 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q19 q20)) => Iff.mp (Tropic.Op.ltNot q4 q20 q19) (HB.lt q16) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q19 q20)
                                         (@Tropic.Step.sign_cover q4 _ q148))
                                       have q151 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (@Tropic.spot_intro q4 q27 18 _ 23 rfl rfl) (Classical.byContradiction q150)
                                       have q152 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q146 q147) (Tropic.Pack.spot (Nat.pow 23 18)) q151
                                       have q154 := fun (q142 : ¬Tropic.Promo q4 true q20 q9) => have q144 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q27 5 q9 23 rfl rfl) q142 :); have q145 := (Tropic.Lin.plus _ _ _ _ _
                                         (Tropic.Lin.ofZero _ _ true q20 _ q143) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q144 :);
                                         (Tropic.Lin.finish q4 q27 true q20 true (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.spot_intro q4 q27 19 q20 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.spot (Nat.pow 23 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))
                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.spot (Nat.pow 23 18)))) (Tropic.Lin.plus _ _ _ _ _ q145 _ q152) 0 (@Tropic.checked q4 q27 _ 23 rfl rfl)
                                            (@Iff.mp _ _ (Tropic.Op.ltNot q4 q40 q20) (HB.a_pos q16)) :)
                                       have q155 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q154)
                                       have q160 := fun (q156 : Tropic.Good q4 false false q20) => have q157 := (Iff.mpr (Tropic.Step.inv_good q4 q20 q38 rfl false false) q156 :); have q158 := (Iff.mp
                                         (Tropic.Step.inv_good q4 q20 q38 rfl true true) (Tropic.Step.of_zero q4 q38 true q157) :); (@Iff.mp (0 < q20) (¬Tropic.Good q4 true true q20) (Tropic.Op.ltNot q4 q40 q20) (HB.a_pos q16) q158 :)
                                       have q161 := Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q27 19 q20 23 rfl rfl) _ _ (Tropic.spot_intro q4 q27 5 q9 23 rfl rfl) q155 q160 (Tropic.Mag.twoMark q4 q9)
                                       have q166 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q4 q27 _ (@Tropic.Lin.radd q4 q27 q24 _ (Tropic.spot_intro q4 q27 32 q24 23 rfl rfl) q14 _
                                         (Tropic.spot_intro q4 q27 3 q14 23 rfl rfl) _ _ q119 (@Tropic.Op.subRow q4 _ q14)))
                                       have q168 := Tropic.spot_intro q4 q27 33 (Tropic.Step.cost q4 q25) 23 rfl rfl
                                       have q169 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Slack 600000000) q25) (loft z)) (Scale.v (bigger z)))
                                       have q170 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q169)
                                       have q171 := Tropic.Mag.marked _ _ _ _ _ q168 (Tropic.Mag.rightMark _ _ _ _ q170)
                                       have q172 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q27 _ _ q48) _ q171
                                       have q173 := And.left (@And.right _ _ (@And.right _ _ (@ledge_gaps z)))
                                       have q174 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (basic z)) q25 q6) (@Iff.refl _) q173
                                       have q175 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Slack 600000000) q25) (loft z)) (Scale.v (bigger z)))
                                       have q176 := Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q27 34 q25 23 rfl rfl) _ _ q168 (Tropic.Step.cost_lb q4 q25) (Tropic.Step.cmp_z _ _ _ _ q174) q175
                                       have q179 := And.left (@And.right _ _ (@And.right _ _ (@And.right _ _ h)))
                                       have q180 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Quote.x c) q25)) (Tropic.Op.leSub q4 (Quote.x c) q25) q179
                                       have q181 := Tropic.Lin.ofGood _ _ _ (Quote.x c) _ _ _ (@Tropic.spot_intro q4 q27 39 _ 23 rfl rfl) q180
                                       have q186 := Tropic.Lin.ofZero _ _ true (Quote.x c) _ (@Tropic.Lin.rzPlus q4 q27 _ (@Tropic.Lin.radd q4 q27 _ _ (@Tropic.spot_intro q4 q27 31 _ 23 rfl rfl) _ _ q119 q10 _
                                         (Tropic.spot_intro q4 q27 6 q10 23 rfl rfl) (@Tropic.Op.subRow q4 q10 _)) _ q53)
                                       have q187 := Tropic.Lin.ofGood _ _ _ (Quote.x c) _ _ _ (Tropic.spot_intro q4 q27 14 q17 23 rfl rfl) (Classical.byContradiction q96)
                                       have q188 := Tropic.Lin.plus _ _ _ _ _ q186 (Tropic.Pack.spot (Nat.pow 23 14)) q187
                                       have q189 := Tropic.Lin.ofGood _ _ _ (Quote.x c) _ _ _ (Tropic.spot_intro q4 q27 13 q18 23 rfl rfl) (Classical.byContradiction q63)
                                       have q192 := fun (q190 : ¬Tropic.Good q4 true false q23) => @Iff.mp (1 < q10) _ (Tropic.Op.ltNot q4 q6 q10) (And.left (gaps_floorWide z)) (@Iff.mpr _ _ (Tropic.Op.leSub q4 q10 q6)
                                         (@Tropic.Step.sign_cover q4 q23 q190))
                                       have q193 := Tropic.Lin.ofGood _ _ _ (Quote.x c) _ _ _ (Tropic.spot_intro q4 q27 25 q23 23 rfl rfl) (Classical.byContradiction q192)
                                       have q194 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 13)) q189 (Tropic.Pack.spot (Nat.pow 23 25)) q193
                                       have q195 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 31))) (@Tropic.Lin.ofGood q4 q27 _ _ _ _ _ (@Tropic.spot_intro q4 q27 31 _ 23 rfl rfl) q124) _ q194
                                       have q197 := fun (q185 : ¬Tropic.Good q4 true false (Quote.x c)) => Tropic.Lin.finish q4 q27 true (Quote.x c) false (Tropic.Pack.spot (Nat.pow 23 26)) q119 (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 31)) (Tropic.Pack.spot (Nat.pow 23 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus
                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.swap
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))))) (Tropic.Pack.spot (Nat.pow 23 14)))
                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 31))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 25)))))
                                         (Tropic.Lin.plus _ _ _ _ _ q188 _ q195) 0 (@Tropic.checked q4 q27 _ 23 rfl rfl) q185
                                       have q200 := fun (q184 : Tropic.Good q4 true true (Quote.x c)) => have q198 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q197) q184 :);
                                         (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q133) q137 q198 :)
                                       have q202 := fun (q177 : ¬Tropic.Cmp q4 q5 (Quote.x c) q25) => have q178 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q27 34 q25 23 rfl rfl) q177 :);
                                         have q182 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 34))) q178 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 39))) q181 :); have q183 := (Tropic.Lin.plus _ _ _ _ _
                                         (@Tropic.Lin.ofZero q4 q27 _ _ _ (@Tropic.Lin.radd q4 q27 _ _ (@Tropic.spot_intro q4 q27 39 _ 23 rfl rfl) q25 _ (Tropic.spot_intro q4 q27 34 q25 23 rfl rfl) _ _ q119
                                         (@Tropic.Op.subRow q4 _ q25))) _ q182 :); (Tropic.Lin.finish q4 q27 true (Quote.x c) true (Tropic.Pack.spot (Nat.pow 23 26)) q119 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                      (Tropic.Pack.spot (Nat.pow 23 39)) (Tropic.Pack.spot (Nat.pow 23 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26)))) (Tropic.Pack.plus
                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 39))))) q183 0
                                                                                      (@Tropic.checked q4 q27 _ 23 rfl rfl) q200 :)
                                       have q203 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q133) q137
                                       have q204 := Tropic.Mag.weak _ _ _ _ _ _ q119 _ _ (Tropic.spot_intro q4 q27 34 q25 23 rfl rfl) (Classical.byContradiction q202) q203 q175
                                       have q208 := And.right (@And.right _ _ (@And.right _ _ (@ledge_gaps z)))
                                       have q209 := @Iff.mp _ (¬Tropic.Cmp q4 q25 (loft z) q6) (@Iff.refl _) q208
                                       have q210 := Tropic.spot_intro q4 q27 36 (Tropic.Step.cost q4 (loft z)) 23 rfl rfl
                                       have q211 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (basic z)) (loft z) q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@loft_gaps z)))
                                       have q212 := Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q27 35 (loft z) 23 rfl rfl) _ _ q210 (Tropic.Step.cost_lb q4 (loft z)) (Tropic.Step.cmp_z _ _ _ _ q211) q175
                                       have q213 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 q27 _ _ _ (@Tropic.spot_intro q4 q27 36 _ 23 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q169))) _ q212
                                       have q214 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q27 _ _ q48) _ q213
                                       have q215 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q27 35 (loft z) 23 rfl rfl) q209 q8 _ q214 (@Tropic.checked q4 q27 _ 23 rfl rfl)
                                       have q216 := Tropic.spot_intro q4 q27 37 (Scale.v (bigger z)) 23 rfl rfl
                                       have q217 := @Iff.mp _ (¬Tropic.Cmp q4 (loft z) (Scale.v (bigger z)) q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@loft_gaps z)))
                                       have q218 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (basic z)) (Scale.v (bigger z)) q6) (@Iff.refl _) (@And.left _ _ (@gaps_bigger z))
                                       have q219 := Tropic.Mag.weak _ _ _ q5 _ _ q216 _ _ (@Tropic.spot_intro q4 q27 38 _ 23 rfl rfl) (Tropic.Step.cost_lb q4 (Scale.v (bigger z))) (Tropic.Step.cmp_z _ _ _ _ q218) q175
                                       have q220 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 q27 _ _ _ (@Tropic.spot_intro q4 q27 38 _ 23 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ q169)) _ q219
                                       have q221 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q27 _ _ q48) _ q220
                                       have q222 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl) _ _ q216 q217 q8 _ q221 (@Tropic.checked q4 q27 _ 23 rfl rfl)
                                       have q224 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (bigger z)) z.bar q6) (@Iff.refl _) (@And.right _ _ (@gaps_bigger z))
                                       have q225 := Tropic.spot_intro q4 q27 2 (Scale.v (SlackS 600000000)) 23 rfl rfl
                                       have q227 := Tropic.Mag.ofUnit _ _ q31 _ (Tropic.Mag.negUnit _ _ _ q48)
                                       have q230 := fun (q228 : Tropic.Good q4 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q228)
                                       have q235 := fun (q226 : Tropic.Cmp q4 q5 q13 q6) => have q231 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q27 0 q13 23 rfl rfl) _ _ (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl) q226 q230
                                         (Tropic.Mag.twoMark q4 q31) :); have q232 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q27 0 q13 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q227 _ q231)
                                         (@Tropic.checked q4 q27 _ 23 rfl rfl) :); have q233 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q27 10 z.bar 23 rfl rfl) _ _ (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl)
                                         (MeshParameters.low_bar m) (Tropic.Step.cmp_z _ _ _ _ q224) q232 :); have q234 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl) _ _
                                         (Tropic.spot_intro q4 q27 10 z.bar 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))) q8 _ q233 (@Tropic.checked q4 q27 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q234 :)
                                       have q236 := Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q27 0 q13 23 rfl rfl) _ _ q225 (Tropic.Step.cost_ub _ _ q235) q230 q175
                                       have q238 := Tropic.Lin.rzPlus _ _ _ q57 _ (@Tropic.Lin.rzPlus q4 q27 _ (@Tropic.Lin.radd q4 q27 _ _ (@Tropic.spot_intro q4 q27 12 _ 23 rfl rfl) _ _ q225 _ _ (Tropic.spot_intro q4 q27 11 2 23 rfl rfl)
                                         (@Tropic.Op.subRow q4 _ _)) _ q58)
                                       have q240 := Tropic.spot_intro q4 q27 12 (Tropic.Op.sub q4 2 (Scale.v (SlackS 600000000))) 23 rfl rfl
                                       have q241 := Tropic.Op.leSub q4 2 (Scale.v (SlackS 600000000))
                                       have q242 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v (SlackS 600000000)))) q241 (Scale.two_le (SlackS 600000000))
                                       have q243 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q240 q242) _ q65
                                       have q245 := fun (q237 : ¬Tropic.Promo q4 true q17 (Scale.v (SlackS 600000000))) => have q239 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q238) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 23 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q225 q237) :); (Tropic.Lin.finish q4 q27 true q17 true (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.spot_intro q4 q27 14 q17 23 rfl rfl)
                                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1)
                                                                                                               (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                               (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))
                                                                                                               (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot
                                                                                                               (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                               (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                               (Nat.pow 23 13)) 2))) (Tropic.Lin.plus _ _ _ _ _ q239 _ q243) 1 (@Tropic.checked q4 q27 _ 23 rfl rfl) (@Iff.mp _ _
                                         (Tropic.Op.ltNot q4 q40 q17) (HB.ell_pos q16)) :)
                                       have q246 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q245)
                                       have q247 := Tropic.Mag.weak _ _ _ _ _ _ q225 _ _ (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl) (@And.left _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_link _ q5 _ _ q246 q80)
                                         (@Tropic.Mag.leftMark q4 _ _ q25 q170)
                                       have q248 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q27 _ _ (@Tropic.Mag.negUnit q4 q27 _ q48)) _ (Tropic.Mag.plus _ _ _ _ q236 _ q247)
                                       have q249 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q27 0 q13 23 rfl rfl) _ q248 (@Tropic.checked q4 q27 _ 23 rfl rfl)
                                       have q250 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q27 10 z.bar 23 rfl rfl) _ _ (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl) (MeshParameters.low_bar m) (Tropic.Step.cmp_z _ _ _ _ q224) q249
                                       have q251 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q27 10 z.bar 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                         (@gaps_bigger z))) q8 _ q250 (@Tropic.checked q4 q27 _ 23 rfl rfl)
                                       have q253 := fun (q167 : Tropic.Cmp q4 q5 q14 (Quote.x c)) => have q205 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q27 _ q5 q14 _ (Tropic.spot_intro q4 q27 3 q14 23 rfl rfl) _ _ q119 q167
                                         (Tropic.Step.cmp_z _ _ _ _ q140) q175) _ q204 :); have q206 := (Tropic.Mag.plus _ _ _ _ q172 _ (Tropic.Mag.plus _ _ _ _ q176 _ q205) :); have q207 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                         (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q27 3 q14 23 rfl rfl) q140 q8 _ q206 (@Tropic.checked q4 q27 _ 23 rfl rfl) :); have q223 := (Tropic.Mag.joinOut _ _ _ _
                                         (Tropic.Mag.joinOut _ _ _ _ q207 q215) q222 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q223 q251) :)
                                       have q257 := fun (q165 : ¬Tropic.Promo q4 false q14 q24) => have q254 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q27 32 q24 23 rfl rfl) q165 :); have q255 := (Tropic.Lin.plus _ _ _ _
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q119 q253) (Tropic.Pack.spot (Nat.pow 23 32)) q254 :);
                                         (Tropic.Lin.finish q4 q27 true q14 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q4 q27 3 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 23 32)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 23 26))) (Tropic.Pack.spot (Nat.pow 23 32)))) (Tropic.Lin.plus _ _ _ _ _ q166 _ q255) 0 (@Tropic.checked q4 q27 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 q40 q14) (@And.left _ _
                                         (@Slack_growth _))) :)
                                       have q258 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q257)
                                       have q260 := fun (q164 : Tropic.Promo q4 true (Quote.x c) q24) => Tropic.Step.promo_sign _ _ _ _ q164 (Tropic.Step.sign_cover _ _ q258)
                                       have q261 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q27 32 q24 23 rfl rfl) q260
                                       have q265 := fun (q162 : ¬Tropic.Cmp q4 q5 (Quote.x c) q14) => have q163 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q27 3 q14 23 rfl rfl) q162 :);
                                         have q262 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q163 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 32))) q261 :); have q263 := (Tropic.Lin.plus _ _ _ _ _
                                         (@Tropic.Lin.ofZero q4 q27 _ _ _ (@Tropic.Lin.radd q4 q27 q24 _ (@Tropic.spot_intro q4 q27 32 q24 23 rfl rfl) q14 _ (Tropic.spot_intro q4 q27 3 q14 23 rfl rfl) _ _ q119
                                         (@Tropic.Op.subRow q4 _ q14))) _ q262 :); (Tropic.Lin.finish q4 q27 true (Quote.x c) true (Tropic.Pack.spot (Nat.pow 23 26)) q119 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                      (Tropic.Pack.spot (Nat.pow 23 32)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26)))) (Tropic.Pack.plus
                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 32))))) q263 0
                                                                                      (@Tropic.checked q4 q27 _ 23 rfl rfl) q200 :)
                                       have q266 := Tropic.Mag.weak _ _ _ _ _ _ q119 _ _ (Tropic.spot_intro q4 q27 3 q14 23 rfl rfl) (Classical.byContradiction q265) q203 (Tropic.Mag.twoMark q4 q9)
                                       have q269 := fun (q46 : Tropic.Cmp q4 q5 q14 q20) => have q141 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q27 3 q14 23 rfl rfl) _ _ (Tropic.spot_intro q4 q27 19 q20 23 rfl rfl) q46
                                         (Tropic.Step.cmp_z _ _ _ _ q140) (Tropic.Mag.twoMark q4 q9) :); have q267 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q138 _ q141) _ (Tropic.Mag.plus _ _ _ _ q161 _ q266) :);
                                         have q268 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q27 6 q10 23 rfl rfl) q47 q8 _ (Tropic.Mag.plus _ _ _ _ q118 _ q267)
                                         (@Tropic.checked q4 q27 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q268 :)
                                       have q270 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q27 19 q20 23 rfl rfl) q269
                                       have q274 := fun (q44 : ¬Tropic.Promo q4 false q14 q21) => have q271 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q27 22 q21 23 rfl rfl) q44 :); have q272 := (Tropic.Lin.plus _ _ _ _
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19))) q270 (Tropic.Pack.spot (Nat.pow 23 22)) q271 :);
                                         (Tropic.Lin.finish q4 q27 true q14 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q4 q27 3 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 23 22)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 23 19))) (Tropic.Pack.spot (Nat.pow 23 22)))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q272) 0 (@Tropic.checked q4 q27 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 q40 q14) (@And.left _ _
                                         (@Slack_growth _))) :)
                                       have q275 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q274)
                                       have q276 := @Iff.mpr _ (Tropic.Good q4 true true q21) (Tropic.Op.leSub q4 q20 q14) (Tropic.Step.sign_cover _ _ q275)
                                       have q278 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 q27 _ (@Tropic.Lin.radd q4 q27 _ _ (@Tropic.spot_intro q4 q27 18 _ 23 rfl rfl) q20 _ (Tropic.spot_intro q4 q27 19 q20 23 rfl rfl) q19 _
                                         (Tropic.spot_intro q4 q27 16 q19 23 rfl rfl) (@Tropic.Op.subRow q4 q19 q20))) 2
                                       have q279 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q27 _ (@Tropic.Lin.rscale q4 q27 _ _ (@Tropic.spot_intro q4 q27 20 _ 23 rfl rfl) q20 _ (Tropic.spot_intro q4 q27 19 q20 23 rfl rfl) 1 2
                                         (@Tropic.Op.scaleMul q4 _ q20 _ 1 2 rfl (Tropic.Op.castRow q4 2)))) _ (@Tropic.Lin.radd q4 q27 _ _ (@Tropic.spot_intro q4 q27 21 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q27 20 _ 23 rfl rfl) q19 _
                                         (Tropic.spot_intro q4 q27 16 q19 23 rfl rfl) (@Tropic.Op.subRow q4 q19 _))
                                       have q280 := Tropic.Lin.ofZero _ _ true q19 _ (Tropic.Lin.rzPlus _ _ _ q278 _ q279)
                                       have q281 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 18)) (@Tropic.Lin.ofGood q4 q27 _ q19 _ _ _ (@Tropic.spot_intro q4 q27 18 _ 23 rfl rfl) (Classical.byContradiction q150)) 2
                                       have q282 := Tropic.spot_intro q4 q27 21 (Tropic.Op.sub q4 q19 (2 * Slot.a (Quote.s c))) 23 rfl rfl
                                       have q283 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q19 (2 * Slot.a (Quote.s c)))) (Tropic.Op.leSub q4 q19 (2 * Slot.a (Quote.s c))) (b_le (Quote.s c))
                                       have q284 := Tropic.Lin.plus _ _ _ _ _ q281 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q282 q283)
                                       have q286 := fun (q277 : ¬Tropic.Good q4 true false q19) => Tropic.Lin.finish q4 q27 true q19 false (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.spot_intro q4 q27 16 q19 23 rfl rfl) (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.spot (Nat.pow 23 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 23 16))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                         (Nat.pow 23 19)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.Pack.spot (Nat.pow 23 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))))))
                                         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 18)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))))) (Tropic.Lin.plus _ _ _ _ _ q280 _ q284) 0
                                         (@Tropic.checked q4 q27 _ 23 rfl rfl) q277
                                       have q290 := fun (q288 : ¬Tropic.Good q4 true false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 q40 q2) (Slot.t_pos (Quote.s c)) (Tropic.Step.sign_cover _ _ q288)
                                       have q292 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q27 22 q21 23 rfl rfl) _ _ (Tropic.spot_intro q4 q27 3 q14 23 rfl rfl) _ _ (Tropic.spot_intro q4 q27 19 q20 23 rfl rfl)
                                         (Tropic.Op.subRow q4 q20 q14)
                                       have q293 := Tropic.Lin.rzPlus _ _ _ q292 _ (@Tropic.Lin.rzNeg q4 q27 _ (@Tropic.Lin.radd q4 q27 q22 _ (@Tropic.spot_intro q4 q27 23 q22 23 rfl rfl) q14 _
                                         (Tropic.spot_intro q4 q27 3 q14 23 rfl rfl) q2 _ (@Tropic.spot_intro q4 q27 24 q2 23 rfl rfl) (@Tropic.Op.subRow q4 q2 q14)))
                                       have q294 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q27 _ (@Tropic.Lin.radd q4 q27 _ _ (@Tropic.spot_intro q4 q27 18 _ 23 rfl rfl) q20 _ (Tropic.spot_intro q4 q27 19 q20 23 rfl rfl) q19 _
                                         (Tropic.spot_intro q4 q27 16 q19 23 rfl rfl) (@Tropic.Op.subRow q4 q19 q20))) _ q279
                                       have q295 := Tropic.Lin.ofZero _ _ true q21 _ (Tropic.Lin.rzPlus _ _ _ q293 _ q294)
                                       have q299 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q2 q9)) (Tropic.Op.leSub q4 q2 q9) (And.right (@And.right _ _ (@And.left _ _ h)))
                                       have q300 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (@Tropic.spot_intro q4 q27 40 _ 23 rfl rfl) q299
                                       have q304 := fun (q297 : ¬Tropic.Cmp q4 q5 q2 q9) => have q298 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q27 5 q9 23 rfl rfl) q297 :); have q301 := (Tropic.Lin.plus _ _ _ _
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q298 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 40))) q300 :); have q302 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q27 _ q2 _
                                         (@Tropic.Lin.radd q4 q27 _ _ (@Tropic.spot_intro q4 q27 40 _ 23 rfl rfl) q9 _ (Tropic.spot_intro q4 q27 5 q9 23 rfl rfl) q2 _ (Tropic.spot_intro q4 q27 24 q2 23 rfl rfl)
                                         (@Tropic.Op.subRow q4 q2 q9))) _ q301 :); (Tropic.Lin.finish q4 q27 true q2 true (Tropic.Pack.spot (Nat.pow 23 24)) (Tropic.spot_intro q4 q27 24 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 40)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24))))
                                                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 40))))) q302 0
                                                                                      (@Tropic.checked q4 q27 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 q40 q2) (Slot.t_pos (Quote.s c))) :)
                                       have q307 := fun (q305 : Tropic.Good q4 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 q40 q2) (Slot.t_pos (Quote.s c)) (Tropic.Step.of_zero q4 q2 true q305)
                                       have q308 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q27 24 q2 23 rfl rfl) _ _ (Tropic.spot_intro q4 q27 5 q9 23 rfl rfl) (Classical.byContradiction q304) q307 q33
                                       have q313 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q27 _ _ q48) _ (@Tropic.Mag.plus q4 q27 _ _ (@Tropic.Mag.marked q4 q27 _ q10 _ (@Tropic.spot_intro q4 q27 7 _ 23 rfl rfl)
                                         (@Tropic.Mag.rightMark q4 _ _ q10 (Tropic.Mag.leftMark _ _ _ _ q11))) _ (@Tropic.Mag.weak q4 q27 _ q5 q10 _ (Tropic.spot_intro q4 q27 6 q10 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q27 7 _ 23 rfl rfl)
                                         (@Tropic.Step.cost_lb q4 q10) (Tropic.Step.cmp_z _ _ _ _ q83) q33))
                                       have q314 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q27 6 q10 23 rfl rfl) q47 q8 _ q313 (@Tropic.checked q4 q27 _ 23 rfl rfl)
                                       have q315 := Tropic.spot_intro q4 q27 8 (Scale.v (d z)) 23 rfl rfl
                                       have q316 := Tropic.spot_intro q4 q27 9 (Tropic.Step.cost q4 (Scale.v (d z))) 23 rfl rfl
                                       have q317 := @Iff.mp _ (¬Tropic.Cmp q4 q31 (Scale.v (d z)) q6) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                       have q318 := Tropic.Mag.weak _ _ _ q5 _ _ q315 _ _ q316 (Tropic.Step.cost_lb q4 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q317) q33
                                       have q319 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 q27 _ _ _ (@Tropic.spot_intro q4 q27 9 _ 23 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ q11)) _ q318
                                       have q320 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q27 _ _ q48) _ q319
                                       have q321 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl) _ _ q315 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ (gaps_floorWide z)))) q8 _ q320
                                         (@Tropic.checked q4 q27 _ 23 rfl rfl)
                                       have q323 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q27 _ q5 q13 _ (Tropic.spot_intro q4 q27 0 q13 23 rfl rfl) _ _ q225 (Tropic.Step.cost_ub _ _ q235) q230 q33) _
                                         (@Tropic.Mag.weak q4 q27 _ _ _ _ q225 q6 _ (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl) (@And.left _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_link _ q5 _ _ q246 q80) (@Tropic.Mag.leftMark q4 _ _ q9 q12))
                                       have q324 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q27 _ _ (Tropic.Mag.negUnit _ _ _ q48)) _ q323
                                       have q325 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q27 0 q13 23 rfl rfl) _ q324 (@Tropic.checked q4 q27 _ 23 rfl rfl)
                                       have q326 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q27 10 z.bar 23 rfl rfl) _ _ (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl) (MeshParameters.low_bar m) (Tropic.Step.cmp_z _ _ _ _ q224) q325
                                       have q327 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q27 10 z.bar 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                         (@gaps_d z))) q8 _ q326 (@Tropic.checked q4 q27 _ 23 rfl rfl)
                                       have q329 := fun (q296 : Tropic.Cmp q4 q5 q21 q2) => have q309 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q27 _ q5 q21 _ (Tropic.spot_intro q4 q27 22 q21 23 rfl rfl) q2 _
                                         (Tropic.spot_intro q4 q27 24 q2 23 rfl rfl) q296 (@Tropic.Step.cmp_link q4 q5 q14 q21 (@Tropic.Step.promo_cmp q4 q14 q21 _ (Classical.byContradiction q274))
                                         (Tropic.Step.cmp_z _ _ _ _ q140)) q33) _ q308 :); have q310 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q27 _ q5 q14 _ (Tropic.spot_intro q4 q27 3 q14 23 rfl rfl) q21 _
                                         (Tropic.spot_intro q4 q27 22 q21 23 rfl rfl) (@Tropic.Step.promo_cmp q4 q14 q21 _ (Classical.byContradiction q274)) (Tropic.Step.cmp_z _ _ _ _ q140) q33) _ q309 :);
                                         have q311 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q27 _ _ (@Tropic.Mag.ofUnit q4 q27 _ _ q48) _ (@Tropic.Mag.plus q4 q27 _ _ q29 _ q34)) _ q310 :);
                                         have q312 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q27 3 q14 23 rfl rfl) q140 q8 _ q311 (@Tropic.checked q4 q27 _ 23 rfl rfl) :);
                                         have q322 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q312 q314) q321 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q322 q327) :)
                                       have q330 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q27 24 q2 23 rfl rfl) q329
                                       have q331 := Tropic.Lin.plus _ _ _ _ _ q295 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24))) q330
                                       have q333 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 18)) (@Tropic.Lin.ofGood q4 q27 _ q21 _ _ _ (@Tropic.spot_intro q4 q27 18 _ 23 rfl rfl) (Classical.byContradiction q150))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))) (@Tropic.Lin.ofGood q4 q27 _ q21 _ _ _ q282 q283)
                                       have q336 := fun (q291 : ¬Tropic.Promo q4 false q21 q22) => have q332 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q27 23 q22 23 rfl rfl) q291 :); have q334 := (Tropic.Lin.plus _ _ _ _
                                         (Tropic.Pack.spot (Nat.pow 23 23)) q332 _ q333 :); (Tropic.Lin.finish q4 q27 true q21 false (Tropic.Pack.spot (Nat.pow 23 22)) (Tropic.spot_intro q4 q27 22 q21 23 rfl rfl) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 22)) (Tropic.Pack.spot
                                                                                               (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                               (Nat.pow 23 23)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.spot (Nat.pow 23 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                               (Nat.pow 23 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 20)) 1)
                                                                                               (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 19)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                               (Nat.pow 23 21)) (Tropic.Pack.spot (Nat.pow 23 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))))))) (Tropic.Pack.swap
                                                                                               (Tropic.Pack.spot (Nat.pow 23 24)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 23)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18))
                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21)))))) (Tropic.Lin.plus _ _ _ _ _ q331 _ q334) 0 (@Tropic.checked q4 q27 _ 23 rfl rfl) q275 :)
                                       have q337 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q336)
                                       have q338 := @Iff.mpr _ (Tropic.Good q4 true true q22) (Tropic.Op.leSub q4 q2 q14) (Tropic.Step.sign_cover _ _ q337)
                                       have q339 := @And.intro (0 ≤ q2) _ (Classical.byContradiction q290) q338
                                       have q340 := @And.intro (0 ≤ Quote.x c) _ (Classical.byContradiction q197) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q14) (Tropic.Step.sign_cover _ _ q258))
                                       have q342 := Tropic.spot_intro q4 q27 42 (Quote.y c) 23 rfl rfl
                                       have q343 := Tropic.Lin.ofZero _ _ true (Quote.y c) _ (@Tropic.Lin.rzPlus q4 q27 _ (@Tropic.Lin.radd q4 q27 _ _ (@Tropic.spot_intro q4 q27 41 _ 23 rfl rfl) _ _ q342 q10 _
                                         (Tropic.spot_intro q4 q27 6 q10 23 rfl rfl) (@Tropic.Op.subRow q4 q10 _)) _ q53)
                                       have q344 := Tropic.Lin.ofGood _ _ _ (Quote.y c) _ _ _ (Tropic.spot_intro q4 q27 14 q17 23 rfl rfl) (Classical.byContradiction q96)
                                       have q345 := Tropic.Lin.plus _ _ _ _ _ q343 (Tropic.Pack.spot (Nat.pow 23 14)) q344
                                       have q346 := And.right (@And.right _ _ (@And.right _ _ (@And.right _ _ h)))
                                       have q347 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q10 (Quote.y c))) (Tropic.Op.leSub q4 q10 (Quote.y c)) (And.left q346)
                                       have q348 := Tropic.Lin.ofGood _ _ _ (Quote.y c) _ _ _ (@Tropic.spot_intro q4 q27 41 _ 23 rfl rfl) q347
                                       have q349 := Tropic.Lin.ofGood _ _ _ (Quote.y c) _ _ _ (Tropic.spot_intro q4 q27 13 q18 23 rfl rfl) (Classical.byContradiction q63)
                                       have q350 := Tropic.Lin.ofGood _ _ _ (Quote.y c) _ _ _ (Tropic.spot_intro q4 q27 25 q23 23 rfl rfl) (Classical.byContradiction q192)
                                       have q351 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 13)) q349 (Tropic.Pack.spot (Nat.pow 23 25)) q350
                                       have q352 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 41))) q348 _ q351
                                       have q354 := fun (q341 : ¬Tropic.Good q4 true false (Quote.y c)) => Tropic.Lin.finish q4 q27 true (Quote.y c) false (Tropic.Pack.spot (Nat.pow 23 42)) q342 (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 41)) (Tropic.Pack.spot (Nat.pow 23 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus
                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.swap
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))))) (Tropic.Pack.spot (Nat.pow 23 14)))
                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 41))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 25)))))
                                         (Tropic.Lin.plus _ _ _ _ _ q345 _ q352) 0 (@Tropic.checked q4 q27 _ 23 rfl rfl) q341
                                       have q356 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q27 _ (@Tropic.Lin.radd q4 q27 q26 _ (@Tropic.spot_intro q4 q27 43 q26 23 rfl rfl) q14 _ (Tropic.spot_intro q4 q27 3 q14 23 rfl rfl) _ _ q342
                                         (@Tropic.Op.subRow q4 _ q14))) _ (@Tropic.Lin.radd q4 q27 _ _ (@Tropic.spot_intro q4 q27 44 _ 23 rfl rfl) q25 _ (Tropic.spot_intro q4 q27 34 q25 23 rfl rfl) _ _ q342 (@Tropic.Op.subRow q4 _ q25))
                                       have q364 := fun (q359 : Tropic.Promo q4 true q14 q25) => have q360 := (Tropic.Mag.plus _ _ _ _ q172 _ (@Tropic.Mag.plus q4 q27 _ _ q176 _ (@Tropic.Mag.weak q4 q27 _ q5 q14 _
                                         (Tropic.spot_intro q4 q27 3 q14 23 rfl rfl) q25 _ (Tropic.spot_intro q4 q27 34 q25 23 rfl rfl) (@Tropic.Step.promo_cmp q4 q14 q25 _ q359) (Tropic.Step.cmp_z _ _ _ _ q140) q175)) :);
                                         have q361 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q27 3 q14 23 rfl rfl) q140 q8 _ q360 (@Tropic.checked q4 q27 _ 23 rfl rfl) :);
                                         have q362 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q361 q215) q222 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q362 q251) :)
                                       have q365 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q27 34 q25 23 rfl rfl) q364
                                       have q366 := Tropic.spot_intro q4 q27 44 (Tropic.Op.sub q4 (Quote.y c) q25) 23 rfl rfl
                                       have q367 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Quote.y c) q25)) (Tropic.Op.leSub q4 (Quote.y c) q25) (And.right q346)
                                       have q368 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 34))) q365 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 44))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q366 q367)
                                       have q370 := fun (q355 : Tropic.Good q4 true false q26) => have q357 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q4 q27 43 q26 23 rfl rfl) q355 :); have q358 := (Tropic.Lin.plus _ _ _ _ _
                                         (Tropic.Lin.ofZero _ _ true q14 _ q356) (Tropic.Pack.spot (Nat.pow 23 43)) q357 :);
                                         (Tropic.Lin.finish q4 q27 true q14 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q4 q27 3 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 43)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 42))))) (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 44)) (Tropic.Pack.spot (Nat.pow 23 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 42))))) (Tropic.Pack.spot (Nat.pow 23 43)))
                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 44))))) (Tropic.Lin.plus _ _ _ _ _ q358 _ q368) 0
                                            (@Tropic.checked q4 q27 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 q40 q14) (@And.left _ _ (@Slack_growth _))) :)
                                       have q371 := @Iff.mpr _ (Tropic.Good q4 true true q26) (Tropic.Op.leSub q4 (Quote.y c) q14) (Tropic.Step.sign_cover _ _ q370)
                                       have q372 := @And.intro (0 ≤ Quote.y c) _ (Classical.byContradiction q354) q371
                                       have q384 := Tropic.checked q4 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))))) 23 rfl rfl
                                       have q388 := fun (q1 : ¬((0 ≤ Slot.a (Quote.s c) ∧ Slot.a (Quote.s c) ≤ quoteMesh) ∧ (0 ≤ Slot.b (Quote.s c) ∧ Slot.b
                                         (Quote.s c) ≤ quoteMesh) ∧ (0 ≤ q2 ∧ q2 ≤ quoteMesh) ∧ (0 ≤ Quote.x c ∧ Quote.x c ≤ quoteMesh) ∧ 0 ≤ Quote.y c ∧ Quote.y c ≤ quoteMesh)) => have q375 := (fun (q37 : ¬Tropic.Good q4 true false
                                         (Tropic.Op.sub q4 q19 q14)) => have q287 := (@And.intro (0 ≤ Slot.b (Quote.s c)) _ (Classical.byContradiction q286) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q19 q14) (@Tropic.Step.sign_cover q4 _ q37)) :);
                                         have q373 := (And.intro q287 (And.intro q339 (And.intro q340 q372)) :); have q374 := (And.intro (@And.intro (0 ≤ Slot.a (Quote.s c)) _ q43 q276) q373 :); (q1 q374 :) :);
                                         have q376 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q4 q27 15 _ 23 rfl rfl) (Classical.byContradiction q375) :); have q377 := (Tropic.Lin.plus _ _ _ _ _
                                         (Tropic.Lin.ofZero _ _ true q14 _ q36) (Tropic.Pack.spot (Nat.pow 23 15)) q376 :); have q381 := (fun (q35 : ¬Tropic.Cmp q4 q5 q14 q9) => have q378 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                         (Tropic.spot_intro q4 q27 5 q9 23 rfl rfl) q35 :); have q379 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q378 (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 23 17))) (@Tropic.Lin.ofGood q4 q27 _ q14 _ _ _ q146 q147) :); (Tropic.Lin.finish q4 q27 true q14 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q4 q27 3 q14 23 rfl rfl)
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 23 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16)))))
                                         (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17)))))
                                         (Tropic.Lin.plus _ _ _ _ _ q377 _ q379) 0 (@Tropic.checked q4 q27 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 q40 q14) (@And.left _ _ (@Slack_growth _))) :) :);
                                         have q382 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q27 3 q14 23 rfl rfl) _ _ (Tropic.spot_intro q4 q27 5 q9 23 rfl rfl) (Classical.byContradiction q381)
                                         (Tropic.Step.cmp_z _ _ _ _ q140) q33 :); have q383 := (Tropic.Mag.plus _ _ _ _ q30 _ (Tropic.Mag.plus _ _ _ _ q34 _ q382) :); have q385 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                         (Tropic.spot_intro q4 q27 1 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q27 3 q14 23 rfl rfl) q140 q8 _ q383 q384 :); have q386 := (Tropic.Mag.joinOut _ _ _ _
                                         (Tropic.Mag.joinOut _ _ _ _ q385 q314) q321 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q386 q327) :)
                                       exact Classical.byContradiction q388)

set_option maxHeartbeats 4000000 in
theorem net_exists : ∃ q, z.Net q := by
  have e : ∃ d : Roster ⟶ᵢ Quotes, (∀ j, z.Client (d j)) ∧
      ∀ c j, z.Client c → z.seatOf c = j → z.seatOf (d j) = j := by
    have n := z.client_exists
    (suffices q0 : ∀ (capture : ℝ), ∀ (x5 : ℝ), ∀ (x6 : ℝ), ∀ (x7 : ℝ), (∃ (c : QuoteData), (c.s.b ≤ capture ∧ c.s.a⁻¹ ≤ capture ∧ c.s.t ≤ capture) ∧ x5⁻¹ ≤ c.s.t * Band.ell c.s.toBand ∧ x6 ≤ c.x ∧ c.x ≤ x7 ∧ x6 ≤ c.y ∧ c.y ≤ x7) → ∀ (x9 : ℕ), ∀ (x10 : ℕ), @Exists
       ((@Prod Bool (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2)
       (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))))))) → QuoteData) (fun
       (d : (@Prod Bool (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2)
       (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))))))) → QuoteData) =>
       @And (∀ (j : @Prod Bool (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _
       (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ
       (nat_lit 1) One.toOfNat1)))))))), ((d j).s.b ≤ capture ∧ (d j).s.a⁻¹ ≤ capture ∧ (d j).s.t ≤ capture) ∧ x5⁻¹ ≤ (d j).s.t * Band.ell (d j).s.toBand ∧ x6 ≤ (d j).x ∧ (d j).x ≤ x7 ∧ x6 ≤ (d j).y ∧ (d j).y ≤ x7)
       (∀ (c : QuoteData), ∀ (j : @Prod Bool (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin
       (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ
       (nat_lit 1) One.toOfNat1)))))))), ((c.s.b ≤ capture ∧ c.s.a⁻¹ ≤ capture ∧ c.s.t ≤ capture) ∧ x5⁻¹ ≤ c.s.t * Band.ell c.s.toBand ∧ x6 ≤ c.x ∧ c.x ≤ x7 ∧ x6 ≤ c.y ∧ c.y ≤ x7) → (@Eq (@Prod Bool (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2)
       (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin
       (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))))))) (@Prod.mk Bool (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ
       (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _
       (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))))))) (@ite Bool (∃ (k : ℕ), Stamp.m c.s x10 = Nat.cast (nat_lit 2) ^ k) (Classical.propDecidable
       (∃ (k : ℕ), Stamp.m c.s x10 = Nat.cast (nat_lit 2) ^ k)) true false) (@Prod.mk (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ
       (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _
       (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))))) (⟨⌊c.s.a * Nat.cast x9⌋₊ % (x9 ^ 2 + 1), pixel._proof_1 ⟨⟨PUnit.unit, x9⟩, c.s.a⟩⟩) (@Prod.mk (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))
       (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ
       (nat_lit 1) One.toOfNat1))))) (⟨⌊c.s.b * Nat.cast x9⌋₊ % (x9 ^ 2 + 1), pixel._proof_1 ⟨⟨PUnit.unit, x9⟩, c.s.b⟩⟩) (@Prod.mk (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin
       (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))) (⟨⌊c.s.t * Nat.cast x9⌋₊ % (x9 ^ 2 + 1), pixel._proof_1
       ⟨⟨PUnit.unit, x9⟩, c.s.t⟩⟩) (@Prod.mk (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))
       (⟨⌊c.x * Nat.cast x9⌋₊ % (x9 ^ 2 + 1), pixel._proof_1 ⟨⟨PUnit.unit, x9⟩, c.x⟩⟩) (⟨⌊c.y * Nat.cast x9⌋₊ % (x9 ^ 2 + 1), pixel._proof_1 ⟨⟨PUnit.unit, x9⟩, c.y⟩⟩)))))) j) → @Eq (@Prod Bool (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2)
       (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin
       (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))))))) (@Prod.mk Bool (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ
       (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _
       (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))))))) (@ite Bool (∃ (k : ℕ), Stamp.m (d j).s x10 = Nat.cast (nat_lit 2) ^ k) (Classical.propDecidable
       (∃ (k : ℕ), Stamp.m (d j).s x10 = Nat.cast (nat_lit 2) ^ k)) true false) (@Prod.mk (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ
       (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _
       (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))))) (⟨⌊(d j).s.a * Nat.cast x9⌋₊ % (x9 ^ 2 + 1), pixel._proof_1 ⟨⟨PUnit.unit, x9⟩, (d j).s.a⟩⟩) (@Prod.mk (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ
       (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _
       (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))))) (⟨⌊(d j).s.b * Nat.cast x9⌋₊ % (x9 ^ 2 + 1), pixel._proof_1 ⟨⟨PUnit.unit, x9⟩, (d j).s.b⟩⟩) (@Prod.mk (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ
       (nat_lit 1) One.toOfNat1))) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))))
       (⟨⌊(d j).s.t * Nat.cast x9⌋₊ % (x9 ^ 2 + 1), pixel._proof_1 ⟨⟨PUnit.unit, x9⟩, (d j).s.t⟩⟩) (@Prod.mk (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (x9 ^ 2) (@OfNat.ofNat ℕ
       (nat_lit 1) One.toOfNat1))) (⟨⌊(d j).x * Nat.cast x9⌋₊ % (x9 ^ 2 + 1), pixel._proof_1 ⟨⟨PUnit.unit, x9⟩, (d j).x⟩⟩) (⟨⌊(d j).y * Nat.cast x9⌋₊ % (x9 ^ 2 + 1), pixel._proof_1 ⟨⟨PUnit.unit, x9⟩, (d j).y⟩⟩)))))) j)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed ℝ
        let q5 := slotCap z
        let q16 := fixed QuoteData
        let q19 := fixed Stamp
        let q69 := SlackN 590000000
        let q72 := z.n
        let q73 := GermKit.U.standard Type
        let q74 := fixed Bool
        let q76 := q69 ^ 2
        have q77 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 2 q69
        let q82 := q76 + 1
        let q86 := ProdObj Raster Raster
        let q89 := ProdObj Raster q86
        let q92 := ProdObj Raster q89
        let q95 := ProdObj Raster q92
        let q102 := Arr Roster Quotes
        let q270 := std true
        let q271 := std false
        have q630 := fun (q1 : ShelfModel.Stage) => have q628 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 q5 q2) => have q626 := (fun (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q1 (Slack 590000000) q6) => have q624 := (fun
          (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 (floorWide z) q8) => have q622 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q1 (ledge z) q10) => have q62 := (fun (q12 : Quote) (q13 : Reidx q1) (q14 : ShelfModel.Sample → QuoteData)
          (q15 : Rep q13.stage q12 q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => QuoteData) q16 _ q12 _ q14 (@Transfer.Prog.models_empty q13.stage) q15 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
          (Quote.s._proof_1 q12) _ q17 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q19 _ (Quote.s q12) _ (fun i => (q14 i).s) (@Transfer.Prog.models_empty q13.stage) q18 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _
          (Slot.I._proof_1 (Quote.s q12)) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I (Quote.s q12)) _ (fun i => (q14 i).s.toBand) (@Transfer.Prog.models_empty q13.stage) q21 :);
          have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I (Quote.s q12))) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Slot.b (Quote.s q12)) _ (fun i => (q14 i).s.b)
          (@Transfer.Prog.models_empty q13.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q5 _ (fun i => q2 (q13.run i)) q24 (Rep.reidx q3 q13) :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q25 :); have q27 := (@instInvHy._proof_1 ℝ Real.instInv (Slot.a (Quote.s q12)) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I (Quote.s q12))) _ q22 :);
          have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Slot.a (Quote.s q12)) _ (fun i => (q14 i).s.a) (@Transfer.Prog.models_empty q13.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ ((Slot.a
          (Quote.s q12))⁻¹) _ (fun i => (q14 i).s.a⁻¹) (@Transfer.Prog.models_empty q13.stage) (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q29) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q5 _ (fun i => q2 (q13.run i)) q30
          (Rep.reidx q3 q13) :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 (Quote.s q12)) _ q20 :); have q34 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q4 _ (Slot.t (Quote.s q12)) _ (fun i => (q14 i).s.t) (@Transfer.Prog.models_empty q13.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q5 _ (fun i => q2 (q13.run i)) q34 (Rep.reidx q3 q13) :);
          have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q35 :); have q37 := (Transfer.tr_and _ _ _ _ q26 (Transfer.tr_and _ _ _ _ q32 q36) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ quoteMesh _
          (fun i => q6 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q7 q13) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv quoteMesh) _ q38 :);
          have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (quoteMesh⁻¹) _ (fun i => (q6 (q13.run i))⁻¹) (@Transfer.Prog.models_empty q13.stage) q39 :); have q41 := (@instMulHy._proof_1 ℝ Real.instMul (Slot.t (Quote.s q12))
          (Slot.ell (Quote.s q12)) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 (Slot.I (Quote.s q12))) _ q22 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Slot.ell (Quote.s q12)) _ (fun i => Band.ell
          (q14 i).s.toBand) q34 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Slot.mu (Quote.s q12)) _ (fun i => (q14 i).s.t * Band.ell (q14 i).s.toBand) q40 (Transfer.Prog.rep_read _ _ _ _ _ q41 _ q43) :);
          have q45 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (floorWide z) _ (fun i => q8 (q13.run i)) (@Transfer.Prog.models_empty q13.stage)
          (Rep.reidx q9 q13) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Quote.x._proof_1 q12) _ q17 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Quote.x q12) _ (fun i => (q14 i).x) q46 q47 :);
          have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Quote.y._proof_1 q12) _ q17 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Quote.y q12) _
          (fun i => (q14 i).y) q46 q50 :); have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Quote.y q12) _ (fun i => (q14 i).y)
          (@Transfer.Prog.models_empty q13.stage) q50 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (ledge z) _ (fun i => q10 (q13.run i)) q53 (Rep.reidx q11 q13) :); have q55 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Quote.x q12) _ (fun i => (q14 i).x) (@Transfer.Prog.models_empty q13.stage) q47 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _
          (ledge z) _ (fun i => q10 (q13.run i)) q56 (Rep.reidx q11 q13) :); have q58 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q57 :); have q59 := (Transfer.tr_and _ _ _ _ q58 (Transfer.tr_and _ _ _ _ q52 q55) :);
          have q60 := (Transfer.tr_and _ _ _ _ q45 (Transfer.tr_and _ _ _ _ q49 q59) :); (Transfer.tr_and (Live z (Quote.s q12)) _ _ _ q37 q60 :) :); have q63 := (@Transfer.tr_ex q1 q16 (fun i => QuoteData) (fun c => Client z c) (fun i c =>
          (c.s.b ≤ q2 i ∧ c.s.a⁻¹ ≤ q2 i ∧ c.s.t ≤ q2 i) ∧ (q6 i)⁻¹ ≤ c.s.t * Band.ell c.s.toBand ∧ q8 i ≤ c.x ∧ c.x ≤ q10 i ∧ q8 i ≤ c.y ∧ c.y ≤ q10 i) (@Transfer.tr_std q1 Type QuoteData) q62 :);
          have q621 : (∀ (q64 : Reidx q1), (∀ (i : ShelfModel.Sample), ∃ (c : QuoteData), (c.s.b ≤ q2 (q64.run i) ∧ c.s.a⁻¹ ≤ q2 (q64.run i) ∧ c.s.t ≤ q2 (q64.run i)) ∧ (q6 (q64.run i))⁻¹ ≤ c.s.t * Band.ell c.s.toBand ∧ q8
            (q64.run i) ≤ c.x ∧ c.x ≤ q10 (q64.run i) ∧ q8 (q64.run i) ≤ c.y ∧ c.y ≤ q10 (q64.run i)) → Transfer.Need q64.stage (Transfer.charge (Transfer.charge ShelfModel.Stage.first (std ℕ) q72) (std ℕ) q69)
            (∃ (x : NSA.Obj.El q102), (∀ (j : NSA.Obj.El Roster), Client z (ieval x j)) ∧ ∀ (c : Quote) (j : NSA.Obj.El Roster), Client z c → seatOf z c = j → seatOf z (ieval x j) = j)) := (fun (q64 : Reidx q1)
          (q65 : ∀ (i : ShelfModel.Sample), ∃ (c : QuoteData), (c.s.b ≤ q2 (q64.run i) ∧ c.s.a⁻¹ ≤ q2 (q64.run i) ∧ c.s.t ≤ q2 (q64.run i)) ∧ (q6 (q64.run i))⁻¹ ≤ c.s.t * Band.ell c.s.toBand ∧ q8 (q64.run i) ≤ c.x ∧ c.x ≤ q10
          (q64.run i) ∧ q8 (q64.run i) ≤ c.y ∧ c.y ≤ q10 (q64.run i)) => let q66 := (q64.stage :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ q74 _ (fun i => Bool) (@Transfer.Prog.models_empty q66)
          (@Transfer.tr_std q66 Type Bool) :); have q619 := (fun (q67 : ShelfModel.Sample → ℕ) (q68 : Rep q66 q69 q67) => have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q69 _ q67 (@Transfer.Prog.models_empty q66) q68 :);
          have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q76 _ (fun i => q67 i ^ 2 :) (@Transfer.Prog.models_empty q66) (Transfer.Prog.rep_read _ _ _ _ _ q77 _ q78) :); have q80 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q79 (@Transfer.tr_std q66 ℕ 1) :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q76 1) _ q80 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q82 _ (fun i => q67 i ^ 2 + 1 :) (@Transfer.Prog.models_empty q66) q81 :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q73 _ Raster _ (fun i => Fin (q67 i ^ 2 + 1) :) (@Transfer.Prog.models_empty q66) q84 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ q86 _ (fun i => Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) :) q85
          (@Transfer.Prog.rep_readType q66 _ _ _ _ (@Transfer.Prog.models_push q66 _ _ q73 _ _ _ _ q85 q84)) :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q87 :); have q90 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q73 _ q89 _ (fun i => Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) :) q85 q88 :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q90 :); have q93 := (Transfer.Prog.models_push _
          (fun ρ => Type) q73 _ q92 _ (fun i => Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) :) q85 q91 :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q93 :);
          have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ q95 _ (fun i => Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) :) q75 q94 :);
          have q97 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ Roster _ (fun i => Bool × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin
          (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) :) (@Transfer.Prog.models_empty q66) q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ Quotes _ (fun i => QuoteData) q98
          (@Transfer.tr_std q66 Type QuoteData) :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q99 :); have q617 := (fun (q70 : ShelfModel.Sample → ℕ) (q71 : Rep q66 q72 q70) => have q612 := (fun
          (q101 : NSA.Obj.El q102) (q103 : Reidx q66) (q104 : ((i : ShelfModel.Sample) → Bool × Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67
          (q103.run i) ^ 2 + 1) → QuoteData :)) (q105 : Rep q103.stage q101 q104) => have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ q74 _ (fun i => Bool) (@Transfer.Prog.models_empty q103.stage)
          (@Transfer.tr_std q103.stage Type Bool) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q76 _ (fun i => q67 (q103.run i) ^ 2 :) (@Transfer.Prog.models_empty q103.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ _ q77 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q69 _ _ (@Transfer.Prog.models_empty q103.stage) (@Rep.reidx q66 _ _ q69 q67 q68 q103))) :); have q108 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q107 (@Transfer.tr_std q103.stage ℕ 1) :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q76 1) _ q108 :); have q110 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ q82 _ (fun i => q67 (q103.run i) ^ 2 + 1 :) (@Transfer.Prog.models_empty q103.stage) q109 :); have q111 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q110 :);
          have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ Raster _ (fun i => Fin (q67 (q103.run i) ^ 2 + 1) :) (@Transfer.Prog.models_empty q103.stage) q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q73 _ q86 _ (fun i => Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1) :) q112 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q73 _ _ _ _ q112 q111)) :);
          have q114 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ q89 _ (fun i => Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1) × Fin
          (q67 (q103.run i) ^ 2 + 1) :) q112 q114 :); have q116 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ q92 _ (fun i => Fin (q67
          (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1) :) q112 q116 :); have q118 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q117 :);
          have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ q95 _ (fun i => Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67
          (q103.run i) ^ 2 + 1) :) q106 q118 :); have q120 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q119 :);
          have q196 : (∀ (q121 : NSA.Obj.El Roster) (q122 : Reidx q103.stage) (q123 : (i : ShelfModel.Sample) → Bool × Fin (q67 (q103.run (q122.run i)) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)) × Fin (q67 (q103.run
            (q122.run i)) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)) × Fin (q67 (q103.run (q122.run i)) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)) × Fin (q67 (q103.run (q122.run i)) ^ OfNat.ofNat
            (nat_lit 2) + OfNat.ofNat (nat_lit 1)) × Fin (q67 (q103.run (q122.run i)) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1))), Rep q122.stage (α := fun (i : ShelfModel.Sample) => Bool × Fin (q67 (q103.run
            (q122.run i)) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)) × Fin (q67 (q103.run (q122.run i)) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)) × Fin (q67 (q103.run (q122.run i)) ^ OfNat.ofNat
            (nat_lit 2) + OfNat.ofNat (nat_lit 1)) × Fin (q67 (q103.run (q122.run i)) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)) × Fin (q67 (q103.run (q122.run i)) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat
            (nat_lit 1))) q121 q123 → Transfer.Tr q122.stage (Live z (Quote.s (ieval q101 q121)) ∧ Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd
            (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) q4 (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) q4 Transfer.Prog.empty quoteMesh⁻¹)
            (Slot.mu (Quote.s (ieval q101 q121)))) ∧ Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun
            (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) q4 (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) q4 Transfer.Prog.empty (floorWide z)) (Quote.x
            (ieval q101 q121))) ∧ Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) =>
            ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) q4 (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) q4 Transfer.Prog.empty (Quote.x (ieval q101 q121))) (ledge z)) ∧ Transfer.Prog.readProp
            ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun
            (ρ : (_ : Unit) × ℝ) => ℝ) q4 (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) q4 Transfer.Prog.empty (floorWide z)) (Quote.y (ieval q101 q121))) ∧ Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun
            (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) q4
            (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) q4 Transfer.Prog.empty (Quote.y (ieval q101 q121))) (ledge z))) fun (i : ShelfModel.Sample) => (LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun
            (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q104 (q122.run i) (q123 i)).s.b) (q2 (q64.run (q103.run (q122.run i)))))) : ℝ) (Sigma.snd (β := fun
            (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q104 (q122.run i) (q123 i)).s.b) (q2 (q64.run (q103.run (q122.run i))))) : ℝ) ∧ LE.le (α := ℝ) (Sigma.snd
            (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q104 (q122.run i) (q123 i)).s.a⁻¹) (q2 (q64.run (q103.run
            (q122.run i)))))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q104 (q122.run i) (q123 i)).s.a⁻¹) (q2 (q64.run (q103.run
            (q122.run i))))) : ℝ) ∧ LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q104
            (q122.run i) (q123 i)).s.t) (q2 (q64.run (q103.run (q122.run i)))))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q104 (q122.run i)
            (q123 i)).s.t) (q2 (q64.run (q103.run (q122.run i))))) : ℝ)) ∧ LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk
            (β := fun (ρ : Unit) => ℝ) () (q6 (q64.run (q103.run (q122.run i))))⁻¹) ((q104 (q122.run i) (q123 i)).s.t * Band.ell (q104 (q122.run i) (q123 i)).s.toBand))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk
            (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q6 (q64.run (q103.run (q122.run i))))⁻¹) ((q104 (q122.run i) (q123 i)).s.t * Band.ell (q104 (q122.run i) (q123 i)).s.toBand)) : ℝ) ∧ LE.le (α := ℝ)
            (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q8 (q64.run (q103.run (q122.run i))))) (q104
            (q122.run i) (q123 i)).x)) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q8 (q64.run (q103.run (q122.run i))))) (q104 (q122.run i)
            (q123 i)).x) : ℝ) ∧ LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q104 (q122.run i)
            (q123 i)).x) (q10 (q64.run (q103.run (q122.run i)))))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q104 (q122.run i) (q123 i)).x)
            (q10 (q64.run (q103.run (q122.run i))))) : ℝ) ∧ LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun
            (ρ : Unit) => ℝ) () (q8 (q64.run (q103.run (q122.run i))))) (q104 (q122.run i) (q123 i)).y)) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) =>
            ℝ) () (q8 (q64.run (q103.run (q122.run i))))) (q104 (q122.run i) (q123 i)).y) : ℝ) ∧ LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun
            (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q104 (q122.run i) (q123 i)).y) (q10 (q64.run (q103.run (q122.run i)))))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun
            (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q104 (q122.run i) (q123 i)).y) (q10 (q64.run (q103.run (q122.run i))))) : ℝ) :) := (fun (q121 : NSA.Obj.El Roster) (q122 : Reidx q103.stage)
          (q123 : ((i : ShelfModel.Sample) → Bool × Fin (q67 (q103.run (q122.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q122.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q122.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q122.run i)) ^ 2 + 1) × Fin (q67
          (q103.run (q122.run i)) ^ 2 + 1) :)) (q124 : Rep q122.stage q121 q123) => let q125 := (ieval q101 q121 :); let q126 := (Quote.s q125 :); let q127 := (Slot.I q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q73 _ q74 _ (fun i => Bool) (@Transfer.Prog.models_empty q122.stage) (@Transfer.tr_std q122.stage Type Bool) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q69 _ (fun i => q67 (q103.run (q122.run i)))
          (@Transfer.Prog.models_empty q122.stage) (Rep.reidx (Rep.reidx q68 q103) q122) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q76 _ (fun i => q67 (q103.run (q122.run i)) ^ 2 :)
          (@Transfer.Prog.models_empty q122.stage) (Transfer.Prog.rep_read _ _ _ _ _ q77 _ q129) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q130 (@Transfer.tr_std q122.stage ℕ 1) :);
          have q132 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q76 1) _ q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q82 _ (fun i => q67 (q103.run (q122.run i)) ^ 2 + 1 :)
          (@Transfer.Prog.models_empty q122.stage) q132 :); have q134 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ Raster _ (fun i => Fin (q67 (q103.run
          (q122.run i)) ^ 2 + 1) :) (@Transfer.Prog.models_empty q122.stage) q134 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ q86 _ (fun i => Fin (q67 (q103.run (q122.run i)) ^ 2 + 1) × Fin (q67 (q103.run
          (q122.run i)) ^ 2 + 1) :) q135 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q73 _ _ _ _ q135 q134)) :); have q137 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q136 :);
          have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ q89 _ (fun i => Fin (q67 (q103.run (q122.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q122.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q122.run i)) ^ 2 + 1) :) q135 q137 :);
          have q139 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q138 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ q92 _ (fun i => Fin (q67 (q103.run (q122.run i)) ^ 2 + 1) × Fin (q67 (q103.run
          (q122.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q122.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q122.run i)) ^ 2 + 1) :) q135 q139 :); have q141 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q140 :);
          have q142 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ q95 _ (fun i => Fin (q67 (q103.run (q122.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q122.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q122.run i)) ^ 2 + 1) × Fin (q67 (q103.run
          (q122.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q122.run i)) ^ 2 + 1) :) q128 q141 :); have q143 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q142 :); have q144 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q73 _ Roster _ (fun i => Bool × Fin (q67 (q103.run (q122.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q122.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q122.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q122.run i)) ^ 2 + 1) × Fin (q67
          (q103.run (q122.run i)) ^ 2 + 1) :) (@Transfer.Prog.models_empty q122.stage) q143 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ Quotes _ (fun i => QuoteData) q144
          (@Transfer.tr_std q122.stage Type QuoteData) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q102 _ q101 _ (fun i => q104 (q122.run i)) q145 (@Rep.reidx _ q102 _ q101 q104 q105 q122) :);
          have q147 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Roster _ q121 _ q123 q146 q124 :); have q148 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Roster Quotes q101 q121) _ q147 :);
          have q149 := (Transfer.Prog.models_push _ (fun ρ => QuoteData) q16 _ q125 _ (fun i => q104 (q122.run i) (q123 i)) (@Transfer.Prog.models_empty q122.stage) q148 :); have q150 := (Transfer.Prog.rep_read _ _ _ _ _
          (Quote.s._proof_1 q125) _ q149 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q19 _ q126 _ (fun i => (q104 (q122.run i) (q123 i)).s) (@Transfer.Prog.models_empty q122.stage) q150 :);
          have q152 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 q126) _ q151 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ q127 _ (fun i => (q104 (q122.run i) (q123 i)).s.toBand)
          (@Transfer.Prog.models_empty q122.stage) q152 :); have q154 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 q127) _ q153 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Slot.b q126) _ (fun i => (q104
          (q122.run i) (q123 i)).s.b) (@Transfer.Prog.models_empty q122.stage) q154 :); have q156 := (Rep.reidx (Rep.reidx (Rep.reidx q3 q64) q103) q122 :); have q157 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q5 _ (fun i => q2
          (q64.run (q103.run (q122.run i)))) q155 q156 :); have q158 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q157 :); have q159 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 q127) _ q153 :);
          have q160 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Slot.a q126) _ (fun i => (q104 (q122.run i) (q123 i)).s.a) (@Transfer.Prog.models_empty q122.stage) q159 :); have q161 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instInvHy._proof_1 ℝ Real.instInv (Slot.a q126)) _ q160 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ ((Slot.a q126)⁻¹) _ (fun i => (q104 (q122.run i) (q123 i)).s.a⁻¹)
          (@Transfer.Prog.models_empty q122.stage) q161 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q5 _ (fun i => q2 (q64.run (q103.run (q122.run i)))) q162 q156 :); have q164 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q163 :); have q165 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 q126) _ q151 :); have q166 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Slot.t q126) _ (fun i => (q104 (q122.run i) (q123 i)).s.t)
          (@Transfer.Prog.models_empty q122.stage) q165 :); have q167 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q5 _ (fun i => q2 (q64.run (q103.run (q122.run i)))) q166 q156 :); have q168 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q167 :); have q169 := (Transfer.tr_and _ _ _ _ q158 (Transfer.tr_and _ _ _ _ q164 q168) :); have q170 := (Rep.reidx (Rep.reidx (Rep.reidx q7 q64) q103) q122 :); have q171 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q4 _ quoteMesh _ (fun i => q6 (q64.run (q103.run (q122.run i)))) (@Transfer.Prog.models_empty q122.stage) q170 :); have q172 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv quoteMesh) _ q171 :);
          have q173 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (quoteMesh⁻¹) _ (fun i => (q6 (q64.run (q103.run (q122.run i))))⁻¹) (@Transfer.Prog.models_empty q122.stage) q172 :); have q174 := (@instMulHy._proof_1 ℝ Real.instMul
          (Slot.t q126) (Slot.ell q126) :); have q175 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 q127) _ q153 :); have q176 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Slot.ell q126) _ (fun i => Band.ell (q104 (q122.run i)
          (q123 i)).s.toBand) q166 q175 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Slot.mu q126) _ (fun i => (q104 (q122.run i) (q123 i)).s.t * Band.ell (q104 (q122.run i) (q123 i)).s.toBand) q173
          (Transfer.Prog.rep_read _ _ _ _ _ q174 _ q176) :); have q178 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q177 :); have q179 := (Rep.reidx (Rep.reidx (Rep.reidx q9 q64) q103) q122 :);
          have q180 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (floorWide z) _ (fun i => q8 (q64.run (q103.run (q122.run i)))) (@Transfer.Prog.models_empty q122.stage) q179 :); have q181 := (Transfer.Prog.rep_read _ _ _ _ _
          (Quote.x._proof_1 q125) _ q149 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Quote.x q125) _ (fun i => (q104 (q122.run i) (q123 i)).x) q180 q181 :); have q183 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q182 :); have q184 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Quote.x q125) _ (fun i => (q104 (q122.run i) (q123 i)).x) (@Transfer.Prog.models_empty q122.stage) q181 :); have q185 := (Rep.reidx (Rep.reidx
          (Rep.reidx q11 q64) q103) q122 :); have q186 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (ledge z) _ (fun i => q10 (q64.run (q103.run (q122.run i)))) q184 q185 :); have q187 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q186 :); have q188 := (Transfer.Prog.rep_read _ _ _ _ _ (Quote.y._proof_1 q125) _ q149 :); have q189 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Quote.y q125) _ (fun i => (q104 (q122.run i)
          (q123 i)).y) q180 q188 :); have q190 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q189 :); have q191 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Quote.y q125) _ (fun i => (q104 (q122.run i) (q123 i)).y)
          (@Transfer.Prog.models_empty q122.stage) q188 :); have q192 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (ledge z) _ (fun i => q10 (q64.run (q103.run (q122.run i)))) q191 q185 :); have q193 := (Transfer.Prog.tr_readProp _
          (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q192 :); have q194 := (Transfer.tr_and _ _ _ _ q187 (Transfer.tr_and _ _ _ _ q190 q193) :); have q195 := (Transfer.tr_and _ _ _ _ q178 (Transfer.tr_and _ _ _ _ q183 q194) :); (Transfer.tr_and
          (Live z q126) _ _ _ q169 q195 :) :); have q197 := (Transfer.tr_all Roster _ (fun j => Client z (ieval q101 j)) (fun i j => ((q104 i j).s.b ≤ q2 (q64.run (q103.run i)) ∧ (q104 i j).s.a⁻¹ ≤ q2 (q64.run
          (q103.run i)) ∧ (q104 i j).s.t ≤ q2 (q64.run (q103.run i))) ∧ (q6 (q64.run (q103.run i)))⁻¹ ≤ (q104 i j).s.t * Band.ell (q104 i j).s.toBand ∧ q8 (q64.run (q103.run i)) ≤ (q104 i j).x ∧ (q104 i j).x ≤ q10 (q64.run
          (q103.run i)) ∧ q8 (q64.run (q103.run i)) ≤ (q104 i j).y ∧ (q104 i j).y ≤ q10 (q64.run (q103.run i))) q120 q196 :);
          have q610 : (∀ (q198 : Quote), ∀ (q199 : Reidx q103.stage), ∀ (q200 : ShelfModel.Sample → QuoteData), (Rep q199.stage q198 q200) → @Transfer.Tr q199.stage (∀ (x : NSA.Obj.El Roster), Client z q198 → seatOf z q198 = x → seatOf z
            (ieval q101 x) = x) (fun (i : ShelfModel.Sample) => ∀ (y : Bool × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run
            (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)), (((q200 i).s.b ≤ q2 (q64.run (q103.run (q199.run i))) ∧ (q200 i).s.a⁻¹ ≤ q2 (q64.run (q103.run (q199.run i))) ∧ (q200 i).s.t ≤ q2 (q64.run (q103.run
            (q199.run i)))) ∧ (q6 (q64.run (q103.run (q199.run i))))⁻¹ ≤ (q200 i).s.t * Band.ell (q200 i).s.toBand ∧ q8 (q64.run (q103.run (q199.run i))) ≤ (q200 i).x ∧ (q200 i).x ≤ q10 (q64.run (q103.run (q199.run i))) ∧ q8 (q64.run
            (q103.run (q199.run i))) ≤ (q200 i).y ∧ (q200 i).y ≤ q10 (q64.run (q103.run (q199.run i)))) → (@Eq (Bool × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run
            (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Prod.mk Bool (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67
            (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@ite Bool (∃ k, Stamp.m (q200 i).s (q70 (q103.run (q199.run i))) = Nat.cast 2 ^ k)
            (Classical.propDecidable (∃ k, Stamp.m (q200 i).s (q70 (q103.run (q199.run i))) = Nat.cast 2 ^ k)) true false) (@Prod.mk (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run
            (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Fin.mk (q67 (q103.run (q199.run i)) ^ 2 + 1) (⌊(q200 i).s.a * Nat.cast (q67 (q103.run (q199.run i)))⌋₊ % (q67
            (q103.run (q199.run i)) ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real)
            (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).s.a).2) (@Nat.cast ℝ _ ((@Sigma.mk
            (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run
            (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).s.a).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
            Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).s.a).1.2) 2) 1) (@Nat.succ_pos
            (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run
            (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).s.a).1.2) 2)))) (@Prod.mk (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67
            (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Fin.mk (q67 (q103.run (q199.run i)) ^ 2 + 1) (⌊(q200 i).s.b * Nat.cast (q67 (q103.run (q199.run i)))⌋₊ % (q67 (q103.run (q199.run i)) ^ 2 + 1))
            (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).s.b).2) (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
            (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i))))
            (q200 i).s.b).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).s.b).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun
            (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage
            (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).s.b).1.2) 2)))) (@Prod.mk (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Fin.mk (q67
            (q103.run (q199.run i)) ^ 2 + 1) (⌊(q200 i).s.t * Nat.cast (q67 (q103.run (q199.run i)))⌋₊ % (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun
            (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage
            (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).s.t).2) (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun
            (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).s.t).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk
            (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run
            (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).s.t).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
            Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).s.t).1.2) 2)))) (@Prod.mk (Fin (q67
            (q103.run (q199.run i)) ^ 2 + 1)) (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Fin.mk (q67 (q103.run (q199.run i)) ^ 2 + 1) (⌊(q200 i).x * Nat.cast (q67 (q103.run (q199.run i)))⌋₊ % (q67 (q103.run (q199.run i)) ^ 2 + 1))
            (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).x).2) (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
            (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i))))
            (q200 i).x).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).x).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun
            (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage
            (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).x).1.2) 2)))) (@Fin.mk (q67 (q103.run (q199.run i)) ^ 2 + 1) (⌊(q200 i).y * Nat.cast (q67 (q103.run (q199.run i)))⌋₊ % (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Nat.mod_lt
            (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67
            (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).y).2) (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun
            (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).y).1.2))))
            (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67
            (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).y).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
            (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i))))
            (q200 i).y).1.2) 2))))))))) y) → @Eq (Bool × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin
            (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Prod.mk Bool (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run
            (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@ite Bool (∃ k, Stamp.m (q104 (q199.run i) y).s (q70 (q103.run (q199.run i))) = Nat.cast 2 ^ k) (Classical.propDecidable (∃ k, Stamp.m (q104 (q199.run i) y).s
            (q70 (q103.run (q199.run i))) = Nat.cast 2 ^ k)) true false) (@Prod.mk (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run
            (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Fin.mk (q67 (q103.run (q199.run i)) ^ 2 + 1) (⌊(q104 (q199.run i) y).s.a * Nat.cast (q67 (q103.run (q199.run i)))⌋₊ % (q67 (q103.run (q199.run i)) ^ 2 + 1))
            (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i) y).s.a).2) (@Nat.cast ℝ _
            ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103
            (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i) y).s.a).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun
            (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage
            (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i) y).s.a).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
            (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i))))
            (q104 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i) y).s.a).1.2) 2)))) (@Prod.mk (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run
            (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Fin.mk (q67 (q103.run (q199.run i)) ^ 2 + 1) (⌊(q104 (q199.run i) y).s.b * Nat.cast (q67 (q103.run (q199.run i)))⌋₊ % (q67 (q103.run (q199.run i)) ^ 2 + 1))
            (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i) y).s.b).2) (@Nat.cast ℝ _
            ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103
            (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i) y).s.b).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun
            (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage
            (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i) y).s.b).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
            (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i))))
            (q104 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i) y).s.b).1.2) 2)))) (@Prod.mk (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1))
            (@Fin.mk (q67 (q103.run (q199.run i)) ^ 2 + 1) (⌊(q104 (q199.run i) y).s.t * Nat.cast (q67 (q103.run (q199.run i)))⌋₊ % (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk
            (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run
            (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i) y).s.t).2) (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
            (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i))))
            (q104 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i) y).s.t).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun
            (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run
            (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i) y).s.t).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real)
            (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run (@Reidx.stage
            (@Reidx.stage q1 q64) q103) q199 i) y).s.t).1.2) 2)))) (@Prod.mk (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Fin.mk (q67 (q103.run (q199.run i)) ^ 2 + 1) (⌊(q104
            (q199.run i) y).x * Nat.cast (q67 (q103.run (q199.run i)))⌋₊ % (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
            (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i))))
            (q104 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i) y).x).2) (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real)
            (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run (@Reidx.stage
            (@Reidx.stage q1 q64) q103) q199 i) y).x).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real)
            (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run (@Reidx.stage
            (@Reidx.stage q1 q64) q103) q199 i) y).x).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real)
            (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run (@Reidx.stage
            (@Reidx.stage q1 q64) q103) q199 i) y).x).1.2) 2)))) (@Fin.mk (q67 (q103.run (q199.run i)) ^ 2 + 1) (⌊(q104 (q199.run i) y).y * Nat.cast (q67 (q103.run (q199.run i)))⌋₊ % (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Nat.mod_lt
            (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67
            (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i) y).y).2) (@Nat.cast ℝ _ ((@Sigma.mk
            (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run
            (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i) y).y).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
            Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage
            (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i) y).y).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
            (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i))))
            (q104 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i) y).y).1.2) 2))))))))) y) :) := (fun (q198 : Quote) (q199 : Reidx q103.stage) (q200 : ShelfModel.Sample → QuoteData) (q201 : Rep q199.stage q198 q200) =>
          have q202 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ q74 _ (fun i => Bool) (@Transfer.Prog.models_empty q199.stage) (@Transfer.tr_std q199.stage Type Bool) :); have q203 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q76 _ (fun i => q67 (q103.run (q199.run i)) ^ 2 :) (@Transfer.Prog.models_empty q199.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q77 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q69 _ _
          (@Transfer.Prog.models_empty q199.stage) (@Rep.reidx _ _ _ q69 _ (Rep.reidx q68 q103) q199))) :); have q204 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q203 (@Transfer.tr_std q199.stage ℕ 1) :);
          have q205 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q76 1) _ q204 :); have q206 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q82 _ (fun i => q67 (q103.run (q199.run i)) ^ 2 + 1 :)
          (@Transfer.Prog.models_empty q199.stage) q205 :); have q207 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q206 :); have q208 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ Raster _ (fun i => Fin (q67 (q103.run
          (q199.run i)) ^ 2 + 1) :) (@Transfer.Prog.models_empty q199.stage) q207 :); have q209 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ q86 _ (fun i => Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run
          (q199.run i)) ^ 2 + 1) :) q208 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q73 _ _ _ _ q208 q207)) :); have q210 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q209 :);
          have q211 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ q89 _ (fun i => Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) :) q208 q210 :);
          have q212 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q211 :); have q213 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ q92 _ (fun i => Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run
          (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) :) q208 q212 :); have q214 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q213 :);
          have q215 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ q95 _ (fun i => Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run
          (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) :) q202 q214 :); have q216 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q215 :); have q229 := (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q64) q103) q199 :); let q232 := (Slot.a (Quote.s q198) :); let q240 := (Slot.t (Quote.s q198) :); have q247 := (@instMulHy._proof_1 ℝ Real.instMul q240 (Slot.ell (Quote.s q198)) :); have q253 := (Rep.reidx (Rep.reidx
          (Rep.reidx q9 q64) q103) q199 :); have q258 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q64) q103) q199 :); let q272 := (@ite (NSA.Obj.El q74) (Dyad z (Quote.s q198)) (Classical.propDecidable (Dyad z (Quote.s q198))) q270 q271 :);
          let q273 := (ipair (pixel (Quote.x q198)) (pixel (Quote.y q198)) :); let q274 := (ipair (pixel q240) q273 :); let q275 := (ipair (pixel (Slot.b (Quote.s q198))) q274 :); let q276 := (ipair (pixel q232) q275 :);
          have q293 := (@ite_internal q74 (Dyad z (Quote.s q198)) (Classical.propDecidable (Dyad z (Quote.s q198))) q270 q271 :); have q294 := (@icond._proof_1 q74 (truthData (Dyad z (Quote.s q198))) q270 q271 :); have q330 := (fun
          (q313 : ShelfModel.Stage) => have q328 := (fun (q314 : ShelfModel.Sample → ℕ) (q315 : Rep q313 q69 q314) => have q318 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q76 _ (fun i => q314 i ^ 2 :)
          (@Transfer.Prog.models_empty q313) (@Transfer.Prog.rep_read q313 _ _ _ _ _ q77 _ (@Transfer.Prog.models_push q313 (PUnit.{1}) _ _ _ q69 _ q314 (@Transfer.Prog.models_empty q313) q315)) :); have q319 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q318 (@Transfer.tr_std q313 ℕ 1) :); have q320 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q76 1) _ q319 :); have q321 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ q82 _ (fun i => q314 i ^ 2 + 1 :) (@Transfer.Prog.models_empty q313) q320 :); have q322 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q321 :); have q323 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q69 _ q314 (@Transfer.Prog.models_empty q313) q315 :); have q326 := (fun (q316 : ShelfModel.Sample → ℝ) (q317 : Rep q313 q232 q316) => have q324 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q4 _ q232 _ q316 q323 q317 :); have q325 := (Transfer.Prog.fits _ ((fun ρ => Fin (ρ.1.2 ^ 2 + 1) : ((_ : (_ : PUnit.{1}) × ℕ) × ℝ → Type)) :) ((fun ρ =>
          ⟨⌊ρ.2 * Nat.cast ρ.1.2⌋₊ % (ρ.1.2 ^ 2 + 1), Nat.mod_lt ⌊ρ.2 * Nat.cast ρ.1.2⌋₊ (Nat.succ_pos (ρ.1.2 ^ 2))⟩ : ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) → Fin (ρ.1.2 ^ 2 + 1) :)) :) _ Raster _ q324 q322 :);
          (Transfer.doneBase q313 _ q325 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q313 Type ℝ) q326 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q313 Type ℕ) q328 :) :);
          have q333 := (@ipair._proof_1 Raster q89 (pixel (Slot.b (Quote.s q198))) q274 :); have q351 := (fun (q334 : ShelfModel.Stage) => have q349 := (fun (q335 : ShelfModel.Sample → ℕ) (q336 : Rep q334 q69 q335) =>
          have q339 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q76 _ (fun i => q335 i ^ 2 :) (@Transfer.Prog.models_empty q334) (@Transfer.Prog.rep_read q334 _ _ _ _ _ q77 _ (@Transfer.Prog.models_push q334
          (PUnit.{1}) _ _ _ q69 _ q335 (@Transfer.Prog.models_empty q334) q336)) :); have q340 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q339 (@Transfer.tr_std q334 ℕ 1) :);
          have q341 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q76 1) _ q340 :); have q342 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q82 _ (fun i => q335 i ^ 2 + 1 :)
          (@Transfer.Prog.models_empty q334) q341 :); have q343 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q342 :); have q344 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q69 _ q335
          (@Transfer.Prog.models_empty q334) q336 :); have q347 := (fun (q337 : ShelfModel.Sample → ℝ) (q338 : Rep q334 (Slot.b (Quote.s q198)) q337) => have q345 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Slot.b
          (Quote.s q198)) _ q337 q344 q338 :); have q346 := (Transfer.Prog.fits _ ((fun ρ => Fin (ρ.1.2 ^ 2 + 1) : ((_ : (_ : PUnit.{1}) × ℕ) × ℝ → Type)) :) ((fun ρ =>
          ⟨⌊ρ.2 * Nat.cast ρ.1.2⌋₊ % (ρ.1.2 ^ 2 + 1), Nat.mod_lt ⌊ρ.2 * Nat.cast ρ.1.2⌋₊ (Nat.succ_pos (ρ.1.2 ^ 2))⟩ : ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) → Fin (ρ.1.2 ^ 2 + 1) :)) :) _ Raster _ q345 q343 :);
          (Transfer.doneBase q334 _ q346 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q334 Type ℝ) q347 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q334 Type ℕ) q349 :) :); have q371 := (fun
          (q354 : ShelfModel.Stage) => have q369 := (fun (q355 : ShelfModel.Sample → ℕ) (q356 : Rep q354 q69 q355) => have q359 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q76 _ (fun i => q355 i ^ 2 :)
          (@Transfer.Prog.models_empty q354) (@Transfer.Prog.rep_read q354 _ _ _ _ _ q77 _ (@Transfer.Prog.models_push q354 (PUnit.{1}) _ _ _ q69 _ q355 (@Transfer.Prog.models_empty q354) q356)) :); have q360 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q359 (@Transfer.tr_std q354 ℕ 1) :); have q361 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q76 1) _ q360 :); have q362 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ q82 _ (fun i => q355 i ^ 2 + 1 :) (@Transfer.Prog.models_empty q354) q361 :); have q363 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q362 :); have q364 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q69 _ q355 (@Transfer.Prog.models_empty q354) q356 :); have q367 := (fun (q357 : ShelfModel.Sample → ℝ) (q358 : Rep q354 q240 q357) => have q365 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q4 _ q240 _ q357 q364 q358 :); have q366 := (Transfer.Prog.fits _ ((fun ρ => Fin (ρ.1.2 ^ 2 + 1) : ((_ : (_ : PUnit.{1}) × ℕ) × ℝ → Type)) :) ((fun ρ =>
          ⟨⌊ρ.2 * Nat.cast ρ.1.2⌋₊ % (ρ.1.2 ^ 2 + 1), Nat.mod_lt ⌊ρ.2 * Nat.cast ρ.1.2⌋₊ (Nat.succ_pos (ρ.1.2 ^ 2))⟩ : ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) → Fin (ρ.1.2 ^ 2 + 1) :)) :) _ Raster _ q365 q363 :);
          (Transfer.doneBase q354 _ q366 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q354 Type ℝ) q367 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q354 Type ℕ) q369 :) :);
          have q374 := (@ipair._proof_1 Raster Raster (pixel (Quote.x q198)) (pixel (Quote.y q198)) :); have q392 := (fun (q375 : ShelfModel.Stage) => have q390 := (fun (q376 : ShelfModel.Sample → ℕ) (q377 : Rep q375 q69 q376) =>
          have q380 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q76 _ (fun i => q376 i ^ 2 :) (@Transfer.Prog.models_empty q375) (@Transfer.Prog.rep_read q375 _ _ _ _ _ q77 _ (@Transfer.Prog.models_push q375
          (PUnit.{1}) _ _ _ q69 _ q376 (@Transfer.Prog.models_empty q375) q377)) :); have q381 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q380 (@Transfer.tr_std q375 ℕ 1) :);
          have q382 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q76 1) _ q381 :); have q383 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q82 _ (fun i => q376 i ^ 2 + 1 :)
          (@Transfer.Prog.models_empty q375) q382 :); have q384 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q383 :); have q385 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q69 _ q376
          (@Transfer.Prog.models_empty q375) q377 :); have q388 := (fun (q378 : ShelfModel.Sample → ℝ) (q379 : Rep q375 (Quote.x q198) q378) => have q386 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Quote.x q198) _ q378 q385 q379 :);
          have q387 := (Transfer.Prog.fits _ ((fun ρ => Fin (ρ.1.2 ^ 2 + 1) : ((_ : (_ : PUnit.{1}) × ℕ) × ℝ → Type)) :) ((fun ρ => ⟨⌊ρ.2 * Nat.cast ρ.1.2⌋₊ % (ρ.1.2 ^ 2 + 1), Nat.mod_lt ⌊ρ.2 * Nat.cast ρ.1.2⌋₊ (Nat.succ_pos
          (ρ.1.2 ^ 2))⟩ : ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) → Fin (ρ.1.2 ^ 2 + 1) :)) :) _ Raster _ q386 q384 :); (Transfer.doneBase q375 _ q387 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q375 Type ℝ) q388 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q375 Type ℕ) q390 :) :); have q413 := (fun (q396 : ShelfModel.Stage) => have q411 := (fun (q397 : ShelfModel.Sample → ℕ) (q398 : Rep q396 q69 q397) =>
          have q401 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q76 _ (fun i => q397 i ^ 2 :) (@Transfer.Prog.models_empty q396) (@Transfer.Prog.rep_read q396 _ _ _ _ _ q77 _ (@Transfer.Prog.models_push q396
          (PUnit.{1}) _ _ _ q69 _ q397 (@Transfer.Prog.models_empty q396) q398)) :); have q402 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q401 (@Transfer.tr_std q396 ℕ 1) :);
          have q403 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q76 1) _ q402 :); have q404 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q82 _ (fun i => q397 i ^ 2 + 1 :)
          (@Transfer.Prog.models_empty q396) q403 :); have q405 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q404 :); have q406 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q69 _ q397
          (@Transfer.Prog.models_empty q396) q398 :); have q409 := (fun (q399 : ShelfModel.Sample → ℝ) (q400 : Rep q396 (Quote.y q198) q399) => have q407 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Quote.y q198) _ q399 q406 q400 :);
          have q408 := (Transfer.Prog.fits _ ((fun ρ => Fin (ρ.1.2 ^ 2 + 1) : ((_ : (_ : PUnit.{1}) × ℕ) × ℝ → Type)) :) ((fun ρ => ⟨⌊ρ.2 * Nat.cast ρ.1.2⌋₊ % (ρ.1.2 ^ 2 + 1), Nat.mod_lt ⌊ρ.2 * Nat.cast ρ.1.2⌋₊ (Nat.succ_pos
          (ρ.1.2 ^ 2))⟩ : ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) → Fin (ρ.1.2 ^ 2 + 1) :)) :) _ Raster _ q407 q405 :); (Transfer.doneBase q396 _ q408 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q396 Type ℝ) q409 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q396 Type ℕ) q411 :) :); have q608 := (fun (q217 : NSA.Obj.El Roster) (q218 : Reidx q199.stage) (q219 : ((i : ShelfModel.Sample) → Bool × Fin (q67 (q103.run (q199.run
          (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run
          (q218.run i))) ^ 2 + 1) :)) => let q221 := (q218.stage :); fun (q220 : Rep q221 q217 q219) => have q222 := (Transfer.Prog.models_push _ (fun ρ => QuoteData) q16 _ q198 _ (fun i => q200 (q218.run i))
          (@Transfer.Prog.models_empty q221) (Rep.reidx q201 q218) :); have q223 := (Transfer.Prog.rep_read _ _ _ _ _ (Quote.s._proof_1 q198) _ q222 :); have q224 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q19 _ (Quote.s q198) _
          (fun i => (q200 (q218.run i)).s) (@Transfer.Prog.models_empty q221) q223 :); have q225 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 (Quote.s q198)) _ q224 :); have q226 := (Transfer.Prog.models_push _ (fun ρ => Band)
          (fixed Band) _ (Slot.I (Quote.s q198)) _ (fun i => (q200 (q218.run i)).s.toBand) (@Transfer.Prog.models_empty q221) q225 :); have q227 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I (Quote.s q198))) _ q226 :);
          have q228 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Slot.b (Quote.s q198)) _ (fun i => (q200 (q218.run i)).s.b) (@Transfer.Prog.models_empty q221) q227 :); have q230 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q5 _
          (fun i => q2 (q64.run (q103.run (q199.run (q218.run i))))) q228 (Rep.reidx q229 q218) :); have q231 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q230 :); have q233 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1
          (Slot.I (Quote.s q198))) _ q226 :); have q234 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q232 _ (fun i => (q200 (q218.run i)).s.a) (@Transfer.Prog.models_empty q221) q233 :); have q235 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instInvHy._proof_1 ℝ Real.instInv q232) _ q234 :); have q236 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q232⁻¹) _ (fun i => (q200 (q218.run i)).s.a⁻¹) (@Transfer.Prog.models_empty q221) q235 :);
          have q237 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q5 _ (fun i => q2 (q64.run (q103.run (q199.run (q218.run i))))) q236 (Rep.reidx q229 q218) :); have q238 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q237 :); have q239 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 (Quote.s q198)) _ q224 :); have q241 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q240 _ (fun i => (q200 (q218.run i)).s.t)
          (@Transfer.Prog.models_empty q221) q239 :); have q242 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q5 _ (fun i => q2 (q64.run (q103.run (q199.run (q218.run i))))) q241 (Rep.reidx q229 q218) :);
          have q243 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q242 :); have q244 := (Transfer.tr_and _ _ _ _ q231 (Transfer.tr_and _ _ _ _ q238 q243) :); have q245 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instInvHy._proof_1 ℝ Real.instInv quoteMesh) _ (@Transfer.Prog.models_push q221 (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q221) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx
          (Rep.reidx q7 q64) q103) q199) q218)) :); have q246 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (quoteMesh⁻¹) _ (fun i => (q6 (q64.run (q103.run (q199.run (q218.run i)))))⁻¹) (@Transfer.Prog.models_empty q221) q245 :);
          have q248 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 (Slot.I (Quote.s q198))) _ q226 :); have q249 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Slot.ell (Quote.s q198)) _ (fun i => Band.ell (q200
          (q218.run i)).s.toBand) q241 q248 :); have q250 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Slot.mu (Quote.s q198)) _ (fun i => (q200 (q218.run i)).s.t * Band.ell (q200 (q218.run i)).s.toBand) q246
          (Transfer.Prog.rep_read _ _ _ _ _ q247 _ q249) :); have q251 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q250 :); have q252 := (Transfer.Prog.rep_read _ _ _ _ _ (Quote.x._proof_1 q198) _ q222 :);
          have q254 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (floorWide z) _ (fun i => q8 (q64.run (q103.run (q199.run (q218.run i))))) (@Transfer.Prog.models_empty q221) (Rep.reidx q253 q218) :);
          have q255 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Quote.x q198) _ (fun i => (q200 (q218.run i)).x) q254 q252 :); have q256 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q255 :);
          have q257 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Quote.x q198) _ (fun i => (q200 (q218.run i)).x) (@Transfer.Prog.models_empty q221) q252 :); have q259 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (ledge z) _
          (fun i => q10 (q64.run (q103.run (q199.run (q218.run i))))) q257 (Rep.reidx q258 q218) :); have q260 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q259 :); have q261 := (Transfer.Prog.rep_read _ _ _ _ _
          (Quote.y._proof_1 q198) _ q222 :); have q262 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Quote.y q198) _ (fun i => (q200 (q218.run i)).y) q254 q261 :); have q263 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q262 :); have q264 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Quote.y q198) _ (fun i => (q200 (q218.run i)).y) (@Transfer.Prog.models_empty q221) q261 :); have q265 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q4 _ (ledge z) _ (fun i => q10 (q64.run (q103.run (q199.run (q218.run i))))) q264 (Rep.reidx q258 q218) :); have q266 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q265 :);
          have q267 := (Transfer.tr_and _ _ _ _ q260 (Transfer.tr_and _ _ _ _ q263 q266) :); have q268 := (Transfer.tr_and _ _ _ _ q251 (Transfer.tr_and _ _ _ _ q256 q267) :); have q269 := (Transfer.tr_and (Live z
          (Quote.s q198)) _ _ _ q244 q268 :); have q277 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ q74 _ (fun i => Bool) (@Transfer.Prog.models_empty q221) (@Transfer.tr_std q221 Type Bool) :); have q278 := (Rep.reidx (Rep.reidx
          (Rep.reidx q68 q103) q199) q218 :); have q279 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q69 _ (fun i => q67 (q103.run (q199.run (q218.run i)))) (@Transfer.Prog.models_empty q221) q278 :);
          have q280 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q76 _ (fun i => q67 (q103.run (q199.run (q218.run i))) ^ 2 :) (@Transfer.Prog.models_empty q221) (Transfer.Prog.rep_read _ _ _ _ _ q77 _ q279) :);
          have q281 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q280 (@Transfer.tr_std q221 ℕ 1) :); have q282 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q76 1) _ q281 :);
          have q283 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q82 _ (fun i => q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1 :) (@Transfer.Prog.models_empty q221) q282 :); have q284 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q283 :); have q285 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ Raster _ (fun i => Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) :) (@Transfer.Prog.models_empty q221) q284 :);
          have q286 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ q86 _ (fun i => Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) :) q285
          (@Transfer.Prog.rep_readType q221 _ _ _ _ (@Transfer.Prog.models_push q221 _ _ q73 _ _ _ _ q285 q284)) :); have q287 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q286 :); have q288 := (Transfer.Prog.models_push _
          (fun ρ => Type) q73 _ q89 _ (fun i => Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) :) q285 q287 :);
          have q289 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q288 :); have q290 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ q92 _ (fun i => Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67
          (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) :) q285 q289 :); have q291 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q290 :); have q292 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ q95 _ (fun i => Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67
          (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) :) q277 q291 :); have q300 := (Rep.reidx (Rep.reidx
          (Rep.reidx q71 q103) q199) q218 :); have q305 := (fun (q295 : NSA.Obj.El (fixed ℕ)) (q296 : Reidx q221) (q297 : ShelfModel.Sample → ℕ) (q298 : Rep q296.stage q295 q297) => have q299 := (Transfer.Prog.models_push _ (fun ρ =>
          Stamp) q19 _ (Quote.s q198) _ (fun i => (q200 (q218.run (q296.run i))).s) (@Transfer.Prog.models_empty q296.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q19 (Quote.s._proof_1 q198) _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ q16 _ q198 _ _ (@Transfer.Prog.models_empty q296.stage) (@Rep.reidx q221 q16 _ q198 _ (Rep.reidx q201 q218) q296))) :); have q301 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q72 _ (fun i => q70 (q103.run
          (q199.run (q218.run (q296.run i))))) q299 (Rep.reidx q300 q296) :); have q302 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1 (Quote.s q198) q72) _ q301 :); have q303 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q295) _ (@Transfer.Prog.models_push _ _ _ _ _ q295 _ q297 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q296.stage) (@Transfer.tr_std _ ℕ _)) q298) :);
          (Transfer.tr_eq _ _ (Slot.m (Quote.s q198) q72) _ _ _ q302 q303 :) :); have q306 := (Transfer.tr_ex _ _ ((fun k => Slot.m (Quote.s q198) q72 = 2 ^ k : (NSA.Obj.El (fixed ℕ) → Prop)) :) (fun i k => Stamp.m (q200 (q218.run i)).s
          (q70 (q103.run (q199.run (q218.run i)))) = Nat.cast 2 ^ k :) (@Transfer.tr_std q221 Type ℕ) q305 :); have q307 := (Transfer.rep_truthData (Dyad z (Quote.s q198)) _ q306 :); have q308 := (Transfer.Prog.models_push _ (fun ρ => Prop)
          (fixed Prop) _ (truthData (Dyad z (Quote.s q198))) _ (fun i => ∃ k, Stamp.m (q200 (q218.run i)).s (q70 (q103.run (q199.run (q218.run i)))) = Nat.cast 2 ^ k :) q277 q307 :); have q309 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2) q74 _ q270 _ (fun i => true) q308 (@Transfer.tr_std q221 Bool true) :); have q310 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q74 _ q271 _ (fun i => false) q309 (@Transfer.tr_std q221 Bool false) :);
          have q311 := (Transfer.rep_rewrite _ _ _ q293 _ _ (Transfer.Prog.rep_read _ _ _ _ _ q294 _ q310) :); have q312 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q74 _ q272 _ (fun (i : ShelfModel.Sample) => @ite Bool (∃ k, Stamp.m
          (q200 (q218.run i)).s (q70 (q103.run (q199.run (q218.run i)))) = Nat.cast 2 ^ k) (Classical.propDecidable (∃ k, Stamp.m (q200 (q218.run i)).s (q70 (q103.run (q199.run (q218.run i)))) = Nat.cast 2 ^ k)) true false :) q292 q311 :);
          have q331 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q330) _ (@Transfer.Prog.models_push q221 _ _ q4 _ q232 _ _ q279 q233) :); have q332 := (@Transfer.Prog.models_push q221 ((_ : (_ : PUnit.{1}) × Type) × Type)
          (fun ρ => ρ.1.2) Raster (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q73 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q73 Transfer.Prog.empty Raster) q92) (pixel q232) ((fun i => ⟨⟨PUnit.unit, Fin (q67 (q103.run
          (q199.run (q218.run i))) ^ 2 + 1)⟩, Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run
          (q218.run i))) ^ 2 + 1)⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) ((fun (i : ShelfModel.Sample) => ⟨⌊(q200 (q218.run i)).s.a * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run
          (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run
          (q218.run i))))) (q200 (q218.run i)).s.a).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200
          (q218.run i)).s.a).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200
          (q218.run i)).s.a).1.2 (OfNat.ofNat (nat_lit 2))))⟩ : ((i : ShelfModel.Sample) → Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) :)) :) q290 q331 :); have q352 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q351) _ (@Transfer.Prog.models_push q221 _ _ q4 _ _ _ _ q279 q227) :); have q353 := (@Transfer.Prog.models_push q221 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Raster (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q73 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q73 Transfer.Prog.empty Raster) q89) (pixel (Slot.b (Quote.s q198))) ((fun i => ⟨⟨PUnit.unit, Fin (q67 (q103.run (q199.run
          (q218.run i))) ^ 2 + 1)⟩, Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run
          (q218.run i))) ^ 2 + 1)⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) ((fun (i : ShelfModel.Sample) => ⟨⌊(q200 (q218.run i)).s.b * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run
          (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run
          (q218.run i))))) (q200 (q218.run i)).s.b).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200
          (q218.run i)).s.b).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200
          (q218.run i)).s.b).1.2 (OfNat.ofNat (nat_lit 2))))⟩ : ((i : ShelfModel.Sample) → Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) :)) :) q288 q352 :); have q372 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q371) _ (@Transfer.Prog.models_push q221 _ _ q4 _ q240 _ _ q279 q239) :); have q373 := (@Transfer.Prog.models_push q221 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Raster (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q73 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q73 Transfer.Prog.empty Raster) q86) (pixel q240) ((fun i => ⟨⟨PUnit.unit, Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1)⟩, Fin (q67
          (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1)⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) ((fun (i : ShelfModel.Sample) => ⟨⌊(q200
          (q218.run i)).s.t * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun
          (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).s.t).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk
          (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).s.t).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun
          (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).s.t).1.2 (OfNat.ofNat (nat_lit 2))))⟩ : ((i : ShelfModel.Sample) → Fin (q67 (q103.run (q199.run
          (q218.run i))) ^ 2 + 1) :)) :) q286 q372 :); have q393 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q392) _ (@Transfer.Prog.models_push q221 _ _ q4 _ _ _ _ q279 q252) :); have q394 := (Transfer.Prog.models_push _
          (fun ρ => Type) q73 _ Raster _ (fun i => Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) :) q285 q284 :); have q395 := (@Transfer.Prog.models_push q221 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Raster
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q73 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q73 Transfer.Prog.empty Raster) Raster) (pixel (Quote.x q198)) ((fun i => ⟨⟨PUnit.unit, Fin (q67 (q103.run (q199.run
          (q218.run i))) ^ 2 + 1)⟩, Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1)⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) ((fun (i : ShelfModel.Sample) => ⟨⌊(q200 (q218.run i)).x * Nat.cast (q67 (q103.run
          (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun
          (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).x).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run
          (q199.run (q218.run i))))) (q200 (q218.run i)).x).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run
          (q218.run i))))) (q200 (q218.run i)).x).1.2 (OfNat.ofNat (nat_lit 2))))⟩ : ((i : ShelfModel.Sample) → Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) :)) :) q394 q393 :); have q414 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q413) _ (@Transfer.Prog.models_push q221 _ _ q4 _ _ _ _ q279 q261) :); have q415 := (@Transfer.Prog.models_push q221 ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) Raster
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Raster (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q73 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q73 Transfer.Prog.empty Raster) Raster) (pixel (Quote.x q198))) (pixel (Quote.y q198)) (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2) (Sigma.mk (β := fun
          (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (Fin (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)))) (Fin (q67 (q103.run (q199.run
          (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)))) ⟨⌊(q200 (q218.run i)).x * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat
          (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).x).2 (Nat.cast
          (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).x).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun
          (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).x).1.2 (OfNat.ofNat (nat_lit 2))))⟩ :) ((fun (i : ShelfModel.Sample) => ⟨⌊(q200
          (q218.run i)).y * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun
          (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).y).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk
          (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).y).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun
          (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).y).1.2 (OfNat.ofNat (nat_lit 2))))⟩ : ((i : ShelfModel.Sample) → Fin (q67 (q103.run (q199.run
          (q218.run i))) ^ 2 + 1) :)) :) q395 q414 :); have q416 := (@Transfer.Prog.models_push q221 ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q86 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
          (fun ρ => ρ.1.2) Raster (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q73 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q73 Transfer.Prog.empty Raster) q86) (pixel q240)) q273 (fun (i : ShelfModel.Sample) =>
          Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (Fin (q67 (q103.run (q199.run
          (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)))) (Fin (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat
          (nat_lit 2) + OfNat.ofNat (nat_lit 1)))) ⟨⌊(q200 (q218.run i)).s.t * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat
          (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).s.t).2 (Nat.cast
          (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).s.t).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk
          (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).s.t).1.2 (OfNat.ofNat (nat_lit 2))))⟩ :) ((fun (i : ShelfModel.Sample) =>
          (⟨⌊(q200 (q218.run i)).x * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun
          (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).x).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk
          (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).x).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun
          (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).x).1.2 (OfNat.ofNat (nat_lit 2))))⟩, ⟨⌊(q200 (q218.run i)).y * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run
          (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run
          (q199.run (q218.run i))))) (q200 (q218.run i)).y).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200
          (q218.run i)).y).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200
          (q218.run i)).y).1.2 (OfNat.ofNat (nat_lit 2))))⟩) : ((i : ShelfModel.Sample) → Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) :)) :) q373
          (Transfer.Prog.rep_read _ _ _ _ _ q374 _ q415) :); have q417 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Raster q86 (pixel q240) q273) _ q416 :); have q418 := (@Transfer.Prog.models_push q221
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q89 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Raster (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q73
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q73 Transfer.Prog.empty Raster) q89) (pixel (Slot.b (Quote.s q198)))) q274 (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2)
          (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (Fin (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)))) (Fin (q67
          (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)) × Fin (q67 (q103.run (q199.run
          (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)))) ⟨⌊(q200 (q218.run i)).s.b * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat
          (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200
          (q218.run i)).s.b).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).s.b).1.2)⌋₊ (Nat.succ_pos
          (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).s.b).1.2 (OfNat.ofNat (nat_lit 2))))⟩ :)
          ((fun (i : ShelfModel.Sample) => (⟨⌊(q200 (q218.run i)).s.t * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat
          (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).s.t).2 (Nat.cast
          (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).s.t).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk
          (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).s.t).1.2 (OfNat.ofNat (nat_lit 2))))⟩, ⟨⌊(q200 (q218.run i)).x * Nat.cast
          (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ)
          (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).x).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
          ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).x).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67
          (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).x).1.2 (OfNat.ofNat (nat_lit 2))))⟩, ⟨⌊(q200 (q218.run i)).y * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat
          (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200
          (q218.run i)).y).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).y).1.2)⌋₊ (Nat.succ_pos (HPow.hPow
          (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).y).1.2 (OfNat.ofNat
          (nat_lit 2))))⟩) : ((i : ShelfModel.Sample) → Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) :)) :) q353 q417 :);
          have q419 := (@Transfer.Prog.models_push q221 ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q92 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Raster (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q73 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q73 Transfer.Prog.empty Raster) q92) (pixel q232)) q275 (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun
          (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (Fin (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat
          (nat_lit 2) + OfNat.ofNat (nat_lit 1)))) (Fin (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat
          (nat_lit 1)) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)))) ⟨⌊(q200
          (q218.run i)).s.a * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun
          (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).s.a).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk
          (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).s.a).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun
          (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).s.a).1.2 (OfNat.ofNat (nat_lit 2))))⟩ :) ((fun (i : ShelfModel.Sample) => (⟨⌊(q200 (q218.run i)).s.b * Nat.cast (q67 (q103.run
          (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun
          (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).s.b).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67
          (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).s.b).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run
          (q199.run (q218.run i))))) (q200 (q218.run i)).s.b).1.2 (OfNat.ofNat (nat_lit 2))))⟩, ⟨⌊(q200 (q218.run i)).s.t * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat
          (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200
          (q218.run i)).s.t).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).s.t).1.2)⌋₊ (Nat.succ_pos
          (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).s.t).1.2 (OfNat.ofNat
          (nat_lit 2))))⟩, ⟨⌊(q200 (q218.run i)).x * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ)
          (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).x).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) =>
          ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).x).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk
          (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).x).1.2 (OfNat.ofNat (nat_lit 2))))⟩, ⟨⌊(q200 (q218.run i)).y * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67
          (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67
          (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).y).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200
          (q218.run i)).y).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200
          (q218.run i)).y).1.2 (OfNat.ofNat (nat_lit 2))))⟩) : ((i : ShelfModel.Sample) → Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run
          (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) :)) :) q332 (Transfer.Prog.rep_read _ _ _ _ _ q333 _ q418) :); have q420 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Raster q92
          (pixel q232) q275) _ q419 :); have q421 := (@Transfer.Prog.models_push q221 ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q95 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q74
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q73 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q73 Transfer.Prog.empty q74) q95) q272) q276 (fun (i : ShelfModel.Sample) => @Sigma.mk
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (⟨⟨PUnit.unit, Bool⟩, Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run
          (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1)⟩) (@ite Bool (∃ k, Stamp.m (q200 (q218.run i)).s (q70 (q103.run (q199.run
          (q218.run i)))) = Nat.cast 2 ^ k) (Classical.propDecidable (∃ k, Stamp.m (q200 (q218.run i)).s (q70 (q103.run (q199.run (q218.run i)))) = Nat.cast 2 ^ k)) true false) :) ((fun (i : ShelfModel.Sample) => (⟨⌊(q200
          (q218.run i)).s.a * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun
          (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).s.a).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk
          (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).s.a).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun
          (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).s.a).1.2 (OfNat.ofNat (nat_lit 2))))⟩, ⟨⌊(q200 (q218.run i)).s.b * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run
          (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run
          (q199.run (q218.run i))))) (q200 (q218.run i)).s.b).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200
          (q218.run i)).s.b).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200
          (q218.run i)).s.b).1.2 (OfNat.ofNat (nat_lit 2))))⟩, ⟨⌊(q200 (q218.run i)).s.t * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat
          (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).s.t).2 (Nat.cast
          (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).s.t).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk
          (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).s.t).1.2 (OfNat.ofNat (nat_lit 2))))⟩, ⟨⌊(q200 (q218.run i)).x * Nat.cast
          (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ)
          (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).x).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
          ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).x).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67
          (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).x).1.2 (OfNat.ofNat (nat_lit 2))))⟩, ⟨⌊(q200 (q218.run i)).y * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat
          (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200
          (q218.run i)).y).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).y).1.2)⌋₊ (Nat.succ_pos (HPow.hPow
          (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q200 (q218.run i)).y).1.2 (OfNat.ofNat
          (nat_lit 2))))⟩) : ((i : ShelfModel.Sample) → Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run
          (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) :)) :) q312 q420 :); have q422 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q74 q95 q272 q276) _ q421 :);
          have q423 := (Transfer.tr_eq _ _ (seatOf z q198) _ _ _ q422 q220 :); let q424 := (ieval q101 q217 :); let q425 := (Quote.s q424 :); let q426 := (@ite (NSA.Obj.El q74) (Dyad z q425) (Classical.propDecidable
          (Dyad z q425)) q270 q271 :); let q427 := (pixel (Slot.a q425) :); let q428 := (pixel (Slot.b q425) :); let q429 := (pixel (Slot.t q425) :); let q430 := (pixel (Quote.x q424) :); let q431 := (pixel (Quote.y q424) :);
          let q432 := (ipair q430 q431 :); let q433 := (ipair q429 q432 :); let q434 := (ipair q428 q433 :); let q435 := (ipair q427 q434 :); have q436 := (@ite_internal q74 (Dyad z q425) (Classical.propDecidable
          (Dyad z q425)) q270 q271 :); have q437 := (@icond._proof_1 q74 (truthData (Dyad z q425)) q270 q271 :); have q469 := (fun (q438 : NSA.Obj.El (fixed ℕ)) (q439 : Reidx q221) (q440 : ShelfModel.Sample → ℕ)
          (q441 : Rep q439.stage q438 q440) => have q442 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ q74 _ (fun i => Bool) (@Transfer.Prog.models_empty q439.stage) (@Transfer.tr_std q439.stage Type Bool) :);
          have q443 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q76 _ (fun i => q67 (q103.run (q199.run (q218.run (q439.run i)))) ^ 2 :) (@Transfer.Prog.models_empty q439.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q77 _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q69 _ _ (@Transfer.Prog.models_empty q439.stage) (@Rep.reidx q221 _ _ q69 _ q278 q439))) :); have q444 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q443
          (@Transfer.tr_std q439.stage ℕ 1) :); have q445 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q76 1) _ q444 :); have q446 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q82 _ (fun i => q67
          (q103.run (q199.run (q218.run (q439.run i)))) ^ 2 + 1 :) (@Transfer.Prog.models_empty q439.stage) q445 :); have q447 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q446 :); have q448 := (Transfer.Prog.models_push _
          (fun ρ => Type) q73 _ Raster _ (fun i => Fin (q67 (q103.run (q199.run (q218.run (q439.run i)))) ^ 2 + 1) :) (@Transfer.Prog.models_empty q439.stage) q447 :); have q449 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ q86 _
          (fun i => Fin (q67 (q103.run (q199.run (q218.run (q439.run i)))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run (q439.run i)))) ^ 2 + 1) :) q448 (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ _ _ q73 _ _ _ _ q448 q447)) :); have q450 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q449 :); have q451 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ q89 _ (fun i => Fin (q67
          (q103.run (q199.run (q218.run (q439.run i)))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run (q439.run i)))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run (q439.run i)))) ^ 2 + 1) :) q448 q450 :);
          have q452 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q451 :); have q453 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ q92 _ (fun i => Fin (q67 (q103.run (q199.run (q218.run (q439.run i)))) ^ 2 + 1) × Fin
          (q67 (q103.run (q199.run (q218.run (q439.run i)))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run (q439.run i)))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run (q439.run i)))) ^ 2 + 1) :) q448 q452 :);
          have q454 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q453 :); have q455 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ q95 _ (fun i => Fin (q67 (q103.run (q199.run (q218.run (q439.run i)))) ^ 2 + 1) × Fin
          (q67 (q103.run (q199.run (q218.run (q439.run i)))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run (q439.run i)))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run (q439.run i)))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run
          (q218.run (q439.run i)))) ^ 2 + 1) :) q442 q454 :); have q456 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q455 :); have q457 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ Roster _ (fun i => Bool × Fin (q67
          (q103.run (q199.run (q218.run (q439.run i)))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run (q439.run i)))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run (q439.run i)))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run
          (q439.run i)))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run (q439.run i)))) ^ 2 + 1) :) (@Transfer.Prog.models_empty q439.stage) q456 :); have q458 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ Quotes _ (fun i =>
          QuoteData) q457 (@Transfer.tr_std q439.stage Type QuoteData) :); have q459 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q102 _ q101 _ (fun i => q104 (q199.run (q218.run (q439.run i)))) q458 (@Rep.reidx q221 q102 _ q101 _
          (@Rep.reidx _ q102 _ q101 _ (@Rep.reidx _ q102 _ q101 q104 q105 q199) q218) q439) :); have q460 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Roster _ q217 _ (fun i => q219 (q439.run i)) q459
          (@Rep.reidx q221 _ _ q217 q219 q220 q439) :); have q461 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Roster Quotes q101 q217) _ q460 :); have q462 := (Transfer.Prog.models_push _ (fun ρ => QuoteData) q16 _ q424 _
          (fun i => q104 (q199.run (q218.run (q439.run i))) (q219 (q439.run i))) (@Transfer.Prog.models_empty q439.stage) q461 :); have q463 := (Transfer.Prog.rep_read _ _ _ _ _ (Quote.s._proof_1 q424) _ q462 :);
          have q464 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q19 _ q425 _ (fun i => (q104 (q199.run (q218.run (q439.run i))) (q219 (q439.run i))).s) (@Transfer.Prog.models_empty q439.stage) q463 :);
          have q465 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q72 _ (fun i => q70 (q103.run (q199.run (q218.run (q439.run i))))) q464 (Rep.reidx q300 q439) :); have q466 := (Transfer.Prog.rep_read _ _ _ _ _
          (Slot.m._proof_1 q425 q72) _ q465 :); have q467 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q438) _ (@Transfer.Prog.models_push _ _ _ _ _ q438 _ q440 (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q439.stage) (@Transfer.tr_std _ ℕ _)) q441) :); (Transfer.tr_eq _ _ (Slot.m q425 q72) _ _ _ q466 q467 :) :); have q470 := (Transfer.tr_ex _ _ ((fun k =>
          Slot.m q425 q72 = 2 ^ k : (NSA.Obj.El (fixed ℕ) → Prop)) :) (fun i k => Stamp.m (q104 (q199.run (q218.run i)) (q219 i)).s (q70 (q103.run (q199.run (q218.run i)))) = Nat.cast 2 ^ k :) (@Transfer.tr_std q221 Type ℕ) q469 :);
          have q471 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (truthData (Dyad z q425)) _ (fun i => ∃ k, Stamp.m (q104 (q199.run (q218.run i)) (q219 i)).s (q70 (q103.run (q199.run
          (q218.run i)))) = Nat.cast 2 ^ k :) q277 (Transfer.rep_truthData (Dyad z q425) _ q470) :); have q472 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q74 _ q270 _ (fun i => true) q471 (@Transfer.tr_std q221 Bool true) :);
          have q473 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q74 _ q271 _ (fun i => false) q472 (@Transfer.tr_std q221 Bool false) :); have q474 := (Transfer.rep_rewrite _ _ _ q436 _ _
          (Transfer.Prog.rep_read _ _ _ _ _ q437 _ q473) :); have q475 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q74 _ q426 _ (fun (i : ShelfModel.Sample) => @ite Bool (∃ k, Stamp.m (q104 (q199.run (q218.run i)) (q219 i)).s (q70
          (q103.run (q199.run (q218.run i)))) = Nat.cast 2 ^ k) (Classical.propDecidable (∃ k, Stamp.m (q104 (q199.run (q218.run i)) (q219 i)).s (q70 (q103.run (q199.run (q218.run i)))) = Nat.cast 2 ^ k)) true false :) q292 q474 :);
          have q493 := (fun (q476 : ShelfModel.Stage) => have q491 := (fun (q477 : ShelfModel.Sample → ℕ) (q478 : Rep q476 q69 q477) => have q481 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q76 _ (fun i => q477 i ^ 2 :)
          (@Transfer.Prog.models_empty q476) (@Transfer.Prog.rep_read q476 _ _ _ _ _ q77 _ (@Transfer.Prog.models_push q476 (PUnit.{1}) _ _ _ q69 _ q477 (@Transfer.Prog.models_empty q476) q478)) :); have q482 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q481 (@Transfer.tr_std q476 ℕ 1) :); have q483 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q76 1) _ q482 :); have q484 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ q82 _ (fun i => q477 i ^ 2 + 1 :) (@Transfer.Prog.models_empty q476) q483 :); have q485 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q484 :); have q486 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q69 _ q477 (@Transfer.Prog.models_empty q476) q478 :); have q489 := (fun (q479 : ShelfModel.Sample → ℝ) (q480 : Rep q476 (Slot.a q425) q479) => have q487 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _
          (Slot.a q425) _ q479 q486 q480 :); have q488 := (Transfer.Prog.fits _ ((fun ρ => Fin (ρ.1.2 ^ 2 + 1) : ((_ : (_ : PUnit.{1}) × ℕ) × ℝ → Type)) :) ((fun ρ =>
          ⟨⌊ρ.2 * Nat.cast ρ.1.2⌋₊ % (ρ.1.2 ^ 2 + 1), Nat.mod_lt ⌊ρ.2 * Nat.cast ρ.1.2⌋₊ (Nat.succ_pos (ρ.1.2 ^ 2))⟩ : ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) → Fin (ρ.1.2 ^ 2 + 1) :)) :) _ Raster _ q487 q485 :);
          (Transfer.doneBase q476 _ q488 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q476 Type ℝ) q489 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q476 Type ℕ) q491 :) :);
          have q494 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ Roster _ (fun i => Bool × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run
          (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) :) (@Transfer.Prog.models_empty q221) (@Transfer.Prog.rep_readType q221 _ _ _ _ q292) :);
          have q495 := (Transfer.Prog.models_push _ (fun ρ => Type) q73 _ Quotes _ (fun i => QuoteData) q494 (@Transfer.tr_std q221 Type QuoteData) :); have q496 := (Rep.reidx (@Rep.reidx _ q102 _ q101 q104 q105 q199) q218 :);
          have q497 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q102 _ q101 _ (fun i => q104 (q199.run (q218.run i))) q495 q496 :); have q498 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Roster _ q217 _ q219 q497 q220 :);
          have q499 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Roster Quotes q101 q217) _ q498 :); have q500 := (Transfer.Prog.models_push _ (fun ρ => QuoteData) q16 _ q424 _ (fun i => q104 (q199.run (q218.run i)) (q219 i))
          (@Transfer.Prog.models_empty q221) q499 :); have q501 := (Transfer.Prog.rep_read _ _ _ _ _ (Quote.s._proof_1 q424) _ q500 :); have q502 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q19 _ q425 _ (fun i => (q104 (q199.run
          (q218.run i)) (q219 i)).s) (@Transfer.Prog.models_empty q221) q501 :); have q503 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 q425) _ q502 :); have q504 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _
          (Slot.I q425) _ (fun i => (q104 (q199.run (q218.run i)) (q219 i)).s.toBand) (@Transfer.Prog.models_empty q221) q503 :); have q505 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I q425)) _ q504 :);
          have q506 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Slot.a q425) _ (fun i => (q104 (q199.run (q218.run i)) (q219 i)).s.a) q279 q505 :); have q507 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q493) _ q506 :); have q508 := (@Transfer.Prog.models_push q221 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Raster (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q73
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q73 Transfer.Prog.empty Raster) q92) q427 ((fun i => ⟨⟨PUnit.unit, Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1)⟩, Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin
          (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1)⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) ((fun
          (i : ShelfModel.Sample) => ⟨⌊(q104 (q199.run (q218.run i)) (q219 i)).s.a * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat
          (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i))
          (q219 i)).s.a).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i))
          (q219 i)).s.a).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run
          (q218.run i)) (q219 i)).s.a).1.2 (OfNat.ofNat (nat_lit 2))))⟩ : ((i : ShelfModel.Sample) → Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) :)) :) q290 q507 :); have q526 := (fun (q509 : ShelfModel.Stage) => have q524 := (fun
          (q510 : ShelfModel.Sample → ℕ) (q511 : Rep q509 q69 q510) => have q514 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q76 _ (fun i => q510 i ^ 2 :) (@Transfer.Prog.models_empty q509)
          (@Transfer.Prog.rep_read q509 _ _ _ _ _ q77 _ (@Transfer.Prog.models_push q509 (PUnit.{1}) _ _ _ q69 _ q510 (@Transfer.Prog.models_empty q509) q511)) :); have q515 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _
          (fun i => 1) q514 (@Transfer.tr_std q509 ℕ 1) :); have q516 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q76 1) _ q515 :); have q517 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q82 _
          (fun i => q510 i ^ 2 + 1 :) (@Transfer.Prog.models_empty q509) q516 :); have q518 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q517 :); have q519 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q69 _ q510
          (@Transfer.Prog.models_empty q509) q511 :); have q522 := (fun (q512 : ShelfModel.Sample → ℝ) (q513 : Rep q509 (Slot.b q425) q512) => have q520 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Slot.b q425) _ q512 q519 q513 :);
          have q521 := (Transfer.Prog.fits _ ((fun ρ => Fin (ρ.1.2 ^ 2 + 1) : ((_ : (_ : PUnit.{1}) × ℕ) × ℝ → Type)) :) ((fun ρ => ⟨⌊ρ.2 * Nat.cast ρ.1.2⌋₊ % (ρ.1.2 ^ 2 + 1), Nat.mod_lt ⌊ρ.2 * Nat.cast ρ.1.2⌋₊ (Nat.succ_pos
          (ρ.1.2 ^ 2))⟩ : ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) → Fin (ρ.1.2 ^ 2 + 1) :)) :) _ Raster _ q520 q518 :); (Transfer.doneBase q509 _ q521 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q509 Type ℝ) q522 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q509 Type ℕ) q524 :) :); have q527 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I q425)) _ q504 :); have q528 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _
          (Slot.b q425) _ (fun i => (q104 (q199.run (q218.run i)) (q219 i)).s.b) q279 q527 :); have q529 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q526) _ q528 :); have q530 := (@Transfer.Prog.models_push q221
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Raster (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q73 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q73 Transfer.Prog.empty Raster) q89) q428 ((fun i =>
          ⟨⟨PUnit.unit, Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1)⟩, Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run
          (q218.run i))) ^ 2 + 1)⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) ((fun (i : ShelfModel.Sample) => ⟨⌊(q104 (q199.run (q218.run i)) (q219 i)).s.b * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67
          (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67
          (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).s.b).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run
          (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).s.b).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run
          (q199.run (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).s.b).1.2 (OfNat.ofNat (nat_lit 2))))⟩ : ((i : ShelfModel.Sample) → Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) :)) :) q288 q529 :); have q548 := (fun
          (q531 : ShelfModel.Stage) => have q546 := (fun (q532 : ShelfModel.Sample → ℕ) (q533 : Rep q531 q69 q532) => have q536 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q76 _ (fun i => q532 i ^ 2 :)
          (@Transfer.Prog.models_empty q531) (@Transfer.Prog.rep_read q531 _ _ _ _ _ q77 _ (@Transfer.Prog.models_push q531 (PUnit.{1}) _ _ _ q69 _ q532 (@Transfer.Prog.models_empty q531) q533)) :); have q537 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q536 (@Transfer.tr_std q531 ℕ 1) :); have q538 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q76 1) _ q537 :); have q539 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ q82 _ (fun i => q532 i ^ 2 + 1 :) (@Transfer.Prog.models_empty q531) q538 :); have q540 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q539 :); have q541 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q69 _ q532 (@Transfer.Prog.models_empty q531) q533 :); have q544 := (fun (q534 : ShelfModel.Sample → ℝ) (q535 : Rep q531 (Slot.t q425) q534) => have q542 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _
          (Slot.t q425) _ q534 q541 q535 :); have q543 := (Transfer.Prog.fits _ ((fun ρ => Fin (ρ.1.2 ^ 2 + 1) : ((_ : (_ : PUnit.{1}) × ℕ) × ℝ → Type)) :) ((fun ρ =>
          ⟨⌊ρ.2 * Nat.cast ρ.1.2⌋₊ % (ρ.1.2 ^ 2 + 1), Nat.mod_lt ⌊ρ.2 * Nat.cast ρ.1.2⌋₊ (Nat.succ_pos (ρ.1.2 ^ 2))⟩ : ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) → Fin (ρ.1.2 ^ 2 + 1) :)) :) _ Raster _ q542 q540 :);
          (Transfer.doneBase q531 _ q543 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q531 Type ℝ) q544 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q531 Type ℕ) q546 :) :);
          have q549 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 q425) _ q502 :); have q550 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Slot.t q425) _ (fun i => (q104 (q199.run (q218.run i)) (q219 i)).s.t) q279 q549 :);
          have q551 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q548) _ q550 :); have q552 := (@Transfer.Prog.models_push q221 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Raster (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q73 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q73 Transfer.Prog.empty Raster) q86) q429 ((fun i => ⟨⟨PUnit.unit, Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1)⟩, Fin (q67
          (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1)⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) ((fun (i : ShelfModel.Sample) => ⟨⌊(q104 (q199.run (q218.run i))
          (q219 i)).s.t * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun
          (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).s.t).2 (Nat.cast (Sigma.mk (β := fun
          (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).s.t).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk
          (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).s.t).1.2 (OfNat.ofNat
          (nat_lit 2))))⟩ : ((i : ShelfModel.Sample) → Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) :)) :) q286 q551 :); have q570 := (fun (q553 : ShelfModel.Stage) => have q568 := (fun (q554 : ShelfModel.Sample → ℕ)
          (q555 : Rep q553 q69 q554) => have q558 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q76 _ (fun i => q554 i ^ 2 :) (@Transfer.Prog.models_empty q553) (@Transfer.Prog.rep_read q553 _ _ _ _ _ q77 _
          (@Transfer.Prog.models_push q553 (PUnit.{1}) _ _ _ q69 _ q554 (@Transfer.Prog.models_empty q553) q555)) :); have q559 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q558 (@Transfer.tr_std q553 ℕ 1) :);
          have q560 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q76 1) _ q559 :); have q561 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q82 _ (fun i => q554 i ^ 2 + 1 :)
          (@Transfer.Prog.models_empty q553) q560 :); have q562 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q561 :); have q563 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q69 _ q554
          (@Transfer.Prog.models_empty q553) q555 :); have q566 := (fun (q556 : ShelfModel.Sample → ℝ) (q557 : Rep q553 (Quote.x q424) q556) => have q564 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Quote.x q424) _ q556 q563 q557 :);
          have q565 := (Transfer.Prog.fits _ ((fun ρ => Fin (ρ.1.2 ^ 2 + 1) : ((_ : (_ : PUnit.{1}) × ℕ) × ℝ → Type)) :) ((fun ρ => ⟨⌊ρ.2 * Nat.cast ρ.1.2⌋₊ % (ρ.1.2 ^ 2 + 1), Nat.mod_lt ⌊ρ.2 * Nat.cast ρ.1.2⌋₊ (Nat.succ_pos
          (ρ.1.2 ^ 2))⟩ : ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) → Fin (ρ.1.2 ^ 2 + 1) :)) :) _ Raster _ q564 q562 :); (Transfer.doneBase q553 _ q565 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q553 Type ℝ) q566 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q553 Type ℕ) q568 :) :); have q571 := (Transfer.Prog.rep_read _ _ _ _ _ (Quote.x._proof_1 q424) _ q500 :); have q572 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _
          (Quote.x q424) _ (fun i => (q104 (q199.run (q218.run i)) (q219 i)).x) q279 q571 :); have q573 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q570) _ q572 :); have q574 := (@Transfer.Prog.models_push q221
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Raster (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q73 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q73 Transfer.Prog.empty Raster) Raster) q430 ((fun i =>
          ⟨⟨PUnit.unit, Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1)⟩, Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1)⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) ((fun (i : ShelfModel.Sample) => ⟨⌊(q104
          (q199.run (q218.run i)) (q219 i)).x * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk
          (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).x).2 (Nat.cast (Sigma.mk (β := fun
          (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).x).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun
          (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).x).1.2 (OfNat.ofNat
          (nat_lit 2))))⟩ : ((i : ShelfModel.Sample) → Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) :)) :) q394 q573 :); have q592 := (fun (q575 : ShelfModel.Stage) => have q590 := (fun (q576 : ShelfModel.Sample → ℕ)
          (q577 : Rep q575 q69 q576) => have q580 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q76 _ (fun i => q576 i ^ 2 :) (@Transfer.Prog.models_empty q575) (@Transfer.Prog.rep_read q575 _ _ _ _ _ q77 _
          (@Transfer.Prog.models_push q575 (PUnit.{1}) _ _ _ q69 _ q576 (@Transfer.Prog.models_empty q575) q577)) :); have q581 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q580 (@Transfer.tr_std q575 ℕ 1) :);
          have q582 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q76 1) _ q581 :); have q583 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q82 _ (fun i => q576 i ^ 2 + 1 :)
          (@Transfer.Prog.models_empty q575) q582 :); have q584 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q583 :); have q585 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q69 _ q576
          (@Transfer.Prog.models_empty q575) q577 :); have q588 := (fun (q578 : ShelfModel.Sample → ℝ) (q579 : Rep q575 (Quote.y q424) q578) => have q586 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Quote.y q424) _ q578 q585 q579 :);
          have q587 := (Transfer.Prog.fits _ ((fun ρ => Fin (ρ.1.2 ^ 2 + 1) : ((_ : (_ : PUnit.{1}) × ℕ) × ℝ → Type)) :) ((fun ρ => ⟨⌊ρ.2 * Nat.cast ρ.1.2⌋₊ % (ρ.1.2 ^ 2 + 1), Nat.mod_lt ⌊ρ.2 * Nat.cast ρ.1.2⌋₊ (Nat.succ_pos
          (ρ.1.2 ^ 2))⟩ : ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) → Fin (ρ.1.2 ^ 2 + 1) :)) :) _ Raster _ q586 q584 :); (Transfer.doneBase q575 _ q587 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q575 Type ℝ) q588 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q575 Type ℕ) q590 :) :); have q593 := (Transfer.Prog.rep_read _ _ _ _ _ (Quote.y._proof_1 q424) _ q500 :); have q594 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _
          (Quote.y q424) _ (fun i => (q104 (q199.run (q218.run i)) (q219 i)).y) q279 q593 :); have q595 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q592) _ q594 :); have q596 := (@Transfer.Prog.models_push q221
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) Raster (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Raster (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q73
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q73 Transfer.Prog.empty Raster) Raster) q430) q431 (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2) (Sigma.mk (β := fun
          (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (Fin (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)))) (Fin (q67 (q103.run (q199.run
          (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)))) ⟨⌊(q104 (q199.run (q218.run i)) (q219 i)).x * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat
          (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104
          (q199.run (q218.run i)) (q219 i)).x).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i))
          (q219 i)).x).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i))
          (q219 i)).x).1.2 (OfNat.ofNat (nat_lit 2))))⟩ :) ((fun (i : ShelfModel.Sample) => ⟨⌊(q104 (q199.run (q218.run i)) (q219 i)).y * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run
          (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run
          (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).y).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104
          (q199.run (q218.run i)) (q219 i)).y).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104
          (q199.run (q218.run i)) (q219 i)).y).1.2 (OfNat.ofNat (nat_lit 2))))⟩ : ((i : ShelfModel.Sample) → Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) :)) :) q574 q595 :); have q597 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ipair._proof_1 Raster Raster q430 q431) _ q596 :); have q598 := (@Transfer.Prog.models_push q221 ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q86 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
          (fun ρ => ρ.1.2) Raster (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q73 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q73 Transfer.Prog.empty Raster) q86) q429) q432 (fun (i : ShelfModel.Sample) => Sigma.mk
          (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (Fin (q67 (q103.run (q199.run
          (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)))) (Fin (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat
          (nat_lit 2) + OfNat.ofNat (nat_lit 1)))) ⟨⌊(q104 (q199.run (q218.run i)) (q219 i)).s.t * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat
          (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i))
          (q219 i)).s.t).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i))
          (q219 i)).s.t).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run
          (q218.run i)) (q219 i)).s.t).1.2 (OfNat.ofNat (nat_lit 2))))⟩ :) ((fun (i : ShelfModel.Sample) => (⟨⌊(q104 (q199.run (q218.run i)) (q219 i)).x * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run
          (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run
          (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).x).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104
          (q199.run (q218.run i)) (q219 i)).x).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104
          (q199.run (q218.run i)) (q219 i)).x).1.2 (OfNat.ofNat (nat_lit 2))))⟩, ⟨⌊(q104 (q199.run (q218.run i)) (q219 i)).y * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat
          (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104
          (q199.run (q218.run i)) (q219 i)).y).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i))
          (q219 i)).y).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i))
          (q219 i)).y).1.2 (OfNat.ofNat (nat_lit 2))))⟩) : ((i : ShelfModel.Sample) → Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) :)) :) q552 q597 :);
          have q599 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Raster q86 q429 q432) _ q598 :); have q600 := (@Transfer.Prog.models_push q221 ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q89
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Raster (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q73 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q73 Transfer.Prog.empty Raster) q89) q428) q433 (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk
          (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (Fin (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)))) (Fin (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat
          (nat_lit 1)) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)))) ⟨⌊(q104 (q199.run
          (q218.run i)) (q219 i)).s.b * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun
          (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).s.b).2 (Nat.cast (Sigma.mk (β := fun
          (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).s.b).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk
          (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).s.b).1.2 (OfNat.ofNat (nat_lit 2))))⟩ :) ((fun
          (i : ShelfModel.Sample) => (⟨⌊(q104 (q199.run (q218.run i)) (q219 i)).s.t * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat
          (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i))
          (q219 i)).s.t).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i))
          (q219 i)).s.t).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run
          (q218.run i)) (q219 i)).s.t).1.2 (OfNat.ofNat (nat_lit 2))))⟩, ⟨⌊(q104 (q199.run (q218.run i)) (q219 i)).x * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat
          (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104
          (q199.run (q218.run i)) (q219 i)).x).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i))
          (q219 i)).x).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i))
          (q219 i)).x).1.2 (OfNat.ofNat (nat_lit 2))))⟩, ⟨⌊(q104 (q199.run (q218.run i)) (q219 i)).y * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat
          (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i))
          (q219 i)).y).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i))
          (q219 i)).y).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i))
          (q219 i)).y).1.2 (OfNat.ofNat (nat_lit 2))))⟩) : ((i : ShelfModel.Sample) → Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run
          (q218.run i))) ^ 2 + 1) :)) :) q530 q599 :); have q601 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Raster q89 q428 q433) _ q600 :); have q602 := (@Transfer.Prog.models_push q221
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q92 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Raster (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q73
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q73 Transfer.Prog.empty Raster) q92) q427) q434 (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2) (Sigma.mk (β := fun
          (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (Fin (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)))) (Fin (q67 (q103.run (q199.run
          (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat
          (nat_lit 2) + OfNat.ofNat (nat_lit 1)) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)))) ⟨⌊(q104 (q199.run (q218.run i)) (q219 i)).s.a * Nat.cast (q67 (q103.run (q199.run
          (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun
          (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).s.a).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
          ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).s.a).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun
          (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).s.a).1.2 (OfNat.ofNat (nat_lit 2))))⟩ :) ((fun (i : ShelfModel.Sample) => (⟨⌊(q104 (q199.run (q218.run i))
          (q219 i)).s.b * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun
          (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).s.b).2 (Nat.cast (Sigma.mk (β := fun
          (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).s.b).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk
          (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).s.b).1.2 (OfNat.ofNat (nat_lit 2))))⟩, ⟨⌊(q104
          (q199.run (q218.run i)) (q219 i)).s.t * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk
          (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).s.t).2 (Nat.cast (Sigma.mk (β := fun
          (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).s.t).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk
          (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).s.t).1.2 (OfNat.ofNat (nat_lit 2))))⟩, ⟨⌊(q104
          (q199.run (q218.run i)) (q219 i)).x * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk
          (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).x).2 (Nat.cast (Sigma.mk (β := fun
          (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).x).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun
          (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).x).1.2 (OfNat.ofNat (nat_lit 2))))⟩, ⟨⌊(q104 (q199.run
          (q218.run i)) (q219 i)).y * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun
          (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).y).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) =>
          ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).y).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) =>
          ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).y).1.2 (OfNat.ofNat (nat_lit 2))))⟩) : ((i : ShelfModel.Sample) → Fin (q67 (q103.run
          (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) :)) :) q508 q601 :);
          have q603 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Raster q92 q427 q434) _ q602 :); have q604 := (@Transfer.Prog.models_push q221 ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q95
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q74 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q73 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q73 Transfer.Prog.empty q74) q95) q426) q435 (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (⟨⟨PUnit.unit, Bool⟩, Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin
          (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1)⟩) (@ite Bool
          (∃ k, Stamp.m (q104 (q199.run (q218.run i)) (q219 i)).s (q70 (q103.run (q199.run (q218.run i)))) = Nat.cast 2 ^ k) (Classical.propDecidable (∃ k, Stamp.m (q104 (q199.run (q218.run i)) (q219 i)).s (q70 (q103.run (q199.run
          (q218.run i)))) = Nat.cast 2 ^ k)) true false) :) ((fun (i : ShelfModel.Sample) => (⟨⌊(q104 (q199.run (q218.run i)) (q219 i)).s.a * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run
          (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run
          (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).s.a).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104
          (q199.run (q218.run i)) (q219 i)).s.a).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i)))))
          (q104 (q199.run (q218.run i)) (q219 i)).s.a).1.2 (OfNat.ofNat (nat_lit 2))))⟩, ⟨⌊(q104 (q199.run (q218.run i)) (q219 i)).s.b * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run
          (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run
          (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).s.b).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104
          (q199.run (q218.run i)) (q219 i)).s.b).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i)))))
          (q104 (q199.run (q218.run i)) (q219 i)).s.b).1.2 (OfNat.ofNat (nat_lit 2))))⟩, ⟨⌊(q104 (q199.run (q218.run i)) (q219 i)).s.t * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run
          (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run
          (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).s.t).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104
          (q199.run (q218.run i)) (q219 i)).s.t).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i)))))
          (q104 (q199.run (q218.run i)) (q219 i)).s.t).1.2 (OfNat.ofNat (nat_lit 2))))⟩, ⟨⌊(q104 (q199.run (q218.run i)) (q219 i)).x * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run
          (q218.run i))) ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run
          (q218.run i))))) (q104 (q199.run (q218.run i)) (q219 i)).x).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104
          (q199.run (q218.run i)) (q219 i)).x).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104
          (q199.run (q218.run i)) (q219 i)).x).1.2 (OfNat.ofNat (nat_lit 2))))⟩, ⟨⌊(q104 (q199.run (q218.run i)) (q219 i)).y * Nat.cast (q67 (q103.run (q199.run (q218.run i))))⌋₊ % (q67 (q103.run (q199.run (q218.run i))) ^ OfNat.ofNat
          (nat_lit 2) + OfNat.ofNat (nat_lit 1)), Nat.mod_lt ⌊HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104
          (q199.run (q218.run i)) (q219 i)).y).2 (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i))
          (q219 i)).y).1.2)⌋₊ (Nat.succ_pos (HPow.hPow (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q67 (q103.run (q199.run (q218.run i))))) (q104 (q199.run (q218.run i))
          (q219 i)).y).1.2 (OfNat.ofNat (nat_lit 2))))⟩) : ((i : ShelfModel.Sample) → Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run
          (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) × Fin (q67 (q103.run (q199.run (q218.run i))) ^ 2 + 1) :)) :) q475 q603 :); have q605 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ipair._proof_1 q74 q95 q426 q435) _ q604 :); have q606 := (Transfer.tr_eq _ _ (seatOf z q424) _ _ _ q605 q220 :); (Transfer.tr_arrow (Client z q198) _ _ _ q269 (Transfer.tr_arrow _ _ _ _ q423 q606) :) :);
          (@Transfer.tr_all.{0} q199.stage Roster (fun i => Bool × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run
          (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) :) (fun j => Client z q198 → seatOf z q198 = j → seatOf z (ieval q101 j) = j) (fun (i : ShelfModel.Sample) => fun (j : Bool × Fin (q67 (q103.run
          (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) => (((q200 i).s.b ≤ q2
          (q64.run (q103.run (q199.run i))) ∧ (q200 i).s.a⁻¹ ≤ q2 (q64.run (q103.run (q199.run i))) ∧ (q200 i).s.t ≤ q2 (q64.run (q103.run (q199.run i)))) ∧ (q6 (q64.run (q103.run (q199.run i))))⁻¹ ≤ (q200 i).s.t * Band.ell
          (q200 i).s.toBand ∧ q8 (q64.run (q103.run (q199.run i))) ≤ (q200 i).x ∧ (q200 i).x ≤ q10 (q64.run (q103.run (q199.run i))) ∧ q8 (q64.run (q103.run (q199.run i))) ≤ (q200 i).y ∧ (q200 i).y ≤ q10 (q64.run (q103.run
          (q199.run i)))) → (@Eq (Bool × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run
          (q199.run i)) ^ 2 + 1)) (@Prod.mk Bool (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67
          (q103.run (q199.run i)) ^ 2 + 1)) (@ite Bool (∃ k, Stamp.m (q200 i).s (q70 (q103.run (q199.run i))) = Nat.cast 2 ^ k) (Classical.propDecidable (∃ k, Stamp.m (q200 i).s (q70 (q103.run (q199.run i))) = Nat.cast 2 ^ k)) true false)
          (@Prod.mk (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1))
          (@Fin.mk (q67 (q103.run (q199.run i)) ^ 2 + 1) (⌊(q200 i).s.a * Nat.cast (q67 (q103.run (q199.run i)))⌋₊ % (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run
          (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).s.a).2) (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real)
          (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).s.a).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _
          (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run
          (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).s.a).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i))))
          (q200 i).s.a).1.2) 2)))) (@Prod.mk (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Fin.mk (q67
          (q103.run (q199.run i)) ^ 2 + 1) (⌊(q200 i).s.b * Nat.cast (q67 (q103.run (q199.run i)))⌋₊ % (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).s.b).2) (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun
          (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).s.b).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run
          (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).s.b).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
          Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).s.b).1.2) 2)))) (@Prod.mk (Fin (q67 (q103.run
          (q199.run i)) ^ 2 + 1)) (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Fin.mk (q67 (q103.run (q199.run i)) ^ 2 + 1) (⌊(q200 i).s.t * Nat.cast (q67 (q103.run (q199.run i)))⌋₊ % (q67
          (q103.run (q199.run i)) ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real)
          (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).s.t).2) (@Nat.cast ℝ _ ((@Sigma.mk
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run
          (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).s.t).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
          Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).s.t).1.2) 2) 1) (@Nat.succ_pos
          (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run
          (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).s.t).1.2) 2)))) (@Prod.mk (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Fin.mk (q67
          (q103.run (q199.run i)) ^ 2 + 1) (⌊(q200 i).x * Nat.cast (q67 (q103.run (q199.run i)))⌋₊ % (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).x).2) (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun
          (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).x).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run
          (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).x).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
          Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).x).1.2) 2)))) (@Fin.mk (q67 (q103.run
          (q199.run i)) ^ 2 + 1) (⌊(q200 i).y * Nat.cast (q67 (q103.run (q199.run i)))⌋₊ % (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat)
          (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).y).2) (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun
          (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).y).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run
          (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).y).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
          Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q200 i).y).1.2) 2))))))))) j) → @Eq (Bool × Fin (q67
          (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Prod.mk Bool (Fin
          (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@ite Bool
          (∃ k, Stamp.m (q104 (q199.run i) j).s (q70 (q103.run (q199.run i))) = Nat.cast 2 ^ k) (Classical.propDecidable (∃ k, Stamp.m (q104 (q199.run i) j).s (q70 (q103.run (q199.run i))) = Nat.cast 2 ^ k)) true false) (@Prod.mk (Fin (q67
          (q103.run (q199.run i)) ^ 2 + 1)) (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Fin.mk (q67
          (q103.run (q199.run i)) ^ 2 + 1) (⌊(q104 (q199.run i) j).s.a * Nat.cast (q67 (q103.run (q199.run i)))⌋₊ % (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run
          (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i) j).s.a).2) (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i))))
          (q104 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i) j).s.a).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run
          (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i) j).s.a).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real)
          (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q64) q103) q199 i) j).s.a).1.2) 2)))) (@Prod.mk (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run
          (q199.run i)) ^ 2 + 1)) (@Fin.mk (q67 (q103.run (q199.run i)) ^ 2 + 1) (⌊(q104 (q199.run i) j).s.b * Nat.cast (q67 (q103.run (q199.run i)))⌋₊ % (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _
          (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run
          (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i) j).s.b).2) (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i) j).s.b).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i))))
          (q104 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i) j).s.b).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q64) q103) q199 i) j).s.b).1.2) 2)))) (@Prod.mk (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1) × Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Fin.mk (q67 (q103.run
          (q199.run i)) ^ 2 + 1) (⌊(q104 (q199.run i) j).s.t * Nat.cast (q67 (q103.run (q199.run i)))⌋₊ % (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i) j).s.t).2) (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run
          (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i) j).s.t).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real)
          (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q64) q103) q199 i) j).s.t).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real)
          (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q64) q103) q199 i) j).s.t).1.2) 2)))) (@Prod.mk (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (Fin (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Fin.mk (q67 (q103.run (q199.run i)) ^ 2 + 1) (⌊(q104
          (q199.run i) j).x * Nat.cast (q67 (q103.run (q199.run i)))⌋₊ % (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i))))
          (q104 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i) j).x).2) (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real)
          (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q64) q103) q199 i) j).x).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real)
          (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q64) q103) q199 i) j).x).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real)
          (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q64) q103) q199 i) j).x).1.2) 2)))) (@Fin.mk (q67 (q103.run (q199.run i)) ^ 2 + 1) (⌊(q104 (q199.run i) j).y * Nat.cast (q67 (q103.run (q199.run i)))⌋₊ % (q67 (q103.run (q199.run i)) ^ 2 + 1)) (@Nat.mod_lt
          (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67
          (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i) j).y).2) (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i) j).y).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i))))
          (q104 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i) j).y).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q64) q103) q199 i)))) (q104 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q64) q103) q199 i) j).y).1.2) 2))))))))) j :) q216 q608 :) :); have q611 := (Transfer.tr_all _ _ (fun c => ∀ (j : NSA.Obj.El Roster), Client z c → seatOf z c = j → seatOf z (ieval q101 j) = j) (fun
          (i : ShelfModel.Sample) => fun (c : QuoteData) => ∀ (j : Bool × Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67
          (q103.run i) ^ 2 + 1)), ((c.s.b ≤ q2 (q64.run (q103.run i)) ∧ c.s.a⁻¹ ≤ q2 (q64.run (q103.run i)) ∧ c.s.t ≤ q2 (q64.run (q103.run i))) ∧ (q6 (q64.run (q103.run i)))⁻¹ ≤ c.s.t * Band.ell c.s.toBand ∧ q8 (q64.run
          (q103.run i)) ≤ c.x ∧ c.x ≤ q10 (q64.run (q103.run i)) ∧ q8 (q64.run (q103.run i)) ≤ c.y ∧ c.y ≤ q10 (q64.run (q103.run i))) → (@Eq (Bool × Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67
          (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1)) (@Prod.mk Bool (Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67
          (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1)) (@ite Bool (∃ k, Stamp.m c.s (q70 (q103.run i)) = Nat.cast 2 ^ k) (Classical.propDecidable (∃ k, Stamp.m c.s (q70 (q103.run i)) = Nat.cast 2 ^ k)) true false) (@Prod.mk (Fin
          (q67 (q103.run i) ^ 2 + 1)) (Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1)) (@Fin.mk (q67 (q103.run i) ^ 2 + 1) (⌊c.s.a * Nat.cast (q67
          (q103.run i))⌋₊ % (q67 (q103.run i) ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real)
          (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) c.s.a).2) (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) c.s.a).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run
          (@Reidx.stage q1 q64) q103 i))) c.s.a).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real)
          (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) c.s.a).1.2) 2)))) (@Prod.mk (Fin (q67 (q103.run i) ^ 2 + 1)) (Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67
          (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1)) (@Fin.mk (q67 (q103.run i) ^ 2 + 1) (⌊c.s.b * Nat.cast (q67 (q103.run i))⌋₊ % (q67 (q103.run i) ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) c.s.b).2)
          (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run
          (@Reidx.stage q1 q64) q103 i))) c.s.b).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real)
          (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) c.s.b).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) c.s.b).1.2) 2)))) (@Prod.mk (Fin (q67 (q103.run i) ^ 2 + 1))
          (Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1)) (@Fin.mk (q67 (q103.run i) ^ 2 + 1) (⌊c.s.t * Nat.cast (q67 (q103.run i))⌋₊ % (q67 (q103.run i) ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _
          ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run
          (@Reidx.stage q1 q64) q103 i))) c.s.t).2) (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
          Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) c.s.t).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) c.s.t).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) c.s.t).1.2) 2)))) (@Prod.mk (Fin (q67
          (q103.run i) ^ 2 + 1)) (Fin (q67 (q103.run i) ^ 2 + 1)) (@Fin.mk (q67 (q103.run i) ^ 2 + 1) (⌊c.x * Nat.cast (q67 (q103.run i))⌋₊ % (q67 (q103.run i) ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) c.x).2)
          (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run
          (@Reidx.stage q1 q64) q103 i))) c.x).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real)
          (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) c.x).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) c.x).1.2) 2)))) (@Fin.mk (q67 (q103.run i) ^ 2 + 1)
          (⌊c.y * Nat.cast (q67 (q103.run i))⌋₊ % (q67 (q103.run i) ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) c.y).2) (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) c.y).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _
          ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run
          (@Reidx.stage q1 q64) q103 i))) c.y).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun
          (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) c.y).1.2) 2))))))))) j) → @Eq (Bool × Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67
          (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1)) (@Prod.mk Bool (Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67
          (q103.run i) ^ 2 + 1)) (@ite Bool (∃ k, Stamp.m (q104 i j).s (q70 (q103.run i)) = Nat.cast 2 ^ k) (Classical.propDecidable (∃ k, Stamp.m (q104 i j).s (q70 (q103.run i)) = Nat.cast 2 ^ k)) true false) (@Prod.mk (Fin (q67
          (q103.run i) ^ 2 + 1)) (Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1)) (@Fin.mk (q67 (q103.run i) ^ 2 + 1) (⌊(q104 i j).s.a * Nat.cast (q67
          (q103.run i))⌋₊ % (q67 (q103.run i) ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real)
          (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) (q104 i j).s.a).2) (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) (q104 i j).s.a).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _
          (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run
          (@Reidx.stage q1 q64) q103 i))) (q104 i j).s.a).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real)
          (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) (q104 i j).s.a).1.2) 2)))) (@Prod.mk (Fin (q67 (q103.run i) ^ 2 + 1)) (Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67
          (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1)) (@Fin.mk (q67 (q103.run i) ^ 2 + 1) (⌊(q104 i j).s.b * Nat.cast (q67 (q103.run i))⌋₊ % (q67 (q103.run i) ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _
          ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run
          (@Reidx.stage q1 q64) q103 i))) (q104 i j).s.b).2) (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun
          (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) (q104 i j).s.b).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) (q104 i j).s.b).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _
          ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run
          (@Reidx.stage q1 q64) q103 i))) (q104 i j).s.b).1.2) 2)))) (@Prod.mk (Fin (q67 (q103.run i) ^ 2 + 1)) (Fin (q67 (q103.run i) ^ 2 + 1) × Fin (q67 (q103.run i) ^ 2 + 1)) (@Fin.mk (q67 (q103.run i) ^ 2 + 1)
          (⌊(q104 i j).s.t * Nat.cast (q67 (q103.run i))⌋₊ % (q67 (q103.run i) ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) (q104 i j).s.t).2) (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) (q104 i j).s.t).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _
          (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run
          (@Reidx.stage q1 q64) q103 i))) (q104 i j).s.t).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real)
          (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) (q104 i j).s.t).1.2) 2)))) (@Prod.mk (Fin (q67 (q103.run i) ^ 2 + 1)) (Fin (q67 (q103.run i) ^ 2 + 1)) (@Fin.mk (q67
          (q103.run i) ^ 2 + 1) (⌊(q104 i j).x * Nat.cast (q67 (q103.run i))⌋₊ % (q67 (q103.run i) ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) (q104 i j).x).2) (@Nat.cast ℝ _ ((@Sigma.mk
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i)))
          (q104 i j).x).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
          Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) (q104 i j).x).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) (q104 i j).x).1.2) 2)))) (@Fin.mk (q67 (q103.run i) ^ 2 + 1) (⌊(q104 i j).y * Nat.cast
          (q67 (q103.run i))⌋₊ % (q67 (q103.run i) ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real)
          (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) (q104 i j).y).2) (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) (q104 i j).y).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i)))
          (q104 i j).y).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
          Nat) PUnit.unit (q67 (@Reidx.run (@Reidx.stage q1 q64) q103 i))) (q104 i j).y).1.2) 2))))))))) j :) (@Transfer.tr_std q103.stage Type QuoteData) q610 :); (Transfer.tr_and _ _ _ _ q197 q611 :) :);
          have q613 := (Transfer.tr_ex q102 _ (fun d => (∀ (j : NSA.Obj.El Roster), Client z (ieval d j)) ∧ ∀ (c : Quote) (j : NSA.Obj.El Roster), Client z c → seatOf z c = j → seatOf z (ieval d j) = j) (fun (i : ShelfModel.Sample) => fun
          (d : Bool × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) → QuoteData) => @And (∀ (j : Bool × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin
          (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1)), ((d j).s.b ≤ q2 (q64.run i) ∧ (d j).s.a⁻¹ ≤ q2 (q64.run i) ∧ (d j).s.t ≤ q2 (q64.run i)) ∧ (q6 (q64.run i))⁻¹ ≤ (d j).s.t * Band.ell (d j).s.toBand ∧ q8 (q64.run i) ≤ (d j).x ∧ (d j).x ≤ q10
          (q64.run i) ∧ q8 (q64.run i) ≤ (d j).y ∧ (d j).y ≤ q10 (q64.run i)) (∀ (c : QuoteData), ∀ (j : Bool × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1)), ((c.s.b ≤ q2
          (q64.run i) ∧ c.s.a⁻¹ ≤ q2 (q64.run i) ∧ c.s.t ≤ q2 (q64.run i)) ∧ (q6 (q64.run i))⁻¹ ≤ c.s.t * Band.ell c.s.toBand ∧ q8 (q64.run i) ≤ c.x ∧ c.x ≤ q10 (q64.run i) ∧ q8 (q64.run i) ≤ c.y ∧ c.y ≤ q10 (q64.run i)) → (@Eq (Bool × Fin
          (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1)) (@Prod.mk Bool (Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1))
          (@ite Bool (∃ k, Stamp.m c.s (q70 i) = Nat.cast 2 ^ k) (Classical.propDecidable (∃ k, Stamp.m c.s (q70 i) = Nat.cast 2 ^ k)) true false) (@Prod.mk (Fin (q67 i ^ 2 + 1)) (Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin
          (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1)) (@Fin.mk (q67 i ^ 2 + 1) (⌊c.s.a * Nat.cast (q67 i)⌋₊ % (q67 i ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) c.s.a).2) (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) c.s.a).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) c.s.a).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) c.s.a).1.2) 2)))) (@Prod.mk (Fin (q67 i ^ 2 + 1))
          (Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1)) (@Fin.mk (q67 i ^ 2 + 1) (⌊c.s.b * Nat.cast (q67 i)⌋₊ % (q67 i ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) c.s.b).2) (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) c.s.b).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) c.s.b).1.2) 2) 1) (@Nat.succ_pos
          (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) c.s.b).1.2) 2))))
          (@Prod.mk (Fin (q67 i ^ 2 + 1)) (Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1)) (@Fin.mk (q67 i ^ 2 + 1) (⌊c.s.t * Nat.cast (q67 i)⌋₊ % (q67 i ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) c.s.t).2) (@Nat.cast ℝ _ ((@Sigma.mk
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) c.s.t).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _
          (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) c.s.t).1.2) 2) 1)
          (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit
          (q67 i)) c.s.t).1.2) 2)))) (@Prod.mk (Fin (q67 i ^ 2 + 1)) (Fin (q67 i ^ 2 + 1)) (@Fin.mk (q67 i ^ 2 + 1) (⌊c.x * Nat.cast (q67 i)⌋₊ % (q67 i ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) c.x).2) (@Nat.cast ℝ _ ((@Sigma.mk
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) c.x).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _
          (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) c.x).1.2) 2) 1)
          (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit
          (q67 i)) c.x).1.2) 2)))) (@Fin.mk (q67 i ^ 2 + 1) (⌊c.y * Nat.cast (q67 i)⌋₊ % (q67 i ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) c.y).2) (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) c.y).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) c.y).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) c.y).1.2) 2))))))))) j) → @Eq (Bool × Fin
          (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1)) (@Prod.mk Bool (Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1))
          (@ite Bool (∃ k, Stamp.m (d j).s (q70 i) = Nat.cast 2 ^ k) (Classical.propDecidable (∃ k, Stamp.m (d j).s (q70 i) = Nat.cast 2 ^ k)) true false) (@Prod.mk (Fin (q67 i ^ 2 + 1)) (Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin
          (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1)) (@Fin.mk (q67 i ^ 2 + 1) (⌊(d j).s.a * Nat.cast (q67 i)⌋₊ % (q67 i ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat)
          (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) (d j).s.a).2) (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) (d j).s.a).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) (d j).s.a).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) (d j).s.a).1.2) 2)))) (@Prod.mk (Fin
          (q67 i ^ 2 + 1)) (Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1)) (@Fin.mk (q67 i ^ 2 + 1) (⌊(d j).s.b * Nat.cast (q67 i)⌋₊ % (q67 i ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) (d j).s.b).2) (@Nat.cast ℝ _ ((@Sigma.mk
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) (d j).s.b).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _
          (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i))
          (d j).s.b).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
          Nat) PUnit.unit (q67 i)) (d j).s.b).1.2) 2)))) (@Prod.mk (Fin (q67 i ^ 2 + 1)) (Fin (q67 i ^ 2 + 1) × Fin (q67 i ^ 2 + 1)) (@Fin.mk (q67 i ^ 2 + 1) (⌊(d j).s.t * Nat.cast (q67 i)⌋₊ % (q67 i ^ 2 + 1)) (@Nat.mod_lt
          (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit
          (q67 i)) (d j).s.t).2) (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i))
          (d j).s.t).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
          Nat) PUnit.unit (q67 i)) (d j).s.t).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun
          (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) (d j).s.t).1.2) 2)))) (@Prod.mk (Fin (q67 i ^ 2 + 1)) (Fin (q67 i ^ 2 + 1)) (@Fin.mk (q67 i ^ 2 + 1) (⌊(d j).x * Nat.cast (q67 i)⌋₊ % (q67 i ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _
          (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) (d j).x).2)
          (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) (d j).x).1.2))))
          (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit
          (q67 i)) (d j).x).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
          Nat) PUnit.unit (q67 i)) (d j).x).1.2) 2)))) (@Fin.mk (q67 i ^ 2 + 1) (⌊(d j).y * Nat.cast (q67 i)⌋₊ % (q67 i ^ 2 + 1)) (@Nat.mod_lt (@Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat)
          (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) (d j).y).2) (@Nat.cast ℝ _ ((@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) (d j).y).1.2)))) (@HAdd.hAdd ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) (d j).y).1.2) 2) 1) (@Nat.succ_pos (@HPow.hPow ℕ ℕ ℕ _ ((@Sigma.mk
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q67 i)) (d j).y).1.2) 2))))))))) j) :) q100 q612 :);
          have q615 := (fun (q614 : ShelfModel.Sample) => q0 _ _ _ _ (q65 q614) (q67 q614) (q70 q614) :); (Transfer.doneBase q66 _ (Transfer.finish _ _ q613 q615) :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q66 Type ℕ) q617 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q66 Type ℕ) q619 :) :); (Transfer.dischargeProof _ _ _ n _ q63 q621 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 Type ℝ) q622 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q624 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q626 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q628 :)
        exact Transfer.doneClose _ _ q630); clear n; intro capture capture capture capture n capture capture)
    exact roster_choice _ _ n
  have : HFinite Roster := by (suffices q0 : ∀ (capture : ℕ), Finite (Bool × Fin (capture ^ 2 + 1) × Fin (capture ^ 2 + 1) × Fin (capture ^ 2 + 1) × Fin (capture ^ 2 + 1) × Fin (capture ^ 2 + 1)) from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  let q4 := SlackN 590000000
                                  let q6 := q4 ^ 2
                                  have q7 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 2 q4
                                  let q19 := ProdObj Raster (ProdObj Raster (ProdObj Raster Raster))
                                  have q30 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q1)
                                    (@Transfer.tr_std q1 Type Bool) :); have q28 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2
                                    (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ (fun i => q2 i ^ 2) (@Transfer.Prog.models_empty q1)
                                    (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q8) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q9 (@Transfer.tr_std q1 ℕ 1) :);
                                    have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q6 1) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q6 + 1) _ (fun i => q2 i ^ 2 + 1)
                                    (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                    (GermKit.U.standard Type) _ Raster _ (fun i => Fin (q2 i ^ 2 + 1)) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                    (ProdObj Raster Raster) _ (fun i => Fin (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1)) q14 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q14 q13)) :);
                                    have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj Raster (ProdObj Raster Raster)) _
                                    (fun i => Fin (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1)) q14 q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q17 :); have q20 := (Transfer.Prog.models_push _
                                    (fun ρ => Type) (GermKit.U.standard Type) _ q19 _ (fun i => Fin (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1)) q14 q18 :); have q21 := (Transfer.Prog.rep_readType _
                                    (fun ρ => ρ.1.2 × ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj Raster q19) _ (fun i => Fin (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1) × Fin
                                    (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1)) q5 q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                    (GermKit.U.standard Type) _ Roster _ (fun i => Bool × Fin (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1)) (@Transfer.Prog.models_empty q1) q23 :);
                                    have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q24 :); have q27 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite Roster) _ q25) (fun (q26 : ShelfModel.Sample) => q0 (q2 q26)) :);
                                    (Transfer.doneBase q1 _ q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q28 :)
                                  exact Transfer.doneClose _ _ q30); intro capture); infer_instance
  have : Nonempty Roster := ⟨z.seatOf z.client_exists.choose⟩
  obtain ⟨d,g,s⟩ := e
  refine ⟨{J := Roster, ask := d, small := roster_size}, g, fun c hc => ⟨z.seatOf c, ?_⟩⟩
  let t : Quote := d (z.seatOf c)
  have h : z.seatOf t = z.seatOf c := s c _ hc rfl
  simp only [seatOf, splitPair] at h
  obtain ⟨h,h₁,h₂,h₃,h₄,h₅⟩ := h
  obtain ⟨x₁,x₂,x₃,x₄,x₅⟩ := cube m (c := t) (g _)
  obtain ⟨y₁,y₂,y₃,y₄,y₅⟩ := cube m hc
  refine ⟨prox x₁ y₁ h₁, prox x₂ y₂ h₂, prox x₃ y₃ h₃, prox x₄ y₄ h₄,
    prox x₅ y₅ h₅, fun e => ?_⟩
  change z.Dyad t.s
  by_contra k
  rw [if_pos e, if_neg k] at h
  exact (show std false ≠ std true by (suffices q0 : ¬false = true from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          have q1 := @Transfer.tr_std ShelfModel.Stage.first Bool false
                                          have q2 := @Transfer.tr_std ShelfModel.Stage.first Bool true
                                          have q3 := Transfer.tr_not _ _ (Transfer.tr_eq _ _ _ _ _ _ q1 q2)
                                          exact Transfer.finish _ _ q3 (fun (q4 : ShelfModel.Sample) => q0))); decide) h

end Params


theorem slot_waste (s : Slot) : s.mu*s.nu ≤ 2*s.self := by
  have h : s.mu*s.nu ≤ s.t*s.nu :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right s.t_pos.le s.ell_lt.le) s.nu_pos.le
  linarith only [h,s.self_bounds.1]

set_option maxHeartbeats 4000000 in
theorem MeshParameters.law {z} (m : MeshParameters z) : MeshLaw z where
  exists_net := Params.net_exists m
  floor h := by (set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1
                 let q2 := Slack 580000000
                 let q3 := Params.floorWide z
                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                 let q6 := Slot.t (Quote.s qi1)
                 let q7 := q6 * Slot.ell (Quote.s qi1)
                 let q8 := Quote.y qi1 - Slot.mu (Quote.s qi1)
                 let q9 := Tropic.Step.one q5
                 let q10 := Slot.I (Quote.s qi1)
                 let q11 := HB.ell q10
                 let q12 := Params.slotCap z
                 let q13 := Tropic.Op.sub q5 q9 q11
                 have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                 let q15 := Slot.nu (Quote.s qi1)
                 let q16 := HB.b q10
                 let q17 := HB.a q10
                 let q18 := q8 * q15
                 let q19 := Tropic.Op.sub q5 q18 q2
                 let q20 := Slot.mu (Quote.s qi1) / Slot.a (Quote.s qi1)
                 let q21 := Tropic.Op.sub q5 q15 q20
                 let q22 := Slack 590000000
                 let q23 := (Slot.a (Quote.s qi1))⁻¹
                 let q24 := Tropic.Op.sub q5 q3 q9
                 let q25 := quoteMesh⁻¹
                 let q26 := Tropic.Op.sub q5 q25 q7
                 let q27 := Tropic.Op.sub q5 q3 (Quote.x qi1)
                 let q28 := Params.ledge z
                 let q29 := Tropic.Op.sub q5 (Quote.x qi1) q28
                 let q30 := Tropic.Op.sub q5 q28 q9
                 let q31 := Tropic.Step.cost q5 (Scale.v (SlackS 600000000))
                 let q32 := Scale.v (Params.basic z)
                 let q33 := Tropic.Op.sub q5 (Quote.y qi1) q28
                 let q34 : (Tropic.Basis q5) := { base := 47, env := Tropic.fork q5 25 (Tropic.fork q5 12 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q7) fun h => Quote.y qi1))
                                                    (Tropic.fork q5 3 (fun h => Tropic.Op.sub q5 q3 (Quote.y qi1)) (Tropic.fork q5 4 (fun h => q3) fun h => q9))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q6) (Tropic.fork q5 7 (fun h =>
                                                    q11) fun h => Tropic.Step.cost q5 q12)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q12) fun h => Scale.v (Scale.of 2 Scale.instBot._proof_1)) (Tropic.fork q5 11 (fun h => q13) fun h =>
                                                    2)))) (Tropic.fork q5 18 (Tropic.fork q5 15 (Tropic.fork q5 13 (fun h => Tropic.Op.sub q5 (Scale.v ⊥) 2) (Tropic.fork q5 14 (fun h => Scale.v ⊥) fun h => Tropic.Op.sub q5 (Scale.v ⊥)
                                                    (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) (Tropic.fork q5 16 (fun h => Tropic.Op.sub q5 q6 q12) (Tropic.fork q5 17 (fun h => Tropic.Op.sub q5 (Slot.mu (Quote.s qi1) / Slot.b
                                                    (Quote.s qi1)) q15) fun h => q15))) (Tropic.fork q5 21 (Tropic.fork q5 19 (fun h => Slot.mu (Quote.s qi1) / Slot.b (Quote.s qi1)) (Tropic.fork q5 20 (fun h => Tropic.Op.sub q5 q16 q17)
                                                    fun h => q17)) (Tropic.fork q5 23 (Tropic.fork q5 22 (fun h => q16) fun h => q19) (Tropic.fork q5 24 (fun h => q2) fun h => q18))))) (Tropic.fork q5 38 (Tropic.fork q5 31
                   (Tropic.fork q5 28 (Tropic.fork q5 26 (fun h => q21) (Tropic.fork q5 27 (fun h => q20) fun h => Scale.v (SlackS 600000000))) (Tropic.fork q5 29 (fun h => q22) (Tropic.fork q5 30 (fun h => Tropic.Step.cost q5 q22) fun h =>
                   q23))) (Tropic.fork q5 34 (Tropic.fork q5 32 (fun h => Tropic.Op.sub q5 2 (Scale.v (SlackS 600000000))) (Tropic.fork q5 33 (fun h => Tropic.Op.sub q5 q23 q12) fun h => q24)) (Tropic.fork q5 36 (Tropic.fork q5 35 (fun h =>
                   q25) fun h => q26) (Tropic.fork q5 37 (fun h => q27) fun h => Quote.x qi1)))) (Tropic.fork q5 45 (Tropic.fork q5 41 (Tropic.fork q5 39 (fun h => q29) (Tropic.fork q5 40 (fun h => q28) fun h => q30)) (Tropic.fork q5 43
                   (Tropic.fork q5 42 (fun h => q31) fun h => Tropic.Step.cost q5 q28) (Tropic.fork q5 44 (fun h => Tropic.Step.cost q5 q3) fun h => q32))) (Tropic.fork q5 48 (Tropic.fork q5 46 (fun h => Tropic.Step.cost q5 q32)
                   (Tropic.fork q5 47 (fun h => Params.loft z) fun h => Tropic.Step.cost q5 (Params.loft z))) (Tropic.fork q5 50 (Tropic.fork q5 49 (fun h => Scale.v (Params.bigger z)) fun h => Tropic.Step.cost q5 (Scale.v
                   (Params.bigger z))) (Tropic.fork q5 51 (fun h => z.bar) fun h => q33))))) }
                 have q35 := Tropic.spot_intro q5 q34 2 (Quote.y qi1) 47 rfl rfl
                 have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q34 0 q8 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 1 q7 47 rfl rfl) _ _ q35 (Tropic.Op.subRow q5 (Quote.y qi1) q7)
                 have q37 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q34 3 _ 47 rfl rfl) _ _ q35 _ _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) (Tropic.Op.subRow q5 q3 (Quote.y qi1))
                 have q38 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzPlus _ _ _ q36 _ q37)
                 let q40 := Tropic.Step.two q5
                 have q41 := @Iff.mp _ (¬Tropic.Cmp q5 q12 q3 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap z)))
                 have q42 := @Iff.mp _ (¬Tropic.Cmp q5 q40 (Scale.v z.G) q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                 have q43 := Tropic.Step.cmp_link q5 (Scale.v z.sharp) (Scale.v z.G) q9 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q42)
                 let q45 := Tropic.Step.zero q5
                 have q47 := fun (q44 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q45 q6) (Slot.t_pos (Quote.s qi1)) (Tropic.Step.of_zero q5 q6 true q44)
                 have q50 := fun (q48 : Tropic.Good q5 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q5 true true q11) (Tropic.Op.ltNot q5 q45 q11) (HB.ell_pos q10) (Tropic.Step.of_zero q5 q11 true q48)
                 have q51 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q34 6 q6 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 1 q7 47 rfl rfl) rfl
                   (Tropic.Step.prod_nz q5 q6 q11 q7 rfl q47 q50)
                 have q52 := Tropic.spot_intro q5 q34 8 (Tropic.Step.cost q5 q12) 47 rfl rfl
                 have q53 := Tropic.Mag.marked _ _ _ _ _ q52 (Tropic.Mag.rootMark q5 q12)
                 let q54 := Scale.v z.u
                 have q55 := @Iff.mp _ (¬Tropic.Cmp q5 q54 q12 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap z)))
                 have q56 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q5 q34 9 q12 47 rfl rfl) _ _ q52 (Tropic.Step.cost_lb q5 q12) (Tropic.Step.cmp_z _ _ _ _ q55) (Tropic.Mag.twoMark q5 q12)
                 have q57 := Tropic.Mag.ofUnit _ _ q12 _ q51
                 have q58 := Tropic.Mag.plus _ _ _ _ q53 _ q56
                 have q59 := Tropic.spot_intro q5 q34 10 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 47 rfl rfl
                 have q61 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q5 q34 _ (@Tropic.Lin.radd q5 q34 q13 _ (@Tropic.spot_intro q5 q34 11 q13 47 rfl rfl) q11 _ (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) q9 _
                   (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) (@Tropic.Op.subRow q5 q9 q11))) 2
                 have q62 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q34 12 2 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.Op.castRow q5 2)
                 have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q34 _ (@Tropic.Lin.radd q5 q34 _ _ (@Tropic.spot_intro q5 q34 13 _ 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 12 2 47 rfl rfl) _ _
                   (@Tropic.spot_intro q5 q34 14 _ 47 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.radd q5 q34 _ _ (@Tropic.spot_intro q5 q34 15 _ 47 rfl rfl) _ _ q59 _ _ (@Tropic.spot_intro q5 q34 14 _ 47 rfl rfl)
                   (@Tropic.Op.subRow q5 _ _))
                 have q64 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q61 _ q62) _ q63
                 have q67 := fun (q65 : ¬Tropic.Good q5 true false q13) => @Iff.mp (q11 < 1) _ (Tropic.Op.ltNot q5 q11 q9) (Slot.ell_lt (Quote.s qi1)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q9 q11) (@Tropic.Step.sign_cover q5 q13 q65))
                 have q68 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q5 q34 11 q13 47 rfl rfl) (Classical.byContradiction q67)
                 have q69 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 11)) q68 2
                 have q70 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q64) _ q69
                 have q71 := Tropic.spot_intro q5 q34 13 (Tropic.Op.sub q5 (Scale.v ⊥) 2) 47 rfl rfl
                 have q72 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ _) Scale.v_bot)
                 have q73 := Tropic.spot_intro q5 q34 15 (Tropic.Op.sub q5 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 47 rfl rfl
                 have q74 := Tropic.Op.eqSub q5 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
                 have q75 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) q74 rfl
                 have q76 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ q73 (Tropic.Step.of_zero _ _ true q75)
                 have q80 := fun (q60 : ¬Tropic.Promo q5 true q11 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 10)))
                   (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q59 q60) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 15))) q76 :); have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 13))
                   (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q71 q72) _ q77 :); (Tropic.Lin.finish q5 q34 true q11 true (Tropic.Pack.spot (Nat.pow 47 7)) (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 11)) (Tropic.Pack.spot
                                                                            (Nat.pow 47 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 5))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 12)) 1)
                                                                            (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 5)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 47 13)) (Tropic.Pack.spot (Nat.pow 47 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 14))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 47 15)) (Tropic.Pack.spot (Nat.pow 47 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 14)))))) (Tropic.Pack.times (Tropic.Pack.spot
                                                                            (Nat.pow 47 11)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 13)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 10))) (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 47 15)))))) (Tropic.Lin.plus _ _ _ _ _ q70 _ q78) 1 (@Tropic.checked q5 q34 _ 47 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 q45 q11)
                   (HB.ell_pos q10)) :)
                 have q81 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q80)
                 have q82 := Tropic.Mag.weak _ _ _ q40 _ _ q59 _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q40 _ _ q81 q50) (Tropic.Mag.twoMark q5 q12)
                 have q83 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) _ _ q59 q81 q50 (Tropic.Mag.twoMark q5 q12)
                 have q86 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q6 q12)) (Tropic.Op.leSub q5 q6 q12) (And.right (@And.right _ _ (@And.left _ _ h)))
                 have q87 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro q5 q34 16 _ 47 rfl rfl) q86
                 have q91 := fun (q84 : ¬Tropic.Promo q5 true q6 q12) => have q85 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q34 9 q12 47 rfl rfl) q84 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 47 9))) q85 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 16))) q87 :); have q89 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q34 _ q6 _ (@Tropic.Lin.radd q5 q34 _ _
                   (@Tropic.spot_intro q5 q34 16 _ 47 rfl rfl) q12 _ (Tropic.spot_intro q5 q34 9 q12 47 rfl rfl) q6 _ (Tropic.spot_intro q5 q34 6 q6 47 rfl rfl) (@Tropic.Op.subRow q5 q6 q12))) _ q88 :);
                   (Tropic.Lin.finish q5 q34 true q6 true (Tropic.Pack.spot (Nat.pow 47 6)) (Tropic.spot_intro q5 q34 6 q6 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 16))
                      (Tropic.Pack.spot (Nat.pow 47 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 47 16))))) q89 0 (@Tropic.checked q5 q34 _ 47 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 q45 q6) (Slot.t_pos (Quote.s qi1))) :)
                 have q92 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q91)
                 have q93 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q5 q34 6 q6 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 9 q12 47 rfl rfl) q92 q47 (Tropic.Mag.twoMark q5 q12)
                 have q94 := @Iff.mp _ (¬Tropic.Cmp q5 q54 q3 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide z)))
                 have q99 := fun (q39 : Tropic.Cmp q5 q40 q3 q7) => have q95 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 1 q7 47 rfl rfl) q39 (Tropic.Step.cmp_z _ _ _ _ q94)
                   (Tropic.Mag.twoMark q5 q12) :); have q96 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q82 _ q83) _ (Tropic.Mag.plus _ _ _ _ q93 _ q95) :); have q97 := (Tropic.Mag.plus _ _ _ _
                   (Tropic.Mag.plus _ _ _ _ q57 _ q58) _ q96 :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) q41 q43 _ q97
                   (@Tropic.checked q5 q34 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ q98 :)
                 have q100 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q34 1 q7 47 rfl rfl) q99
                 have q101 := Tropic.Lin.plus _ _ _ _ _ q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1))) q100
                 have q104 := Tropic.spot_intro q5 q34 19 (Slot.mu (Quote.s qi1) / Slot.b (Quote.s qi1)) 47 rfl rfl
                 have q107 := fun (q105 : ¬Tropic.Good q5 true false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q45 q6) (Slot.t_pos (Quote.s qi1)) (Tropic.Step.sign_cover _ _ q105)
                 have q110 := fun (q108 : ¬Tropic.Good q5 true false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q5 true true q11) (Tropic.Op.ltNot q5 q45 q11) (HB.ell_pos q10) (Tropic.Step.sign_cover _ _ q108)
                 have q111 := Tropic.Step.prod_sign q5 q6 q11 q7 rfl false false (Classical.byContradiction q107) (Classical.byContradiction q110)
                 let q112 := Tropic.Op.inv q5 q16
                 have q114 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzNeg q5 q34 _ (@Tropic.Lin.radd q5 q34 _ _ (@Tropic.spot_intro q5 q34 20 _ 47 rfl rfl) q17 _ (@Tropic.spot_intro q5 q34 21 q17 47 rfl rfl) q16 _
                   (Tropic.spot_intro q5 q34 22 q16 47 rfl rfl) (@Tropic.Op.subRow q5 q16 q17)))
                 have q117 := fun (q115 : ¬Tropic.Good q5 true false q23) => @Iff.mp (0 < q17) (¬Tropic.Good q5 true true q17) (Tropic.Op.ltNot q5 q45 q17) (HB.a_pos q10) (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q17 q23 rfl _ _)
                   (@Tropic.Step.sign_cover q5 q23 q115))
                 have q118 := Iff.mp (Tropic.Step.inv_good q5 q17 q23 rfl true false) (Classical.byContradiction q117)
                 have q119 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q5 q34 21 q17 47 rfl rfl) q118
                 have q122 := fun (q120 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q16 q17)) => Iff.mp (Tropic.Op.ltNot q5 q17 q16) (HB.lt q10) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q16 q17) (@Tropic.Step.sign_cover q5 _ q120))
                 have q123 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q5 q34 20 _ 47 rfl rfl) (Classical.byContradiction q122)
                 have q124 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 21)) q119 (Tropic.Pack.spot (Nat.pow 47 20)) q123
                 have q126 := fun (q113 : ¬Tropic.Good q5 true false q16) => Tropic.Lin.finish q5 q34 true q16 false (Tropic.Pack.spot (Nat.pow 47 22)) (Tropic.spot_intro q5 q34 22 q16 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 20)) (Tropic.Pack.spot (Nat.pow 47 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 22))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 21))
                   (Tropic.Pack.spot (Nat.pow 47 20)))) (Tropic.Lin.plus _ _ _ _ _ q114 _ q124) 0 (@Tropic.checked q5 q34 _ 47 rfl rfl) q113
                 have q127 := Iff.mpr (Tropic.Step.inv_good q5 q16 q112 rfl true false) (Classical.byContradiction q126)
                 have q128 := Tropic.Step.prod_sign q5 q7 q112 (Slot.mu (Quote.s qi1) / Slot.b (Quote.s qi1)) (Tropic.Op.divRow q5 q7 q16) false false q111 q127
                 have q129 := Tropic.spot_intro q5 q34 17 (Tropic.Op.sub q5 (Slot.mu (Quote.s qi1) / Slot.b (Quote.s qi1)) q15) 47 rfl rfl
                 have q130 := Tropic.Op.leSub q5 (Slot.mu (Quote.s qi1) / Slot.b (Quote.s qi1)) q15
                 have q131 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Slot.mu (Quote.s qi1) / Slot.b (Quote.s qi1)) q15)) q130 (@And.left _ _ (@Slot.nu_bounds _))
                 have q132 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 19)) (Tropic.Lin.ofGood _ _ _ q15 false _ _ q104 q128) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 17))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q129 q131)
                 have q133 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q34 _ q15 _ (@Tropic.Lin.radd q5 q34 _ _ (@Tropic.spot_intro q5 q34 17 _ 47 rfl rfl) q15 _ (Tropic.spot_intro q5 q34 18 q15 47 rfl rfl) _ _
                   (@Tropic.spot_intro q5 q34 19 _ 47 rfl rfl) (@Tropic.Op.subRow q5 _ q15))) _ q132
                 have q135 := fun (q103 : ¬Tropic.Good q5 true false q15) => Tropic.Lin.finish q5 q34 true q15 false (Tropic.Pack.spot (Nat.pow 47 18)) (Tropic.spot_intro q5 q34 18 q15 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 17)) (Tropic.Pack.spot (Nat.pow 47 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 19)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 19)) (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 47 17))))) q133 0 (@Tropic.checked q5 q34 _ 47 rfl rfl) q103
                 have q138 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzNeg q5 q34 _ (@Tropic.Lin.radd q5 q34 q19 _ (@Tropic.spot_intro q5 q34 23 q19 47 rfl rfl) q2 _ (Tropic.spot_intro q5 q34 24 q2 47 rfl rfl) q18 _
                   (@Tropic.spot_intro q5 q34 25 q18 47 rfl rfl) (@Tropic.Op.subRow q5 q18 q2)))
                 have q140 := @Nat.le_of_ble_eq_true (Nat.succ 580000000) 590000000 rfl
                 have q141 := @Iff.mp _ (¬Tropic.Cmp q5 q22 q2 q9) (@Iff.refl _) (Slack_gap q140)
                 let q144 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q22 q12) q3) q32) q28) (Params.loft z)) (Scale.v (Params.bigger z)))
                   (Slack 600000000)
                 have q147 := fun (q145 : Tropic.Good q5 false false q23) => @Iff.mp (0 < q17) (¬Tropic.Good q5 true true q17) (Tropic.Op.ltNot q5 q45 q17) (HB.a_pos q10) (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q17 q23 rfl _ _)
                   (@Tropic.Step.of_zero q5 q23 _ q145))
                 have q148 := Tropic.Step.prod_nz q5 q7 q23 q20 (Tropic.Op.divRow q5 q7 q17) (Tropic.Step.prod_nz q5 q6 q11 q7 rfl q47 q50) q147
                 have q149 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q34 1 q7 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 31 q23 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 27 q20 47 rfl rfl) (Tropic.Op.divRow q5 q7 q17) q148
                 have q152 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 q144 _ _ (@Tropic.Mag.leftMark q5 q144 _ _ (@Tropic.Mag.rootMark q5 q144)))
                 have q153 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q152)
                 have q154 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q153)
                 have q155 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q52 q154) 2
                 have q156 := Tropic.Mag.plus _ _ _ _ q155 _ (@Tropic.Mag.times q5 q34 q144 _ (@Tropic.Mag.weak q5 q34 q144 q40 q12 _ (Tropic.spot_intro q5 q34 9 q12 47 rfl rfl) _ _ q52 (Tropic.Step.cost_lb q5 q12)
                   (Tropic.Step.cmp_z _ _ _ _ q55) (@Tropic.Mag.twoMark q5 q144)) 2)
                 have q157 := Tropic.Mag.plus _ _ _ _ q156 _ (@Tropic.Mag.plus q5 q34 q144 _ (@Tropic.Mag.marked q5 q34 q144 q3 _ (@Tropic.spot_intro q5 q34 44 _ 47 rfl rfl) (@Tropic.Mag.rightMark q5 q144 _ q3 q153)) _
                   (@Tropic.Mag.weak q5 q34 q144 q40 q3 _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q34 44 _ 47 rfl rfl) (@Tropic.Step.cost_lb q5 q3) (Tropic.Step.cmp_z _ _ _ _ q94)
                   (@Tropic.Mag.twoMark q5 q144)))
                 have q158 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q34 46 _ 47 rfl rfl) (@Tropic.Mag.rightMark q5 q144 _ q32 (Tropic.Mag.leftMark _ _ _ _ q152))
                 have q159 := @Iff.mp _ (¬Tropic.Cmp q5 q54 q32 q9) (@Iff.refl _) (@And.left _ _ (@Params.gaps_basic z))
                 have q160 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q5 q34 45 q32 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q34 46 _ 47 rfl rfl) (Tropic.Step.cost_lb q5 q32) (Tropic.Step.cmp_z _ _ _ _ q159)
                   (Tropic.Mag.twoMark q5 q144)
                 have q163 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q34 36 q26 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 1 q7 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 35 q25 47 rfl rfl) (Tropic.Op.subRow q5 q25 q7)
                 have q164 := Tropic.Lin.rzPlus _ _ _ q163 _ (@Tropic.Lin.rzNeg q5 q34 _ (@Tropic.Lin.radd q5 q34 q27 _ (@Tropic.spot_intro q5 q34 37 q27 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q34 38 _ 47 rfl rfl) q3 _
                   (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) (@Tropic.Op.subRow q5 q3 _)))
                 have q165 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q34 _ q36) _ q164
                 have q166 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q34 52 q33 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 40 q28 47 rfl rfl) _ _ q35 (Tropic.Op.subRow q5 (Quote.y qi1) q28)
                 have q167 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q34 _ (@Tropic.Lin.radd q5 q34 q29 _ (@Tropic.spot_intro q5 q34 39 q29 47 rfl rfl) q28 _ (@Tropic.spot_intro q5 q34 40 q28 47 rfl rfl) _ _
                   (@Tropic.spot_intro q5 q34 38 _ 47 rfl rfl) (@Tropic.Op.subRow q5 _ q28))) _ q166
                 have q168 := Tropic.Lin.rzPlus _ _ _ q167 _ (@Tropic.Lin.rzPlus q5 q34 _ (@Tropic.Lin.radd q5 q34 q13 _ (Tropic.spot_intro q5 q34 11 q13 47 rfl rfl) q11 _ (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) q9 _
                   (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) (@Tropic.Op.subRow q5 q9 q11)) _ (@Tropic.Lin.radd q5 q34 q24 _ (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl) q9 _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) q3 _
                   (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) (@Tropic.Op.subRow q5 q3 q9)))
                 have q169 := Tropic.Lin.ofZero _ _ false q8 _ (Tropic.Lin.rzPlus _ _ _ q165 _ q168)
                 have q171 := Tropic.spot_intro q5 q34 28 (Scale.v (SlackS 600000000)) 47 rfl rfl
                 have q173 := Tropic.Lin.rzPlus _ _ _ q61 _ (@Tropic.Lin.rzPlus q5 q34 _ q62 _ (@Tropic.Lin.radd q5 q34 _ _ (@Tropic.spot_intro q5 q34 32 _ 47 rfl rfl) _ _ q171 _ _ (Tropic.spot_intro q5 q34 12 2 47 rfl rfl)
                   (@Tropic.Op.subRow q5 _ _)))
                 have q175 := Tropic.spot_intro q5 q34 32 (Tropic.Op.sub q5 2 (Scale.v (SlackS 600000000))) 47 rfl rfl
                 have q176 := Tropic.Op.leSub q5 2 (Scale.v (SlackS 600000000))
                 have q177 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v (SlackS 600000000)))) q176 (Scale.two_le (SlackS 600000000))
                 have q178 := Tropic.Lin.plus _ _ _ _ _ q69 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 32))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q175 q177)
                 have q180 := fun (q172 : ¬Tropic.Promo q5 true q11 (Scale.v (SlackS 600000000))) => have q174 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q173) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 28)))
                   (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q171 q172) :); (Tropic.Lin.finish q5 q34 true q11 true (Tropic.Pack.spot (Nat.pow 47 7)) (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 11)) (Tropic.Pack.spot (Nat.pow 47 7))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 47 5))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 12)) 1) (Tropic.Pack.swap
                                                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 32)) (Tropic.Pack.spot (Nat.pow 47 28)))
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 28)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                        (Nat.pow 47 11)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 32))))) (Tropic.Lin.plus _ _ _ _ _ q174 _ q178) 1 (@Tropic.checked q5 q34 _ 47 rfl rfl) (@Iff.mp _ _
                   (Tropic.Op.ltNot q5 q45 q11) (HB.ell_pos q10)) :)
                 have q181 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q180)
                 have q182 := Tropic.Mag.weak _ _ _ _ _ _ q171 _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) (@And.left _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_link _ q40 _ _ q181 q50) (@Tropic.Mag.rightMark q5 _ q12 _
                   (@Tropic.Mag.leftMark q5 _ _ q22 (@Tropic.Mag.rootMark q5 _)))
                 have q183 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q34 _ _ q51) _ q182
                 have q184 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q12 (Slack 600000000)) q22)
                 have q185 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q184)
                 have q186 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q52 q185) _ (@Tropic.Mag.weak q5 q34 _ q40 q12 _ (Tropic.spot_intro q5 q34 9 q12 47 rfl rfl) _ _ q52 (Tropic.Step.cost_lb q5 q12)
                   (Tropic.Step.cmp_z _ _ _ _ q55) (@Tropic.Mag.twoMark q5 _))
                 have q191 := fun (q189 : ¬Tropic.Good q5 true false q25) => @Iff.mp (0 < q22) (¬Tropic.Good q5 true true q22) (Tropic.Op.ltNot q5 q45 q22) (@And.left _ _ (@Slack_growth _)) (@Iff.mp _ _
                   (@Tropic.Step.inv_good q5 q22 q25 rfl _ _) (@Tropic.Step.sign_cover q5 q25 q189))
                 have q192 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q5 q34 35 q25 47 rfl rfl) (Classical.byContradiction q191)
                 have q197 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q34 _ (@Tropic.Lin.radd q5 q34 q13 _ (Tropic.spot_intro q5 q34 11 q13 47 rfl rfl) q11 _ (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) q9 _
                   (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) (@Tropic.Op.subRow q5 q9 q11))) _ (@Tropic.Lin.rzNeg q5 q34 _ (@Tropic.Lin.radd q5 q34 q24 _ (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl) q9 _
                   (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) q3 _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) (@Tropic.Op.subRow q5 q3 q9)))
                 have q198 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q34 _ q36 _ (@Tropic.Lin.rzNeg q5 q34 _ q163)) _ (Tropic.Lin.rzPlus _ _ _ q37 _ q197)
                 have q199 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) (Classical.byContradiction q110)
                 have q204 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q12 (Slack 600000000)) q22)
                 have q209 := @Nat.le_of_ble_eq_true (Nat.succ 590000000) 600000000 rfl
                 have q210 := @Iff.mp _ (¬Tropic.Cmp q5 (Slack 600000000) q22 q9) (@Iff.refl _) (Slack_gap q209)
                 have q211 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q5 q34 29 q22 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q34 30 _ 47 rfl rfl) (Tropic.Step.cost_lb q5 q22) (Tropic.Step.cmp_z _ _ _ _ q210) q204
                 have q212 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q34 _ q22 _ (@Tropic.spot_intro q5 q34 30 _ 47 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q22 q184)) _ q211
                 have q213 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q34 _ _ (@Tropic.Mag.ofOne q5 q34 _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl))) _ q212
                 have q214 := Tropic.checked q5 q34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 5))
                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 30))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 30)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 29))))))) 47 rfl rfl
                 have q215 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 29 q22 47 rfl rfl) q210 q43 _ q213 q214
                 have q216 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl)
                 have q217 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Tropic.Mag.join q5 q12 (Slack 600000000)) q22) _ (Tropic.Mag.negUnit _ _ _ q216)
                 have q218 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Tropic.Mag.join q5 q12 (Slack 600000000)) q22) _ q51
                 have q225 := Tropic.Lin.ofZero _ _ false q15 _ (@Tropic.Lin.rzNeg q5 q34 _ (@Tropic.Lin.radd q5 q34 q21 _ (Tropic.spot_intro q5 q34 26 q21 47 rfl rfl) q20 _ (Tropic.spot_intro q5 q34 27 q20 47 rfl rfl) q15 _
                   (Tropic.spot_intro q5 q34 18 q15 47 rfl rfl) (@Tropic.Op.subRow q5 q15 q20)))
                 have q236 := Tropic.Lin.ofZero _ _ true q21 _ (@Tropic.Lin.rzPlus q5 q34 _ (@Tropic.Lin.radd q5 q34 _ _ q129 q15 _ (Tropic.spot_intro q5 q34 18 q15 47 rfl rfl) _ _ q104 (@Tropic.Op.subRow q5 _ q15)) _
                   (@Tropic.Lin.radd q5 q34 q21 _ (Tropic.spot_intro q5 q34 26 q21 47 rfl rfl) q20 _ (Tropic.spot_intro q5 q34 27 q20 47 rfl rfl) q15 _ (Tropic.spot_intro q5 q34 18 q15 47 rfl rfl) (@Tropic.Op.subRow q5 q15 q20)))
                 have q238 := fun (q237 : Tropic.Promo q5 false q21 (Slot.mu (Quote.s qi1) / Slot.b (Quote.s qi1))) => Tropic.Step.promo_sign _ _ _ _ q237 q128
                 have q239 := Tropic.Lin.plus _ _ _ _ _ q236 (Tropic.Pack.spot (Nat.pow 47 19)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q104 q238)
                 have q255 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q23 q12)) (Tropic.Op.leSub q5 q23 q12) (And.left (@And.right _ _ (@And.left _ _ h)))
                 have q256 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q5 q34 33 _ 47 rfl rfl) q255
                 have q261 := fun (q259 : Tropic.Good q5 true true q23) => @Iff.mp (0 < q17) (¬Tropic.Good q5 true true q17) (Tropic.Op.ltNot q5 q45 q17) (HB.a_pos q10) (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q17 q23 rfl _ _) q259)
                 have q263 := fun (q253 : ¬Tropic.Cmp q5 q40 q23 q12) => have q254 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q34 9 q12 47 rfl rfl) q253 :); have q257 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 47 9))) q254 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 33))) q256 :); have q258 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q34 _ q23 _ (@Tropic.Lin.radd q5 q34 _ _
                   (@Tropic.spot_intro q5 q34 33 _ 47 rfl rfl) q12 _ (Tropic.spot_intro q5 q34 9 q12 47 rfl rfl) q23 _ (Tropic.spot_intro q5 q34 31 q23 47 rfl rfl) (@Tropic.Op.subRow q5 q23 q12))) _ q257 :);
                   (Tropic.Lin.finish q5 q34 true q23 true (Tropic.Pack.spot (Nat.pow 47 31)) (Tropic.spot_intro q5 q34 31 q23 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 33))
                      (Tropic.Pack.spot (Nat.pow 47 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 31)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 47 33))))) q258 0 (@Tropic.checked q5 q34 _ 47 rfl rfl) q261 :)
                 have q264 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 31 q23 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 9 q12 47 rfl rfl) (Classical.byContradiction q263) q147 q204
                 have q265 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q34 _ q40 q6 _ (Tropic.spot_intro q5 q34 6 q6 47 rfl rfl) q12 _ (Tropic.spot_intro q5 q34 9 q12 47 rfl rfl) q92 q47 q204) _ q264
                 have q275 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q5 q34 _ (@Tropic.Lin.radd q5 q34 q13 _ (Tropic.spot_intro q5 q34 11 q13 47 rfl rfl) q11 _ (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) q9 _
                   (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) (@Tropic.Op.subRow q5 q9 q11)))
                 have q277 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) (Classical.byContradiction q110)
                 have q281 := fun (q279 : Tropic.Good q5 true true q13) => @Iff.mp (q11 < 1) _ (Tropic.Op.ltNot q5 q11 q9) (Slot.ell_lt (Quote.s qi1)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q9 q11) q279)
                 have q283 := fun (q274 : ¬Tropic.Cmp q5 q40 q13 q9) => have q276 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) q274 :); have q278 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 47 5))) q276 (Tropic.Pack.spot (Nat.pow 47 7)) q277 :); (Tropic.Lin.finish q5 q34 true q13 true (Tropic.Pack.spot (Nat.pow 47 11)) (Tropic.spot_intro q5 q34 11 q13 47 rfl rfl) (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 11)) (Tropic.Pack.spot (Nat.pow 47 7)))
                                                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 5)))
                                                                                                         (Tropic.Pack.spot (Nat.pow 47 7)))) (Tropic.Lin.plus _ _ _ _ _ q275 _ q278) 0 (@Tropic.checked q5 q34 _ 47 rfl rfl) q281 :)
                 have q287 := fun (q284 : Tropic.Good q5 false false q13) => have q285 := (@Iff.mpr _ (Tropic.Good q5 true true q13) (Tropic.Op.leSub q5 q9 q11) (Tropic.Step.of_zero _ _ true q284) :);
                   (@Iff.mp (q11 < 1) _ (Tropic.Op.ltNot q5 q11 q9) (Slot.ell_lt (Quote.s qi1)) q285 :)
                 have q288 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 11 q13 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) (Classical.byContradiction q283) q287 (Tropic.Mag.twoMark q5 q12)
                 have q291 := fun (q273 : Tropic.Cmp q5 q40 q3 q13) => have q289 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 11 q13 47 rfl rfl) q273
                   (Tropic.Step.cmp_z _ _ _ _ q94) (Tropic.Mag.twoMark q5 q12) :); have q290 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) q41 q43 _
                   (Tropic.Mag.plus _ _ _ _ q288 _ q289) (@Tropic.checked q5 q34 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ q290 :)
                 have q292 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q34 11 q13 47 rfl rfl) q291
                 have q301 := fun (q298 : Tropic.Good q5 false false q24) => have q299 := (@Iff.mpr _ (Tropic.Good q5 true true q24) (Tropic.Op.leSub q5 q3 q9) (Tropic.Step.of_zero _ _ true q298) :);
                   (@Iff.mp (1 < q3) _ (Tropic.Op.ltNot q5 q9 q3) (And.left (Params.gaps_floorWide z)) q299 :)
                 have q312 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q216) 2
                 have q313 := Tropic.Mag.plus _ _ _ _ q312 _ (@Tropic.Mag.ofUnit q5 q34 q12 _ (@Tropic.Mag.negUnit q5 q34 _ (@Tropic.Mag.ofInv q5 q34 q22 _ (Tropic.spot_intro q5 q34 29 q22 47 rfl rfl) q25 _
                   (Tropic.spot_intro q5 q34 35 q25 47 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q210))))
                 have q314 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999999) q22 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                 have q315 := Tropic.Mag.strong _ _ q12 _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 29 q22 47 rfl rfl) q314 q43
                 have q322 := And.right (@And.right _ _ (@And.right _ _ (@And.right _ _ h)))
                 have q323 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q3 (Quote.y qi1))) (Tropic.Op.leSub q5 q3 (Quote.y qi1)) (And.left q322)
                 have q324 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro q5 q34 3 _ 47 rfl rfl) q323
                 have q325 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q5 q34 11 q13 47 rfl rfl) (Classical.byContradiction q67)
                 have q326 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3))) q324 (Tropic.Pack.spot (Nat.pow 47 11)) q325
                 have q330 := fun (q328 : Tropic.Good q5 true true q24) => @Iff.mp (1 < q3) _ (Tropic.Op.ltNot q5 q9 q3) (And.left (Params.gaps_floorWide z)) (@Iff.mpr _ _ (Tropic.Op.leSub q5 q3 q9) q328)
                 have q349 := Tropic.Mag.plus _ _ _ _ q57 _ (@Tropic.Mag.ofUnit q5 q34 q12 _ (@Tropic.Mag.negUnit q5 q34 _ (@Tropic.Mag.ofInv q5 q34 q22 _ (Tropic.spot_intro q5 q34 29 q22 47 rfl rfl) q25 _
                   (Tropic.spot_intro q5 q34 35 q25 47 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q210))))
                 have q350 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q312 _ q349) _ (@Tropic.Mag.plus q5 q34 q12 _ q53 _ (@Tropic.Mag.plus q5 q34 q12 _ q56 _ (@Tropic.Mag.strong q5 q34 q12 _ q9 _
                   (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) q22 _ (Tropic.spot_intro q5 q34 29 q22 47 rfl rfl) q210 q43)))
                 have q355 := Tropic.Mag.strong _ _ q12 _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 29 q22 47 rfl rfl) q210 q43
                 have q356 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q34 q12 _ (@Tropic.Mag.negUnit q5 q34 _ (@Tropic.Mag.ofInv q5 q34 q22 _ (Tropic.spot_intro q5 q34 29 q22 47 rfl rfl) q25 _
                   (Tropic.spot_intro q5 q34 35 q25 47 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q210)))) _ q355
                 have q394 := Tropic.checked q5 q34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 36)) (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 47 35)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.spot (Nat.pow 47 35)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 36)) 1))) 47 rfl rfl
                 have q418 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q34 _ _ (@Tropic.Mag.ofUnit q5 q34 _ _ q149) _ (@Tropic.Mag.times q5 q34 _ _ q182 2)) _ (@Tropic.Mag.plus q5 q34 _ _ (@Tropic.Mag.times q5 q34 _ _
                   (Tropic.Mag.marked _ _ _ _ _ q52 q185) 3) _ (@Tropic.Mag.times q5 q34 _ _ (@Tropic.Mag.weak q5 q34 _ q40 q12 _ (Tropic.spot_intro q5 q34 9 q12 47 rfl rfl) _ _ q52 (Tropic.Step.cost_lb q5 q12)
                   (Tropic.Step.cmp_z _ _ _ _ q55) q204) 3))
                 have q434 := Tropic.Mag.plus _ _ _ _ q183 _ (@Tropic.Mag.plus q5 q34 _ _ (Tropic.Mag.marked _ _ _ _ _ q52 q185) _ (@Tropic.Mag.plus q5 q34 _ _ (@Tropic.Mag.weak q5 q34 _ q40 q12 _
                   (Tropic.spot_intro q5 q34 9 q12 47 rfl rfl) _ _ q52 (Tropic.Step.cost_lb q5 q12) (Tropic.Step.cmp_z _ _ _ _ q55) q204) _ (@Tropic.Mag.weak q5 q34 _ q40 q11 _
                   (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) _ _ q171 q181 q50 q204)))
                 have q464 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (Params.bigger z)) z.bar q9) (@Iff.refl _) (@And.right _ _ (@Params.gaps_bigger z))
                 have q465 := Tropic.Mag.ofUnit _ _ q54 _ (Tropic.Mag.negUnit _ _ _ q216)
                 have q468 := fun (q466 : Tropic.Good q5 false false q31) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q466)
                 have q473 := fun (q463 : Tropic.Cmp q5 q40 q31 q9) => have q469 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 42 q31 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) q463 q468
                   (Tropic.Mag.twoMark q5 q54) :); have q470 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q34 42 q31 47 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q465 _ q469) (@Tropic.checked q5 q34 _ 47 rfl rfl) :);
                   have q471 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 51 z.bar 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) (low_bar m) (Tropic.Step.cmp_z _ _ _ _ q464) q470 :);
                   have q472 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 51 z.bar 47 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))) q43 _ q471
                   (@Tropic.checked q5 q34 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ q472 :)
                 have q474 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q22 (Slack 600000000)) q12) q3) q32) q28)
                   (Params.loft z)) (Scale.v (Params.bigger z)))
                 have q475 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q5 q34 42 q31 47 rfl rfl) _ _ q171 (Tropic.Step.cost_ub _ _ q473) q468 q474
                 have q476 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q22 (Slack 600000000)) q12) q3) q32) q28)
                   (Params.loft z)) (Scale.v (Params.bigger z)))
                 have q477 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q476)
                 have q478 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q477)
                 have q479 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q478)
                 have q480 := Tropic.Mag.weak _ _ _ _ _ _ q171 _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) (@And.left _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_link _ q40 _ _ q181 q50) (Tropic.Mag.rightMark _ _ _ _ q479)
                 have q481 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q34 _ _ (Tropic.Mag.negUnit _ _ _ q216)) _ (Tropic.Mag.plus _ _ _ _ q475 _ q480)
                 have q482 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q34 42 q31 47 rfl rfl) _ q481 (@Tropic.checked q5 q34 _ 47 rfl rfl)
                 have q483 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q34 42 q31 47 rfl rfl) q482
                 have q486 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q34 _ _ (@Tropic.Mag.marked q5 q34 _ q12 _ q52 (@Tropic.Mag.rightMark q5 _ _ q12 (Tropic.Mag.leftMark _ _ _ _ q478))) 2) _ (@Tropic.Mag.plus q5 q34 _ _
                   (@Tropic.Mag.times q5 q34 _ _ (@Tropic.Mag.weak q5 q34 _ q40 q12 _ (Tropic.spot_intro q5 q34 9 q12 47 rfl rfl) _ _ q52 (Tropic.Step.cost_lb q5 q12) (Tropic.Step.cmp_z _ _ _ _ q55) q474) 2) _
                   (@Tropic.Mag.marked q5 q34 _ q28 _ (@Tropic.spot_intro q5 q34 43 _ 47 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q28 q477)))
                 have q487 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q34 _ _ (@Tropic.Mag.weak q5 q34 _ q40 _ _ q171 q31 _ (Tropic.spot_intro q5 q34 42 q31 47 rfl rfl) (@Tropic.Step.cost_lb q5 _)
                   (Tropic.Step.cmp_link _ q40 _ _ q181 q50) q474) _ (@Tropic.Mag.ofUnit q5 q34 _ _ q149)) _ q486
                 have q488 := Tropic.spot_intro q5 q34 43 (Tropic.Step.cost q5 q28) 47 rfl rfl
                 have q489 := And.left (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps z)))
                 have q490 := @Iff.mp _ (¬Tropic.Cmp q5 q32 q28 q9) (@Iff.refl _) q489
                 have q491 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q5 q34 40 q28 47 rfl rfl) _ _ q488 (Tropic.Step.cost_lb q5 q28) (Tropic.Step.cmp_z _ _ _ _ q490) q474
                 have q492 := Tropic.Mag.plus _ _ _ _ q491 _ (@Tropic.Mag.weak q5 q34 _ q40 q11 _ (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) _ _ q171 q181 q50 q474)
                 have q495 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q34 41 q30 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 40 q28 47 rfl rfl) (Tropic.Op.subRow q5 q28 q9)
                 have q496 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q34 _ (@Tropic.Lin.radd q5 q34 q24 _ (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl) q9 _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) q3 _
                   (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) (@Tropic.Op.subRow q5 q3 q9))) _ q495
                 have q497 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q34 _ (@Tropic.Lin.radd q5 q34 q27 _ (Tropic.spot_intro q5 q34 37 q27 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q34 38 _ 47 rfl rfl) q3 _
                   (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) (@Tropic.Op.subRow q5 q3 _)) _ (@Tropic.Lin.radd q5 q34 q29 _ (@Tropic.spot_intro q5 q34 39 q29 47 rfl rfl) q28 _ (Tropic.spot_intro q5 q34 40 q28 47 rfl rfl) _ _
                   (@Tropic.spot_intro q5 q34 38 _ 47 rfl rfl) (@Tropic.Op.subRow q5 _ q28))) _ q496
                 have q498 := And.left (@And.right _ _ (@And.right _ _ (@And.right _ _ h)))
                 have q499 := @Iff.mp _ (Tropic.Good q5 true true q29) (Tropic.Op.leSub q5 (Quote.x qi1) q28) q498
                 have q500 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q5 q34 39 q29 47 rfl rfl) q499
                 have q501 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q27 _ q497) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 39))) q500
                 have q504 := fun (q502 : ¬Tropic.Good q5 true false q24) => @Iff.mp (1 < q3) _ (Tropic.Op.ltNot q5 q9 q3) (And.left (Params.gaps_floorWide z)) (@Iff.mpr _ _ (Tropic.Op.leSub q5 q3 q9) (@Tropic.Step.sign_cover q5 q24 q502))
                 have q505 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl) (Classical.byContradiction q504)
                 have q509 := @Iff.mp _ (Tropic.Good q5 true true q27) (Tropic.Op.leSub q5 q3 (Quote.x qi1)) (@And.left _ _ (@And.right _ _ (@And.right _ _ h)))
                 have q518 := fun (q516 : ¬Tropic.Good q5 true false q9) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q516)
                 have q519 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) (Classical.byContradiction q518)
                 have q525 := fun (q523 : Tropic.Good q5 true true q30) => @Iff.mp (1 < q28) _ (Tropic.Op.ltNot q5 q9 q28) (@And.left _ _ (@Params.ledge_gaps z)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q28 q9) q523)
                 have q527 := fun (q515 : ¬Tropic.Promo q5 true q30 q28) => have q520 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q34 40 q28 47 rfl rfl) q515 :); have q521 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                   (Nat.pow 47 5)) q519 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 40))) q520 :); have q522 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q34 _ q30 _ (@Tropic.Lin.rzNeg q5 q34 _ q495)) _ q521 :);
                   (Tropic.Lin.finish q5 q34 true q30 true (Tropic.Pack.spot (Nat.pow 47 41)) (Tropic.spot_intro q5 q34 41 q30 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 47 41)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 40))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 47 40))))) q522 0 (@Tropic.checked q5 q34 _ 47 rfl rfl) q525 :)
                 have q528 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q527)
                 have q532 := fun (q529 : Tropic.Good q5 false false q30) => have q530 := (@Iff.mpr _ (Tropic.Good q5 true true q30) (Tropic.Op.leSub q5 q28 q9) (Tropic.Step.of_zero _ _ true q529) :);
                   (@Iff.mp (1 < q28) _ (Tropic.Op.ltNot q5 q9 q28) (And.left (Params.ledge_gaps z)) q530 :)
                 have q533 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q5 q34 41 q30 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 40 q28 47 rfl rfl) q528 q532 q474
                 have q538 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q34 _ _ q216) _ (@Tropic.Mag.plus q5 q34 _ _ (@Tropic.Mag.marked q5 q34 _ q22 _ (@Tropic.spot_intro q5 q34 30 _ 47 rfl rfl)
                   (@Tropic.Mag.leftMark q5 _ q22 _ q479)) _ (@Tropic.Mag.weak q5 q34 _ q40 q22 _ (Tropic.spot_intro q5 q34 29 q22 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q34 30 _ 47 rfl rfl) (Tropic.Step.cost_lb q5 q22)
                   (Tropic.Step.cmp_z _ _ _ _ q210) q474))
                 have q539 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 29 q22 47 rfl rfl) q210 q43 _ q538 q214
                 have q540 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q34 _ _ q216) _ (@Tropic.Mag.plus q5 q34 _ _ (@Tropic.Mag.marked q5 q34 _ q3 _ (@Tropic.spot_intro q5 q34 44 _ 47 rfl rfl)
                   (@Tropic.Mag.rightMark q5 _ _ q3 q478)) _ (@Tropic.Mag.weak q5 q34 _ q40 q3 _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q34 44 _ 47 rfl rfl) (@Tropic.Step.cost_lb q5 q3)
                   (Tropic.Step.cmp_z _ _ _ _ q94) q474))
                 have q541 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) q41 q43 _ q540 (@Tropic.checked q5 q34 _ 47 rfl rfl)
                 have q543 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q34 _ _ q216) _ (@Tropic.Mag.plus q5 q34 _ _ (@Tropic.Mag.marked q5 q34 _ q32 _ (@Tropic.spot_intro q5 q34 46 _ 47 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q32
                   (Tropic.Mag.leftMark _ _ _ _ q477))) _ (@Tropic.Mag.weak q5 q34 _ q40 q32 _ (Tropic.spot_intro q5 q34 45 q32 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q34 46 _ 47 rfl rfl) (Tropic.Step.cost_lb q5 q32)
                   (Tropic.Step.cmp_z _ _ _ _ q159) q474))
                 have q544 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 45 q32 47 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _
                   (Params.ledge_gaps z)))) q43 _ q543 (@Tropic.checked q5 q34 _ 47 rfl rfl)
                 have q545 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q34 _ _ q216) _ (@Tropic.Mag.plus q5 q34 _ _ (@Tropic.Mag.marked q5 q34 _ q28 _ q488 (@Tropic.Mag.rightMark q5 _ _ q28 q477)) _ q491)
                 have q546 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 40 q28 47 rfl rfl) q490 q43 _ q545 (@Tropic.checked q5 q34 _ 47 rfl rfl)
                 have q548 := Tropic.spot_intro q5 q34 47 (Params.loft z) 47 rfl rfl
                 have q549 := @Iff.mp _ (¬Tropic.Cmp q5 q28 (Params.loft z) q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@And.right _ _ (Params.ledge_gaps z))))
                 have q550 := Tropic.spot_intro q5 q34 48 (Tropic.Step.cost q5 (Params.loft z)) 47 rfl rfl
                 have q551 := @Iff.mp _ (¬Tropic.Cmp q5 q32 (Params.loft z) q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.loft_gaps z)))
                 have q552 := Tropic.Mag.weak _ _ _ q40 _ _ q548 _ _ q550 (Tropic.Step.cost_lb q5 (Params.loft z)) (Tropic.Step.cmp_z _ _ _ _ q551) q474
                 have q553 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q34 _ _ _ (@Tropic.spot_intro q5 q34 48 _ 47 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q476))) _ q552
                 have q554 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q34 _ _ q216) _ q553
                 have q555 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ q548 q549 q43 _ q554 (@Tropic.checked q5 q34 _ 47 rfl rfl)
                 have q556 := Tropic.spot_intro q5 q34 49 (Scale.v (Params.bigger z)) 47 rfl rfl
                 have q557 := @Iff.mp _ (¬Tropic.Cmp q5 (Params.loft z) (Scale.v (Params.bigger z)) q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.loft_gaps z)))
                 have q558 := Tropic.Step.cost_lb q5 (Scale.v (Params.bigger z))
                 have q559 := @Iff.mp _ (¬Tropic.Cmp q5 q32 (Scale.v (Params.bigger z)) q9) (@Iff.refl _) (@And.left _ _ (@Params.gaps_bigger z))
                 have q560 := Tropic.Mag.weak _ _ _ q40 _ _ q556 _ _ (@Tropic.spot_intro q5 q34 50 _ 47 rfl rfl) q558 (Tropic.Step.cmp_z _ _ _ _ q559) q474
                 have q561 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q34 _ _ _ (@Tropic.spot_intro q5 q34 50 _ 47 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q476)) _ q560
                 have q562 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q34 _ _ q216) _ q561
                 have q563 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ q556 q557 q43 _ q562 (@Tropic.checked q5 q34 _ 47 rfl rfl)
                 have q570 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 31 q23 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 9 q12 47 rfl rfl) (Classical.byContradiction q263) q147 (Tropic.Mag.twoMark q5 q144)
                 have q572 := Tropic.Mag.weak _ _ _ q40 _ _ q59 _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q40 _ _ q81 q50) (Tropic.Mag.twoMark q5 q3)
                 have q575 := fun (q571 : Tropic.Cmp q5 q40 q32 q11) => have q573 := (Tropic.Mag.plus _ _ _ _ q572 _ (@Tropic.Mag.plus q5 q34 q3 _ (@Tropic.Mag.weak q5 q34 q3 q40 q11 _
                   (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) _ _ q59 q81 q50 (Tropic.Mag.twoMark q5 q3)) _ (@Tropic.Mag.weak q5 q34 q3 q40 q32 _ (Tropic.spot_intro q5 q34 45 q32 47 rfl rfl) q11 _
                   (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) q571 (Tropic.Step.cmp_z _ _ _ _ q159) (Tropic.Mag.twoMark q5 q3))) :); have q574 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _
                   (Tropic.spot_intro q5 q34 45 q32 47 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ (Params.ledge_gaps z)))) q43 _ q573 (@Tropic.checked q5 q34 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ q574 :)
                 have q576 := Tropic.Mag.strong _ _ q144 _ _ _ (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 45 q32 47 rfl rfl) q575 q50
                 have q578 := Tropic.Lin.ofZero _ _ true q29 _ (@Tropic.Lin.rzPlus q5 q34 _ (@Tropic.Lin.radd q5 q34 q27 _ (Tropic.spot_intro q5 q34 37 q27 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q34 38 _ 47 rfl rfl) q3 _
                   (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) (@Tropic.Op.subRow q5 q3 _)) _ (@Tropic.Lin.radd q5 q34 q29 _ (Tropic.spot_intro q5 q34 39 q29 47 rfl rfl) q28 _ (Tropic.spot_intro q5 q34 40 q28 47 rfl rfl) _ _
                   (@Tropic.spot_intro q5 q34 38 _ 47 rfl rfl) (@Tropic.Op.subRow q5 _ q28)))
                 have q585 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q144 _ q216) _ (@Tropic.Mag.plus q5 q34 q144 _ (@Tropic.Mag.marked q5 q34 q144 q3 _ (@Tropic.spot_intro q5 q34 44 _ 47 rfl rfl)
                   (@Tropic.Mag.rightMark q5 q144 _ q3 q153)) _ (@Tropic.Mag.weak q5 q34 q144 q40 q3 _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q34 44 _ 47 rfl rfl) (@Tropic.Step.cost_lb q5 q3)
                   (Tropic.Step.cmp_z _ _ _ _ q94) (Tropic.Mag.twoMark q5 q144)))
                 have q586 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) q41 q43 _ q585 (@Tropic.checked q5 q34 _ 47 rfl rfl)
                 have q587 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 45 q32 47 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _
                   (Params.ledge_gaps z)))) q43 _ (@Tropic.Mag.plus q5 q34 q144 _ (Tropic.Mag.ofUnit _ _ q144 _ q216) _ (Tropic.Mag.plus _ _ _ _ q158 _ q160)) (@Tropic.checked q5 q34 _ 47 rfl rfl)
                 have q589 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q144 _ q216) _ (@Tropic.Mag.plus q5 q34 q144 _ (@Tropic.Mag.marked q5 q34 q144 q28 _ q488 (@Tropic.Mag.rightMark q5 q144 _ q28 q152)) _
                   (@Tropic.Mag.weak q5 q34 q144 q40 q28 _ (Tropic.spot_intro q5 q34 40 q28 47 rfl rfl) _ _ q488 (Tropic.Step.cost_lb q5 q28) (Tropic.Step.cmp_z _ _ _ _ q490) (Tropic.Mag.twoMark q5 q144)))
                 have q590 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 40 q28 47 rfl rfl) q490 q43 _ q589 (@Tropic.checked q5 q34 _ 47 rfl rfl)
                 have q591 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 q144 _ _ (@Tropic.Mag.leftMark q5 q144 _ _ (@Tropic.Mag.rootMark q5 q144)))
                 have q592 := Tropic.Mag.weak _ _ _ q40 _ _ q548 _ _ q550 (Tropic.Step.cost_lb q5 (Params.loft z)) (Tropic.Step.cmp_z _ _ _ _ q551) (Tropic.Mag.twoMark q5 q144)
                 have q593 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q550 q591) _ q592
                 have q594 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q144 _ q216) _ q593
                 have q595 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ q548 q549 q43 _ q594 (@Tropic.checked q5 q34 _ 47 rfl rfl)
                 have q597 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q34 50 _ 47 rfl rfl) (@Tropic.Mag.rightMark q5 q144 _ _ (@Tropic.Mag.leftMark q5 q144 _ _ (@Tropic.Mag.rootMark q5 q144)))
                 have q598 := Tropic.Mag.plus _ _ _ _ q597 _ (@Tropic.Mag.weak q5 q34 q144 q40 _ _ q556 _ _ (@Tropic.spot_intro q5 q34 50 _ 47 rfl rfl) q558 (Tropic.Step.cmp_z _ _ _ _ q559) (Tropic.Mag.twoMark q5 q144))
                 have q599 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q144 _ q216) _ q598
                 have q600 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ q556 q557 q43 _ q599 (@Tropic.checked q5 q34 _ 47 rfl rfl)
                 have q601 := Tropic.Mag.ofUnit _ _ q144 _ (Tropic.Mag.negUnit _ _ _ q216)
                 have q602 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q5 q34 42 q31 47 rfl rfl) _ _ q171 (Tropic.Step.cost_ub _ _ q473) q468 (Tropic.Mag.twoMark q5 q144)
                 have q603 := Tropic.Mag.weak _ _ _ _ _ _ q171 _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) (@And.left _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_link _ q40 _ _ q181 q50) (@Tropic.Mag.rightMark q5 q144 _ _
                   (@Tropic.Mag.rootMark q5 q144))
                 have q604 := Tropic.Mag.plus _ _ _ _ q601 _ (Tropic.Mag.plus _ _ _ _ q602 _ q603)
                 have q605 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q34 42 q31 47 rfl rfl) _ q604 (@Tropic.checked q5 q34 _ 47 rfl rfl)
                 have q606 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 51 z.bar 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) (low_bar m) (Tropic.Step.cmp_z _ _ _ _ q464) q605
                 have q607 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 51 z.bar 47 rfl rfl) q464 q43 _ q606 (@Tropic.checked q5 q34 _ 47 rfl rfl)
                 have q609 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q144 _ q216) _ (@Tropic.Mag.plus q5 q34 q144 _ (@Tropic.Mag.marked q5 q34 q144 q22 _ (@Tropic.spot_intro q5 q34 30 _ 47 rfl rfl)
                   (@Tropic.Mag.leftMark q5 q144 q22 q12 (Tropic.Mag.leftMark _ _ _ _ q153))) _ (@Tropic.Mag.weak q5 q34 q144 q40 q22 _ (Tropic.spot_intro q5 q34 29 q22 47 rfl rfl) _ _ (@Tropic.spot_intro q5 q34 30 _ 47 rfl rfl)
                   (Tropic.Step.cost_lb q5 q22) (Tropic.Step.cmp_z _ _ _ _ q210) (Tropic.Mag.twoMark q5 q144)))
                 have q610 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 29 q22 47 rfl rfl) q210 q43 _ q609 q214
                 have q615 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro q5 q34 37 q27 47 rfl rfl) q509
                 have q688 := Tropic.Lin.ofZero _ _ true q24 _ (@Tropic.Lin.rzNeg q5 q34 _ (@Tropic.Lin.radd q5 q34 q24 _ (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl) q9 _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) q3 _
                   (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) (@Tropic.Op.subRow q5 q3 q9)))
                 have q689 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) (Classical.byContradiction q518)
                 have q693 := fun (q687 : ¬Tropic.Promo q5 true q24 q3) => have q690 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) q687 :); have q691 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                   (Nat.pow 47 5)) q689 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4))) q690 :); (Tropic.Lin.finish q5 q34 true q24 true (Tropic.Pack.spot (Nat.pow 47 34)) (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl) (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 34)) (Tropic.Pack.spot (Nat.pow 47 5)))
                                                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 5)) (Tropic.Pack.swap
                                                                                                         (Tropic.Pack.spot (Nat.pow 47 4))))) (Tropic.Lin.plus _ _ _ _ _ q688 _ q691) 0 (@Tropic.checked q5 q34 _ 47 rfl rfl) q330 :)
                 have q694 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q693)
                 have q695 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) q694 q301 (Tropic.Mag.twoMark q5 q144)
                 have q696 := Tropic.Mag.plus _ _ _ _ q570 _ (Tropic.Mag.plus _ _ _ _ q576 _ q695)
                 have q699 := Tropic.checked q5 q34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 5)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 6)) (Tropic.Pack.spot (Nat.pow 47 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1)))))
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.spot (Nat.pow 47 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 25)))) (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.spot (Nat.pow 47 1)) (Tropic.Pack.spot (Nat.pow 47 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 27)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 47 8))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 9)))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 44)))
                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 44)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 46)))
                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 46)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 45))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 25)) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 47 24)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 34)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 27))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 18)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 47 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 31)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 45)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 7)))) (Tropic.Pack.plus
                   (Tropic.Pack.spot (Nat.pow 47 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 34)))))))))) 47 rfl rfl
                 have q705 := fun (q139 : Tropic.Promo q5 true q2 q18) => have q142 := (Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q139) (Tropic.Step.cmp_z _ _ _ _ q141) :); have q143 := (Tropic.Mag.ofMul _ _ _ _
                   (Tropic.spot_intro q5 q34 0 q8 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 18 q15 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 25 q18 47 rfl rfl) rfl q142 :); have q150 := (Tropic.Mag.plus _ _ _ _
                   (Tropic.Mag.ofUnit _ _ q144 _ q143) _ (Tropic.Mag.ofUnit _ _ q144 _ q149) :); have q151 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q34 _ _ (@Tropic.Mag.ofUnit q5 q34 _ _ (@Tropic.Mag.ofOne q5 q34 _
                   (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl))) _ (@Tropic.Mag.ofUnit q5 q34 _ _ q51)) _ q150 :); have q161 := (Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q5 q34 24 q2 47 rfl rfl) _ _
                   (Tropic.spot_intro q5 q34 25 q18 47 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q139) (Tropic.Step.cmp_z _ _ _ _ q141) (Tropic.Mag.twoMark q5 q144) :); have q203 := (fun (q201 : Tropic.Good q5 false false q8) =>
                   Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q139) (Tropic.Step.cmp_z _ _ _ _ q141) (Tropic.Step.prod_left q5 q8 q15 q18 rfl q201) :); have q219 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5
                   (Tropic.Mag.join q5 q12 (Slack 600000000)) q22) _ q143 :); have q220 := (Tropic.Mag.plus _ _ _ _ q217 _ (Tropic.Mag.plus _ _ _ _ q218 _ q219) :); have q221 := (Tropic.Mag.plus _ _ _ _ q220 _ (@Tropic.Mag.plus q5 q34 _ _
                   (@Tropic.Mag.ofUnit q5 q34 _ _ q149) _ (@Tropic.Mag.plus q5 q34 _ _ (@Tropic.Mag.times q5 q34 _ _ q182 2) _ (@Tropic.Mag.times q5 q34 _ _ (Tropic.Mag.marked _ _ _ _ _ q52 q185) 2))) :);
                   have q222 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q34 _ _ (@Tropic.Mag.weak q5 q34 _ q40 q12 _ (Tropic.spot_intro q5 q34 9 q12 47 rfl rfl) _ _ q52 (Tropic.Step.cost_lb q5 q12)
                   (Tropic.Step.cmp_z _ _ _ _ q55) q204) 2) _ (@Tropic.Mag.plus q5 q34 _ _ (@Tropic.Mag.times q5 q34 _ _ (@Tropic.Mag.weak q5 q34 _ q40 q11 _ (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) _ _ q171 q181 q50 q204) 2) _
                   (@Tropic.Mag.weak q5 q34 _ q40 q2 _ (Tropic.spot_intro q5 q34 24 q2 47 rfl rfl) q18 _ (Tropic.spot_intro q5 q34 25 q18 47 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q139) (Tropic.Step.cmp_z _ _ _ _ q141) q204)) :);
                   have q231 := (fun (q229 : Tropic.Good q5 false false q15) => Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q139) (Tropic.Step.cmp_z _ _ _ _ q141) (Tropic.Step.prod_right q5 q8 q15 q18 rfl q229) :);
                   have q251 := (fun (q223 : ¬Tropic.Cmp q5 q40 q15 q20) => have q226 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q34 27 q20 47 rfl rfl) q223 :); have q233 := (fun
                   (q224 : ¬Tropic.Cmp q5 q40 q15 q21) => have q227 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q34 26 q21 47 rfl rfl) q224 :); have q228 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                   (Nat.pow 47 27)) q226 (Tropic.Pack.spot (Nat.pow 47 26)) q227 :); (Tropic.Lin.finish q5 q34 false q15 false (Tropic.Pack.spot (Nat.pow 47 18)) (Tropic.spot_intro q5 q34 18 q15 47 rfl rfl) (Tropic.Pack.plus
                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 26)) (Tropic.Pack.spot (Nat.pow 47 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 18))))) (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 47 27)) (Tropic.Pack.spot (Nat.pow 47 26)))) (Tropic.Lin.plus _ _ _ _ _ q225 _ q228) 0 (@Tropic.checked q5 q34 _ 47 rfl rfl) q231 :) :); have q234 := (Tropic.Mag.weak _ _ _ _ _ _
                   (Tropic.spot_intro q5 q34 18 q15 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 26 q21 47 rfl rfl) (Classical.byContradiction q233) q231 (Tropic.Mag.rootMark q5 q40) :); have q245 := (fun
                   (q242 : Tropic.Good q5 true false q21) => have q243 := (Tropic.Step.sign_zero _ _ q242 (@Iff.mp _ _ (@Tropic.Op.leSub q5 q15 q20) (@And.right _ _ (@Slot.nu_bounds _))) :); (Tropic.Step.cmp_link _ _ _ _
                   (Classical.byContradiction q233) q231 q243 :) :); have q247 := (fun (q235 : ¬Tropic.Cmp q5 q40 q21 q20) => have q240 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q34 27 q20 47 rfl rfl) q235 :);
                   have q241 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 17))) (@Tropic.Lin.ofGood q5 q34 _ q21 _ _ _ q129 q131) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 27))) q240 :);
                   (Tropic.Lin.finish q5 q34 true q21 false (Tropic.Pack.spot (Nat.pow 47 26)) (Tropic.spot_intro q5 q34 26 q21 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.spot (Nat.pow 47 17)) (Tropic.Pack.spot (Nat.pow 47 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 19)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 26)) (Tropic.Pack.spot
                   (Nat.pow 47 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 18))))) (Tropic.Pack.spot (Nat.pow 47 19))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 47 27))))) (Tropic.Lin.plus _ _ _ _ _ q239 _ q241) 0 (@Tropic.checked q5 q34 _ 47 rfl rfl) q245 :) :); have q248 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q233) q231 :);
                   have q249 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 26 q21 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 27 q20 47 rfl rfl) (Classical.byContradiction q247) q248 (Tropic.Mag.rootMark q5 q40) :);
                   have q250 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 27 q20 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 18 q15 47 rfl rfl) q223 q148 _ (Tropic.Mag.plus _ _ _ _ q234 _ q249)
                   (@Tropic.checked q5 q34 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ q250 :) :); have q252 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 18 q15 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 27 q20 47 rfl rfl)
                   (Classical.byContradiction q251) q231 q204 :); have q345 := (fun (q170 : Tropic.Cmp q5 q40 q8 q11) => have q205 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 0 q8 47 rfl rfl) _ _
                   (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) q170 q203 q204 :); have q266 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q205 _ q252) _ q265 :); have q267 := (Tropic.Mag.plus _ _ _ _ q221 _
                   (Tropic.Mag.plus _ _ _ _ q222 _ q266) :); have q268 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 24 q2 47 rfl rfl) q141 q43 _ q267
                   (@Tropic.checked q5 q34 _ 47 rfl rfl) :); have q270 := (fun (q207 : Tropic.Cmp q5 q40 q3 q11) => have q208 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _
                   (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) q41 q43 _ (@Tropic.Mag.plus q5 q34 _ _ q182 _ (@Tropic.Mag.plus q5 q34 _ _ (@Tropic.Mag.weak q5 q34 _ q40 q11 _
                   (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) _ _ q171 q181 q50 q204) _ (@Tropic.Mag.weak q5 q34 _ q40 q3 _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) q11 _ (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) q207
                   (Tropic.Step.cmp_z _ _ _ _ q94) q204))) (@Tropic.checked q5 q34 _ 47 rfl rfl) :); have q269 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q208 q215) q268 :); (Tropic.Mag.finish _ _ q269 :) :);
                   have q271 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) q270 :); have q272 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q34 _ q3 _ q197) (Tropic.Pack.spot
                   (Nat.pow 47 7)) q271 :); have q296 := (fun (q206 : ¬Tropic.Cmp q5 q40 q3 q24) => have q293 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl) q206 :);
                   have q294 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 11)) q292 (Tropic.Pack.spot (Nat.pow 47 34)) q293 :); (Tropic.Lin.finish q5 q34 false q3 false (Tropic.Pack.spot (Nat.pow 47 4))
                   (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 11)) (Tropic.Pack.spot (Nat.pow 47 7)))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 34)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 47 4)))))) (Tropic.Pack.spot (Nat.pow 47 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 11)) (Tropic.Pack.spot (Nat.pow 47 34)))) (Tropic.Lin.plus _ _ _ _ _ q272 _ q294) 0
                   (@Tropic.checked q5 q34 _ 47 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q94) :) :); have q297 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl)
                   (Classical.byContradiction q296) (Tropic.Step.cmp_z _ _ _ _ q94) q204 :); have q307 := (fun (q200 : Tropic.Promo q5 true q24 q8) => have q302 := (Tropic.Mag.weak _ _ _ q40 _ _
                   (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 0 q8 47 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q200) q301 q204 :); have q303 := (Tropic.Mag.plus _ _ _ _ q205 _
                   (Tropic.Mag.plus _ _ _ _ q297 _ q302) :); have q304 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q34 _ _ q182 _ (@Tropic.Mag.weak q5 q34 _ q40 q11 _ (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) _ _ q171 q181 q50
                   (@Tropic.Mag.twoMark q5 _))) _ q303 :); have q305 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) q41 q43 _ q304
                   (@Tropic.checked q5 q34 _ 47 rfl rfl) :); have q306 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q305 q215) q268 :); (Tropic.Mag.finish _ _ q306 :) :); have q308 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                   (Tropic.spot_intro q5 q34 0 q8 47 rfl rfl) q307 :); have q309 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 7)) q199 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0))) q308 :);
                   have q310 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q198) _ q309 :); have q318 := (fun (q311 : Tropic.Cmp q5 q40 q24 q25) => have q316 := (Tropic.Mag.plus _ _ _ _ q315 _
                   (@Tropic.Mag.plus q5 q34 q12 _ (@Tropic.Mag.weak q5 q34 q12 q40 q3 _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) q24 _ (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl) (Classical.byContradiction q296)
                   (Tropic.Step.cmp_z _ _ _ _ q94) (Tropic.Mag.twoMark q5 q12)) _ (@Tropic.Mag.weak q5 q34 q12 q40 q24 _ (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl) q25 _ (Tropic.spot_intro q5 q34 35 q25 47 rfl rfl) q311 q301
                   (Tropic.Mag.twoMark q5 q12))) :); have q317 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) q41 q43 _ (Tropic.Mag.plus _ _ _ _ q313 _ q316)
                   (@Tropic.checked q5 q34 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ q317 :) :); have q319 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q34 35 q25 47 rfl rfl) q318 :); have q332 := (fun
                   (q196 : ¬Tropic.Cmp q5 q40 q24 q26) => have q320 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q34 36 q26 47 rfl rfl) q196 :); have q321 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 47 35))) q319 (Tropic.Pack.spot (Nat.pow 47 36)) q320 :); have q327 := (Tropic.Lin.plus _ _ _ _ _ q310 _ (Tropic.Lin.plus _ _ _ _ _ q321 _ q326) :); (Tropic.Lin.finish q5 q34 true q24 true (Tropic.Pack.spot
                   (Nat.pow 47 34)) (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.spot
                   (Nat.pow 47 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 36)) (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 47 35)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.Pack.spot (Nat.pow 47 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4))))
                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 11)) (Tropic.Pack.spot (Nat.pow 47 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 5))))) (Tropic.Pack.swap
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 34)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 7))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 35))) (Tropic.Pack.spot (Nat.pow 47 36))) (Tropic.Pack.plus (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 47 3))) (Tropic.Pack.spot (Nat.pow 47 11))))) q327 0 (@Tropic.checked q5 q34 _ 47 rfl rfl) q330 :) :); have q335 := (fun (q195 : Tropic.Good q5 true false q26) =>
                   have q333 := (Tropic.Step.sign_zero _ _ q195 (@Iff.mp _ _ (@Tropic.Op.leSub q5 q25 q7) (@And.left _ _ (@And.right _ _ h))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q332) q301 q333 :) :);
                   have q337 := (fun (q187 : ¬Tropic.Cmp q5 q40 q26 q7) => have q188 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q34 1 q7 47 rfl rfl) q187 :); have q193 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 47 1))) q188 (Tropic.Pack.spot (Nat.pow 47 35)) q192 :); have q194 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q34 _ q26 _ q163) _ q193 :); (Tropic.Lin.finish q5 q34 true q26 false
                   (Tropic.Pack.spot (Nat.pow 47 36)) (Tropic.spot_intro q5 q34 36 q26 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 36)) (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 47 35)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.spot (Nat.pow 47 35)))) q194 0 (@Tropic.checked q5 q34 _ 47 rfl rfl) q335 :) :);
                   have q338 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q332) q301 :); have q339 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 36 q26 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 1 q7 47 rfl rfl)
                   (Classical.byContradiction q337) q338 q204 :); have q340 := (Tropic.Mag.plus _ _ _ _ q339 _ (@Tropic.Mag.plus q5 q34 _ _ q297 _ (@Tropic.Mag.weak q5 q34 _ q40 q24 _ (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl) q26 _
                   (Tropic.spot_intro q5 q34 36 q26 47 rfl rfl) (Classical.byContradiction q332) q301 q204)) :); have q341 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q34 _ _ (@Tropic.Mag.weak q5 q34 _ q40 q11 _
                   (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) _ _ q171 q181 q50 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q34 _ q40 q6 _ (Tropic.spot_intro q5 q34 6 q6 47 rfl rfl) q12 _
                   (Tropic.spot_intro q5 q34 9 q12 47 rfl rfl) q92 q47 (@Tropic.Mag.twoMark q5 _))) _ q340 :); have q342 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q183 _ q186) _ q341 :);
                   have q343 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) q41 q43 _ q342 (@Tropic.checked q5 q34 _ 47 rfl rfl) :);
                   have q344 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q343 q215) q268 :); (Tropic.Mag.finish _ _ q344 :) :); have q346 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                   (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) q345 :); have q347 := (Tropic.Lin.plus _ _ _ _ _ q169 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 7))) q346 :); have q402 := (fun (q348 : Tropic.Cmp q5 q40 q8 q25) =>
                   have q357 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 0 q8 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 35 q25 47 rfl rfl) q348 q203 (Tropic.Mag.twoMark q5 q12) :); have q362 := (fun
                   (q359 : Tropic.Cmp q5 q40 q3 q11) => have q360 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q312 _ q356) _ (@Tropic.Mag.plus q5 q34 q12 _ (@Tropic.Mag.strong q5 q34 q12 q40 q11 _
                   (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) q8 _ (Tropic.spot_intro q5 q34 0 q8 47 rfl rfl) q345 q50) _ (@Tropic.Mag.plus q5 q34 q12 _ q357 _ (@Tropic.Mag.weak q5 q34 q12 q40 q3 _
                   (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) q11 _ (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) q359 (Tropic.Step.cmp_z _ _ _ _ q94) (Tropic.Mag.twoMark q5 q12)))) :); have q361 := (Tropic.Mag.forceOut _ _ _ _ _ _
                   (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) q41 q43 _ q360 (@Tropic.checked q5 q34 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ q361 :) :);
                   have q363 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) q362 :); have q364 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q34 _ q3 _ q197) (Tropic.Pack.spot
                   (Nat.pow 47 7)) q363 :); have q368 := (fun (q358 : ¬Tropic.Cmp q5 q40 q3 q24) => have q365 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl) q358 :);
                   have q366 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 11)) q292 (Tropic.Pack.spot (Nat.pow 47 34)) q365 :); (Tropic.Lin.finish q5 q34 false q3 false (Tropic.Pack.spot (Nat.pow 47 4))
                   (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 11)) (Tropic.Pack.spot (Nat.pow 47 7)))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 34)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 47 4)))))) (Tropic.Pack.spot (Nat.pow 47 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 11)) (Tropic.Pack.spot (Nat.pow 47 34)))) (Tropic.Lin.plus _ _ _ _ _ q364 _ q366) 0
                   (@Tropic.checked q5 q34 _ 47 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q94) :) :); have q369 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl)
                   (Classical.byContradiction q368) (Tropic.Step.cmp_z _ _ _ _ q94) (Tropic.Mag.twoMark q5 q12) :); have q374 := (fun (q354 : Tropic.Promo q5 true q24 q8) => have q370 := (Tropic.Mag.weak _ _ _ q40 _ _
                   (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 0 q8 47 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q354) q301 (Tropic.Mag.twoMark q5 q12) :); have q371 := (Tropic.Mag.plus _ _ _ _ q357 _
                   (Tropic.Mag.plus _ _ _ _ q369 _ q370) :); have q372 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q312 _ q356) _ q371 :); have q373 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _
                   (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) q41 q43 _ q372 (@Tropic.checked q5 q34 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ q373 :) :); have q375 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                   (Tropic.spot_intro q5 q34 0 q8 47 rfl rfl) q374 :); have q376 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 7)) q199 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0))) q375 :);
                   have q377 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q198) _ q376 :); have q381 := (fun (q378 : Tropic.Cmp q5 q40 q24 q25) => have q379 := (Tropic.Mag.plus _ _ _ _ q313 _
                   (@Tropic.Mag.plus q5 q34 q12 _ q315 _ (@Tropic.Mag.plus q5 q34 q12 _ q369 _ (@Tropic.Mag.weak q5 q34 q12 q40 q24 _ (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl) q25 _ (Tropic.spot_intro q5 q34 35 q25 47 rfl rfl) q378 q301
                   (Tropic.Mag.twoMark q5 q12)))) :); have q380 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) q41 q43 _ q379
                   (@Tropic.checked q5 q34 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ q380 :) :); have q382 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q34 35 q25 47 rfl rfl) q381 :); have q387 := (fun
                   (q353 : ¬Tropic.Cmp q5 q40 q24 q26) => have q383 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q34 36 q26 47 rfl rfl) q353 :); have q384 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 47 35))) q382 (Tropic.Pack.spot (Nat.pow 47 36)) q383 :); have q385 := (Tropic.Lin.plus _ _ _ _ _ q377 _ (Tropic.Lin.plus _ _ _ _ _ q384 _ q326) :); (Tropic.Lin.finish q5 q34 true q24 true (Tropic.Pack.spot
                   (Nat.pow 47 34)) (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.spot
                   (Nat.pow 47 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 36)) (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 47 35)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.Pack.spot (Nat.pow 47 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4))))
                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 11)) (Tropic.Pack.spot (Nat.pow 47 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 5))))) (Tropic.Pack.swap
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 34)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 7))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 35))) (Tropic.Pack.spot (Nat.pow 47 36))) (Tropic.Pack.plus (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 47 3))) (Tropic.Pack.spot (Nat.pow 47 11))))) q385 0 (@Tropic.checked q5 q34 _ 47 rfl rfl) q330 :) :); have q390 := (fun (q352 : Tropic.Good q5 true false q26) =>
                   have q388 := (Tropic.Step.sign_zero _ _ q352 (@Iff.mp _ _ (@Tropic.Op.leSub q5 q25 q7) (@And.left _ _ (@And.right _ _ h))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q387) q301 q388 :) :);
                   have q396 := (fun (q351 : ¬Tropic.Cmp q5 q40 q26 q7) => have q391 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q34 1 q7 47 rfl rfl) q351 :); have q392 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 47 1))) q391 (Tropic.Pack.spot (Nat.pow 47 35)) q192 :); have q393 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q34 _ q26 _ q163) _ q392 :); (Tropic.Lin.finish q5 q34 true q26 false
                   (Tropic.Pack.spot (Nat.pow 47 36)) (Tropic.spot_intro q5 q34 36 q26 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 36)) (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 47 35)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.spot (Nat.pow 47 35)))) q393 0 q394 q390 :) :); have q397 := (Tropic.Step.cmp_link _ _ _ _
                   (Classical.byContradiction q387) q301 :); have q398 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 36 q26 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 1 q7 47 rfl rfl) (Classical.byContradiction q396) q397
                   (Tropic.Mag.twoMark q5 q12) :); have q399 := (Tropic.Mag.plus _ _ _ _ q398 _ (@Tropic.Mag.plus q5 q34 q12 _ q369 _ (@Tropic.Mag.weak q5 q34 q12 q40 q24 _ (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl) q26 _
                   (Tropic.spot_intro q5 q34 36 q26 47 rfl rfl) (Classical.byContradiction q387) q301 (Tropic.Mag.twoMark q5 q12))) :); have q400 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q34 q12 _
                   (@Tropic.Mag.strong q5 q34 q12 q40 q11 _ (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) q8 _ (Tropic.spot_intro q5 q34 0 q8 47 rfl rfl) q345 q50) _ (@Tropic.Mag.plus q5 q34 q12 _ (@Tropic.Mag.weak q5 q34 q12 q40 q8 _
                   (Tropic.spot_intro q5 q34 0 q8 47 rfl rfl) q25 _ (Tropic.spot_intro q5 q34 35 q25 47 rfl rfl) q348 q203 (Tropic.Mag.twoMark q5 q12)) _ q93)) _ q399 :); have q401 := (Tropic.Mag.forceOut _ _ _ _ _ _
                   (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) q41 q43 _ (Tropic.Mag.plus _ _ _ _ q350 _ q400) (@Tropic.checked q5 q34 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ q401 :) :);
                   have q403 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q34 35 q25 47 rfl rfl) q402 :); have q419 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q34 _ _ q217 _ (@Tropic.Mag.plus q5 q34 _ _
                   (@Tropic.Mag.times q5 q34 _ _ q218 2) _ q219)) _ q418 :); have q459 := (fun (q404 : Tropic.Cmp q5 q40 q8 q26) => have q408 := (fun (q406 : Tropic.Good q5 true false q26) => have q407 := (Tropic.Step.sign_zero _ _ q406
                   (@Iff.mp _ _ (@Tropic.Op.leSub q5 q25 q7) (@And.left _ _ (@And.right _ _ h))) :); (Tropic.Step.cmp_link _ _ _ _ q404 q203 q407 :) :); have q413 := (fun (q405 : ¬Tropic.Cmp q5 q40 q26 q7) =>
                   have q409 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q34 1 q7 47 rfl rfl) q405 :); have q410 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1))) q409 (Tropic.Pack.spot
                   (Nat.pow 47 35)) q192 :); have q411 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q34 _ q26 _ q163) _ q410 :); (Tropic.Lin.finish q5 q34 true q26 false (Tropic.Pack.spot (Nat.pow 47 36))
                   (Tropic.spot_intro q5 q34 36 q26 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 36)) (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 47 35)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.spot (Nat.pow 47 35)))) q411 0 q394 q408 :) :); have q414 := (Tropic.Mag.weak _ _ _ _ _ _
                   (Tropic.spot_intro q5 q34 36 q26 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 1 q7 47 rfl rfl) (Classical.byContradiction q413) (Tropic.Step.cmp_link _ _ _ _ q404 q203) q204 :); have q420 := (Tropic.Mag.plus _ _ _ _
                   (@Tropic.Mag.plus q5 q34 _ _ q252 _ (@Tropic.Mag.times q5 q34 _ _ (@Tropic.Mag.weak q5 q34 _ q40 q6 _ (Tropic.spot_intro q5 q34 6 q6 47 rfl rfl) q12 _ (Tropic.spot_intro q5 q34 9 q12 47 rfl rfl) q92 q47 q204) 2)) _
                   (@Tropic.Mag.plus q5 q34 _ _ q264 _ q414) :); have q421 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q34 _ _ (@Tropic.Mag.times q5 q34 _ _ (@Tropic.Mag.weak q5 q34 _ q40 q11 _
                   (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) _ _ q171 q181 q50 q204) 2) _ (@Tropic.Mag.plus q5 q34 _ _ (@Tropic.Mag.weak q5 q34 _ q40 q2 _ (Tropic.spot_intro q5 q34 24 q2 47 rfl rfl) q18 _
                   (Tropic.spot_intro q5 q34 25 q18 47 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q139) (Tropic.Step.cmp_z _ _ _ _ q141) q204) _ (@Tropic.Mag.weak q5 q34 _ q40 q8 _ (Tropic.spot_intro q5 q34 0 q8 47 rfl rfl) q26 _
                   (Tropic.spot_intro q5 q34 36 q26 47 rfl rfl) q404 q203 q204))) _ q420 :); have q422 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 24 q2 47 rfl rfl) q141 q43 _
                   (Tropic.Mag.plus _ _ _ _ q419 _ q421) (@Tropic.checked q5 q34 _ 47 rfl rfl) :); have q424 := (fun (q416 : Tropic.Cmp q5 q40 q3 q11) => have q417 := (Tropic.Mag.forceOut _ _ _ _ _ _
                   (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) q41 q43 _ (@Tropic.Mag.plus q5 q34 _ _ q182 _ (@Tropic.Mag.plus q5 q34 _ _ (@Tropic.Mag.weak q5 q34 _ q40 q11 _
                   (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) _ _ q171 q181 q50 q204) _ (@Tropic.Mag.weak q5 q34 _ q40 q3 _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) q11 _ (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) q416
                   (Tropic.Step.cmp_z _ _ _ _ q94) q204))) (@Tropic.checked q5 q34 _ 47 rfl rfl) :); have q423 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q417 q215) q422 :); (Tropic.Mag.finish _ _ q423 :) :);
                   have q425 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) q424 :); have q426 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q34 _ q3 _ q197) (Tropic.Pack.spot
                   (Nat.pow 47 7)) q425 :); have q430 := (fun (q415 : ¬Tropic.Cmp q5 q40 q3 q24) => have q427 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl) q415 :);
                   have q428 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 11)) q292 (Tropic.Pack.spot (Nat.pow 47 34)) q427 :); (Tropic.Lin.finish q5 q34 false q3 false (Tropic.Pack.spot (Nat.pow 47 4))
                   (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 11)) (Tropic.Pack.spot (Nat.pow 47 7)))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 34)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 47 4)))))) (Tropic.Pack.spot (Nat.pow 47 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 11)) (Tropic.Pack.spot (Nat.pow 47 34)))) (Tropic.Lin.plus _ _ _ _ _ q426 _ q428) 0
                   (@Tropic.checked q5 q34 _ 47 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q94) :) :); have q431 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl)
                   (Classical.byContradiction q430) (Tropic.Step.cmp_z _ _ _ _ q94) q204 :); have q439 := (fun (q433 : Tropic.Promo q5 true q24 q8) => have q435 := (Tropic.Mag.plus _ _ _ _ q414 _ (@Tropic.Mag.plus q5 q34 _ _ q431 _
                   (@Tropic.Mag.weak q5 q34 _ q40 q24 _ (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl) q8 _ (Tropic.spot_intro q5 q34 0 q8 47 rfl rfl) (@Tropic.Step.promo_cmp q5 q24 q8 _ q433) q301 q204)) :);
                   have q436 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q34 _ _ (@Tropic.Mag.weak q5 q34 _ q40 q8 _ (Tropic.spot_intro q5 q34 0 q8 47 rfl rfl) q26 _ (Tropic.spot_intro q5 q34 36 q26 47 rfl rfl) q404 q203 q204) _
                   (@Tropic.Mag.weak q5 q34 _ q40 q6 _ (Tropic.spot_intro q5 q34 6 q6 47 rfl rfl) q12 _ (Tropic.spot_intro q5 q34 9 q12 47 rfl rfl) q92 q47 q204)) _ q435 :); have q437 := (Tropic.Mag.forceOut _ _ _ _ _ _
                   (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) q41 q43 _ (Tropic.Mag.plus _ _ _ _ q434 _ q436) (@Tropic.checked q5 q34 _ 47 rfl rfl) :); have q438 := (Tropic.Mag.joinOut _ _ _ _
                   (Tropic.Mag.joinOut _ _ _ _ q437 q215) q422 :); (Tropic.Mag.finish _ _ q438 :) :); have q440 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q34 0 q8 47 rfl rfl) q439 :); have q441 := (Tropic.Lin.plus _ _ _ _
                   (Tropic.Pack.spot (Nat.pow 47 7)) q199 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0))) q440 :); have q442 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q198) _ q441 :); have q446 := (fun
                   (q443 : Tropic.Cmp q5 q40 q24 q25) => have q444 := (Tropic.Mag.plus _ _ _ _ q313 _ (@Tropic.Mag.plus q5 q34 q12 _ q315 _ (@Tropic.Mag.plus q5 q34 q12 _ (@Tropic.Mag.weak q5 q34 q12 q40 q3 _
                   (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) q24 _ (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl) (Classical.byContradiction q430) (Tropic.Step.cmp_z _ _ _ _ q94) (Tropic.Mag.twoMark q5 q12)) _
                   (@Tropic.Mag.weak q5 q34 q12 q40 q24 _ (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl) q25 _ (Tropic.spot_intro q5 q34 35 q25 47 rfl rfl) q443 q301 (Tropic.Mag.twoMark q5 q12)))) :);
                   have q445 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) q41 q43 _ q444 (@Tropic.checked q5 q34 _ 47 rfl rfl) :);
                   (Tropic.Mag.finish _ _ q445 :) :); have q447 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q34 35 q25 47 rfl rfl) q446 :); have q452 := (fun (q432 : ¬Tropic.Cmp q5 q40 q24 q26) =>
                   have q448 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q34 36 q26 47 rfl rfl) q432 :); have q449 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 35))) q447
                   (Tropic.Pack.spot (Nat.pow 47 36)) q448 :); have q450 := (Tropic.Lin.plus _ _ _ _ _ q442 _ (Tropic.Lin.plus _ _ _ _ _ q449 _ q326) :); (Tropic.Lin.finish q5 q34 true q24 true (Tropic.Pack.spot (Nat.pow 47 34))
                   (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.spot (Nat.pow 47 1)))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 36)) (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 47 35)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.Pack.spot (Nat.pow 47 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4)))) (Tropic.Pack.plus
                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 11)) (Tropic.Pack.spot (Nat.pow 47 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 5))))) (Tropic.Pack.swap (Tropic.Pack.plus
                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 34)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 7)) (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 47 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 35))) (Tropic.Pack.spot (Nat.pow 47 36))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 47 3))) (Tropic.Pack.spot (Nat.pow 47 11))))) q450 0 (@Tropic.checked q5 q34 _ 47 rfl rfl) q330 :) :); have q453 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl) _ _
                   (Tropic.spot_intro q5 q34 36 q26 47 rfl rfl) (Classical.byContradiction q452) q301 q204 :); have q454 := (Tropic.Mag.plus _ _ _ _ q414 _ (Tropic.Mag.plus _ _ _ _ q431 _ q453) :); have q455 := (Tropic.Mag.plus _ _ _ _
                   (@Tropic.Mag.plus q5 q34 _ _ (@Tropic.Mag.weak q5 q34 _ q40 q11 _ (Tropic.spot_intro q5 q34 7 q11 47 rfl rfl) _ _ q171 q181 q50 q204) _ (@Tropic.Mag.weak q5 q34 _ q40 q6 _ (Tropic.spot_intro q5 q34 6 q6 47 rfl rfl) q12 _
                   (Tropic.spot_intro q5 q34 9 q12 47 rfl rfl) q92 q47 q204)) _ q454 :); have q456 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q183 _ q186) _ q455 :); have q457 := (Tropic.Mag.forceOut _ _ _ _ _ _
                   (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) q41 q43 _ q456 (@Tropic.checked q5 q34 _ 47 rfl rfl) :); have q458 := (Tropic.Mag.joinOut _ _ _ _
                   (Tropic.Mag.joinOut _ _ _ _ q457 q215) q422 :); (Tropic.Mag.finish _ _ q458 :) :); have q460 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q34 36 q26 47 rfl rfl) q459 :);
                   have q461 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 35)) q403 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 36))) q460 :); have q484 := (Tropic.Mag.plus _ _ _ _
                   (@Tropic.Mag.ofUnit q5 q34 _ _ q143) _ q483 :); have q485 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q34 _ _ (@Tropic.Mag.ofUnit q5 q34 _ _ q216) _ (@Tropic.Mag.ofUnit q5 q34 _ _ q51)) _ q484 :); have q566 := (fun
                   (q462 : Tropic.Cmp q5 q40 q8 q27) => have q493 := (Tropic.Mag.plus _ _ _ _ q492 _ (@Tropic.Mag.plus q5 q34 _ _ (@Tropic.Mag.weak q5 q34 _ q40 q2 _ (Tropic.spot_intro q5 q34 24 q2 47 rfl rfl) q18 _
                   (Tropic.spot_intro q5 q34 25 q18 47 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q139) (Tropic.Step.cmp_z _ _ _ _ q141) q474) _ (@Tropic.Mag.weak q5 q34 _ q40 q8 _ (Tropic.spot_intro q5 q34 0 q8 47 rfl rfl) q27 _
                   (Tropic.spot_intro q5 q34 37 q27 47 rfl rfl) q462 q203 q474)) :); have q511 := (fun (q508 : Tropic.Good q5 true false q27) => Tropic.Step.cmp_link _ _ _ _ q462 q203 (Tropic.Step.sign_zero _ _ q508 q509) :);
                   have q513 := (fun (q494 : ¬Tropic.Cmp q5 q40 q27 q30) => have q506 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q34 41 q30 47 rfl rfl) q494 :); have q507 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                   (Nat.pow 47 34)) q505 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 41))) q506 :); (Tropic.Lin.finish q5 q34 true q27 false (Tropic.Pack.spot (Nat.pow 47 37)) (Tropic.spot_intro q5 q34 37 q27 47 rfl rfl)
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 37)) (Tropic.Pack.spot (Nat.pow 47 38))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 47 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 39)) (Tropic.Pack.spot (Nat.pow 47 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 38))))) (Tropic.Pack.plus (Tropic.Pack.swap
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 34)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 47 41)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 40)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 39)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 34))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 41))))) (Tropic.Lin.plus _ _ _ _ _ q501 _ q507) 0 (@Tropic.checked q5 q34 _ 47 rfl rfl) q511 :) :); have q514 := (Tropic.Mag.weak _ _ _ _ _ _
                   (Tropic.spot_intro q5 q34 37 q27 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 41 q30 47 rfl rfl) (Classical.byContradiction q513) (Tropic.Step.cmp_link _ _ _ _ q462 q203) q474 :); have q534 := (Tropic.Mag.plus _ _ _ _
                   (@Tropic.Mag.weak q5 q34 _ q40 q23 _ (Tropic.spot_intro q5 q34 31 q23 47 rfl rfl) q12 _ (Tropic.spot_intro q5 q34 9 q12 47 rfl rfl) (Classical.byContradiction q263) q147 q474) _ (Tropic.Mag.plus _ _ _ _ q514 _ q533) :);
                   have q535 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q34 _ _ (@Tropic.Mag.weak q5 q34 _ q40 q15 _ (Tropic.spot_intro q5 q34 18 q15 47 rfl rfl) q20 _ (Tropic.spot_intro q5 q34 27 q20 47 rfl rfl)
                   (Classical.byContradiction q251) q231 q474) _ (@Tropic.Mag.weak q5 q34 _ q40 q6 _ (Tropic.spot_intro q5 q34 6 q6 47 rfl rfl) q12 _ (Tropic.spot_intro q5 q34 9 q12 47 rfl rfl) q92 q47 q474)) _ q534 :);
                   have q536 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q485 _ q487) _ (Tropic.Mag.plus _ _ _ _ q493 _ q535) :); have q537 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _
                   (Tropic.spot_intro q5 q34 24 q2 47 rfl rfl) q141 q43 _ q536 (@Tropic.checked q5 q34 _ 47 rfl rfl) :); have q542 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q537 q539) q541 :);
                   have q547 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q542 q544) q546 :); have q564 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q547 q555) q563 :);
                   have q565 := (Tropic.Mag.joinOut _ _ _ _ q564 (@Tropic.Mag.forceOut q5 q34 _ _ q9 _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 51 z.bar 47 rfl rfl) q464 q43 _ (@Tropic.Mag.weak q5 q34 _ _ _ _
                   (Tropic.spot_intro q5 q34 51 z.bar 47 rfl rfl) q9 _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) (low_bar m) (Tropic.Step.cmp_z _ _ _ _ q464) q482) (@Tropic.checked q5 q34 _ 47 rfl rfl)) :);
                   (Tropic.Mag.finish _ _ q565 :) :); have q567 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q34 37 q27 47 rfl rfl) q566 :); have q632 := (fun (q568 : Tropic.Cmp q5 q40 q8 q29) =>
                   have q569 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q34 q144 _ (@Tropic.Mag.marked q5 q34 q144 q28 _ q488 (@Tropic.Mag.rightMark q5 q144 _ q28 q152)) _ (@Tropic.Mag.weak q5 q34 q144 q40 q28 _
                   (Tropic.spot_intro q5 q34 40 q28 47 rfl rfl) _ _ q488 (Tropic.Step.cost_lb q5 q28) (Tropic.Step.cmp_z _ _ _ _ q490) (Tropic.Mag.twoMark q5 q144))) _ (@Tropic.Mag.plus q5 q34 q144 _ q161 _
                   (@Tropic.Mag.weak q5 q34 q144 q40 q8 _ (Tropic.spot_intro q5 q34 0 q8 47 rfl rfl) q29 _ (Tropic.spot_intro q5 q34 39 q29 47 rfl rfl) q568 q203 (Tropic.Mag.twoMark q5 q144))) :); have q612 := (fun
                   (q579 : Tropic.Promo q5 false q29 q3) => have q580 := (Tropic.Mag.plus _ _ _ _ q570 _ (@Tropic.Mag.plus q5 q34 q144 _ q576 _ (@Tropic.Mag.weak q5 q34 q144 q40 q29 _ (Tropic.spot_intro q5 q34 39 q29 47 rfl rfl) q3 _
                   (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) (@Tropic.Step.promo_cmp q5 q29 q3 _ q579) (@Tropic.Step.cmp_link q5 q40 q8 q29 q568 q203) (Tropic.Mag.twoMark q5 q144))) :); have q581 := (Tropic.Mag.plus _ _ _ _
                   (@Tropic.Mag.plus q5 q34 q144 _ (@Tropic.Mag.weak q5 q34 q144 q40 q15 _ (Tropic.spot_intro q5 q34 18 q15 47 rfl rfl) q20 _ (Tropic.spot_intro q5 q34 27 q20 47 rfl rfl) (Classical.byContradiction q251) q231
                   (Tropic.Mag.twoMark q5 q144)) _ (@Tropic.Mag.weak q5 q34 q144 q40 q6 _ (Tropic.spot_intro q5 q34 6 q6 47 rfl rfl) q12 _ (Tropic.spot_intro q5 q34 9 q12 47 rfl rfl) q92 q47 (Tropic.Mag.twoMark q5 q144))) _ q580 :);
                   have q582 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q34 q144 _ (Tropic.Mag.plus _ _ _ _ q158 _ q160) _ (@Tropic.Mag.plus q5 q34 q144 _ q161 _ (@Tropic.Mag.weak q5 q34 q144 q40 q8 _
                   (Tropic.spot_intro q5 q34 0 q8 47 rfl rfl) q29 _ (Tropic.spot_intro q5 q34 39 q29 47 rfl rfl) q568 q203 (Tropic.Mag.twoMark q5 q144)))) _ q581 :); have q583 := (Tropic.Mag.plus _ _ _ _
                   (Tropic.Mag.plus _ _ _ _ q151 _ q157) _ q582 :); have q584 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 24 q2 47 rfl rfl) q141 q43 _ q583
                   (@Tropic.checked q5 q34 _ 47 rfl rfl) :); have q588 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q584 q586) q587 :); have q596 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q588 q590) q595 :);
                   have q608 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q596 q600) q607 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q608 q610) :) :); have q613 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                   (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) q612 :); have q614 := (Tropic.Lin.plus _ _ _ _ _ q578 (Tropic.Pack.spot (Nat.pow 47 4)) q613 :); have q620 := (fun (q618 : Tropic.Good q5 true false q29) =>
                   Tropic.Step.cmp_link _ _ _ _ q568 q203 (Tropic.Step.sign_zero _ _ q618 q499) :); have q622 := (fun (q577 : ¬Tropic.Cmp q5 q40 q29 q28) => have q616 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                   (Tropic.spot_intro q5 q34 40 q28 47 rfl rfl) q577 :); have q617 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 37))) q615 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 40))) q616 :);
                   (Tropic.Lin.finish q5 q34 true q29 false (Tropic.Pack.spot (Nat.pow 47 39)) (Tropic.spot_intro q5 q34 39 q29 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.spot (Nat.pow 47 37)) (Tropic.Pack.spot (Nat.pow 47 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 39)) (Tropic.Pack.spot
                   (Nat.pow 47 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 38))))) (Tropic.Pack.spot (Nat.pow 47 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 37))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 47 40))))) (Tropic.Lin.plus _ _ _ _ _ q614 _ q617) 0 (@Tropic.checked q5 q34 _ 47 rfl rfl) q620 :) :); have q623 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 39 q29 47 rfl rfl) _ _
                   (Tropic.spot_intro q5 q34 40 q28 47 rfl rfl) (Classical.byContradiction q622) (Tropic.Step.cmp_link _ _ _ _ q568 q203) (Tropic.Mag.twoMark q5 q144) :); have q624 := (Tropic.Mag.plus _ _ _ _ q570 _
                   (Tropic.Mag.plus _ _ _ _ q576 _ q623) :); have q625 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q34 q144 _ (@Tropic.Mag.weak q5 q34 q144 q40 q15 _ (Tropic.spot_intro q5 q34 18 q15 47 rfl rfl) q20 _
                   (Tropic.spot_intro q5 q34 27 q20 47 rfl rfl) (Classical.byContradiction q251) q231 (Tropic.Mag.twoMark q5 q144)) _ (@Tropic.Mag.weak q5 q34 q144 q40 q6 _ (Tropic.spot_intro q5 q34 6 q6 47 rfl rfl) q12 _
                   (Tropic.spot_intro q5 q34 9 q12 47 rfl rfl) q92 q47 (Tropic.Mag.twoMark q5 q144))) _ q624 :); have q626 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q34 q144 _ q151 _ (@Tropic.Mag.plus q5 q34 q144 _ q156 _
                   (Tropic.Mag.plus _ _ _ _ q158 _ q160))) _ (Tropic.Mag.plus _ _ _ _ q569 _ q625) :); have q627 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _
                   (Tropic.spot_intro q5 q34 24 q2 47 rfl rfl) q141 q43 _ q626 (@Tropic.checked q5 q34 _ 47 rfl rfl) :); have q628 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q627 q586) q587 :);
                   have q629 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q628 q590) q595 :); have q630 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q629 q600) q607 :); (Tropic.Mag.finish _ _
                   (Tropic.Mag.joinOut _ _ _ _ q630 q610) :) :); have q633 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q34 39 q29 47 rfl rfl) q632 :); have q634 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                   (Nat.pow 47 37)) q567 (Tropic.Pack.spot (Nat.pow 47 39)) q633 :); have q667 := (fun (q635 : Tropic.Cmp q5 q40 q8 q33) => have q636 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q34 q144 _
                   (@Tropic.Mag.marked q5 q34 q144 q28 _ q488 (@Tropic.Mag.rightMark q5 q144 _ q28 q152)) _ (@Tropic.Mag.weak q5 q34 q144 q40 q28 _ (Tropic.spot_intro q5 q34 40 q28 47 rfl rfl) _ _ q488 (Tropic.Step.cost_lb q5 q28)
                   (Tropic.Step.cmp_z _ _ _ _ q490) (Tropic.Mag.twoMark q5 q144))) _ (@Tropic.Mag.plus q5 q34 q144 _ q161 _ (@Tropic.Mag.weak q5 q34 q144 q40 q8 _ (Tropic.spot_intro q5 q34 0 q8 47 rfl rfl) q33 _
                   (Tropic.spot_intro q5 q34 52 q33 47 rfl rfl) q635 q203 (Tropic.Mag.twoMark q5 q144))) :); have q648 := (fun (q638 : Tropic.Promo q5 false q33 q3) => have q639 := (Tropic.Mag.plus _ _ _ _ q570 _
                   (@Tropic.Mag.plus q5 q34 q144 _ q576 _ (@Tropic.Mag.weak q5 q34 q144 q40 q33 _ (Tropic.spot_intro q5 q34 52 q33 47 rfl rfl) q3 _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) (@Tropic.Step.promo_cmp q5 q33 q3 _ q638)
                   (@Tropic.Step.cmp_link q5 q40 q8 q33 q635 q203) (Tropic.Mag.twoMark q5 q144))) :); have q640 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q34 q144 _ (@Tropic.Mag.weak q5 q34 q144 q40 q15 _
                   (Tropic.spot_intro q5 q34 18 q15 47 rfl rfl) q20 _ (Tropic.spot_intro q5 q34 27 q20 47 rfl rfl) (Classical.byContradiction q251) q231 (Tropic.Mag.twoMark q5 q144)) _ (@Tropic.Mag.weak q5 q34 q144 q40 q6 _
                   (Tropic.spot_intro q5 q34 6 q6 47 rfl rfl) q12 _ (Tropic.spot_intro q5 q34 9 q12 47 rfl rfl) q92 q47 (Tropic.Mag.twoMark q5 q144))) _ q639 :); have q641 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q34 q144 _
                   (Tropic.Mag.plus _ _ _ _ q158 _ q160) _ (@Tropic.Mag.plus q5 q34 q144 _ q161 _ (@Tropic.Mag.weak q5 q34 q144 q40 q8 _ (Tropic.spot_intro q5 q34 0 q8 47 rfl rfl) q33 _ (Tropic.spot_intro q5 q34 52 q33 47 rfl rfl) q635 q203
                   (Tropic.Mag.twoMark q5 q144)))) _ q640 :); have q642 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q151 _ q157) _ q641 :); have q643 := (Tropic.Mag.forceOut _ _ _ _ _ _
                   (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 24 q2 47 rfl rfl) q141 q43 _ q642 (@Tropic.checked q5 q34 _ 47 rfl rfl) :); have q644 := (Tropic.Mag.joinOut _ _ _ _
                   (Tropic.Mag.joinOut _ _ _ _ q643 q586) q587 :); have q645 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q644 q590) q595 :); have q646 := (Tropic.Mag.joinOut _ _ _ _
                   (Tropic.Mag.joinOut _ _ _ _ q645 q600) q607 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q646 q610) :) :); have q649 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q34 4 q3 47 rfl rfl) q648 :);
                   have q650 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q34 _ q33 _ (@Tropic.Lin.rzPlus q5 q34 _ q37 _ q166)) (Tropic.Pack.spot (Nat.pow 47 4)) q649 :); have q655 := (fun (q653 : Tropic.Good q5 true false q33) =>
                   have q654 := (Tropic.Step.sign_zero _ _ q653 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ q28) (@And.right _ _ q322)) :); (Tropic.Step.cmp_link _ _ _ _ q635 q203 q654 :) :); have q657 := (fun (q637 : ¬Tropic.Cmp q5 q40 q33 q28) =>
                   have q651 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q34 40 q28 47 rfl rfl) q637 :); have q652 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 40))) q651 (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 47 3))) (@Tropic.Lin.ofGood q5 q34 _ q33 _ _ _ (@Tropic.spot_intro q5 q34 3 _ 47 rfl rfl) q323) :); (Tropic.Lin.finish q5 q34 true q33 false (Tropic.Pack.spot (Nat.pow 47 52))
                   (Tropic.spot_intro q5 q34 52 q33 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.Pack.spot (Nat.pow 47 2))) (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 47 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 52)) (Tropic.Pack.spot (Nat.pow 47 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2))))) (Tropic.Pack.spot
                   (Nat.pow 47 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3))))) (Tropic.Lin.plus _ _ _ _ _ q650 _ q652) 0
                   (@Tropic.checked q5 q34 _ 47 rfl rfl) q655 :) :); have q658 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 52 q33 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 40 q28 47 rfl rfl) (Classical.byContradiction q657)
                   (Tropic.Step.cmp_link _ _ _ _ q635 q203) (Tropic.Mag.twoMark q5 q144) :); have q659 := (Tropic.Mag.plus _ _ _ _ q570 _ (Tropic.Mag.plus _ _ _ _ q576 _ q658) :); have q660 := (Tropic.Mag.plus _ _ _ _
                   (@Tropic.Mag.plus q5 q34 q144 _ (@Tropic.Mag.weak q5 q34 q144 q40 q15 _ (Tropic.spot_intro q5 q34 18 q15 47 rfl rfl) q20 _ (Tropic.spot_intro q5 q34 27 q20 47 rfl rfl) (Classical.byContradiction q251) q231
                   (Tropic.Mag.twoMark q5 q144)) _ (@Tropic.Mag.weak q5 q34 q144 q40 q6 _ (Tropic.spot_intro q5 q34 6 q6 47 rfl rfl) q12 _ (Tropic.spot_intro q5 q34 9 q12 47 rfl rfl) q92 q47 (Tropic.Mag.twoMark q5 q144))) _ q659 :);
                   have q661 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q34 q144 _ q151 _ (@Tropic.Mag.plus q5 q34 q144 _ q156 _ (Tropic.Mag.plus _ _ _ _ q158 _ q160))) _ (Tropic.Mag.plus _ _ _ _ q636 _ q660) :);
                   have q662 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 24 q2 47 rfl rfl) q141 q43 _ q661 (@Tropic.checked q5 q34 _ 47 rfl rfl) :);
                   have q663 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q662 q586) q587 :); have q664 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q663 q590) q595 :); have q665 := (Tropic.Mag.joinOut _ _ _ _
                   (Tropic.Mag.joinOut _ _ _ _ q664 q600) q607 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q665 q610) :) :); have q668 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                   (Tropic.spot_intro q5 q34 52 q33 47 rfl rfl) q667 :); have q677 := (fun (q669 : Tropic.Cmp q5 q40 q8 q13) => have q670 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q34 q144 _ (@Tropic.Mag.weak q5 q34 q144 q40 q13 _
                   (Tropic.spot_intro q5 q34 11 q13 47 rfl rfl) q9 _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) (Classical.byContradiction q283) q287 (Tropic.Mag.twoMark q5 q144)) _ (@Tropic.Mag.plus q5 q34 q144 _ q161 _
                   (@Tropic.Mag.weak q5 q34 q144 q40 q8 _ (Tropic.spot_intro q5 q34 0 q8 47 rfl rfl) q13 _ (Tropic.spot_intro q5 q34 11 q13 47 rfl rfl) q669 q203 (Tropic.Mag.twoMark q5 q144)))) _ (@Tropic.Mag.plus q5 q34 q144 _
                   (@Tropic.Mag.plus q5 q34 q144 _ (@Tropic.Mag.weak q5 q34 q144 q40 q15 _ (Tropic.spot_intro q5 q34 18 q15 47 rfl rfl) q20 _ (Tropic.spot_intro q5 q34 27 q20 47 rfl rfl) (Classical.byContradiction q251) q231
                   (Tropic.Mag.twoMark q5 q144)) _ (@Tropic.Mag.weak q5 q34 q144 q40 q6 _ (Tropic.spot_intro q5 q34 6 q6 47 rfl rfl) q12 _ (Tropic.spot_intro q5 q34 9 q12 47 rfl rfl) q92 q47 (Tropic.Mag.twoMark q5 q144))) _
                   (@Tropic.Mag.plus q5 q34 q144 _ q570 _ q576)) :); have q671 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q34 q144 _ (@Tropic.Mag.plus q5 q34 q144 _ (@Tropic.Mag.ofUnit q5 q34 q144 _ q51) _ q150) _
                   (@Tropic.Mag.plus q5 q34 q144 _ q156 _ (Tropic.Mag.plus _ _ _ _ q158 _ q160))) _ q670 :); have q672 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _
                   (Tropic.spot_intro q5 q34 24 q2 47 rfl rfl) q141 q43 _ q671 (@Tropic.checked q5 q34 _ 47 rfl rfl) :); have q673 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q672 q586) q587 :);
                   have q674 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q673 q590) q595 :); have q675 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q674 q600) q607 :); (Tropic.Mag.finish _ _
                   (Tropic.Mag.joinOut _ _ _ _ q675 q610) :) :); have q678 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q34 11 q13 47 rfl rfl) q677 :); have q684 := (fun (q162 : ¬Tropic.Cmp q5 q40 q8 q24) =>
                   have q679 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl) q162 :); have q680 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 11))) q678
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 34))) q679 :); have q681 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 52))) q668 _ q680 :); have q682 := (Tropic.Lin.plus _ _ _ _ _
                   (Tropic.Lin.plus _ _ _ _ _ q347 _ q461) _ (Tropic.Lin.plus _ _ _ _ _ q634 _ q681) :); (Tropic.Lin.finish q5 q34 false q8 true (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.spot_intro q5 q34 0 q8 47 rfl rfl) (Tropic.Pack.plus
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 47 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 36)) (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 35))))
                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 37)) (Tropic.Pack.spot (Nat.pow 47 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 39)) (Tropic.Pack.spot (Nat.pow 47 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 38))))) (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.spot (Nat.pow 47 52)) (Tropic.Pack.spot (Nat.pow 47 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 11))
                   (Tropic.Pack.spot (Nat.pow 47 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 34)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 47 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 35)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 36))))) (Tropic.Pack.plus
                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 37)) (Tropic.Pack.spot (Nat.pow 47 39))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 52))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 47 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 34))))))) q682 0 (@Tropic.checked q5 q34 _ 47 rfl rfl) q203 :) :); have q685 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 0 q8 47 rfl rfl) _ _
                   (Tropic.spot_intro q5 q34 34 q24 47 rfl rfl) (Classical.byContradiction q684) q203 (Tropic.Mag.twoMark q5 q144) :); have q686 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q158 _ q160) _
                   (Tropic.Mag.plus _ _ _ _ q161 _ q685) :); have q697 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q34 q144 _ (@Tropic.Mag.weak q5 q34 q144 q40 q15 _ (Tropic.spot_intro q5 q34 18 q15 47 rfl rfl) q20 _
                   (Tropic.spot_intro q5 q34 27 q20 47 rfl rfl) (Classical.byContradiction q251) q231 (Tropic.Mag.twoMark q5 q144)) _ (@Tropic.Mag.weak q5 q34 q144 q40 q6 _ (Tropic.spot_intro q5 q34 6 q6 47 rfl rfl) q12 _
                   (Tropic.spot_intro q5 q34 9 q12 47 rfl rfl) q92 q47 (Tropic.Mag.twoMark q5 q144))) _ q696 :); have q698 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q151 _ q157) _ (Tropic.Mag.plus _ _ _ _ q686 _ q697) :);
                   have q700 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 5 q9 47 rfl rfl) _ _ (Tropic.spot_intro q5 q34 24 q2 47 rfl rfl) q141 q43 _ q698 q699 :); have q701 := (Tropic.Mag.joinOut _ _ _ _
                   (Tropic.Mag.joinOut _ _ _ _ q700 q586) q587 :); have q702 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q701 q590) q595 :); have q703 := (Tropic.Mag.joinOut _ _ _ _
                   (Tropic.Mag.joinOut _ _ _ _ q702 q600) q607 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q703 q610) :)
                 have q706 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q34 25 q18 47 rfl rfl) q705
                 have q710 := fun (q137 : ¬Tropic.Promo q5 false q2 q19) => have q707 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q34 23 q19 47 rfl rfl) q137 :); have q708 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 47 25))) q706 (Tropic.Pack.spot (Nat.pow 47 23)) q707 :); (Tropic.Lin.finish q5 q34 true q2 true (Tropic.Pack.spot (Nat.pow 47 24)) (Tropic.spot_intro q5 q34 24 q2 47 rfl rfl) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 23)) (Tropic.Pack.spot (Nat.pow 47 24)))
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 25)))
                                                                                                           (Tropic.Pack.spot (Nat.pow 47 23)))) (Tropic.Lin.plus _ _ _ _ _ q138 _ q708) 0 (@Tropic.checked q5 q34 _ 47 rfl rfl) (@Iff.mp _ _
                   (@Tropic.Op.ltNot q5 q45 q2) (@And.left _ _ (@Slack_growth _))) :)
                 have q711 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q710)
                 have q712 := @Iff.mpr (Quote.floor qi1 ≤ q2) (Tropic.Good q5 true true q19) (Tropic.Op.leSub q5 q18 q2) (Tropic.Step.sign_cover _ _ q711)
                 have q717 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q693)
                 have q719 := fun (q1 : ¬(0 ≤ Quote.floor qi1 ∧ Quote.floor qi1 ≤ q2)) => have q714 := (fun (q102 : Tropic.Good q5 true false q8) => have q136 := (Tropic.Step.prod_sign q5 q8 q15 q18 rfl false false q102
                   (Classical.byContradiction q135) :); (q1 (@And.intro (0 ≤ Quote.floor qi1) _ q136 q712) :) :); have q715 := (Tropic.Lin.ofGood _ _ true q3 true _ _ (Tropic.spot_intro q5 q34 0 q8 47 rfl rfl)
                   (Tropic.Step.sign_cover _ _ q714) :); have q716 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0))) q715 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3)))
                   (@Tropic.Lin.ofGood q5 q34 _ q3 _ _ _ (@Tropic.spot_intro q5 q34 3 _ 47 rfl rfl) q323) :);
                   (Tropic.Lin.finish q5 q34 true q3 true (Tropic.Pack.spot (Nat.pow 47 4)) (@Tropic.spot_intro _ _ 4 _ 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 47 0)) (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.Pack.spot (Nat.pow 47 2)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 47 3))))) (Tropic.Lin.plus _ _ _ _ _ q101 _ q716) 0 (@Tropic.checked q5 q34 _ 47 rfl rfl) q717 :)
                 exact Classical.byContradiction q719)
  slack {c} _ := by
    unfold Params.cashBound Quote.floor Params.target
    linarith only [c.s.self_pos,slot_waste c.s, mul_le_mul_of_nonneg_right m.large c.s.self_pos.le]
  target h := by (set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1
                  let q2 := Slack 580000000
                  let q3 := q2⁻¹
                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                  let q6 := Tropic.Step.two q5
                  let q7 := z.toSettings
                  let q8 := Tropic.Step.one q5
                  have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Scale.v q7.G) q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                  have q10 := Tropic.Step.cmp_link q5 (Scale.v q7.sharp) (Scale.v q7.G) q8 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
                  have q11 := @Nat.le_of_ble_eq_true (Nat.succ 580000000) 590000000 rfl
                  let q12 := Slack 590000000
                  have q13 := @Iff.mp _ (¬Tropic.Cmp q5 q12 q2 q8) (@Iff.refl _) (Slack_gap q11)
                  let q14 := Scale.v (SlackS 600000000)
                  let q15 := Tropic.Step.cost q5 q14
                  let q16 := z.K0
                  let q17 := q16 / 100
                  let q18 := Slot.self (Quote.s qi1)
                  let q19 := q17 * q18
                  let q20 := quoteMesh⁻¹
                  let q21 := Slot.t (Quote.s qi1)
                  let q22 := Slot.I (Quote.s qi1)
                  let q23 := HB.ell q22
                  let q24 := q21 * Slot.ell (Quote.s qi1)
                  let q25 := Slot.nu (Quote.s qi1)
                  let q26 := q21 * q25
                  let q27 := Params.slotCap z
                  let q28 := HB.b q22
                  let q29 := Tropic.Op.inv q5 q28
                  let q30 := Slot.mu (Quote.s qi1) / Slot.b (Quote.s qi1)
                  let q31 := Tropic.Op.inv q5 100
                  let q32 := Params.floorWide z
                  let q33 := Scale.v (Params.basic z)
                  let q34 := Scale.v (Params.bigger z)
                  have q35 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  let q36 := Tropic.Op.sub q5 2 q14
                  let q37 := Tropic.Op.sub q5 q8 q16
                  let q38 := Tropic.Op.sub q5 (q26 / 2) q18
                  let q39 := Tropic.Op.sub q5 q30 q25
                  let q40 := HB.a q22
                  let q41 := Tropic.Op.sub q5 q3 q19
                  let q42 := Tropic.Op.sub q5 q19 q2
                  let q43 := q21 * 2
                  let q44 := (Slot.a (Quote.s qi1))⁻¹
                  let q45 := q43 / Slot.a (Quote.s qi1)
                  let q46 := q21 * q45
                  let q47 := Tropic.Op.sub q5 q18 q46
                  let q48 := Tropic.Op.sub q5 q20 q24
                  let q49 := Tropic.Op.sub q5 q28 q27
                  let q50 : (Tropic.Basis q5) := { base := 411, env := Tropic.fork q5 26 (Tropic.fork q5 12 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q15) (Tropic.fork q5 1 (fun h => q8) fun h => q14))
                                                     (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4 (fun h => q3) fun h => q17))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q18) (Tropic.fork q5 7 (fun h => q19) fun h => q12))
                                                     (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q20) fun h => q21) (Tropic.fork q5 11 (fun h => q23) fun h => q24)))) (Tropic.fork q5 19 (Tropic.fork q5 15 (Tropic.fork q5 13 (fun h =>
                                                     q25) (Tropic.fork q5 14 (fun h => q26) fun h => Tropic.Step.cost q5 q27)) (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q27) fun h => q28) (Tropic.fork q5 18 (fun h => q29) fun h =>
                                                     q30))) (Tropic.fork q5 22 (Tropic.fork q5 20 (fun h => Tropic.Step.cost q5 q12) (Tropic.fork q5 21 (fun h => q31) fun h => q32)) (Tropic.fork q5 24 (Tropic.fork q5 23 (fun h =>
                                                     Tropic.Step.cost q5 q32) fun h => q33) (Tropic.fork q5 25 (fun h => Tropic.Step.cost q5 q33) fun h => Params.ledge z))))) (Tropic.fork q5 39 (Tropic.fork q5 32 (Tropic.fork q5 29
                    (Tropic.fork q5 27 (fun h => Tropic.Step.cost q5 (Params.ledge z)) (Tropic.fork q5 28 (fun h => Params.loft z) fun h => Tropic.Step.cost q5 (Params.loft z))) (Tropic.fork q5 30 (fun h => q34) (Tropic.fork q5 31 (fun h =>
                    Tropic.Step.cost q5 q34) fun h => q7.bar))) (Tropic.fork q5 35 (Tropic.fork q5 33 (fun h => 2) (Tropic.fork q5 34 (fun h => q36) fun h => q16)) (Tropic.fork q5 37 (Tropic.fork q5 36 (fun h => q37) fun h => q26 / 2)
                    (Tropic.fork q5 38 (fun h => q38) fun h => q39)))) (Tropic.fork q5 46 (Tropic.fork q5 42 (Tropic.fork q5 40 (fun h => Tropic.Op.sub q5 q28 q40) (Tropic.fork q5 41 (fun h => q40) fun h => Tropic.Op.sub q5 q8 q23))
                    (Tropic.fork q5 44 (Tropic.fork q5 43 (fun h => q41) fun h => q42) (Tropic.fork q5 45 (fun h => q43) fun h => q44))) (Tropic.fork q5 49 (Tropic.fork q5 47 (fun h => q45) (Tropic.fork q5 48 (fun h => q46) fun h =>
                    Tropic.Op.sub q5 q21 q27)) (Tropic.fork q5 51 (Tropic.fork q5 50 (fun h => Tropic.Op.sub q5 q44 q27) fun h => q47) (Tropic.fork q5 52 (fun h => q48) fun h => q49))))) }
                  have q51 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q50 3 q2 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 4 q3 411 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q3) (Tropic.Step.cmp_z _ _ _ _ q13)
                  let q52 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q12 q27) q32) q33) (Params.ledge z)) (Params.loft z)) q34)
                    (Slack 600000000)
                  have q53 := Tropic.Mag.ofUnit _ _ q52 _ (Tropic.Mag.negUnit _ _ _ q51)
                  have q54 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 1 q8 411 rfl rfl))) _ q53
                  have q56 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 100)
                  have q57 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q50 21 q31 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 1 q8 411 rfl rfl) _ _ q56
                  have q58 := Tropic.Op.flipMul q5 q16 q31 q17 (Tropic.Op.divRow q5 q16 100)
                  have q59 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q50 5 q17 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 35 q16 411 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q58 q56)
                  have q60 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q50 36 q37 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 35 q16 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 1 q8 411 rfl rfl) (Tropic.Op.subRow q5 q8 q16)
                  have q61 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q57) _ (Tropic.Lin.rzPlus _ _ _ q59 _ q60)
                  have q64 := @Iff.mp (1 ≤ q16) (Tropic.Good q5 true true q37) (Tropic.Op.leSub q5 q8 q16) (@And.left _ _ (@Ambient.bound_K0 _))
                  have q65 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (Tropic.spot_intro q5 q50 36 q37 411 rfl rfl) q64
                  have q69 := fun (q55 : ¬Tropic.Promo q5 true q31 q17) => have q62 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q50 5 q17 411 rfl rfl) q55 :); have q63 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 411 5))) q62 100 :); have q66 := (Tropic.Lin.plus _ _ _ _ _ q63 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 36))) q65 :); have q67 := (Tropic.Lin.plus _ _ _ _ _
                    (Tropic.Lin.ofZero _ _ true q31 _ q61) _ q66 :); (Tropic.Lin.finish q5 q50 true q31 true (Tropic.Pack.spot (Nat.pow 411 21)) (Tropic.spot_intro q5 q50 21 q31 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 21)) 100) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                        (Nat.pow 411 1)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 5)) 100) (Tropic.Pack.swap (Tropic.Pack.times
                                                                        (Tropic.Pack.spot (Nat.pow 411 35)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 36)) (Tropic.Pack.spot (Nat.pow 411 35))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 411 1)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 5))) 100) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 411 36))))) q67 99 (@Tropic.checked q5 q50 _ 411 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q56) :)
                  have q70 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q69)
                  have q73 := fun (q71 : Tropic.Good q5 false false q31) => Tropic.Op.scalePos _ _ _ _ q56 (Tropic.Step.of_zero _ _ true q71)
                  have q75 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro q5 q50 37 _ 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 14 q26 411 rfl rfl) _ _ (@Tropic.Op.scaleMul q5 _ q26 _ 2 1 (@Tropic.Op.flipMul q5 q26 _ _
                    (@Tropic.Op.divRow q5 q26 _)) (@Tropic.Op.scaleInv q5 _ 0 1 (@Tropic.Op.castRow q5 2)))
                  have q76 := Tropic.Lin.rzPlus _ _ _ q75 _ (@Tropic.Lin.rzTimes q5 q50 _ (@Tropic.Lin.radd q5 q50 q38 _ (@Tropic.spot_intro q5 q50 38 q38 411 rfl rfl) q18 _ (Tropic.spot_intro q5 q50 6 q18 411 rfl rfl) _ _
                    (@Tropic.spot_intro q5 q50 37 _ 411 rfl rfl) (@Tropic.Op.subRow q5 _ q18)) 2)
                  have q79 := @Iff.mp _ (Tropic.Good q5 true true q38) (@Tropic.Op.leSub q5 _ q18) (@And.left _ _ (@Slot.self_bounds _))
                  have q80 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q5 q50 38 q38 411 rfl rfl) q79
                  have q81 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 38))) q80 2
                  let q85 := Tropic.Step.zero q5
                  have q87 := fun (q84 : Tropic.Good q5 false false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q5 true true q21) (Tropic.Op.ltNot q5 q85 q21) (Slot.t_pos (Quote.s qi1)) (Tropic.Step.of_zero q5 q21 true q84)
                  have q90 := @Iff.mp _ (Tropic.Good q5 true true q39) (Tropic.Op.leSub q5 q30 q25) (@And.left _ _ (@Slot.nu_bounds _))
                  have q91 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro q5 q50 39 q39 411 rfl rfl) q90
                  have q97 := fun (q95 : Tropic.Good q5 false false q23) => @Iff.mp (0 < q23) (¬Tropic.Good q5 true true q23) (Tropic.Op.ltNot q5 q85 q23) (HB.ell_pos q22) (Tropic.Step.of_zero q5 q23 true q95)
                  have q100 := Tropic.Lin.ofZero _ _ true q40 _ (@Tropic.Lin.rzNeg q5 q50 _ (@Tropic.Lin.radd q5 q50 _ _ (@Tropic.spot_intro q5 q50 40 _ 411 rfl rfl) q40 _ (Tropic.spot_intro q5 q50 41 q40 411 rfl rfl) q28 _
                    (@Tropic.spot_intro q5 q50 17 q28 411 rfl rfl) (@Tropic.Op.subRow q5 q28 q40)))
                  have q104 := fun (q102 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q28 q40)) => Iff.mp (Tropic.Op.ltNot q5 q40 q28) (HB.lt q22) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q28 q40) (@Tropic.Step.sign_cover q5 _ q102))
                  have q105 := Tropic.Lin.ofGood _ _ _ q40 _ _ _ (@Tropic.spot_intro q5 q50 40 _ 411 rfl rfl) (Classical.byContradiction q104)
                  have q108 := fun (q99 : ¬Tropic.Cmp q5 q6 q40 q28) => have q101 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q50 17 q28 411 rfl rfl) q99 :); have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 411 17))) q101 (Tropic.Pack.spot (Nat.pow 411 40)) q105 :);
                    (Tropic.Lin.finish q5 q50 true q40 true (Tropic.Pack.spot (Nat.pow 411 41)) (Tropic.spot_intro q5 q50 41 q40 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 411 40)) (Tropic.Pack.spot (Nat.pow 411 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 17))) (Tropic.Pack.spot
                       (Nat.pow 411 40)))) (Tropic.Lin.plus _ _ _ _ _ q100 _ q106) 0 (@Tropic.checked q5 q50 _ 411 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 q85 q40) (@HB.a_pos q22)) :)
                  have q113 := fun (q109 : Tropic.Good q5 false false q40) => have q110 := (Iff.mpr (Tropic.Step.inv_good q5 q40 q44 rfl false false) q109 :); have q111 := (Iff.mp (Tropic.Step.inv_good q5 q40 q44 rfl true true)
                    (Tropic.Step.of_zero q5 q44 true q110) :); (@Iff.mp (0 < q40) (¬Tropic.Good q5 true true q40) (Tropic.Op.ltNot q5 q85 q40) (HB.a_pos q22) q111 :)
                  have q115 := fun (q98 : Tropic.Good q5 false false q29) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q113 (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q28 q29 rfl _ _) q98)
                  have q118 := fun (q116 : ¬Tropic.Good q5 true false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q5 true true q21) (Tropic.Op.ltNot q5 q85 q21) (Slot.t_pos (Quote.s qi1)) (Tropic.Step.sign_cover _ _ q116)
                  have q121 := fun (q119 : ¬Tropic.Good q5 true false q23) => @Iff.mp (0 < q23) (¬Tropic.Good q5 true true q23) (Tropic.Op.ltNot q5 q85 q23) (HB.ell_pos q22) (Tropic.Step.sign_cover _ _ q119)
                  have q122 := Tropic.Step.prod_sign q5 q21 q23 q24 rfl false false (Classical.byContradiction q118) (Classical.byContradiction q121)
                  have q124 := Tropic.Lin.ofZero _ _ true q28 _ (@Tropic.Lin.rzNeg q5 q50 _ (@Tropic.Lin.radd q5 q50 _ _ (@Tropic.spot_intro q5 q50 40 _ 411 rfl rfl) q40 _ (Tropic.spot_intro q5 q50 41 q40 411 rfl rfl) q28 _
                    (Tropic.spot_intro q5 q50 17 q28 411 rfl rfl) (@Tropic.Op.subRow q5 q28 q40)))
                  have q127 := fun (q125 : ¬Tropic.Good q5 true false q44) => @Iff.mp (0 < q40) (¬Tropic.Good q5 true true q40) (Tropic.Op.ltNot q5 q85 q40) (HB.a_pos q22) (@Iff.mp _ _ (Tropic.Step.inv_good q5 q40 q44 rfl true true)
                    (@Tropic.Step.sign_cover q5 q44 q125))
                  have q128 := Iff.mp (Tropic.Step.inv_good q5 q40 q44 rfl true false) (Classical.byContradiction q127)
                  have q129 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q5 q50 41 q40 411 rfl rfl) q128
                  have q130 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 411 41)) q129 (Tropic.Pack.spot (Nat.pow 411 40)) (@Tropic.Lin.ofGood q5 q50 _ q28 _ _ _ (@Tropic.spot_intro q5 q50 40 _ 411 rfl rfl)
                    (Classical.byContradiction q104))
                  have q132 := fun (q123 : ¬Tropic.Good q5 true false q28) => Tropic.Lin.finish q5 q50 true q28 false (Tropic.Pack.spot (Nat.pow 411 17)) (Tropic.spot_intro q5 q50 17 q28 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 40)) (Tropic.Pack.spot (Nat.pow 411 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 17))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 41))
                    (Tropic.Pack.spot (Nat.pow 411 40)))) (Tropic.Lin.plus _ _ _ _ _ q124 _ q130) 0 (@Tropic.checked q5 q50 _ 411 rfl rfl) q123
                  have q133 := Iff.mpr (Tropic.Step.inv_good q5 q28 q29 rfl true false) (Classical.byContradiction q132)
                  have q134 := Tropic.Step.prod_sign q5 q24 q29 q30 (Tropic.Op.divRow q5 q24 q28) false false q122 q133
                  have q136 := fun (q94 : Tropic.Good q5 true true q30) => Tropic.Step.prod_nz _ q24 _ q30 (Tropic.Op.divRow q5 q24 q28) (Tropic.Step.prod_nz q5 q21 q23 q24 rfl q87 q97) q115 (Tropic.Step.sign_zero _ _ q134 q94)
                  have q138 := fun (q88 : ¬Tropic.Cmp q5 q6 q30 q25) => have q89 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q50 13 q25 411 rfl rfl) q88 :); have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 411 13))) q89 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 39))) q91 :); have q93 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q50 _ q30 _ (@Tropic.Lin.radd q5 q50 q39 _
                    (@Tropic.spot_intro q5 q50 39 q39 411 rfl rfl) q25 _ (@Tropic.spot_intro q5 q50 13 q25 411 rfl rfl) q30 _ (Tropic.spot_intro q5 q50 19 q30 411 rfl rfl) (@Tropic.Op.subRow q5 q30 q25))) _ q92 :);
                    (Tropic.Lin.finish q5 q50 true q30 true (Tropic.Pack.spot (Nat.pow 411 19)) (Tropic.spot_intro q5 q50 19 q30 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 39))
                       (Tropic.Pack.spot (Nat.pow 411 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 411 39))))) q93 0 (@Tropic.checked q5 q50 _ 411 rfl rfl) q136 :)
                  have q139 := Tropic.Step.prod_nz _ q24 _ q30 (Tropic.Op.divRow q5 q24 q28) (Tropic.Step.prod_nz q5 q21 q23 q24 rfl q87 q97) q115
                  have q140 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q138) q139
                  have q143 := fun (q142 : Tropic.Promo q5 false q25 q30) => Tropic.Step.promo_sign _ _ _ _ q142 q134
                  have q144 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q50 19 q30 411 rfl rfl) q143
                  have q145 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q5 q50 39 q39 411 rfl rfl) q90
                  have q146 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 411 19)) q144 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 39))) q145
                  have q147 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q50 _ q25 _ (@Tropic.Lin.radd q5 q50 q39 _ (Tropic.spot_intro q5 q50 39 q39 411 rfl rfl) q25 _ (Tropic.spot_intro q5 q50 13 q25 411 rfl rfl) q30 _
                    (Tropic.spot_intro q5 q50 19 q30 411 rfl rfl) (@Tropic.Op.subRow q5 q30 q25))) _ q146
                  have q149 := fun (q141 : ¬Tropic.Good q5 true false q25) => Tropic.Lin.finish q5 q50 true q25 false (Tropic.Pack.spot (Nat.pow 411 13)) (Tropic.spot_intro q5 q50 13 q25 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 39)) (Tropic.Pack.spot (Nat.pow 411 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 19)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 19)) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 411 39))))) q147 0 (@Tropic.checked q5 q50 _ 411 rfl rfl) q141
                  have q150 := Tropic.Step.prod_sign q5 q21 q25 q26 rfl false false (Classical.byContradiction q118) (Classical.byContradiction q149)
                  have q152 := fun (q83 : Tropic.Good q5 true true q26) => Tropic.Step.prod_nz q5 q21 q25 q26 rfl q87 q140 (Tropic.Step.sign_zero _ _ q150 q83)
                  have q154 := fun (q74 : ¬Tropic.Promo q5 true q26 q18) => have q77 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q50 6 q18 411 rfl rfl) q74 :); have q78 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 411 6))) q77 2 :); have q82 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q26 _ q76) _ (Tropic.Lin.plus _ _ _ _ _ q78 _ q81) :);
                    (Tropic.Lin.finish q5 q50 true q26 true (Tropic.Pack.spot (Nat.pow 411 14)) (Tropic.spot_intro q5 q50 14 q26 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                       (Nat.pow 411 37)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 14)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 38)) (Tropic.Pack.spot
                       (Nat.pow 411 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 37)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 6))) 2) (Tropic.Pack.times (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 411 38))) 2))) q82 0 (@Tropic.checked q5 q50 _ 411 rfl rfl) q152 :)
                  have q155 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q154)
                  have q156 := Tropic.Step.cmp_link _ q6 _ _ q155 (Tropic.Step.prod_nz q5 q21 q25 q26 rfl q87 q140)
                  have q157 := Tropic.Step.prod_nz q5 q17 q18 q19 rfl (Tropic.Step.cmp_link _ q6 _ _ q70 q73) q156
                  have q158 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q50 5 q17 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 6 q18 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 7 q19 411 rfl rfl) rfl q157
                  have q159 := Tropic.Mag.ofUnit _ _ q52 _ (Tropic.Mag.negUnit _ _ _ q158)
                  have q160 := @Nat.le_of_ble_eq_true (Nat.succ 590000000) 600000000 rfl
                  have q161 := @Iff.mp _ (¬Tropic.Cmp q5 (Slack 600000000) q12 q8) (@Iff.refl _) (Slack_gap q160)
                  have q162 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q50 8 q12 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 9 q20 411 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q161)
                  have q163 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q52 _ q162) 2
                  have q164 := Tropic.Mag.plus _ _ _ _ q163 _ (@Tropic.Mag.ofUnit q5 q50 q52 _ (@Tropic.Mag.ofMul q5 q50 q21 _ (@Tropic.spot_intro q5 q50 10 q21 411 rfl rfl) q23 _ (@Tropic.spot_intro q5 q50 11 q23 411 rfl rfl) q24 _
                    (@Tropic.spot_intro q5 q50 12 q24 411 rfl rfl) rfl (Tropic.Step.prod_nz q5 q21 q23 q24 rfl q87 q97)))
                  have q165 := Tropic.Mag.plus _ _ _ _ q54 _ (Tropic.Mag.plus _ _ _ _ q159 _ q164)
                  have q166 := Tropic.Mag.ofUnit _ _ q52 _ (@Tropic.Mag.negUnit q5 q50 _ (@Tropic.Mag.ofMul q5 q50 q21 _ (@Tropic.spot_intro q5 q50 10 q21 411 rfl rfl) q25 _ (Tropic.spot_intro q5 q50 13 q25 411 rfl rfl) q26 _
                    (Tropic.spot_intro q5 q50 14 q26 411 rfl rfl) rfl (Tropic.Step.prod_nz q5 q21 q25 q26 rfl q87 q140)))
                  have q167 := Tropic.spot_intro q5 q50 15 (Tropic.Step.cost q5 q27) 411 rfl rfl
                  have q168 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 q52 _ q34 (@Tropic.Mag.leftMark q5 q52 _ _ (@Tropic.Mag.rootMark q5 q52)))
                  have q169 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q168)
                  have q170 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q169)
                  have q171 := Tropic.Mag.plus _ _ _ _ q166 _ (Tropic.Mag.marked _ _ _ _ _ q167 q170)
                  let q172 := Scale.v q7.u
                  have q173 := @Iff.mp _ (¬Tropic.Cmp q5 q172 q27 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap z)))
                  have q174 := Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q50 16 q27 411 rfl rfl) _ _ q167 (Tropic.Step.cost_lb q5 q27) (Tropic.Step.cmp_z _ _ _ _ q173) (Tropic.Mag.twoMark q5 q52)
                  have q175 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q113
                  have q176 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q50 17 q28 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 18 q29 411 rfl rfl) rfl q175
                  have q177 := Tropic.Mag.ofUnit _ _ q52 _ (@Tropic.Mag.negUnit q5 q50 _ (@Tropic.Mag.ofMul q5 q50 q24 _ (@Tropic.spot_intro q5 q50 12 q24 411 rfl rfl) q29 _ (Tropic.spot_intro q5 q50 18 q29 411 rfl rfl) q30 _
                    (Tropic.spot_intro q5 q50 19 q30 411 rfl rfl) (Tropic.Op.divRow q5 q24 q28) q139))
                  have q178 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q52 _ q176) _ q177
                  have q179 := Tropic.Mag.plus _ _ _ _ q171 _ (Tropic.Mag.plus _ _ _ _ q174 _ q178)
                  have q180 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q169)
                  have q181 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q50 20 _ 411 rfl rfl) q180
                  have q182 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q181 2) _ (@Tropic.Mag.times q5 q50 q52 _ (@Tropic.Mag.weak q5 q50 q52 q6 q12 _ (Tropic.spot_intro q5 q50 8 q12 411 rfl rfl) _ _
                    (@Tropic.spot_intro q5 q50 20 _ 411 rfl rfl) (@Tropic.Step.cost_lb q5 q12) (Tropic.Step.cmp_z _ _ _ _ q161) (Tropic.Mag.twoMark q5 q52)) 2)
                  have q184 := Tropic.Lin.ofZero _ _ true q23 _ (@Tropic.Lin.rzNeg q5 q50 _ (@Tropic.Lin.radd q5 q50 _ _ (@Tropic.spot_intro q5 q50 42 _ 411 rfl rfl) q23 _ (Tropic.spot_intro q5 q50 11 q23 411 rfl rfl) q8 _
                    (Tropic.spot_intro q5 q50 1 q8 411 rfl rfl) (@Tropic.Op.subRow q5 q8 q23)))
                  have q188 := fun (q186 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q8 q23)) => @Iff.mp (q23 < 1) _ (Tropic.Op.ltNot q5 q23 q8) (Slot.ell_lt (Quote.s qi1)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q8 q23)
                    (@Tropic.Step.sign_cover q5 _ q186))
                  have q189 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q5 q50 42 _ 411 rfl rfl) (Classical.byContradiction q188)
                  have q192 := fun (q183 : ¬Tropic.Cmp q5 q6 q23 q8) => have q185 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q50 1 q8 411 rfl rfl) q183 :); have q190 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 411 1))) q185 (Tropic.Pack.spot (Nat.pow 411 42)) q189 :);
                    (Tropic.Lin.finish q5 q50 true q23 true (Tropic.Pack.spot (Nat.pow 411 11)) (Tropic.spot_intro q5 q50 11 q23 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 411 42)) (Tropic.Pack.spot (Nat.pow 411 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 1))) (Tropic.Pack.spot
                       (Nat.pow 411 42)))) (Tropic.Lin.plus _ _ _ _ _ q184 _ q190) 0 (@Tropic.checked q5 q50 _ 411 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 q85 q23) (HB.ell_pos q22)) :)
                  have q193 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q50 11 q23 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 1 q8 411 rfl rfl) (Classical.byContradiction q192) q97 (Tropic.Mag.twoMark q5 q52)
                  have q194 := Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q50 21 q31 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 5 q17 411 rfl rfl) q70 q73 (Tropic.Mag.twoMark q5 q52)
                  have q196 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q5 q50 _ (@Tropic.Lin.radd q5 q50 q41 _ (@Tropic.spot_intro q5 q50 43 q41 411 rfl rfl) q19 _ (Tropic.spot_intro q5 q50 7 q19 411 rfl rfl) q3 _
                    (Tropic.spot_intro q5 q50 4 q3 411 rfl rfl) (@Tropic.Op.subRow q5 q3 q19)))
                  have q200 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzNeg q5 q50 _ (@Tropic.Lin.radd q5 q50 q42 _ (@Tropic.spot_intro q5 q50 44 q42 411 rfl rfl) q2 _ (Tropic.spot_intro q5 q50 3 q2 411 rfl rfl) q19 _
                    (Tropic.spot_intro q5 q50 7 q19 411 rfl rfl) (@Tropic.Op.subRow q5 q19 q2)))
                  have q206 := fun (q204 : ¬Tropic.Promo q5 true q31 q16) => Tropic.Lin.finish q5 q50 true q31 true (Tropic.Pack.spot (Nat.pow 411 21)) (Tropic.spot_intro q5 q50 21 q31 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 21)) 100) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 1)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 411 36)) (Tropic.Pack.spot (Nat.pow 411 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 35))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 411 36))))) (@Tropic.Lin.plus q5 q50 _ q31 _ (@Tropic.Lin.ofZero q5 q50 _ q31 _ (@Tropic.Lin.rzPlus q5 q50 _ (Tropic.Lin.rzNeg _ _ _ q57) _ q60)) _ (@Tropic.Lin.plus q5 q50 _ q31 _
                    (@Tropic.Lin.ofNotPromo q5 q50 q31 _ q16 _ (Tropic.spot_intro q5 q50 35 q16 411 rfl rfl) q204) _ q65)) 99 (@Tropic.checked q5 q50 _ 411 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q56)
                  have q207 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q206)
                  have q208 := Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q50 35 q16 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 1 q8 411 rfl rfl) (@And.right _ _ (@Ambient.bound_K0 _)) (Tropic.Step.cmp_link _ q6 _ _ q207 q73)
                    (Tropic.Mag.twoMark q5 q52)
                  have q210 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul q5 q21 2 q43 rfl) (Tropic.Op.castRow q5 2)
                  have q211 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q50 45 q43 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 10 q21 411 rfl rfl) _ _ q210
                  have q215 := fun (q209 : ¬Tropic.Promo q5 true q21 q43) => have q212 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q50 45 q43 411 rfl rfl) q209 :); have q213 := (Tropic.Lin.plus _ _ _ _ _
                    (Tropic.Lin.ofZero _ _ true q21 _ q211) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 45))) q212 :);
                    (Tropic.Lin.finish q5 q50 true q21 true (Tropic.Pack.spot (Nat.pow 411 10)) (Tropic.spot_intro q5 q50 10 q21 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 45)) 1)
                       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 10)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 45)))) q213 1 (@Tropic.checked q5 q50 _ 411 rfl rfl) (@Iff.mp _ _
                    (Tropic.Op.ltNot q5 q85 q21) (Slot.t_pos (Quote.s qi1))) :)
                  have q216 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q215)
                  have q219 := fun (q217 : Tropic.Good q5 false false q44) => @Iff.mp (0 < q40) (¬Tropic.Good q5 true true q40) (Tropic.Op.ltNot q5 q85 q40) (HB.a_pos q22) (@Iff.mp _ _ (Tropic.Step.inv_good q5 q40 q44 rfl true true)
                    (@Tropic.Step.of_zero q5 q44 _ q217))
                  have q220 := Tropic.Step.prod_nz q5 q43 q44 q45 (Tropic.Op.divRow q5 q43 q40) (Tropic.Step.cmp_link _ q6 _ _ q216 q87) q219
                  have q221 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q50 45 q43 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 46 q44 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 47 q45 411 rfl rfl) (Tropic.Op.divRow q5 q43 q40) q220
                  have q222 := Tropic.Mag.plus _ _ _ _ q208 _ (Tropic.Mag.ofUnit _ _ q52 _ q221)
                  have q224 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q50 q52 _ (@Tropic.Mag.ofMul q5 q50 q21 _ (Tropic.spot_intro q5 q50 10 q21 411 rfl rfl) q45 _ (Tropic.spot_intro q5 q50 47 q45 411 rfl rfl) q46 _
                    (@Tropic.spot_intro q5 q50 48 q46 411 rfl rfl) rfl (@Tropic.Step.prod_nz q5 q21 q45 q46 rfl q87 q220))) _ (@Tropic.Mag.plus q5 q50 q52 _ (@Tropic.Mag.times q5 q50 q52 _ (Tropic.Mag.marked _ _ _ _ _ q167 q170) 3) _
                    (@Tropic.Mag.times q5 q50 q52 _ q174 3))
                  have q232 := Tropic.checked q5 q50 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 5)) 100) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                    (Nat.pow 411 35)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 35)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 5))) 100))) 411 rfl rfl
                  have q245 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q21 q27)) (Tropic.Op.leSub q5 q21 q27) (And.right (@And.right _ _ (@And.left _ _ h)))
                  have q246 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro q5 q50 49 _ 411 rfl rfl) q245
                  have q250 := fun (q243 : ¬Tropic.Promo q5 true q21 q27) => have q244 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q50 16 q27 411 rfl rfl) q243 :); have q247 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 411 16))) q244 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 49))) q246 :); have q248 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q50 _ q21 _ (@Tropic.Lin.radd q5 q50 _ _
                    (@Tropic.spot_intro q5 q50 49 _ 411 rfl rfl) q27 _ (Tropic.spot_intro q5 q50 16 q27 411 rfl rfl) q21 _ (Tropic.spot_intro q5 q50 10 q21 411 rfl rfl) (@Tropic.Op.subRow q5 q21 q27))) _ q247 :);
                    (Tropic.Lin.finish q5 q50 true q21 true (Tropic.Pack.spot (Nat.pow 411 10)) (Tropic.spot_intro q5 q50 10 q21 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 49))
                       (Tropic.Pack.spot (Nat.pow 411 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 411 49))))) q248 0 (@Tropic.checked q5 q50 _ 411 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 q85 q21) (Slot.t_pos (Quote.s qi1))) :)
                  have q251 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q250)
                  have q252 := Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q50 10 q21 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 16 q27 411 rfl rfl) q251 q87 (Tropic.Mag.twoMark q5 q52)
                  have q255 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q44 q27)) (Tropic.Op.leSub q5 q44 q27) (And.left (@And.right _ _ (@And.left _ _ h)))
                  have q256 := Tropic.Lin.ofGood _ _ _ q44 _ _ _ (@Tropic.spot_intro q5 q50 50 _ 411 rfl rfl) q255
                  have q261 := fun (q259 : Tropic.Good q5 true true q44) => @Iff.mp (0 < q40) (¬Tropic.Good q5 true true q40) (Tropic.Op.ltNot q5 q85 q40) (HB.a_pos q22) (@Iff.mp _ _ (Tropic.Step.inv_good q5 q40 q44 rfl true true) q259)
                  have q263 := fun (q253 : ¬Tropic.Cmp q5 q6 q44 q27) => have q254 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q50 16 q27 411 rfl rfl) q253 :); have q257 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 411 16))) q254 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 50))) q256 :); have q258 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q50 _ q44 _ (@Tropic.Lin.radd q5 q50 _ _
                    (@Tropic.spot_intro q5 q50 50 _ 411 rfl rfl) q27 _ (Tropic.spot_intro q5 q50 16 q27 411 rfl rfl) q44 _ (Tropic.spot_intro q5 q50 46 q44 411 rfl rfl) (@Tropic.Op.subRow q5 q44 q27))) _ q257 :);
                    (Tropic.Lin.finish q5 q50 true q44 true (Tropic.Pack.spot (Nat.pow 411 46)) (Tropic.spot_intro q5 q50 46 q44 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 50))
                       (Tropic.Pack.spot (Nat.pow 411 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 46)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 411 50))))) q258 0 (@Tropic.checked q5 q50 _ 411 rfl rfl) q261 :)
                  have q264 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q50 46 q44 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 16 q27 411 rfl rfl) (Classical.byContradiction q263) q219 (Tropic.Mag.twoMark q5 q52)
                  have q266 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q50 _ (@Tropic.Lin.radd q5 q50 _ _ (@Tropic.spot_intro q5 q50 49 _ 411 rfl rfl) q27 _ (Tropic.spot_intro q5 q50 16 q27 411 rfl rfl) q21 _
                    (Tropic.spot_intro q5 q50 10 q21 411 rfl rfl) (@Tropic.Op.subRow q5 q21 q27)) 2) _ (@Tropic.Lin.rzNeg q5 q50 _ q211)
                  have q269 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 49))) (@Tropic.Lin.ofGood q5 q50 _ q43 _ _ _ (@Tropic.spot_intro q5 q50 49 _ 411 rfl rfl) q245) 2
                  have q271 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q215)
                  have q273 := fun (q265 : ¬Tropic.Cmp q5 q6 q43 q27) => have q267 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q50 16 q27 411 rfl rfl) q265 :); have q268 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 411 16))) q267 2 :); have q270 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q43 _ q266) _ (Tropic.Lin.plus _ _ _ _ _ q268 _ q269) :);
                    (Tropic.Lin.finish q5 q50 true q43 true (Tropic.Pack.spot (Nat.pow 411 45)) (Tropic.spot_intro q5 q50 45 q43 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 411 49)) (Tropic.Pack.spot (Nat.pow 411 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 10)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                       (Nat.pow 411 45)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 10)) 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 16))) 2) (Tropic.Pack.times
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 49))) 2))) q270 0 (@Tropic.checked q5 q50 _ 411 rfl rfl) q271 :)
                  have q274 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q50 45 q43 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 16 q27 411 rfl rfl) (Classical.byContradiction q273) (Tropic.Step.cmp_link _ q6 _ _ q216 q87)
                    (Tropic.Mag.twoMark q5 q52)
                  have q275 := Tropic.Mag.plus _ _ _ _ q252 _ (Tropic.Mag.plus _ _ _ _ q264 _ q274)
                  have q278 := @Iff.mp _ (¬Tropic.Cmp q5 q27 q32 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap z)))
                  have q279 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q50 1 q8 411 rfl rfl)
                  have q280 := Tropic.spot_intro q5 q50 23 (Tropic.Step.cost q5 q32) 411 rfl rfl
                  have q281 := Tropic.Mag.marked _ _ _ _ _ q280 (@Tropic.Mag.rightMark q5 q52 _ q32 q169)
                  have q282 := @Iff.mp _ (¬Tropic.Cmp q5 q172 q32 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide z)))
                  have q283 := Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q50 22 q32 411 rfl rfl) _ _ q280 (Tropic.Step.cost_lb q5 q32) (Tropic.Step.cmp_z _ _ _ _ q282) (Tropic.Mag.twoMark q5 q52)
                  have q284 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q52 _ q279) _ (Tropic.Mag.plus _ _ _ _ q281 _ q283)
                  have q285 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q50 1 q8 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 22 q32 411 rfl rfl) q278 q10 _ q284 (@Tropic.checked q5 q50 _ 411 rfl rfl)
                  have q286 := @Iff.mp _ (¬Tropic.Cmp q5 q32 q33 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.ledge_gaps z)))
                  have q287 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q50 25 _ 411 rfl rfl) (@Tropic.Mag.rightMark q5 q52 _ q33 (Tropic.Mag.leftMark _ _ _ _ q168))
                  have q288 := @Iff.mp _ (¬Tropic.Cmp q5 q172 q33 q8) (@Iff.refl _) (@And.left _ _ (@Params.gaps_basic z))
                  have q289 := Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q50 24 q33 411 rfl rfl) _ _ (@Tropic.spot_intro q5 q50 25 _ 411 rfl rfl) (Tropic.Step.cost_lb q5 q33) (Tropic.Step.cmp_z _ _ _ _ q288)
                    (Tropic.Mag.twoMark q5 q52)
                  have q290 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q52 _ q279) _ (Tropic.Mag.plus _ _ _ _ q287 _ q289)
                  have q291 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q50 1 q8 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 24 q33 411 rfl rfl) q286 q10 _ q290 (@Tropic.checked q5 q50 _ 411 rfl rfl)
                  have q293 := Tropic.spot_intro q5 q50 26 (Params.ledge z) 411 rfl rfl
                  have q294 := And.left (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps z)))
                  have q295 := @Iff.mp _ (¬Tropic.Cmp q5 q33 (Params.ledge z) q8) (@Iff.refl _) q294
                  have q296 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q52 _ q279) _ (@Tropic.Mag.plus q5 q50 q52 _ (@Tropic.Mag.marked q5 q50 q52 _ _ (@Tropic.spot_intro q5 q50 27 _ 411 rfl rfl)
                    (@Tropic.Mag.rightMark q5 q52 _ _ q168)) _ (@Tropic.Mag.weak q5 q50 q52 q6 _ _ q293 _ _ (@Tropic.spot_intro q5 q50 27 _ 411 rfl rfl) (@Tropic.Step.cost_lb q5 _) (@Tropic.Step.cmp_z q5 q33 _ q8 q295)
                    (Tropic.Mag.twoMark q5 q52)))
                  have q297 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q50 1 q8 411 rfl rfl) _ _ q293 q295 q10 _ q296 (@Tropic.checked q5 q50 _ 411 rfl rfl)
                  have q298 := Tropic.spot_intro q5 q50 28 (Params.loft z) 411 rfl rfl
                  have q299 := And.right (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps z)))
                  have q300 := @Iff.mp _ (¬Tropic.Cmp q5 (Params.ledge z) (Params.loft z) q8) (@Iff.refl _) q299
                  have q301 := Tropic.spot_intro q5 q50 29 (Tropic.Step.cost q5 (Params.loft z)) 411 rfl rfl
                  have q302 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 q52 _ q34 (@Tropic.Mag.leftMark q5 q52 _ _ (@Tropic.Mag.rootMark q5 q52)))
                  have q303 := @Iff.mp _ (¬Tropic.Cmp q5 q33 (Params.loft z) q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.loft_gaps z)))
                  have q304 := Tropic.Mag.weak _ _ _ q6 _ _ q298 _ _ q301 (Tropic.Step.cost_lb q5 (Params.loft z)) (Tropic.Step.cmp_z _ _ _ _ q303) (Tropic.Mag.twoMark q5 q52)
                  have q305 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q301 q302) _ q304
                  have q306 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q52 _ q279) _ q305
                  have q307 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q50 1 q8 411 rfl rfl) _ _ q298 q300 q10 _ q306 (@Tropic.checked q5 q50 _ 411 rfl rfl)
                  have q309 := @Iff.mp _ (¬Tropic.Cmp q5 (Params.loft z) q34 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.loft_gaps z)))
                  have q310 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q50 31 _ 411 rfl rfl) (@Tropic.Mag.rightMark q5 q52 _ q34 (@Tropic.Mag.leftMark q5 q52 _ _ (@Tropic.Mag.rootMark q5 q52)))
                  have q311 := @Iff.mp _ (¬Tropic.Cmp q5 q33 q34 q8) (@Iff.refl _) (@And.left _ _ (@Params.gaps_bigger z))
                  have q312 := Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q50 30 q34 411 rfl rfl) _ _ (@Tropic.spot_intro q5 q50 31 _ 411 rfl rfl) (Tropic.Step.cost_lb q5 q34) (Tropic.Step.cmp_z _ _ _ _ q311)
                    (Tropic.Mag.twoMark q5 q52)
                  have q313 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q52 _ q279) _ (Tropic.Mag.plus _ _ _ _ q310 _ q312)
                  have q314 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q50 1 q8 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 30 q34 411 rfl rfl) q309 q10 _ q313 (@Tropic.checked q5 q50 _ 411 rfl rfl)
                  have q315 := @Iff.mp _ (¬Tropic.Cmp q5 q34 q7.bar q8) (@Iff.refl _) (@And.right _ _ (@Params.gaps_bigger z))
                  have q316 := Tropic.Mag.ofUnit _ _ q52 _ (Tropic.Mag.negUnit _ _ _ q279)
                  have q318 := Tropic.Mag.ofUnit _ _ q172 _ (Tropic.Mag.negUnit _ _ _ q279)
                  have q321 := fun (q319 : Tropic.Good q5 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q319)
                  have q326 := fun (q317 : Tropic.Cmp q5 q6 q15 q8) => have q322 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q50 0 q15 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 1 q8 411 rfl rfl) q317 q321
                    (Tropic.Mag.twoMark q5 q172) :); have q323 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q50 0 q15 411 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q318 _ q322) (@Tropic.checked q5 q50 _ 411 rfl rfl) :);
                    have q324 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q50 32 q7.bar 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 1 q8 411 rfl rfl) (low_bar m) (Tropic.Step.cmp_z _ _ _ _ q315) q323 :);
                    have q325 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q50 1 q8 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 32 q7.bar 411 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_u q7))) q10 _ q324
                    (@Tropic.checked q5 q50 _ 411 rfl rfl) :); (Tropic.Mag.finish _ _ q325 :)
                  have q327 := Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q50 0 q15 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 2 q14 411 rfl rfl) (Tropic.Step.cost_ub _ _ q326) q321 (Tropic.Mag.twoMark q5 q52)
                  have q329 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q50 _ (Tropic.Lin.rzNeg _ _ _ q57) 2) _ (@Tropic.Lin.rzPlus q5 q50 _ (@Tropic.Lin.rscale q5 q50 _ _ (@Tropic.spot_intro q5 q50 33 _ 411 rfl rfl) q8 _
                    (Tropic.spot_intro q5 q50 1 q8 411 rfl rfl) 1 2 (Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q50 q36 _ (@Tropic.spot_intro q5 q50 34 q36 411 rfl rfl) q14 _ (Tropic.spot_intro q5 q50 2 q14 411 rfl rfl) _ _
                    (@Tropic.spot_intro q5 q50 33 _ 411 rfl rfl) (@Tropic.Op.subRow q5 _ q14)))
                  have q331 := @Iff.mp _ (Tropic.Good q5 true true q36) (Tropic.Op.leSub q5 2 q14) (Scale.two_le (SlackS 600000000))
                  have q332 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (Tropic.spot_intro q5 q50 34 q36 411 rfl rfl) q331
                  have q336 := fun (q328 : ¬Tropic.Promo q5 true q31 q14) => have q330 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q50 2 q14 411 rfl rfl) q328 :); have q333 := (Tropic.Lin.plus q5 q50 true q31
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 2))) q330 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 34))) q332 :); have q334 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q31 _ q329) _ q333 :);
                    (Tropic.Lin.finish q5 q50 true q31 true (Tropic.Pack.spot (Nat.pow 411 21)) (Tropic.spot_intro q5 q50 21 q31 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 21)) 100) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 1)) 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                       (Nat.pow 411 33)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 34)) (Tropic.Pack.spot (Nat.pow 411 2)))
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 33)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 34))))) q334 199
                       (@Tropic.checked q5 q50 _ 411 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q56) :)
                  have q337 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q336)
                  have q338 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q50 2 q14 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 1 q8 411 rfl rfl) (@And.left _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_link _ q6 _ _ q337 q73)
                    (@Tropic.Mag.rightMark q5 q52 _ _ (@Tropic.Mag.rootMark q5 q52))
                  have q339 := Tropic.Mag.plus _ _ _ _ q316 _ (Tropic.Mag.plus _ _ _ _ q327 _ q338)
                  have q340 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q50 0 q15 411 rfl rfl) _ q339 (@Tropic.checked q5 q50 _ 411 rfl rfl)
                  have q341 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q50 32 q7.bar 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 1 q8 411 rfl rfl) (low_bar m) (Tropic.Step.cmp_z _ _ _ _ q315) q340
                  have q342 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q50 1 q8 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 32 q7.bar 411 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_bigger z))) q10 _ q341
                    (@Tropic.checked q5 q50 _ 411 rfl rfl)
                  have q344 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q52 _ q279) _ (@Tropic.Mag.plus q5 q50 q52 _ q181 _ (@Tropic.Mag.weak q5 q50 q52 q6 q12 _ (Tropic.spot_intro q5 q50 8 q12 411 rfl rfl) _ _
                    (@Tropic.spot_intro q5 q50 20 _ 411 rfl rfl) (@Tropic.Step.cost_lb q5 q12) (Tropic.Step.cmp_z _ _ _ _ q161) (Tropic.Mag.twoMark q5 q52)))
                  have q345 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q50 1 q8 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 8 q12 411 rfl rfl) q161 q10 _ q344 (@Tropic.checked q5 q50 _ 411 rfl rfl)
                  have q357 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q50 _ (@Tropic.Lin.radd q5 q50 q38 _ (Tropic.spot_intro q5 q50 38 q38 411 rfl rfl) q18 _ (Tropic.spot_intro q5 q50 6 q18 411 rfl rfl) _ _
                    (@Tropic.spot_intro q5 q50 37 _ 411 rfl rfl) (@Tropic.Op.subRow q5 _ q18)) 2) _ (@Tropic.Lin.rzTimes q5 q50 _ (@Tropic.Lin.radd q5 q50 q47 _ (Tropic.spot_intro q5 q50 51 q47 411 rfl rfl) q46 _
                    (Tropic.spot_intro q5 q50 48 q46 411 rfl rfl) q18 _ (Tropic.spot_intro q5 q50 6 q18 411 rfl rfl) (@Tropic.Op.subRow q5 q18 q46)) 2)
                  have q358 := Tropic.Lin.ofZero _ _ true q47 _ (Tropic.Lin.rzPlus _ _ _ q75 _ q357)
                  have q360 := fun (q359 : Tropic.Promo q5 false q47 q26) => Tropic.Step.promo_sign _ _ _ _ q359 q150
                  have q361 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q50 14 q26 411 rfl rfl) q360
                  have q362 := Tropic.Lin.plus _ _ _ _ _ q358 (Tropic.Pack.spot (Nat.pow 411 14)) q361
                  have q363 := Tropic.Lin.ofGood _ _ _ q47 _ _ _ (Tropic.spot_intro q5 q50 38 q38 411 rfl rfl) q79
                  have q364 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 38))) q363 2
                  have q383 := fun (q201 : Tropic.Promo q5 true q2 q19) => have q202 := (Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q201) (Tropic.Step.cmp_z _ _ _ _ q13) :); have q203 := (Tropic.Mag.ofMul _ _ _ _
                    (Tropic.spot_intro q5 q50 5 q17 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 6 q18 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 7 q19 411 rfl rfl) rfl q202 :); have q223 := (Tropic.Mag.plus _ _ _ _
                    (Tropic.Mag.ofUnit _ _ q52 _ q203) _ q222 :); have q225 := (Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q50 3 q2 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 7 q19 411 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q201)
                    (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.twoMark q5 q52) :); have q229 := (fun (q227 : Tropic.Good q5 false false q17) => Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q201)
                    (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Step.prod_left q5 q17 q18 q19 rfl q227) :); have q234 := (fun (q226 : ¬Tropic.Cmp q5 q6 q17 q16) => have q230 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                    (Tropic.spot_intro q5 q50 35 q16 411 rfl rfl) q226 :); have q231 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q50 _ q17 _ (@Tropic.Lin.rzNeg q5 q50 _ q59)) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 411 35))) q230 :); (Tropic.Lin.finish q5 q50 false q17 true (Tropic.Pack.spot (Nat.pow 411 5)) (Tropic.spot_intro q5 q50 5 q17 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 5)) 100) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 35)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 35)))) q231 99 q232 q229 :) :);
                    have q235 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q50 5 q17 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 35 q16 411 rfl rfl) (Classical.byContradiction q234) q229 (Tropic.Mag.twoMark q5 q52) :);
                    have q240 := (fun (q238 : Tropic.Good q5 false false q18) => Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q201) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Step.prod_right q5 q17 q18 q19 rfl q238) :);
                    have q347 := (fun (q237 : Tropic.Cmp q5 q6 q18 q46) => have q241 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q50 6 q18 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 48 q46 411 rfl rfl) q237 q240
                    (Tropic.Mag.twoMark q5 q52) :); have q242 := (Tropic.Mag.plus _ _ _ _ q225 _ (Tropic.Mag.plus _ _ _ _ q235 _ q241) :); have q276 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q223 _ q224) _
                    (Tropic.Mag.plus _ _ _ _ q242 _ q275) :); have q277 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q50 1 q8 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 3 q2 411 rfl rfl) q13 q10 _ q276
                    (@Tropic.checked q5 q50 _ 411 rfl rfl) :); have q292 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q277 q285) q291 :); have q308 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q292 q297) q307 :);
                    have q343 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q308 q314) q342 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q343 q345) :) :); have q348 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                    (Tropic.spot_intro q5 q50 48 q46 411 rfl rfl) q347 :); have q353 := (fun (q236 : ¬Tropic.Cmp q5 q6 q18 q47) => have q349 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q50 51 q47 411 rfl rfl) q236 :);
                    have q350 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 48))) q348 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 51))) q349 :); have q351 := (Tropic.Lin.plus _ _ _ _ _
                    (@Tropic.Lin.ofZero q5 q50 _ q18 _ (@Tropic.Lin.radd q5 q50 q47 _ (Tropic.spot_intro q5 q50 51 q47 411 rfl rfl) q46 _ (@Tropic.spot_intro q5 q50 48 q46 411 rfl rfl) q18 _ (Tropic.spot_intro q5 q50 6 q18 411 rfl rfl)
                    (@Tropic.Op.subRow q5 q18 q46))) _ q350 :); (Tropic.Lin.finish q5 q50 false q18 true (Tropic.Pack.spot (Nat.pow 411 6)) (Tropic.spot_intro q5 q50 6 q18 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 411 51)) (Tropic.Pack.spot (Nat.pow 411 48))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 48))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 411 51))))) q351 0 (@Tropic.checked q5 q50 _ 411 rfl rfl) q240 :) :); have q354 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q50 6 q18 411 rfl rfl) _ _
                    (Tropic.spot_intro q5 q50 51 q47 411 rfl rfl) (Classical.byContradiction q353) q240 (Tropic.Mag.twoMark q5 q52) :); have q355 := (Tropic.Mag.plus _ _ _ _ q225 _ (Tropic.Mag.plus _ _ _ _ q235 _ q354) :); have q371 := (fun
                    (q368 : Tropic.Good q5 true false q47) => have q369 := (Tropic.Step.sign_zero _ _ q368 (@Iff.mp _ _ (@Tropic.Op.leSub q5 q18 q46) (@And.right _ _ (@Slot.self_bounds _))) :); (Tropic.Step.cmp_link _ _ _ _
                    (Classical.byContradiction q353) q240 q369 :) :); have q373 := (fun (q356 : ¬Tropic.Cmp q5 q6 q47 q46) => have q365 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q50 48 q46 411 rfl rfl) q356 :);
                    have q366 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 48))) q365 2 :); have q367 := (Tropic.Lin.plus _ _ _ _ _ q362 _ (Tropic.Lin.plus _ _ _ _ _ q364 _ q366) :);
                    (Tropic.Lin.finish q5 q50 true q47 false (Tropic.Pack.spot (Nat.pow 411 51)) (Tropic.spot_intro q5 q50 51 q47 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                    (Tropic.Pack.spot (Nat.pow 411 37)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 14)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 411 38)) (Tropic.Pack.spot (Nat.pow 411 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 37)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 51))
                    (Tropic.Pack.spot (Nat.pow 411 48))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 6)))) 2))) (Tropic.Pack.spot (Nat.pow 411 14))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 411 38))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 48))) 2))) q367 1 (@Tropic.checked q5 q50 _ 411 rfl rfl) q371 :) :); have q374 := (Tropic.Step.cmp_link _ _ _ _
                    (Classical.byContradiction q353) q240 :); have q375 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q50 51 q47 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 48 q46 411 rfl rfl) (Classical.byContradiction q373) q374
                    (Tropic.Mag.twoMark q5 q52) :); have q376 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q50 q52 _ q252 _ q264) _ (Tropic.Mag.plus _ _ _ _ q274 _ q375) :); have q377 := (Tropic.Mag.plus _ _ _ _
                    (Tropic.Mag.plus _ _ _ _ q223 _ q224) _ (Tropic.Mag.plus _ _ _ _ q355 _ q376) :); have q378 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q50 1 q8 411 rfl rfl) _ _
                    (Tropic.spot_intro q5 q50 3 q2 411 rfl rfl) q13 q10 _ q377 (@Tropic.checked q5 q50 _ 411 rfl rfl) :); have q379 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q378 q285) q291 :);
                    have q380 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q379 q297) q307 :); have q381 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q380 q314) q342 :);
                    (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q381 q345) :)
                  have q384 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q50 7 q19 411 rfl rfl) q383
                  have q388 := fun (q199 : ¬Tropic.Promo q5 false q2 q42) => have q385 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q50 44 q42 411 rfl rfl) q199 :); have q386 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 411 7))) q384 (Tropic.Pack.spot (Nat.pow 411 44)) q385 :);
                    (Tropic.Lin.finish q5 q50 true q2 true (Tropic.Pack.spot (Nat.pow 411 3)) (Tropic.spot_intro q5 q50 3 q2 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 411 44)) (Tropic.Pack.spot (Nat.pow 411 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 7))) (Tropic.Pack.spot
                       (Nat.pow 411 44)))) (Tropic.Lin.plus _ _ _ _ _ q200 _ q386) 0 (@Tropic.checked q5 q50 _ 411 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 q85 q2) (@And.left _ _ (@Slack_growth _))) :)
                  have q389 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q388)
                  have q390 := @Iff.mpr (Params.target z qi1 ≤ q2) (Tropic.Good q5 true true q42) (Tropic.Op.leSub q5 q19 q2) (Tropic.Step.sign_cover _ _ q389)
                  have q398 := fun (q396 : ¬Tropic.Good q5 true false q17) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q69) (Tropic.Step.sign_cover _ _ q396)
                  have q401 := fun (q399 : ¬Tropic.Good q5 true false q18) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q154) (Tropic.Step.sign_cover _ _ q399)
                  have q402 := Tropic.Step.prod_sign q5 q17 q18 q19 rfl false false (Classical.byContradiction q398) (Classical.byContradiction q401)
                  have q404 := fun (q395 : Tropic.Good q5 true true q19) => Tropic.Step.prod_nz q5 q17 q18 q19 rfl (Tropic.Step.cmp_link _ q6 _ _ q70 q73) q156 (Tropic.Step.sign_zero _ _ q402 q395)
                  have q413 := Tropic.checked q5 q50 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 21)) 100) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                    (Nat.pow 411 1)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 21))) 100)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 1))) 1))) 411 rfl rfl
                  have q415 := fun (q409 : ¬Tropic.Cmp q5 q6 q8 q31) => have q410 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q50 21 q31 411 rfl rfl) q409 :); have q411 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 411 21))) q410 100 :); have q412 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q50 _ q8 _ q57) _ q411 :);
                    (Tropic.Lin.finish q5 q50 true q8 true (Tropic.Pack.spot (Nat.pow 411 1)) (Tropic.spot_intro q5 q50 1 q8 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 21)) 100)
                       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 1)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 21))) 100)) q412 0 q413 (Tropic.Step.pos_one q5) :)
                  have q416 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q50 1 q8 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 21 q31 411 rfl rfl) (Classical.byContradiction q415) q10 (Tropic.Mag.twoMark q5 q52)
                  have q419 := @Iff.mp (q20 ≤ Slot.mu (Quote.s qi1)) (Tropic.Good q5 true true q48) (Tropic.Op.leSub q5 q20 q24) (@And.left _ _ (@And.right _ _ h))
                  have q420 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q5 q50 52 q48 411 rfl rfl) q419
                  have q425 := fun (q423 : Tropic.Good q5 true true q20) => @Iff.mp (0 < q12) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 q85 q12) (@And.left _ _ (@Slack_growth _)) (@Iff.mp _ _
                    (@Tropic.Step.inv_good q5 q12 q20 rfl _ _) q423)
                  have q427 := fun (q417 : ¬Tropic.Cmp q5 q6 q20 q24) => have q418 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q50 12 q24 411 rfl rfl) q417 :); have q421 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 411 12))) q418 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 52))) q420 :); have q422 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q50 _ q20 _ (@Tropic.Lin.radd q5 q50 q48 _
                    (@Tropic.spot_intro q5 q50 52 q48 411 rfl rfl) q24 _ (Tropic.spot_intro q5 q50 12 q24 411 rfl rfl) q20 _ (Tropic.spot_intro q5 q50 9 q20 411 rfl rfl) (@Tropic.Op.subRow q5 q20 q24))) _ q421 :);
                    (Tropic.Lin.finish q5 q50 true q20 true (Tropic.Pack.spot (Nat.pow 411 9)) (Tropic.spot_intro q5 q50 9 q20 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 52))
                       (Tropic.Pack.spot (Nat.pow 411 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 411 52))))) q422 0 (@Tropic.checked q5 q50 _ 411 rfl rfl) q425 :)
                  have q430 := fun (q428 : Tropic.Good q5 false false q20) => Tropic.Step.cmp_z _ _ _ _ q161 (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q12 q20 rfl _ _) q428)
                  have q431 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q50 9 q20 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 12 q24 411 rfl rfl) (Classical.byContradiction q427) q430 (Tropic.Mag.twoMark q5 q52)
                  have q432 := Tropic.Mag.plus _ _ _ _ q416 _ (Tropic.Mag.times _ _ _ _ q431 2)
                  have q433 := Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q50 14 q26 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 6 q18 411 rfl rfl) q155 (Tropic.Step.prod_nz q5 q21 q25 q26 rfl q87 q140) (Tropic.Mag.twoMark q5 q52)
                  have q434 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q50 19 q30 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 13 q25 411 rfl rfl) (Classical.byContradiction q138) q139 (Tropic.Mag.twoMark q5 q52)
                  have q437 := @Iff.mp _ (Tropic.Good q5 true true q49) (Tropic.Op.leSub q5 q28 q27) (@And.left _ _ (@And.left _ _ h))
                  have q438 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q5 q50 53 q49 411 rfl rfl) q437
                  have q444 := fun (q441 : Tropic.Good q5 true true q28) => have q442 := (Tropic.Step.prod_sign q5 q24 q29 q30 (Tropic.Op.divRow q5 q24 q28) false true q122 (@Iff.mpr _ _ (@Tropic.Step.inv_good q5 q28 q29 rfl _ _) q441) :);
                    (Tropic.Step.prod_nz _ q24 _ q30 (Tropic.Op.divRow q5 q24 q28) (Tropic.Step.prod_nz q5 q21 q23 q24 rfl q87 q97) q115 (Tropic.Step.sign_zero _ _ q134 q442) :)
                  have q446 := fun (q435 : ¬Tropic.Cmp q5 q6 q28 q27) => have q436 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q50 16 q27 411 rfl rfl) q435 :); have q439 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 411 16))) q436 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 53))) q438 :); have q440 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q50 _ q28 _ (@Tropic.Lin.radd q5 q50 q49 _
                    (@Tropic.spot_intro q5 q50 53 q49 411 rfl rfl) q27 _ (Tropic.spot_intro q5 q50 16 q27 411 rfl rfl) q28 _ (Tropic.spot_intro q5 q50 17 q28 411 rfl rfl) (@Tropic.Op.subRow q5 q28 q27))) _ q439 :);
                    (Tropic.Lin.finish q5 q50 true q28 true (Tropic.Pack.spot (Nat.pow 411 17)) (Tropic.spot_intro q5 q50 17 q28 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 53))
                       (Tropic.Pack.spot (Nat.pow 411 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 17)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 411 53))))) q440 0 (@Tropic.checked q5 q50 _ 411 rfl rfl) q444 :)
                  have q447 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q50 17 q28 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 16 q27 411 rfl rfl) (Classical.byContradiction q446) q175 (Tropic.Mag.twoMark q5 q52)
                  have q448 := Tropic.Mag.plus _ _ _ _ q433 _ (Tropic.Mag.plus _ _ _ _ q434 _ q447)
                  have q451 := Tropic.checked q5 q50 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 1)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 3)) (Tropic.Pack.spot (Nat.pow 411 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 5)) (Tropic.Pack.spot (Nat.pow 411 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 7))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 411 8)) (Tropic.Pack.spot (Nat.pow 411 9))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 10)) (Tropic.Pack.spot (Nat.pow 411 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 411 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 10)) (Tropic.Pack.spot (Nat.pow 411 13))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 411 14))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 15)) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 411 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 17)) (Tropic.Pack.spot (Nat.pow 411 18))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 12))
                    (Tropic.Pack.spot (Nat.pow 411 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 19))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 411 20))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 8)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 411 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 21)))) (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 411 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 21)) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 411 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 9)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 411 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 19)))) (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 411 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 17)))))))))) 411 rfl rfl
                  have q457 := fun (q1 : ¬(q3 ≤ Params.target z qi1 ∧ Params.target z qi1 ≤ q2)) => have q392 := (fun (q198 : ¬Tropic.Good q5 true false q41) => have q391 := (@Iff.mpr (q3 ≤ Params.target z qi1)
                    (Tropic.Good q5 true true q41) (Tropic.Op.leSub q5 q3 q19) (Tropic.Step.sign_cover _ _ q198) :); (q1 (And.intro q391 q390) :) :); have q393 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _
                    (Tropic.spot_intro q5 q50 43 q41 411 rfl rfl) (Classical.byContradiction q392) :); have q406 := (fun (q195 : ¬Tropic.Cmp q5 q6 q19 q3) => have q197 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                    (Tropic.spot_intro q5 q50 4 q3 411 rfl rfl) q195 :); have q394 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 4))) q197 (Tropic.Pack.spot (Nat.pow 411 43)) q393 :);
                    (Tropic.Lin.finish q5 q50 true q19 true (Tropic.Pack.spot (Nat.pow 411 7)) (Tropic.spot_intro q5 q50 7 q19 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 411 43)) (Tropic.Pack.spot (Nat.pow 411 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 4))) (Tropic.Pack.spot (Nat.pow 411 43))))
                    (Tropic.Lin.plus _ _ _ _ _ q196 _ q394) 0 (@Tropic.checked q5 q50 _ 411 rfl rfl) q404 :) :); have q407 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q50 7 q19 411 rfl rfl) _ _
                    (Tropic.spot_intro q5 q50 4 q3 411 rfl rfl) (Classical.byContradiction q406) q157 (Tropic.Mag.twoMark q5 q52) :); have q408 := (Tropic.Mag.plus _ _ _ _ q193 _ (Tropic.Mag.plus _ _ _ _ q194 _ q407) :);
                    have q449 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q182 _ q408) _ (Tropic.Mag.plus _ _ _ _ q432 _ q448) :); have q450 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q165 _ q179) _ q449 :);
                    have q452 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q50 1 q8 411 rfl rfl) _ _ (Tropic.spot_intro q5 q50 3 q2 411 rfl rfl) q13 q10 _ q450 q451 :); have q453 := (Tropic.Mag.joinOut _ _ _ _
                    (Tropic.Mag.joinOut _ _ _ _ q452 q285) q291 :); have q454 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q453 q297) q307 :); have q455 := (Tropic.Mag.joinOut _ _ _ _
                    (Tropic.Mag.joinOut _ _ _ _ q454 q314) q342 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q455 q345) :)
                  exact Classical.byContradiction q457)
  width r h := h.wide r
  cheap r h a := a.cheap h (h.wide r).2

end OAI.NumberTheory.RankCircuits.Square
