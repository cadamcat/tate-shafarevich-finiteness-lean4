-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Port

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {a b : Mode}
variable {r : z.Pen p}

/-- Cleared after one stroke. -/
def Prepaid (s : Slot) (r : z.Pen p) :=
  ((z.stroke 1).pen * r).Sends (z.plain s) (z.plain s)

/-- Address uncertainty. -/
def draft (s : Slot) : z.soil p :=
  (z.stroke 1).pen.pull (z.baseboard s)

lemma draft_eq (s) : z.draft (p := p) s = z.stroke 7 ◃ z.plain s := by
  rw [draft,Wind.pull,baseboard,show (8:ℕˢ) = 1+7 by norm_num, stroke_add,Wind.mul,Wind.inv]

lemma base_draft (s) : z.baseboard (p := p) s ≤ z.draft s := by
  rw [draft_eq]; exact z.stroke_anti (by norm_num) _

lemma Prepaid.base {z : Boat} {r : z.Pen p} (h : z.Prepaid s r) :
    r.Sends (z.baseboard s) (z.draft s) := by
  rw [draft,←Rod.pull_iff,←Rod.mul_pull,Rod.pull_iff]
  exact (Wind.sends ..).mpr h
variable (hp : z.Has p) (hs : z.Live s)
variable (ha : z.Valid a) (hb : z.Valid b)

include hp hs ha hb

lemma prepaid (k : r.Sends (z.berth s a) (z.berth s b)) : z.Prepaid s r := by
  replace k := (Wind.sends (z.ballast (-a.shift)) ..).mpr k
  rw [← berth_twist, ← berth_twist] at k
  refine Rod.Sends.mul ?_ (k.on (z.berth_shape (by (suffices q0 : ∀ {x14 : Gauge}, @LE.le (Fin 3) _ (@Gauge.shape (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) (@Fin.instOfNat 3 Mode.canon._proof_1 (nat_lit 0))) 0)) (@Gauge.shape
                                                      ({ shape := x14.shape, shift := x14.shift + -x14.shift })) from (by
                                                       set_option backward.isDefEq.respectTransparency false in
                                                       let q8 := Mode.twist a (-Mode.shift a)
                                                       have q10 := @instNegHy._proof_1 ℤ Int.instNegInt (Mode.shift a)
                                                       have q23 := fun (q1 : ShelfModel.Stage) => have q4 := (@Transfer.tr_std q1 Gauge (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0) :); have q5 := (Transfer.Prog.models_push _ (fun ρ =>
                                                         Gauge) (fixed Gauge) _ Mode.canon _ (fun (i : ShelfModel.Sample) => @Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0) (@Transfer.Prog.models_empty q1) q4 :);
                                                         have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (Mode.shape._proof_1 Mode.canon) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Fin 3) (fixed (Fin 3)) _
                                                         (Mode.shape Mode.canon) _ (fun (i : ShelfModel.Sample) => @Gauge.shape (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0)) (@Transfer.Prog.models_empty q1) q6 :); have q21 := (fun
                                                         (q2 : ShelfModel.Sample → Gauge) (q3 : Rep q1 a q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ a _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                         have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (Mode.shift._proof_1 a) _ q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (Mode.shift a) _ (fun i =>
                                                         (q2 i).shift) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (-Mode.shift a) _ (fun i => -(q2 i).shift) q9
                                                         (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q12) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Mode.twist._proof_1 a (-Mode.shift a)) _ q13 :);
                                                         have q15 := (Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ q8 _ (fun i => { shape := (q2 i).shape, shift := (q2 i).shift + -(q2 i).shift })
                                                         (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (Mode.shape._proof_1 q8) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Fin 3)
                                                         (fixed (Fin 3)) _ (Mode.shape q8) _ (fun (i : ShelfModel.Sample) => @Gauge.shape ({ shape := (q2 i).shape, shift := (q2 i).shift + -(q2 i).shift })) q7 q16 :);
                                                         have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q17 :); have q20 := (Transfer.finish _ _ q18 (fun (q19 : ShelfModel.Sample) => @q0 (q2 q19)) :);
                                                         (Transfer.doneBase q1 _ q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gauge) q21 :)
                                                       exact Transfer.doneClose _ _ q23); clear a ha prepaid k; intro a); exact Fin.zero_le _) (by simp) s))
  rw [← Rod.send_iff]
  refine z.one_inward hp hs ?_ (by (set_option backward.isDefEq.respectTransparency false in
                                    rename_i qi1 _
                                    let q2 := z.toParams
                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                    have q7 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v (buoy q2)) (hintCast (Mode.shift Mode.canon) / hnatCast q2.n) (Tropic.Step.one q5)) => Tropic.Step.cmp_z _ _ _ _ q3 (@Tropic.Step.prod_left q5 _ _ _
                                      (@Tropic.Op.divRow q5 _ _) cast_shift_canon)
                                    have q8 := fun (q1 : ¬Light q2 Mode.canon) => q1 (Classical.byContradiction q7)
                                    exact Classical.byContradiction q8))
  unfold Light; rw [Mode.shift_twist, load_add,show z.load (-a.shift) = -z.load a.shift by (suffices q0 : ∀ {a : Gauge} (capture : ℕ), HDiv.hDiv (α := ℝ) (Int.cast (-a.shift)) (Nat.cast capture) = -HDiv.hDiv (α := ℝ) (Int.cast a.shift)
                                                                                              (Nat.cast capture) from (by
                                                                                               set_option backward.isDefEq.respectTransparency false in
                                                                                               rename_i qi1 _
                                                                                               let q6 := z.toParams
                                                                                               let q7 := q6.n
                                                                                               let q8 := -Mode.shift a
                                                                                               let q9 : (Hy ℝ) := hnatCast q7
                                                                                               have q10 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hintCast q8) q9
                                                                                               have q11 := @instNegHy._proof_1 ℤ Int.instNegInt (Mode.shift a)
                                                                                               let q21 := load q6 (Mode.shift a)
                                                                                               have q22 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hintCast (Mode.shift a)) q9
                                                                                               have q23 := @hintCast._proof_1 ℝ Real.instIntCast (Mode.shift a)
                                                                                               have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Gauge) (q3 : Rep q1 a q2) =>
                                                                                                 have q12 := (Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ a _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                                 have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Mode.shift._proof_1 a) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                                                                                 (fixed ℤ) _ (Mode.shift a) _ (fun i => (q2 i).shift) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.models_push _
                                                                                                 (fun ρ => ℤ) (fixed ℤ) _ q8 _ (fun i => -(q2 i).shift) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q14) :);
                                                                                                 have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast q8) _ q15 :); have q17 := (Transfer.Prog.models_push _
                                                                                                 (fun ρ => ℝ) (fixed ℝ) _ (hintCast q8) _ (fun i => Int.cast (-(q2 i).shift)) (@Transfer.Prog.models_empty q1) q16 :);
                                                                                                 have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (Mode.shift a)) _ (fun i => Int.cast (q2 i).shift)
                                                                                                 (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q14) :); have q32 := (fun (q4 : ShelfModel.Sample → ℕ)
                                                                                                 (q5 : Rep q1 q7 q4) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ q4 (@Transfer.Prog.models_empty q1) q5 :);
                                                                                                 have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q7) _ q18 :); have q20 := (Transfer.Prog.models_push _
                                                                                                 (fun ρ => ℝ) (fixed ℝ) _ q9 _ (fun i => Nat.cast (q4 i)) q17 q19 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q9 _
                                                                                                 (fun i => Nat.cast (q4 i)) q24 q19 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q21 _ (fun i => Int.cast
                                                                                                 (q2 i).shift / Nat.cast (q4 i)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q25) :);
                                                                                                 have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg q21) _ q26 :); have q28 := (Transfer.tr_eq _ _
                                                                                                 (load q6 q8) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q20) q27 :); have q30 := (fun (q29 : ShelfModel.Sample) => @q0 (q2 q29) (q4 q29) :);
                                                                                                 (Transfer.doneBase q1 _ (Transfer.finish _ _ q28 q30) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q32 :) :);
                                                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gauge) q34 :)
                                                                                               exact Transfer.doneClose _ _ q36); clear a ha prepaid k; intro a capture); simp [neg_div]]; 
                                                                                                                         (set_option backward.isDefEq.respectTransparency false in
                                                                                                                          rename_i qi1 _
                                                                                                                          let q2 := z.toParams
                                                                                                                          let q3 := load q2 (Mode.shift b) + -load q2 (Mode.shift a)
                                                                                                                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                          let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                                                          let q6 := Tropic.Step.two q5
                                                                                                                          let q7 := q2.toSettings
                                                                                                                          have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Scale.v q7.G) (Tropic.Step.one q5)) (@Iff.refl _) (@And.left _ _
                                                                                                                            (@Settings.on_G _))
                                                                                                                          have q9 := Tropic.Step.cmp_link q5 (Scale.v q7.sharp) (Scale.v q7.G) (Tropic.Step.one q5) (@And.right _ _
                                                                                                                            (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                                                                          let q11 : (Hy ℝ) := hnatCast q7.n
                                                                                                                          have q12 := Tropic.spot_intro q5
                                                                                                                            ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h =>
                                                                                                                                 q3) (Tropic.fork q5 2 (fun h => hintCast (Mode.shift a) / q11) fun h => Scale.v (buoy q2))) (Tropic.fork q5 5
                                                                                                                            (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v (buoy q2))) fun h => -load q2 (Mode.shift a))
                                                                                                                            (Tropic.fork q5 6 (fun h => Tropic.Step.zero q5) fun h => hintCast (Mode.shift b) / q11)) }) 5 (-load q2
                                                                                                                            (Mode.shift a)) 11 rfl rfl
                                                                                                                          have q13 := Tropic.spot_intro q5
                                                                                                                            ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h =>
                                                                                                                                 q3) (Tropic.fork q5 2 (fun h => hintCast (Mode.shift a) / q11) fun h => Scale.v (buoy q2))) (Tropic.fork q5 5
                                                                                                                            (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v (buoy q2))) fun h => -load q2 (Mode.shift a))
                                                                                                                            (Tropic.fork q5 6 (fun h => Tropic.Step.zero q5) fun h => hintCast (Mode.shift b) / q11)) }) 2 (hintCast
                                                                                                                            (Mode.shift a) / q11) 11 rfl rfl
                                                                                                                          have q14 := Tropic.spot_intro q5
                                                                                                                            ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h =>
                                                                                                                                 q3) (Tropic.fork q5 2 (fun h => hintCast (Mode.shift a) / q11) fun h => Scale.v (buoy q2))) (Tropic.fork q5 5
                                                                                                                            (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v (buoy q2))) fun h => -load q2 (Mode.shift a))
                                                                                                                            (Tropic.fork q5 6 (fun h => Tropic.Step.zero q5) fun h => hintCast (Mode.shift b) / q11)) }) 6
                                                                                                                            (Tropic.Step.zero q5) 11 rfl rfl
                                                                                                                          have q15 := Tropic.Op.negRow q5 (hintCast (Mode.shift a) / q11)
                                                                                                                          have q16 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 q15)
                                                                                                                          have q17 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 _ 7 _ 11 rfl rfl) _ _ q12 _ _
                                                                                                                            (@Tropic.spot_intro q5 _ 1 q3 11 rfl rfl) rfl
                                                                                                                          have q18 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
                                                                                                                          have q19 := Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))
                                                                                                                            (Tropic.Lin.ofGood _ _ false q3 true _ _ q14 rfl)
                                                                                                                          have q21 := Tropic.spot_intro q5
                                                                                                                            ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h =>
                                                                                                                                 q3) (Tropic.fork q5 2 (fun h => hintCast (Mode.shift a) / q11) fun h => Scale.v (buoy q2))) (Tropic.fork q5 5
                                                                                                                            (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v (buoy q2))) fun h => -load q2 (Mode.shift a))
                                                                                                                            (Tropic.fork q5 6 (fun h => Tropic.Step.zero q5) fun h => hintCast (Mode.shift b) / q11)) }) 7 (hintCast
                                                                                                                            (Mode.shift b) / q11) 11 rfl rfl
                                                                                                                          have q22 := Tropic.spot_intro q5
                                                                                                                            ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h =>
                                                                                                                                 q3) (Tropic.fork q5 2 (fun h => hintCast (Mode.shift a) / q11) fun h => Scale.v (buoy q2))) (Tropic.fork q5 5
                                                                                                                            (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v (buoy q2))) fun h => -load q2 (Mode.shift a))
                                                                                                                            (Tropic.fork q5 6 (fun h => Tropic.Step.zero q5) fun h => hintCast (Mode.shift b) / q11)) }) 0
                                                                                                                            (Tropic.Step.one q5) 11 rfl rfl
                                                                                                                          have q24 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v (buoy q2)) (Scale.v (d q2)))
                                                                                                                          have q26 := Tropic.spot_intro q5
                                                                                                                            ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h =>
                                                                                                                                 q3) (Tropic.fork q5 2 (fun h => hintCast (Mode.shift a) / q11) fun h => Scale.v (buoy q2))) (Tropic.fork q5 5
                                                                                                                            (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v (buoy q2))) fun h => -load q2 (Mode.shift a))
                                                                                                                            (Tropic.fork q5 6 (fun h => Tropic.Step.zero q5) fun h => hintCast (Mode.shift b) / q11)) }) 1 q3 11 rfl rfl
                                                                                                                          have q28 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v (buoy q2)) (Scale.v (d q2)))
                                                                                                                          have q30 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => hintCast (Mode.shift a) / q11) fun h => Scale.v (buoy q2))) (Tropic.fork q5 5
                                                                                                                            (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v (buoy q2))) fun h => -load q2 (Mode.shift a))
                                                                                                                            (Tropic.fork q5 6 (fun h => Tropic.Step.zero q5) fun h => hintCast (Mode.shift b) / q11)) }) (Tropic.Pack.plus
                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                            (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                            (Nat.pow 11 1)))))) 11 rfl rfl
                                                                                                                          have q32 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (d q2)) (Scale.v (buoy q2)) (Tropic.Step.one q5)) (@Iff.refl _)
                                                                                                                            (@And.left _ _ (@gaps_buoy q2))
                                                                                                                          have q33 := Tropic.spot_intro q5
                                                                                                                            ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h =>
                                                                                                                                 q3) (Tropic.fork q5 2 (fun h => hintCast (Mode.shift a) / q11) fun h => Scale.v (buoy q2))) (Tropic.fork q5 5
                                                                                                                            (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v (buoy q2))) fun h => -load q2 (Mode.shift a))
                                                                                                                            (Tropic.fork q5 6 (fun h => Tropic.Step.zero q5) fun h => hintCast (Mode.shift b) / q11)) }) 3 (Scale.v
                                                                                                                            (buoy q2)) 11 rfl rfl
                                                                                                                          have q34 := Tropic.spot_intro q5
                                                                                                                            ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h =>
                                                                                                                                 q3) (Tropic.fork q5 2 (fun h => hintCast (Mode.shift a) / q11) fun h => Scale.v (buoy q2))) (Tropic.fork q5 5
                                                                                                                            (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v (buoy q2))) fun h => -load q2 (Mode.shift a))
                                                                                                                            (Tropic.fork q5 6 (fun h => Tropic.Step.zero q5) fun h => hintCast (Mode.shift b) / q11)) }) 4 (Tropic.Step.cost q5
                                                                                                                            (Scale.v (buoy q2))) 11 rfl rfl
                                                                                                                          have q35 := Tropic.Mag.weak _ _ _ q6 _ _ q33 _ _ q34 (Tropic.Step.cost_lb q5 (Scale.v (buoy q2)))
                                                                                                                            (Tropic.Step.cmp_z _ _ _ _ q32) q28
                                                                                                                          have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl)
                                                                                                                            (@Tropic.Mag.leftMark q5 _ _ _ q24)) _ q35
                                                                                                                          have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q22)) _ q36
                                                                                                                          have q38 := Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) (@Iff.mp _ _
                                                                                                                            (@Iff.refl _) (@And.left _ _ (@gaps_buoy q2))) q9 _ q37 (@Tropic.checked q5 _ _ 11 rfl rfl)
                                                                                                                          have q47 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => hintCast (Mode.shift a) / q11) fun h => Scale.v (buoy q2))) (Tropic.fork q5 5
                                                                                                                            (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v (buoy q2))) fun h => -load q2 (Mode.shift a))
                                                                                                                            (Tropic.fork q5 6 (fun h => Tropic.Step.zero q5) fun h => hintCast (Mode.shift b) / q11)) }) (Tropic.Pack.plus
                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                            (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                            (Nat.pow 11 1)))))) 11 rfl rfl
                                                                                                                          have q50 := fun (q1 : ¬Scale.Mod (buoy q2) q3) => have q27 := (Tropic.Step.cmp_z q5 (Scale.v (buoy q2)) q3
                                                                                                                            (Tropic.Step.one q5) q1 :); have q40 := (fun (q20 : Tropic.Cmp q5 q6 q3 (hintCast (Mode.shift b) / q11)) =>
                                                                                                                            have q23 := (Tropic.Step.cmp_link _ _ _ _ q20 (@Tropic.Step.cmp_z q5 _ q3 _ q1) :);
                                                                                                                            have q25 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ q22 hb q23 (Tropic.Mag.rightMark _ _ _ _ q24) :);
                                                                                                                            have q29 := (Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ q21 q20 q27 q28 :);
                                                                                                                            have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q26 q1 q9 _ (Tropic.Mag.plus _ _ _ _ q25 _ q29) q30 :);
                                                                                                                            (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q38) :) :); have q43 := (fun (q10 : ¬Tropic.Cmp q5 q6 q3
                                                                                                                            (hintCast (Mode.shift a) / q11)) => have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                            (Nat.pow 11 7))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q21 q40) (Tropic.Pack.spot (Nat.pow 11 2))
                                                                                                                            (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q10) :); (Tropic.Lin.finish q5
                                                                                                                            ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h =>
                                                                                                                                 q3) (Tropic.fork q5 2 (fun h => hintCast (Mode.shift a) / q11) fun h => Scale.v (buoy q2))) (Tropic.fork q5 5
                                                                                                                            (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v (buoy q2))) fun h => -load q2 (Mode.shift a))
                                                                                                                            (Tropic.fork q5 6 (fun h => Tropic.Step.zero q5) fun h => hintCast (Mode.shift b) / q11)) }) false q3 true
                                                                                                                            (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
                                                                                                                            (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus
                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap
                                                                                                                            (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.plus
                                                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.spot (Nat.pow 11 2))))
                                                                                                                            (Tropic.Lin.plus _ _ _ _ _ q19 _ q41) 0 (@Tropic.checked q5 _ _ 11 rfl rfl) q27 :) :);
                                                                                                                            have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q27 :);
                                                                                                                            have q45 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q22 ha q44 (Tropic.Mag.rightMark _ _ _ _ q24) :);
                                                                                                                            have q46 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.weak q5 _ _ q6 q3 _ q26 _ _ q13
                                                                                                                            (Classical.byContradiction q43) q27 q28) :);
                                                                                                                            have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q26 q1 q9 _ q46 q47 :);
                                                                                                                            (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q38) :)
                                                                                                                          exact Classical.byContradiction q50)

end Boat
end OAI.NumberTheory.RankCircuits.Square
