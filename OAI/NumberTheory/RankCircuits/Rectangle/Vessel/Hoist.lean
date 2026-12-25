-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Hold
public import OAI.NumberTheory.RankCircuits.Rectangle.TrayPage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
open Classical
variable {s t : Slot} {a b : Mode}

def rewind (p : HPrime) (q : ℕˢ) (a : Mode) :=
  if p = z.q then a.twist q else a

lemma light_rewind {q} (hq : z.Seat q) (ha : z.Light a) : z.Light (z.rewind p q a) := by
  unfold rewind; split
  · unfold Light; rw [Mode.shift_twist, load_add]; (set_option backward.isDefEq.respectTransparency false in
                                                    rename_i qqi1 _ _
                                                    let qq2 := z.toParams
                                                    let qq3 := load qq2 (Mode.shift a) + load qq2 (hnatCast q)
                                                    have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                                    let qq6 := Tropic.Step.two qq5
                                                    let qq7 := qq2.toSettings
                                                    have qq8 := @Iff.mp _ (¬Tropic.Cmp qq5 qq6 (Scale.v qq7.G) (Tropic.Step.one qq5)) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                    have qq9 := Tropic.Step.cmp_link qq5 (Scale.v qq7.sharp) (Scale.v qq7.G) (Tropic.Step.one qq5) (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ qq8)
                                                    let qq11 : (Hy ℝ) := hnatCast qq7.n
                                                    have qq12 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => Tropic.Step.one qq5) (Tropic.fork qq5 1 (fun h => qq3) fun h => hintCast
                                                                                            (hnatCast q) / qq11)) (Tropic.fork qq5 3 (fun h => Scale.v (buoy qq2)) (Tropic.fork qq5 4 (fun h => Tropic.Step.cost qq5 (Scale.v (buoy qq2)))
                                                      fun h => hintCast (Mode.shift a) / qq11)) }) 5 (hintCast (Mode.shift a) / qq11) 7 rfl rfl
                                                    have qq13 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => Tropic.Step.one qq5) (Tropic.fork qq5 1 (fun h => qq3) fun h => hintCast
                                                                                            (hnatCast q) / qq11)) (Tropic.fork qq5 3 (fun h => Scale.v (buoy qq2)) (Tropic.fork qq5 4 (fun h => Tropic.Step.cost qq5 (Scale.v (buoy qq2)))
                                                      fun h => hintCast (Mode.shift a) / qq11)) }) 2 (hintCast (hnatCast q) / qq11) 7 rfl rfl
                                                    have qq14 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => Tropic.Step.one qq5) (Tropic.fork qq5 1 (fun h => qq3) fun h => hintCast
                                                                                            (hnatCast q) / qq11)) (Tropic.fork qq5 3 (fun h => Scale.v (buoy qq2)) (Tropic.fork qq5 4 (fun h => Tropic.Step.cost qq5 (Scale.v (buoy qq2)))
                                                      fun h => hintCast (Mode.shift a) / qq11)) }) 1 qq3 7 rfl rfl
                                                    have qq15 := Tropic.Lin.radd _ _ _ _ qq12 _ _ qq13 _ _ qq14 (@Eq.refl (NSA.Obj.El (fixed ℝ)) qq3)
                                                    have qq16 := Tropic.Lin.ofZero _ _ false qq3 _ (Tropic.Lin.rzNeg _ _ _ qq15)
                                                    have qq27 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => Tropic.Step.one qq5) (Tropic.fork qq5 1 (fun h => qq3) fun h => hintCast
                                                                                            (hnatCast q) / qq11)) (Tropic.fork qq5 3 (fun h => Scale.v (buoy qq2)) (Tropic.fork qq5 4 (fun h => Tropic.Step.cost qq5 (Scale.v (buoy qq2)))
                                                      fun h => hintCast (Mode.shift a) / qq11)) }) 0 (Tropic.Step.one qq5) 7 rfl rfl
                                                    have qq28 := Tropic.Mag.rootMark qq5 (Tropic.Mag.join qq5 (Scale.v (buoy qq2)) (Scale.v (d qq2)))
                                                    have qq31 := Tropic.checked qq5 ({ base := 7, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => Tropic.Step.one qq5) (Tropic.fork qq5 1 (fun h => qq3) fun h => hintCast
                                                                                         (hnatCast q) / qq11)) (Tropic.fork qq5 3 (fun h => Scale.v (buoy qq2)) (Tropic.fork qq5 4 (fun h => Tropic.Step.cost qq5 (Scale.v (buoy qq2))) fun h =>
                                                      hintCast (Mode.shift a) / qq11)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                    have qq33 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v (d qq2)) (Scale.v (buoy qq2)) (Tropic.Step.one qq5)) (@Iff.refl _) (@And.left _ _ (@gaps_buoy qq2))
                                                    have qq34 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => Tropic.Step.one qq5) (Tropic.fork qq5 1 (fun h => qq3) fun h => hintCast
                                                                                            (hnatCast q) / qq11)) (Tropic.fork qq5 3 (fun h => Scale.v (buoy qq2)) (Tropic.fork qq5 4 (fun h => Tropic.Step.cost qq5 (Scale.v (buoy qq2)))
                                                      fun h => hintCast (Mode.shift a) / qq11)) }) 3 (Scale.v (buoy qq2)) 7 rfl rfl
                                                    have qq35 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => Tropic.Step.one qq5) (Tropic.fork qq5 1 (fun h => qq3) fun h => hintCast
                                                                                            (hnatCast q) / qq11)) (Tropic.fork qq5 3 (fun h => Scale.v (buoy qq2)) (Tropic.fork qq5 4 (fun h => Tropic.Step.cost qq5 (Scale.v (buoy qq2)))
                                                      fun h => hintCast (Mode.shift a) / qq11)) }) 4 (Tropic.Step.cost qq5 (Scale.v (buoy qq2))) 7 rfl rfl
                                                    have qq36 := Tropic.Mag.twoMark qq5 (Tropic.Mag.join qq5 (Scale.v (buoy qq2)) (Scale.v (d qq2)))
                                                    have qq37 := Tropic.Mag.weak _ _ _ qq6 _ _ qq34 _ _ qq35 (Tropic.Step.cost_lb qq5 (Scale.v (buoy qq2))) (Tropic.Step.cmp_z _ _ _ _ qq33) qq36
                                                    have qq38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq5 _ _ _ _ (@Tropic.spot_intro qq5 _ 4 _ 7 rfl rfl) (@Tropic.Mag.leftMark qq5 _ _ _ qq28)) _ qq37
                                                    have qq39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ _ _ (@Tropic.Mag.ofOne qq5 _ _ qq27)) _ qq38
                                                    have qq40 := Tropic.Mag.forceOut _ _ _ _ _ _ qq27 _ _ (@Tropic.spot_intro qq5 _ 3 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@gaps_buoy qq2))) qq9 _ qq39
                                                      (@Tropic.checked qq5 _ _ 7 rfl rfl)
                                                    have qq42 := fun (qq1 : ¬Scale.Mod (buoy qq2) qq3) => have qq20 := (fun (qq17 : Tropic.Cmp qq5 qq6 qq3 (hintCast (Mode.shift a) / qq11)) => have qq18 := (Tropic.Mag.plus _ _ _ _
                                                      (@Tropic.Mag.weak qq5 _ _ _ _ _ qq12 _ _ (@Tropic.spot_intro qq5 _ 0 _ 7 rfl rfl) ha (@Tropic.Step.cmp_link qq5 qq6 qq3 _ qq17 (@Tropic.Step.cmp_z qq5 _ qq3 _ qq1))
                                                      (@Tropic.Mag.rootMark qq5 _)) _ (@Tropic.Mag.weak qq5 _ _ qq6 qq3 _ qq14 _ _ qq12 qq17 (@Tropic.Step.cmp_z qq5 _ qq3 _ qq1) (@Tropic.Mag.twoMark qq5 _)) :);
                                                      have qq19 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq5 _ 0 _ 7 rfl rfl) _ _ qq14 qq1 qq9 _ qq18 (@Tropic.checked qq5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ qq19 :) :);
                                                      have qq21 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq12 qq20 :); have qq25 := (fun (qq10 : ¬Tropic.Cmp qq5 qq6 qq3 (hintCast (hnatCast q) / qq11)) =>
                                                      have qq22 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq13 qq10 :); have qq23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 5)) qq21 (Tropic.Pack.spot (Nat.pow 7 2)) qq22 :);
                                                      (Tropic.Lin.finish qq5 ({ base := 7, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => Tropic.Step.one qq5) (Tropic.fork qq5 1 (fun h => qq3) fun h => hintCast (hnatCast q) / qq11))
                                                                                  (Tropic.fork qq5 3 (fun h => Scale.v (buoy qq2)) (Tropic.fork qq5 4 (fun h => Tropic.Step.cost qq5 (Scale.v (buoy qq2))) fun h => hintCast
                                                      (Mode.shift a) / qq11)) }) false qq3 false (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro qq5 _ 1 qq3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 5)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                      (Nat.pow 7 5)) (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Lin.plus _ _ _ _ _ qq16 _ qq23) 0 (@Tropic.checked qq5 _ _ 7 rfl rfl) (@Tropic.Step.cmp_z qq5 _ qq3 _ qq1) :) :);
                                                      have qq26 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction qq25) (@Tropic.Step.cmp_z qq5 _ qq3 _ qq1) :); have qq29 := (Tropic.Mag.weak _ _ _ _ _ _ qq13 _ _ qq27 hq qq26
                                                      (Tropic.Mag.rightMark _ _ _ _ qq28) :); have qq30 := (Tropic.Mag.plus _ _ _ _ qq29 _ (@Tropic.Mag.weak qq5 _ _ qq6 qq3 _ qq14 _ _ qq13 (byContradiction qq25)
                                                      (@Tropic.Step.cmp_z qq5 _ qq3 _ qq1) (@Tropic.Mag.twoMark qq5 _)) :); have qq32 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq27 _ _ qq14 qq1 qq9 _ qq30 qq31 :);
                                                      (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq32 qq40) :)
                                                    exact byContradiction qq42)
  · exact ha

lemma valid_unwind' {q} (hq : z.Seat q) (ha : z.Valid a) : z.Valid (z.unwind p q a) := by
  unfold unwind; split
  · exact ha.twist (by unfold load; rw [show ((-(q : ℤˢ) : ℤˢ) : ℝˢ) =
      - ((q : ℤˢ) : ℝˢ) by (suffices qqq0 : ∀ {q : ℕ}, Eq (α := ℝ) (Int.cast (-Nat.cast q)) (-Int.cast (Nat.cast q)) from (by
                               set_option backward.isDefEq.respectTransparency false in
                               let qq4 : (Hy ℤ) := hnatCast q
                               have qq11 := @instNegHy._proof_1 ℝ Real.instNeg (hintCast qq4)
                               have qq20 := fun (qq1 : ShelfModel.Stage) => have qq18 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 q qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q _ qq2
                                 (@Transfer.Prog.models_empty qq1) qq3 :); have qq6 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q) _ qq5 :); have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                 (fixed ℤ) _ qq4 _ (fun i => Nat.cast (qq2 i)) (@Transfer.Prog.models_empty qq1) qq6 :); have qq8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℤ Int.instNegInt qq4) _ qq7 :);
                                 have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (-qq4) _ (fun i => -Nat.cast (qq2 i)) (@Transfer.Prog.models_empty qq1) qq8 :); have qq10 := (Transfer.Prog.rep_read _ _ _ _ _
                                 (@hintCast._proof_1 ℝ Real.instIntCast (-qq4)) _ qq9 :); have qq12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast qq4) _ qq7 :); have qq13 := (Transfer.Prog.models_push _
                                 (fun ρ => ℝ) (fixed ℝ) _ (hintCast qq4) _ (fun i => Int.cast (Nat.cast (qq2 i))) (@Transfer.Prog.models_empty qq1) qq12 :); have qq14 := (Transfer.tr_eq _ _ (hintCast (-qq4)) _ _ _ qq10
                                 (Transfer.Prog.rep_read _ _ _ _ _ qq11 _ qq13) :); have qq16 := (fun (qq15 : ShelfModel.Sample) => @qqq0 (qq2 qq15) :); (Transfer.doneBase qq1 _ (Transfer.finish _ _ qq14 qq16) :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq18 :)
                               exact Transfer.doneClose _ _ qq20); clear q hq; intro q); simp]; (set_option backward.isDefEq.respectTransparency false in
                                                                                                 rename_i qqi1 _ _
                                                                                                 let qq2 := d z.toParams
                                                                                                 let qq3 : (Hy ℝ) := hintCast (hnatCast q)
                                                                                                 let qq4 := -qq3
                                                                                                 let qq5 := z.toSettings
                                                                                                 let qq6 : (Hy ℝ) := hnatCast qq5.n
                                                                                                 let qq7 := qq4 / qq6
                                                                                                 have qq8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                 let qq9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq8 }
                                                                                                 let qq10 := Tropic.Step.one qq9
                                                                                                 have qq11 := @Iff.mp _ (¬Tropic.Cmp qq9 (Tropic.Step.two qq9) (Scale.v qq5.G) qq10) (@Iff.refl _) (@And.left _ _ (@Settings.on_G qq5))
                                                                                                 have qq12 := Tropic.Step.cmp_link qq9 (Scale.v qq5.sharp) (Scale.v qq5.G) qq10 (@And.right _ _ (@And.right _ _ (@Settings.on_G qq5)))
                                                                                                   (Tropic.Step.cmp_z _ _ _ _ qq11)
                                                                                                 have qq14 := Tropic.spot_intro qq9 ({ base := 13, env := Tropic.fork qq9 2 (Tropic.fork qq9 0 (fun h => qq10) (Tropic.fork qq9 1 (fun h => qq7)
                                                                                                                                         fun h => qq4)) (Tropic.fork qq9 4 (Tropic.fork qq9 3 (fun h => Tropic.Op.inv qq9 qq6) fun h => qq3)
                                                                                                   (Tropic.fork qq9 5 (fun h => qq3 / qq6) fun h => Tropic.Step.zero qq9)) }) 2 qq4 13 rfl rfl
                                                                                                 have qq15 := Tropic.spot_intro qq9 ({ base := 13, env := Tropic.fork qq9 2 (Tropic.fork qq9 0 (fun h => qq10) (Tropic.fork qq9 1 (fun h => qq7)
                                                                                                                                         fun h => qq4)) (Tropic.fork qq9 4 (Tropic.fork qq9 3 (fun h => Tropic.Op.inv qq9 qq6) fun h => qq3)
                                                                                                   (Tropic.fork qq9 5 (fun h => qq3 / qq6) fun h => Tropic.Step.zero qq9)) }) 4 qq3 13 rfl rfl
                                                                                                 have qq16 := Tropic.spot_intro qq9 ({ base := 13, env := Tropic.fork qq9 2 (Tropic.fork qq9 0 (fun h => qq10) (Tropic.fork qq9 1 (fun h => qq7)
                                                                                                                                         fun h => qq4)) (Tropic.fork qq9 4 (Tropic.fork qq9 3 (fun h => Tropic.Op.inv qq9 qq6) fun h => qq3)
                                                                                                   (Tropic.fork qq9 5 (fun h => qq3 / qq6) fun h => Tropic.Step.zero qq9)) }) 6 (Tropic.Step.zero qq9) 13 rfl rfl
                                                                                                 have qq17 := Tropic.Lin.radd _ _ _ _ qq14 _ _ qq15 _ _ qq16 (Tropic.Op.negRow qq9 qq3)
                                                                                                 have qq18 := Tropic.Lin.ofZero _ _ false qq4 _ (Tropic.Lin.rzNeg _ _ _ qq17)
                                                                                                 have qq19 := Tropic.Lin.ofGood _ _ false qq4 true _ _ qq16 rfl
                                                                                                 let qq23 := Scale.v qq2
                                                                                                 have qq30 := @Iff.mp _ (¬Tropic.Cmp qq9 (Scale.v qq5.sharp) qq6 (hnatCast qq5.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds qq5))
                                                                                                 have qq32 := fun (qq29 : Tropic.Good qq9 false false (Tropic.Op.inv qq9 qq6)) => have qq31 := (Iff.mp
                                                                                                   (@Tropic.Step.inv_good qq9 qq6 _ rfl _ _) qq29 :); (Tropic.Step.cmp_z _ _ _ _ qq30 qq31 :)
                                                                                                 have qq34 := Tropic.spot_intro qq9 ({ base := 13, env := Tropic.fork qq9 2 (Tropic.fork qq9 0 (fun h => qq10) (Tropic.fork qq9 1 (fun h => qq7)
                                                                                                                                         fun h => qq4)) (Tropic.fork qq9 4 (Tropic.fork qq9 3 (fun h => Tropic.Op.inv qq9 qq6) fun h => qq3)
                                                                                                   (Tropic.fork qq9 5 (fun h => qq3 / qq6) fun h => Tropic.Step.zero qq9)) }) 3 (Tropic.Op.inv qq9 qq6) 13 rfl rfl
                                                                                                 have qq35 := Tropic.spot_intro qq9 ({ base := 13, env := Tropic.fork qq9 2 (Tropic.fork qq9 0 (fun h => qq10) (Tropic.fork qq9 1 (fun h => qq7)
                                                                                                                                         fun h => qq4)) (Tropic.fork qq9 4 (Tropic.fork qq9 3 (fun h => Tropic.Op.inv qq9 qq6) fun h => qq3)
                                                                                                   (Tropic.fork qq9 5 (fun h => qq3 / qq6) fun h => Tropic.Step.zero qq9)) }) 5 (qq3 / qq6) 13 rfl rfl
                                                                                                 have qq40 := Tropic.spot_intro qq9 ({ base := 13, env := Tropic.fork qq9 2 (Tropic.fork qq9 0 (fun h => qq10) (Tropic.fork qq9 1 (fun h => qq7)
                                                                                                                                         fun h => qq4)) (Tropic.fork qq9 4 (Tropic.fork qq9 3 (fun h => Tropic.Op.inv qq9 qq6) fun h => qq3)
                                                                                                   (Tropic.fork qq9 5 (fun h => qq3 / qq6) fun h => Tropic.Step.zero qq9)) }) 0 qq10 13 rfl rfl
                                                                                                 have qq41 := Tropic.spot_intro qq9 ({ base := 13, env := Tropic.fork qq9 2 (Tropic.fork qq9 0 (fun h => qq10) (Tropic.fork qq9 1 (fun h => qq7)
                                                                                                                                         fun h => qq4)) (Tropic.fork qq9 4 (Tropic.fork qq9 3 (fun h => Tropic.Op.inv qq9 qq6) fun h => qq3)
                                                                                                   (Tropic.fork qq9 5 (fun h => qq3 / qq6) fun h => Tropic.Step.zero qq9)) }) 1 qq7 13 rfl rfl
                                                                                                 have qq42 := Tropic.checked qq9 ({ base := 13, env := Tropic.fork qq9 2 (Tropic.fork qq9 0 (fun h => qq10) (Tropic.fork qq9 1 (fun h => qq7)
                                                                                                                                      fun h => qq4)) (Tropic.fork qq9 4 (Tropic.fork qq9 3 (fun h => Tropic.Op.inv qq9 qq6) fun h => qq3)
                                                                                                   (Tropic.fork qq9 5 (fun h => qq3 / qq6) fun h => Tropic.Step.zero qq9)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                   (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                   (Nat.pow 13 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                   (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
                                                                                                 have qq44 := fun (qq1 : ¬Scale.Mod qq2 qq7) => have qq25 := (fun (qq22 : Tropic.Good qq9 false false qq4) =>
                                                                                                   Tropic.Step.cmp_z qq9 qq23 qq7 qq10 qq1 (@Tropic.Step.prod_left qq9 qq4 _ qq7 (@Tropic.Op.divRow qq9 qq4 qq6) qq22) :); have qq27 := (fun
                                                                                                   (qq13 : ¬Tropic.Cmp qq9 (Tropic.Step.two qq9) qq4 qq3) => have qq20 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq15 qq13 :);
                                                                                                   have qq21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) qq19 (Tropic.Pack.spot (Nat.pow 13 4)) qq20 :);
                                                                                                   (Tropic.Lin.finish qq9 ({ base := 13, env := Tropic.fork qq9 2 (Tropic.fork qq9 0 (fun h => qq10) (Tropic.fork qq9 1 (fun h => qq7) fun h =>
                                                                                                                               qq4)) (Tropic.fork qq9 4 (Tropic.fork qq9 3 (fun h => Tropic.Op.inv qq9 qq6) fun h => qq3) (Tropic.fork qq9 5
                                                                                                   (fun h => qq3 / qq6) fun h => Tropic.Step.zero qq9)) }) false qq4 true (Tropic.Pack.spot (Nat.pow 13 2))
                                                                                                   (@Tropic.spot_intro qq9 _ 2 qq4 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                   (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                   (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Lin.plus _ _ _ _ _ qq18 _ qq21) 0
                                                                                                   (@Tropic.checked qq9 _ _ 13 rfl rfl) qq25 :) :); have qq28 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction qq27) qq25 :);
                                                                                                   have qq33 := (Tropic.Step.prod_nz _ qq3 _ (qq3 / qq6) (Tropic.Op.divRow qq9 qq3 qq6) qq28 qq32 :);
                                                                                                   have qq36 := (Tropic.Mag.ofMul _ _ _ _ qq15 _ _ qq34 _ _ qq35 (Tropic.Op.divRow qq9 qq3 qq6) qq33 :);
                                                                                                   have qq37 := (Tropic.Mag.ofUnit _ _ qq23 _ (Tropic.Mag.negUnit _ _ _ qq36) :); have qq38 := (Tropic.Mag.plus _ _ _ _
                                                                                                   (@Tropic.Mag.ofUnit qq9 _ _ _ (@Tropic.Mag.ofMul qq9 _ qq4 _ (@Tropic.spot_intro qq9 _ 2 qq4 13 rfl rfl) _ _
                                                                                                   (@Tropic.spot_intro qq9 _ 3 _ 13 rfl rfl) qq7 _ (@Tropic.spot_intro qq9 _ 1 qq7 13 rfl rfl) (@Tropic.Op.divRow qq9 qq4 qq6)
                                                                                                   (@Tropic.Step.cmp_z qq9 _ qq7 qq10 qq1))) _ qq37 :); have qq39 := (Tropic.Mag.plus _ _ _ _ qq38 _ (@Tropic.Mag.plus qq9 _ qq23 _
                                                                                                   (@Tropic.Mag.weak qq9 _ qq23 qq23 _ _ qq35 qq10 _ (@Tropic.spot_intro qq9 _ 0 qq10 13 rfl rfl) hq qq33 (@Tropic.Mag.rootMark qq9 qq23)) _
                                                                                                   (@Tropic.Mag.weak qq9 _ qq23 _ qq4 _ qq14 qq3 _ qq15 (byContradiction qq27) qq25 (@Tropic.Mag.twoMark qq9 qq23))) :);
                                                                                                   have qq43 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq40 _ _ qq41 qq1 qq12 _ qq39 qq42 :); (Tropic.Mag.finish _ _ qq43 :)
                                                                                                 exact byContradiction qq44))
  · exact ha

lemma rewind_unwind (p q a) : z.rewind p q (z.unwind p q a) = a := by
  unfold rewind unwind; split
  · rw [← Mode.twist_add,neg_add_cancel,Mode.twist_zero]
  · rfl

def winch (q : ℕˢ) : z.Wind p := z.jib z.q q

lemma winch_berth (s a q) :
    z.winch (p := p) q ◃ z.berth s a = z.berth s (z.rewind p q a) := by
  unfold winch rewind; split
  · subst p; rw [jib_p,berth_twist]
  · exact z.jib_off_berth (Ne.symm ‹_›) s a _

lemma winch_bowtop (s a q) :
    z.winch (p := p) q ◃ z.bowtop s a = z.bowtop s (z.rewind p q a) := by
  rw [bowtop,Wind.swap,winch_berth]

lemma winch_stern (s a q) :
    z.winch (p := p) q ◃ z.stern s a = z.stern s (z.rewind p q a) := by
  rw [stern,Wind.swap,winch_berth]

/-- Safety criterion for mounting via tray. -/
structure Hoist (s : Slot) (p : HPrime) (q : ℕˢ) (a : Mode) : Prop where
  deep : z.baseboard s ≤ z.winch (p := p) q ◃ z.stern s a
  roll : z.stroke 4 ◃ z.plain s ≤ z.winch (p := p) q ◃ z.bowtop s a
  safe : z.winch (p := p) q ◃ z.bowtop s a ≤ z.plain s

lemma Hoist.base {z : Boat} {q} (h : z.Hoist s p q a) :
    z.baseboard s ≤ z.winch (p := p) q ◃ z.bowtop s a :=
  h.deep.trans (Wind.mono _ (z.stroke_anti (by norm_num) _))
variable (hp : z.Has p) (hs : z.Live s)
variable {q : ℕˢ} (hq : z.Seat q)

include hp hs hq
lemma stirs (ha : z.Light a) : z.Hoist s p q a := by
  have h : z.Light (z.rewind p q a) := z.light_rewind hq ha
  constructor
  · rw [winch_stern]
    exact z.stroke_inward hp hs (by (set_option backward.isDefEq.respectTransparency false in
                                     rename_i qqi1 _
                                     let qq2 := z.toParams
                                     have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                     have qq7 := fun (qq3 : ¬Tropic.Cmp qq5 (Scale.v (buoy qq2)) (hintCast (Mode.shift Mode.canon) / hnatCast qq2.n) (Tropic.Step.one qq5)) => Tropic.Step.cmp_z _ _ _ _ qq3 (@Tropic.Step.prod_left qq5 _ _ _
                                       (@Tropic.Op.divRow qq5 _ _) cast_shift_canon)
                                     have qq8 := fun (qq1 : ¬Light qq2 Mode.canon) => qq1 (byContradiction qq7)
                                     exact byContradiction qq8)) h (by norm_num)
  · rw [winch_bowtop]
    exact z.stroke_inward hp hs (by (set_option backward.isDefEq.respectTransparency false in
                                     rename_i qqi1 _
                                     let qq2 := z.toParams
                                     have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                     have qq7 := fun (qq3 : ¬Tropic.Cmp qq5 (Scale.v (buoy qq2)) (hintCast (Mode.shift Mode.canon) / hnatCast qq2.n) (Tropic.Step.one qq5)) => Tropic.Step.cmp_z _ _ _ _ qq3 (@Tropic.Step.prod_left qq5 _ _ _
                                       (@Tropic.Op.divRow qq5 _ _) cast_shift_canon)
                                     have qq8 := fun (qq1 : ¬Light qq2 Mode.canon) => qq1 (byContradiction qq7)
                                     exact byContradiction qq8)) h (by norm_num)
  · rw [winch_bowtop]
    exact z.stroke_le hp hs h (by (set_option backward.isDefEq.respectTransparency false in
                                   rename_i qqi1 _
                                   let qq2 := z.toParams
                                   have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                   have qq7 := fun (qq3 : ¬Tropic.Cmp qq5 (Scale.v (buoy qq2)) (hintCast (Mode.shift Mode.canon) / hnatCast qq2.n) (Tropic.Step.one qq5)) => Tropic.Step.cmp_z _ _ _ _ qq3 (@Tropic.Step.prod_left qq5 _ _ _
                                     (@Tropic.Op.divRow qq5 _ _) cast_shift_canon)
                                   have qq8 := fun (qq1 : ¬Light qq2 Mode.canon) => qq1 (byContradiction qq7)
                                   exact byContradiction qq8)) (by norm_num)

lemma drag_rewind (ha : z.Valid a) :
    z.drag s p (z.rewind p q a) =ₐ[z.G.v]
      (z.wharf s p a - (if p = z.q then z.G.res (z.fare z.q q * s.nu) else 0)).val := by
  rw [rewind]; split
  · subst p
    rw [← z.wharf_twist hp hs ha hq]
    exact z.wharf_follows hp hs (ha.twist hq)
  · rw [sub_zero]; exact z.wharf_follows hp hs ha

lemma hoist_size (ha : z.Valid a) :
    z.vol (z.baseboard s) (z.winch (p := p) q ◃ z.bowtop s a) =ₐ[z.G.v]
      (3*z.B/2*z.G.res s.mu + z.wharf s p a -
        (if p = z.q then z.G.res (z.fare z.q q * s.nu) else 0)).val := by
  let d := z.rewind p q a
  have h := z.stirs hp hs hq (show z.Light a by (set_option backward.isDefEq.respectTransparency false in
                                                 rename_i qqi1 _
                                                 let qq2 := z.toParams
                                                 have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let qq4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                                 let qq5 := Tropic.Step.two qq4
                                                 let qq6 := qq2.toSettings
                                                 let qq7 := Scale.v qq6.G
                                                 let qq8 := Tropic.Step.one qq4
                                                 have qq9 := @Iff.mp _ (¬Tropic.Cmp qq4 qq5 qq7 qq8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                 have qq10 := Tropic.Step.cmp_link qq4 (Scale.v qq6.sharp) qq7 qq8 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ qq9)
                                                 let qq11 := Scale.v (Params.d qq2)
                                                 let qq12 := Scale.v (buoy qq2)
                                                 have qq13 := @Iff.mp _ (¬Tropic.Cmp qq4 qq11 qq12 qq8) (@Iff.refl _) (@And.left _ _ (@gaps_buoy qq2))
                                                 let qq14 : (Hy ℝ) := hintCast (Mode.shift a) / hnatCast qq6.n
                                                 let qq15 : (Tropic.Basis qq4) := { base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq8) fun h => qq12) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq12) fun h =>
                                                   qq14) }
                                                 have qq16 := Tropic.spot_intro qq4 qq15 2 (Tropic.Step.cost qq4 qq12) 7 rfl rfl
                                                 let qq17 := Tropic.Mag.join qq4 qq11 qq12
                                                 have qq18 := Tropic.Mag.weak _ _ _ qq5 _ _ (Tropic.spot_intro qq4 qq15 1 qq12 7 rfl rfl) _ _ qq16 (Tropic.Step.cost_lb qq4 qq12) (Tropic.Step.cmp_z _ _ _ _ qq13) (Tropic.Mag.twoMark qq4 qq17)
                                                 have qq19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq4 _ _ _ _ (@Tropic.spot_intro qq4 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark qq4 _ _ _ (@Tropic.Mag.rootMark qq4 _))) _ qq18
                                                 have qq20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ (@Tropic.spot_intro qq4 _ 0 qq8 7 rfl rfl))) _ qq19
                                                 have qq21 := Tropic.checked qq4 qq15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 7 1))))))) 7 rfl rfl
                                                 have qq22 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq15 0 qq8 7 rfl rfl) _ _ (Tropic.spot_intro qq4 qq15 1 qq12 7 rfl rfl) qq13 qq10 _ qq20 qq21
                                                 have qq23 := Tropic.Mag.leftMark qq4 qq17 qq11 qq12 (Tropic.Mag.rootMark qq4 qq17)
                                                 have qq25 := Tropic.checked qq4 qq15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                                                 have qq28 := fun (qq1 : ¬Light qq2 a) => have qq24 := (Tropic.Mag.weak qq4 qq15 qq17 qq11 qq14 (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.spot_intro qq4 qq15 3 qq14 7 rfl rfl) qq8
                                                   (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.spot_intro qq4 qq15 0 qq8 7 rfl rfl) ha (Tropic.Step.cmp_z qq4 qq12 qq14 qq8 qq1) qq23 :); have qq26 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro qq4 qq15 0 qq8 7 rfl rfl) _ _ (Tropic.spot_intro qq4 qq15 3 qq14 7 rfl rfl) qq1 qq10 _ qq24 qq25 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq22 qq26) :)
                                                 exact byContradiction qq28))
  rw [← z.debt_eq h.base,z.winch_bowtop,bowtop,baseboard,plain,
    ← z.debt_add (z.link_gust ..) ((z.link_room s d).trans (z.link_gust ..).symm),
    ← z.debt_add (z.link_room s d) (z.link_gust ..).symm,
    ← z.debt_neg (_ ◃ z.berth s d),z.debt_eq (z.gust_le ..),z.debt_eq (z.gust_le ..),
    ← plain,← drag]

  have full := z.vol_gust hp hs (by (set_option backward.isDefEq.respectTransparency false in
                                     rename_i qqi1 _
                                     let qq2 := z.toSettings
                                     have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     let qq4 := qq2.bar
                                     let qq5 := 2 * qq4
                                     have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let qq7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
                                     have qq8 := @Iff.mp _ (¬Tropic.Cmp qq7 (Scale.v qq2.u) qq4 (Tropic.Step.one qq7)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u qq2))
                                     have qq9 := Tropic.Step.cmp_link qq7 (Scale.v qq2.r) qq4 (Tropic.Step.one qq7) (@And.right _ _ (@Settings.on_r qq2)) (Tropic.Step.cmp_z _ _ _ _ qq8)
                                     have qq10 := Tropic.spot_intro qq7 ({ base := 7, env := Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => Tropic.Step.one qq7) (Tropic.fork qq7 1 (fun h => qq5) fun h => qq4)) (Tropic.fork qq7 4
                                       (Tropic.fork qq7 3 (fun h => Scale.v qq2.h) fun h => Tropic.Step.cost qq7 (Scale.v qq2.h)) (Tropic.fork qq7 5 (fun h => Scale.v qq2.G) fun h => Tropic.Step.cost qq7 (Scale.v qq2.G))) }) 2 qq4 7 rfl rfl
                                     have qq11 := Tropic.spot_intro qq7 ({ base := 7, env := Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => Tropic.Step.one qq7) (Tropic.fork qq7 1 (fun h => qq5) fun h => qq4)) (Tropic.fork qq7 4
                                       (Tropic.fork qq7 3 (fun h => Scale.v qq2.h) fun h => Tropic.Step.cost qq7 (Scale.v qq2.h)) (Tropic.fork qq7 5 (fun h => Scale.v qq2.G) fun h => Tropic.Step.cost qq7 (Scale.v qq2.G))) }) 0
                                       (Tropic.Step.one qq7) 7 rfl rfl
                                     have qq12 := Tropic.Mag.rootMark qq7 (Tropic.Mag.join qq7 (Tropic.Mag.join qq7 (Scale.v qq2.G) (Scale.v qq2.r)) (Scale.v qq2.h))
                                     have qq13 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq12)
                                     have qq14 := Tropic.Mag.weak _ _ _ _ _ _ qq10 _ _ qq11 (And.right (Settings.on_r qq2)) (Tropic.Step.cmp_z _ _ _ _ qq8) qq13
                                     let qq16 := Tropic.Step.two qq7
                                     have qq17 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale qq7 _ qq5 _ (@Tropic.spot_intro qq7 _ 1 qq5 7 rfl rfl) qq4 _ qq10 1 2 (@Tropic.Op.scaleMul qq7 _ qq4 qq5 1 2 rfl (@Tropic.Op.castRow qq7 2)))
                                     have qq23 := Tropic.spot_intro qq7 ({ base := 7, env := Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => Tropic.Step.one qq7) (Tropic.fork qq7 1 (fun h => qq5) fun h => qq4)) (Tropic.fork qq7 4
                                       (Tropic.fork qq7 3 (fun h => Scale.v qq2.h) fun h => Tropic.Step.cost qq7 (Scale.v qq2.h)) (Tropic.fork qq7 5 (fun h => Scale.v qq2.G) fun h => Tropic.Step.cost qq7 (Scale.v qq2.G))) }) 1 qq5 7 rfl rfl
                                     have qq25 := Tropic.Mag.twoMark qq7 (Tropic.Mag.join qq7 (Tropic.Mag.join qq7 (Scale.v qq2.G) (Scale.v qq2.r)) (Scale.v qq2.h))
                                     have qq27 := Tropic.checked qq7 ({ base := 7, env := Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => Tropic.Step.one qq7) (Tropic.fork qq7 1 (fun h => qq5) fun h => qq4)) (Tropic.fork qq7 4
                                       (Tropic.fork qq7 3 (fun h => Scale.v qq2.h) fun h => Tropic.Step.cost qq7 (Scale.v qq2.h)) (Tropic.fork qq7 5 (fun h => Scale.v qq2.G) fun h => Tropic.Step.cost qq7 (Scale.v qq2.G))) })
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                     have qq29 := @Iff.mp _ (¬Tropic.Cmp qq7 (Scale.v qq2.r) (Scale.v qq2.h) (Tropic.Step.one qq7)) (@Iff.refl _) (@And.right _ _ (@Settings.on_h qq2))
                                     have qq30 := Tropic.spot_intro qq7 ({ base := 7, env := Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => Tropic.Step.one qq7) (Tropic.fork qq7 1 (fun h => qq5) fun h => qq4)) (Tropic.fork qq7 4
                                       (Tropic.fork qq7 3 (fun h => Scale.v qq2.h) fun h => Tropic.Step.cost qq7 (Scale.v qq2.h)) (Tropic.fork qq7 5 (fun h => Scale.v qq2.G) fun h => Tropic.Step.cost qq7 (Scale.v qq2.G))) }) 3
                                       (Scale.v qq2.h) 7 rfl rfl
                                     have qq31 := Tropic.spot_intro qq7 ({ base := 7, env := Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => Tropic.Step.one qq7) (Tropic.fork qq7 1 (fun h => qq5) fun h => qq4)) (Tropic.fork qq7 4
                                       (Tropic.fork qq7 3 (fun h => Scale.v qq2.h) fun h => Tropic.Step.cost qq7 (Scale.v qq2.h)) (Tropic.fork qq7 5 (fun h => Scale.v qq2.G) fun h => Tropic.Step.cost qq7 (Scale.v qq2.G))) }) 4
                                       (Tropic.Step.cost qq7 (Scale.v qq2.h)) 7 rfl rfl
                                     have qq32 := Tropic.Mag.weak _ _ _ qq16 _ _ qq30 _ _ qq31 (Tropic.Step.cost_lb qq7 (Scale.v qq2.h)) (Tropic.Step.cmp_z _ _ _ _ qq29) qq25
                                     have qq33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq7 _ _ _ _ (@Tropic.spot_intro qq7 _ 4 _ 7 rfl rfl) (@Tropic.Mag.rightMark qq7 _ _ _ qq12)) _ qq32
                                     have qq34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ _ _ (@Tropic.Mag.ofOne qq7 _ _ qq11)) _ qq33
                                     have qq35 := Tropic.Mag.forceOut _ _ _ _ _ _ qq11 _ _ (@Tropic.spot_intro qq7 _ 3 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h qq2))) qq9 _ qq34
                                       (@Tropic.checked qq7 _ _ 7 rfl rfl)
                                     have qq36 := @Iff.mp _ (¬Tropic.Cmp qq7 (Scale.v qq2.h) (Scale.v qq2.G) (Tropic.Step.one qq7)) (@Iff.refl _) (@And.left _ _ (@Settings.on_h qq2))
                                     have qq37 := Tropic.spot_intro qq7 ({ base := 7, env := Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => Tropic.Step.one qq7) (Tropic.fork qq7 1 (fun h => qq5) fun h => qq4)) (Tropic.fork qq7 4
                                       (Tropic.fork qq7 3 (fun h => Scale.v qq2.h) fun h => Tropic.Step.cost qq7 (Scale.v qq2.h)) (Tropic.fork qq7 5 (fun h => Scale.v qq2.G) fun h => Tropic.Step.cost qq7 (Scale.v qq2.G))) }) 5
                                       (Scale.v qq2.G) 7 rfl rfl
                                     have qq38 := Tropic.spot_intro qq7 ({ base := 7, env := Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => Tropic.Step.one qq7) (Tropic.fork qq7 1 (fun h => qq5) fun h => qq4)) (Tropic.fork qq7 4
                                       (Tropic.fork qq7 3 (fun h => Scale.v qq2.h) fun h => Tropic.Step.cost qq7 (Scale.v qq2.h)) (Tropic.fork qq7 5 (fun h => Scale.v qq2.G) fun h => Tropic.Step.cost qq7 (Scale.v qq2.G))) }) 6
                                       (Tropic.Step.cost qq7 (Scale.v qq2.G)) 7 rfl rfl
                                     have qq39 := Tropic.Mag.weak _ _ _ qq16 _ _ qq37 _ _ qq38 (Tropic.Step.cost_lb qq7 (Scale.v qq2.G)) (Tropic.Step.cmp_z _ _ _ _ qq36) qq25
                                     have qq40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq7 _ _ _ _ (@Tropic.spot_intro qq7 _ 6 _ 7 rfl rfl) (@Tropic.Mag.leftMark qq7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq12))) _ qq39
                                     have qq41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ _ _ (@Tropic.Mag.ofOne qq7 _ _ qq11)) _ qq40
                                     have qq42 := Tropic.Mag.forceOut _ _ _ _ _ _ qq11 _ _ (@Tropic.spot_intro qq7 _ 5 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_h qq2))) qq9 _ qq41
                                       (@Tropic.checked qq7 _ _ 7 rfl rfl)
                                     have qq44 := fun (qq1 : ¬Scale.Mod qq2.G qq5) => have qq22 := (fun (qq15 : ¬Tropic.Cmp qq7 qq16 qq5 qq4) => have qq18 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq10 qq15 :);
                                       have qq19 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) qq18 2 :); have qq20 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq5 _ qq17) _ qq19 :);
                                       (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro qq7 _ 1 qq5 7 rfl rfl) _ qq20 0 (@Tropic.checked qq7 _ _ 7 rfl rfl) (@Tropic.Step.cmp_z qq7 _ qq5 _ qq1) :) :); have qq24 := (Tropic.Step.cmp_z qq7
                                       (Scale.v qq2.G) qq5 (Tropic.Step.one qq7) qq1 :); have qq26 := (Tropic.Mag.weak _ _ _ _ _ _ qq23 _ _ qq10 (byContradiction qq22) qq24 qq25 :);
                                       have qq28 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq11 _ _ qq23 qq1 qq9 _ (Tropic.Mag.plus _ _ _ _ qq14 _ qq26) qq27 :); have qq43 := (Tropic.Mag.joinOut _ _ _ _
                                       (Tropic.Mag.joinOut _ _ _ _ qq28 qq35) qq42 :); (Tropic.Mag.finish _ _ qq43 :)
                                     exact byContradiction qq44)) (z.beats_full p) Mode.canon
  have mid := z.vol_gust hp hs (by (set_option backward.isDefEq.respectTransparency false in
                                    rename_i qqi1 _
                                    let qq2 := z.toSettings
                                    let qq3 := qq2.bar
                                    have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    let qq5 := qq3 / 2
                                    have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let qq7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
                                    have qq8 := @Iff.mp _ (¬Tropic.Cmp qq7 (Scale.v qq2.u) qq3 (Tropic.Step.one qq7)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u qq2))
                                    have qq9 := Tropic.Step.cmp_link qq7 (Scale.v qq2.r) qq3 (Tropic.Step.one qq7) (@And.right _ _ (@Settings.on_r qq2)) (Tropic.Step.cmp_z _ _ _ _ qq8)
                                    have qq10 := Tropic.spot_intro qq7 ({ base := 7, env := Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => Tropic.Step.one qq7) (Tropic.fork qq7 1 (fun h => qq5) fun h => qq3)) (Tropic.fork qq7 4
                                      (Tropic.fork qq7 3 (fun h => Scale.v qq2.h) fun h => Tropic.Step.cost qq7 (Scale.v qq2.h)) (Tropic.fork qq7 5 (fun h => Scale.v qq2.G) fun h => Tropic.Step.cost qq7 (Scale.v qq2.G))) }) 2 qq3 7 rfl rfl
                                    have qq11 := Tropic.spot_intro qq7 ({ base := 7, env := Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => Tropic.Step.one qq7) (Tropic.fork qq7 1 (fun h => qq5) fun h => qq3)) (Tropic.fork qq7 4
                                      (Tropic.fork qq7 3 (fun h => Scale.v qq2.h) fun h => Tropic.Step.cost qq7 (Scale.v qq2.h)) (Tropic.fork qq7 5 (fun h => Scale.v qq2.G) fun h => Tropic.Step.cost qq7 (Scale.v qq2.G))) }) 0
                                      (Tropic.Step.one qq7) 7 rfl rfl
                                    have qq12 := Tropic.Mag.rootMark qq7 (Tropic.Mag.join qq7 (Tropic.Mag.join qq7 (Scale.v qq2.G) (Scale.v qq2.r)) (Scale.v qq2.h))
                                    have qq13 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq12)
                                    have qq14 := Tropic.Mag.weak _ _ _ _ _ _ qq10 _ _ qq11 (And.right (Settings.on_r qq2)) (Tropic.Step.cmp_z _ _ _ _ qq8) qq13
                                    let qq16 := Tropic.Step.two qq7
                                    have qq17 := Tropic.Op.flipMul qq7 qq3 (Tropic.Op.inv qq7 2) qq5 (Tropic.Op.divRow qq7 qq3 2)
                                    have qq18 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow qq7 2)
                                    have qq19 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro qq7 _ 1 qq5 7 rfl rfl) _ _ qq10 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ qq17 qq18)
                                    have qq20 := Tropic.Lin.ofZero _ _ false qq5 _ (Tropic.Lin.rzNeg _ _ _ qq19)
                                    have qq25 := Tropic.spot_intro qq7 ({ base := 7, env := Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => Tropic.Step.one qq7) (Tropic.fork qq7 1 (fun h => qq5) fun h => qq3)) (Tropic.fork qq7 4
                                      (Tropic.fork qq7 3 (fun h => Scale.v qq2.h) fun h => Tropic.Step.cost qq7 (Scale.v qq2.h)) (Tropic.fork qq7 5 (fun h => Scale.v qq2.G) fun h => Tropic.Step.cost qq7 (Scale.v qq2.G))) }) 1 qq5 7 rfl rfl
                                    have qq27 := Tropic.Mag.twoMark qq7 (Tropic.Mag.join qq7 (Tropic.Mag.join qq7 (Scale.v qq2.G) (Scale.v qq2.r)) (Scale.v qq2.h))
                                    have qq29 := Tropic.checked qq7 ({ base := 7, env := Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => Tropic.Step.one qq7) (Tropic.fork qq7 1 (fun h => qq5) fun h => qq3)) (Tropic.fork qq7 4
                                      (Tropic.fork qq7 3 (fun h => Scale.v qq2.h) fun h => Tropic.Step.cost qq7 (Scale.v qq2.h)) (Tropic.fork qq7 5 (fun h => Scale.v qq2.G) fun h => Tropic.Step.cost qq7 (Scale.v qq2.G))) })
                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                    have qq31 := @Iff.mp _ (¬Tropic.Cmp qq7 (Scale.v qq2.r) (Scale.v qq2.h) (Tropic.Step.one qq7)) (@Iff.refl _) (@And.right _ _ (@Settings.on_h qq2))
                                    have qq32 := Tropic.spot_intro qq7 ({ base := 7, env := Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => Tropic.Step.one qq7) (Tropic.fork qq7 1 (fun h => qq5) fun h => qq3)) (Tropic.fork qq7 4
                                      (Tropic.fork qq7 3 (fun h => Scale.v qq2.h) fun h => Tropic.Step.cost qq7 (Scale.v qq2.h)) (Tropic.fork qq7 5 (fun h => Scale.v qq2.G) fun h => Tropic.Step.cost qq7 (Scale.v qq2.G))) }) 3
                                      (Scale.v qq2.h) 7 rfl rfl
                                    have qq33 := Tropic.spot_intro qq7 ({ base := 7, env := Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => Tropic.Step.one qq7) (Tropic.fork qq7 1 (fun h => qq5) fun h => qq3)) (Tropic.fork qq7 4
                                      (Tropic.fork qq7 3 (fun h => Scale.v qq2.h) fun h => Tropic.Step.cost qq7 (Scale.v qq2.h)) (Tropic.fork qq7 5 (fun h => Scale.v qq2.G) fun h => Tropic.Step.cost qq7 (Scale.v qq2.G))) }) 4
                                      (Tropic.Step.cost qq7 (Scale.v qq2.h)) 7 rfl rfl
                                    have qq34 := Tropic.Mag.weak _ _ _ qq16 _ _ qq32 _ _ qq33 (Tropic.Step.cost_lb qq7 (Scale.v qq2.h)) (Tropic.Step.cmp_z _ _ _ _ qq31) qq27
                                    have qq35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq7 _ _ _ _ (@Tropic.spot_intro qq7 _ 4 _ 7 rfl rfl) (@Tropic.Mag.rightMark qq7 _ _ _ qq12)) _ qq34
                                    have qq36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ _ _ (@Tropic.Mag.ofOne qq7 _ _ qq11)) _ qq35
                                    have qq37 := Tropic.Mag.forceOut _ _ _ _ _ _ qq11 _ _ (@Tropic.spot_intro qq7 _ 3 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h qq2))) qq9 _ qq36
                                      (@Tropic.checked qq7 _ _ 7 rfl rfl)
                                    have qq38 := @Iff.mp _ (¬Tropic.Cmp qq7 (Scale.v qq2.h) (Scale.v qq2.G) (Tropic.Step.one qq7)) (@Iff.refl _) (@And.left _ _ (@Settings.on_h qq2))
                                    have qq39 := Tropic.spot_intro qq7 ({ base := 7, env := Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => Tropic.Step.one qq7) (Tropic.fork qq7 1 (fun h => qq5) fun h => qq3)) (Tropic.fork qq7 4
                                      (Tropic.fork qq7 3 (fun h => Scale.v qq2.h) fun h => Tropic.Step.cost qq7 (Scale.v qq2.h)) (Tropic.fork qq7 5 (fun h => Scale.v qq2.G) fun h => Tropic.Step.cost qq7 (Scale.v qq2.G))) }) 5
                                      (Scale.v qq2.G) 7 rfl rfl
                                    have qq40 := Tropic.spot_intro qq7 ({ base := 7, env := Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => Tropic.Step.one qq7) (Tropic.fork qq7 1 (fun h => qq5) fun h => qq3)) (Tropic.fork qq7 4
                                      (Tropic.fork qq7 3 (fun h => Scale.v qq2.h) fun h => Tropic.Step.cost qq7 (Scale.v qq2.h)) (Tropic.fork qq7 5 (fun h => Scale.v qq2.G) fun h => Tropic.Step.cost qq7 (Scale.v qq2.G))) }) 6
                                      (Tropic.Step.cost qq7 (Scale.v qq2.G)) 7 rfl rfl
                                    have qq41 := Tropic.Mag.weak _ _ _ qq16 _ _ qq39 _ _ qq40 (Tropic.Step.cost_lb qq7 (Scale.v qq2.G)) (Tropic.Step.cmp_z _ _ _ _ qq38) qq27
                                    have qq42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq7 _ _ _ _ (@Tropic.spot_intro qq7 _ 6 _ 7 rfl rfl) (@Tropic.Mag.leftMark qq7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq12))) _ qq41
                                    have qq43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ _ _ (@Tropic.Mag.ofOne qq7 _ _ qq11)) _ qq42
                                    have qq44 := Tropic.Mag.forceOut _ _ _ _ _ _ qq11 _ _ (@Tropic.spot_intro qq7 _ 5 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_h qq2))) qq9 _ qq43
                                      (@Tropic.checked qq7 _ _ 7 rfl rfl)
                                    have qq46 := fun (qq1 : ¬Scale.Mod qq2.G qq5) => have qq24 := (fun (qq15 : ¬Tropic.Cmp qq7 qq16 qq5 qq3) => have qq21 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq10 qq15 :);
                                      have qq22 := (Tropic.Lin.plus _ _ _ _ _ qq20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) qq21 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro qq7 _ 1 qq5 7 rfl rfl) _ qq22 1
                                      (@Tropic.checked qq7 _ _ 7 rfl rfl) (@Tropic.Step.cmp_z qq7 _ qq5 _ qq1) :) :); have qq26 := (Tropic.Step.cmp_z qq7 (Scale.v qq2.G) qq5 (Tropic.Step.one qq7) qq1 :);
                                      have qq28 := (Tropic.Mag.weak _ _ _ _ _ _ qq25 _ _ qq10 (byContradiction qq24) qq26 qq27 :); have qq30 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq11 _ _ qq25 qq1 qq9 _
                                      (Tropic.Mag.plus _ _ _ _ qq14 _ qq28) qq29 :); have qq45 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq30 qq37) qq44 :); (Tropic.Mag.finish _ _ qq45 :)
                                    exact byContradiction qq46)) (z.beats_film p) d
  rw [mul_assoc] at full
  rw [div_mul_eq_mul_div] at mid
  rw [div_mul_eq_mul_div,mul_assoc,z.payload (by (set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qqi1 _
                                                  let qq2 := z.toParams
                                                  let qq3 := qq2.toSettings
                                                  let qq4 := qq3.G
                                                  have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let qq6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
                                                  let qq7 := Scale.v qq3.u
                                                  let qq8 := Tropic.Step.one qq6
                                                  have qq9 := @Iff.mp _ (¬Tropic.Cmp qq6 qq7 qq3.bar qq8) (@Iff.refl _) (@And.right _ _ (@Settings.on_u qq3))
                                                  let qq10 := Scale.v qq3.r
                                                  have qq11 := Tropic.Step.cmp_link qq6 qq10 qq3.bar qq8 (@And.right _ _ (@Settings.on_r qq3)) (Tropic.Step.cmp_z _ _ _ _ qq9)
                                                  let qq13 := Tropic.Step.zero qq6
                                                  have qq15 := fun (qq12 : Tropic.Good qq6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq6 true true (Slot.t s)) (Tropic.Op.ltNot qq6 qq13 (Slot.t s)) (Slot.t_pos s)
                                                    (Tropic.Step.of_zero qq6 (Slot.t s) true qq12)
                                                  let qq17 := HB.ell (Slot.I s)
                                                  have qq19 := fun (qq16 : Tropic.Good qq6 false false qq17) => @Iff.mp (0 < qq17) (¬Tropic.Good qq6 true true qq17) (Tropic.Op.ltNot qq6 qq13 qq17) (HB.ell_pos (Slot.I s))
                                                    (Tropic.Step.of_zero qq6 qq17 true qq16)
                                                  have qq20 := Tropic.Step.prod_nz qq6 (Slot.t s) qq17 (Slot.t s * Slot.ell s) rfl qq15 qq19
                                                  let qq21 := slotCap qq2
                                                  let qq22 := floorWide qq2
                                                  let qq23 := Scale.v (Params.d qq2)
                                                  let qq24 : (Tropic.Basis qq6) := { base := 13, env := Tropic.fork qq6 7 (Tropic.fork qq6 3 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq8) fun h => Slot.t s * Slot.ell s)
                                                                                       (Tropic.fork qq6 2 (fun h => Slot.t s) fun h => qq17)) (Tropic.fork qq6 5 (Tropic.fork qq6 4 (fun h => Tropic.Step.cost qq6 qq21) fun h => qq21)
                                                                                       (Tropic.fork qq6 6 (fun h => qq22) fun h => Tropic.Step.cost qq6 qq22))) (Tropic.fork qq6 11 (Tropic.fork qq6 9 (Tropic.fork qq6 8 (fun h => qq23)
                                                    fun h => Tropic.Step.cost qq6 qq23) (Tropic.fork qq6 10 (fun h => qq3.bar) fun h => Scale.v qq3.h)) (Tropic.fork qq6 13 (Tropic.fork qq6 12 (fun h => Tropic.Step.cost qq6 (Scale.v qq3.h))
                                                    fun h => Scale.v qq4) (Tropic.fork qq6 14 (fun h => Tropic.Step.cost qq6 (Scale.v qq4)) (Tropic.fork qq6 15 (fun h => Tropic.Op.sub qq6 (Slot.t s) qq21) fun h =>
                                                    Tropic.Op.sub qq6 qq8 qq17)))) }
                                                  have qq25 := Tropic.spot_intro qq6 qq24 2 (Slot.t s) 13 rfl rfl
                                                  have qq26 := Tropic.spot_intro qq6 qq24 1 (Slot.t s * Slot.ell s) 13 rfl rfl
                                                  have qq27 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Slot.t s * Slot.ell s)
                                                  have qq28 := Tropic.Mag.ofMul _ _ _ _ qq25 _ _ (Tropic.spot_intro qq6 qq24 3 qq17 13 rfl rfl) _ _ qq26 qq27 qq20
                                                  have qq29 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 (Scale.v qq4) qq21) qq22) qq23) qq10)
                                                    (Scale.v qq3.h)) _ qq28
                                                  have qq30 := Tropic.Mag.rootMark qq6 (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 (Scale.v qq4) qq21) qq22) qq23) qq10)
                                                    (Scale.v qq3.h))
                                                  have qq31 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq30)
                                                  have qq32 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq31)
                                                  have qq33 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq6 qq24 4 _ 13 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ qq32)
                                                  have qq34 := @Iff.mp _ (¬Tropic.Cmp qq6 qq7 qq21 qq8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap qq2)))
                                                  let qq35 := Tropic.Step.two qq6
                                                  have qq36 := Tropic.spot_intro qq6 qq24 4 (Tropic.Step.cost qq6 qq21) 13 rfl rfl
                                                  have qq37 := Tropic.Mag.twoMark qq6 (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 (Scale.v qq4) qq21) qq22) qq23) qq10)
                                                    (Scale.v qq3.h))
                                                  have qq38 := Tropic.Mag.weak _ _ _ qq35 _ _ (Tropic.spot_intro qq6 qq24 5 qq21 13 rfl rfl) _ _ qq36 (Tropic.Step.cost_lb qq6 qq21) (Tropic.Step.cmp_z _ _ _ _ qq34) qq37
                                                  have qq41 := Tropic.spot_intro qq6 qq24 15 (Tropic.Op.sub qq6 (Slot.t s) qq21) 13 rfl rfl
                                                  have qq42 := @Iff.mp _ (Tropic.Good qq6 true true (Tropic.Op.sub qq6 (Slot.t s) qq21)) (Tropic.Op.leSub qq6 (Slot.t s) qq21) (@And.right _ _ (@And.right _ _ hs))
                                                  have qq43 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ qq41 qq42
                                                  have qq47 := fun (qq39 : ¬Tropic.Promo qq6 true (Slot.t s) qq21) => have qq40 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq24 5 qq21 13 rfl rfl) qq39 :);
                                                    have qq44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) qq40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))) qq43 :);
                                                    have qq45 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq6 qq24 _ _ _ (@Tropic.Lin.radd qq6 qq24 _ _ (@Tropic.spot_intro qq6 qq24 15 _ 13 rfl rfl) qq21 _
                                                    (Tropic.spot_intro qq6 qq24 5 qq21 13 rfl rfl) _ _ qq25 (@Tropic.Op.subRow qq6 _ qq21))) _ qq44 :);
                                                    (Tropic.Lin.finish qq6 qq24 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 13 2)) qq25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 15))
                                                       (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 13 15))))) qq45 0 (@Tropic.checked qq6 qq24 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq6 qq13 (Slot.t s)) (Slot.t_pos s)) :)
                                                  have qq48 := Tropic.Step.promo_cmp _ _ _ _ (byContradiction qq47)
                                                  have qq49 := Tropic.Mag.weak _ _ _ qq35 _ _ qq25 _ _ (Tropic.spot_intro qq6 qq24 5 qq21 13 rfl rfl) qq48 qq15 qq37
                                                  have qq51 := Tropic.Lin.ofZero _ _ true qq17 _ (@Tropic.Lin.rzNeg qq6 qq24 _ (@Tropic.Lin.radd qq6 qq24 _ _ (@Tropic.spot_intro qq6 qq24 16 _ 13 rfl rfl) qq17 _
                                                    (Tropic.spot_intro qq6 qq24 3 qq17 13 rfl rfl) qq8 _ (Tropic.spot_intro qq6 qq24 0 qq8 13 rfl rfl) (@Tropic.Op.subRow qq6 qq8 qq17)))
                                                  have qq55 := fun (qq53 : ¬Tropic.Good qq6 true false (Tropic.Op.sub qq6 qq8 qq17)) => @Iff.mp (qq17 < 1) _ (Tropic.Op.ltNot qq6 qq17 qq8) (Slot.ell_lt s) (@Iff.mpr _ _
                                                    (@Tropic.Op.leSub qq6 qq8 qq17) (@Tropic.Step.sign_cover qq6 _ qq53))
                                                  have qq56 := Tropic.Lin.ofGood _ _ _ qq17 _ _ _ (@Tropic.spot_intro qq6 qq24 16 _ 13 rfl rfl) (byContradiction qq55)
                                                  have qq59 := fun (qq50 : ¬Tropic.Cmp qq6 qq35 qq17 qq8) => have qq52 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq24 0 qq8 13 rfl rfl) qq50 :);
                                                    have qq57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) qq52 (Tropic.Pack.spot (Nat.pow 13 16)) qq56 :);
                                                    (Tropic.Lin.finish qq6 qq24 true qq17 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro qq6 qq24 3 qq17 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 16)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 16)))) (Tropic.Lin.plus _ _ _ _ _ qq51 _ qq57) 0 (@Tropic.checked qq6 qq24 _ 13 rfl rfl) (@Iff.mp _ _
                                                    (Tropic.Op.ltNot qq6 qq13 qq17) (HB.ell_pos (Slot.I s))) :)
                                                  have qq60 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq24 3 qq17 13 rfl rfl) _ _ (Tropic.spot_intro qq6 qq24 0 qq8 13 rfl rfl) (byContradiction qq59) qq19 qq37
                                                  have qq61 := Tropic.Mag.plus _ _ _ _ qq38 _ (Tropic.Mag.plus _ _ _ _ qq49 _ qq60)
                                                  have qq62 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq29 _ qq33) _ qq61
                                                  have qq63 := Tropic.checked qq6 qq24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                                                  have qq65 := @Iff.mp _ (¬Tropic.Cmp qq6 qq21 qq22 qq8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap qq2)))
                                                  have qq66 := @Iff.mp _ (¬Tropic.Cmp qq6 qq7 qq22 qq8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide qq2)))
                                                  have qq67 := Tropic.Mag.weak _ _ _ qq35 _ _ (Tropic.spot_intro qq6 qq24 6 qq22 13 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq24 7 _ 13 rfl rfl) (Tropic.Step.cost_lb qq6 qq22)
                                                    (Tropic.Step.cmp_z _ _ _ _ qq66) qq37
                                                  have qq68 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq6 qq24 _ qq22 _ (@Tropic.spot_intro qq6 qq24 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark qq6 _ _ qq22
                                                    (Tropic.Mag.leftMark _ _ _ _ qq31))) _ qq67
                                                  have qq69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 qq24 _ _ (@Tropic.Mag.ofOne qq6 qq24 _ (Tropic.spot_intro qq6 qq24 0 qq8 13 rfl rfl))) _ qq68
                                                  have qq70 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq24 0 qq8 13 rfl rfl) _ _ (Tropic.spot_intro qq6 qq24 6 qq22 13 rfl rfl) qq65 qq11 _ qq69
                                                    (@Tropic.checked qq6 qq24 _ 13 rfl rfl)
                                                  have qq71 := @Iff.mp _ (¬Tropic.Cmp qq6 qq22 qq23 qq8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide qq2)))
                                                  have qq72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 qq24 _ _ (@Tropic.Mag.ofOne qq6 qq24 _ (Tropic.spot_intro qq6 qq24 0 qq8 13 rfl rfl))) _ (@Tropic.Mag.plus qq6 qq24 _ _
                                                    (@Tropic.Mag.marked qq6 qq24 _ qq23 _ (@Tropic.spot_intro qq6 qq24 9 _ 13 rfl rfl) (@Tropic.Mag.rightMark qq6 _ _ qq23 qq31)) _ (@Tropic.Mag.weak qq6 qq24 _ qq35 qq23 _
                                                    (Tropic.spot_intro qq6 qq24 8 qq23 13 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq24 9 _ 13 rfl rfl) (@Tropic.Step.cost_lb qq6 qq23) (@Tropic.Step.cmp_z qq6 qq22 qq23 qq8 qq71) qq37))
                                                  have qq73 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq24 0 qq8 13 rfl rfl) _ _ (Tropic.spot_intro qq6 qq24 8 qq23 13 rfl rfl) qq71 qq11 _ qq72
                                                    (@Tropic.checked qq6 qq24 _ 13 rfl rfl)
                                                  have qq75 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq24 0 qq8 13 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq24 10 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                    (@gaps_d qq2))) qq11 _ (@Tropic.Mag.weak qq6 qq24 _ qq10 _ _ (@Tropic.spot_intro qq6 qq24 10 _ 13 rfl rfl) qq8 _ (Tropic.spot_intro qq6 qq24 0 qq8 13 rfl rfl) (@And.right _ _
                                                    (@Settings.on_r qq3)) (Tropic.Step.cmp_z _ _ _ _ qq9) (@Tropic.Mag.rightMark qq6 _ _ qq10 (Tropic.Mag.leftMark _ _ _ _ qq30))) (@Tropic.checked qq6 qq24 _ 13 rfl rfl)
                                                  have qq76 := @Iff.mp _ (¬Tropic.Cmp qq6 qq10 (Scale.v qq3.h) qq8) (@Iff.refl _) (@And.right _ _ (@Settings.on_h qq3))
                                                  have qq77 := Tropic.Mag.weak _ _ _ qq35 _ _ (@Tropic.spot_intro qq6 qq24 11 _ 13 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq24 12 _ 13 rfl rfl) (@Tropic.Step.cost_lb qq6 _)
                                                    (Tropic.Step.cmp_z _ _ _ _ qq76) qq37
                                                  have qq78 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq6 qq24 _ _ _ (@Tropic.spot_intro qq6 qq24 12 _ 13 rfl rfl) (@Tropic.Mag.rightMark qq6 _ _ _ qq30)) _ qq77
                                                  have qq79 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 qq24 _ _ (@Tropic.Mag.ofOne qq6 qq24 _ (Tropic.spot_intro qq6 qq24 0 qq8 13 rfl rfl))) _ qq78
                                                  have qq80 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq24 0 qq8 13 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq24 11 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                    (@Settings.on_h qq3))) qq11 _ qq79 (@Tropic.checked qq6 qq24 _ 13 rfl rfl)
                                                  have qq82 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v qq3.h) (Scale.v qq4) qq8) (@Iff.refl _) (@And.left _ _ (@Settings.on_h qq3))
                                                  have qq83 := Tropic.Mag.weak _ _ _ qq35 _ _ (@Tropic.spot_intro qq6 qq24 13 _ 13 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq24 14 _ 13 rfl rfl) (@Tropic.Step.cost_lb qq6 _)
                                                    (Tropic.Step.cmp_z _ _ _ _ qq82) qq37
                                                  have qq84 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq6 qq24 _ _ _ (@Tropic.spot_intro qq6 qq24 14 _ 13 rfl rfl) (@Tropic.Mag.leftMark qq6 _ _ qq21 qq32)) _ qq83
                                                  have qq85 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 qq24 _ _ (@Tropic.Mag.ofOne qq6 qq24 _ (Tropic.spot_intro qq6 qq24 0 qq8 13 rfl rfl))) _ qq84
                                                  have qq86 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq24 0 qq8 13 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq24 13 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                    (@Settings.on_h qq3))) qq11 _ qq85 (@Tropic.checked qq6 qq24 _ 13 rfl rfl)
                                                  have qq88 := fun (qq1 : ¬Scale.Mod qq4 (Slot.mu s)) => have qq64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq24 0 qq8 13 rfl rfl) _ _ qq26 qq1 qq11 _ qq62 qq63 :);
                                                    have qq74 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq64 qq70) qq73 :); have qq81 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq74 qq75) qq80 :);
                                                    (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq81 qq86) :)
                                                  exact byContradiction qq88))]
  rw [← sub_eq_add_neg]
  have drag := z.drag_rewind hp hs hq ha
  rw [add_sub_assoc (3 * _ / 2)]
  unfold d at *
  rw [plain]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 _
   let qq2 := z.toParams
   let qq3 := qq2.toSettings
   let qq4 := qq3.G
   let qq5 := Scale.v qq4
   let qq6 : (soil qq2 p) := berth qq2 s Mode.canon
   let qq7 := Params.drag qq2 s p (rewind z p q a)
   let qq8 : (soil qq2 p) := berth qq2 s (rewind z p q a)
   let qq9 := vol qq2 (Wind.blow (gust qq2 (rhythm qq2 8)) qq6) qq6 + (qq7 - vol qq2 (Wind.blow (gust qq2 (rhythm qq2 2)) qq8) qq8)
   have qq10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   let qq11 := qq3.bar
   let qq12 := qq11 * Slot.mu s
   let qq13 := Scale.res qq4 qq12
   have qq14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq15 := qq3.q
   let qq16 := wharf qq2 s p a - if p = qq15 then Scale.res qq4 (fare qq2 qq15 (hnatCast q) * Slot.nu s) else 0
   let qq17 := Scale.R.val (3 * qq13 / 2 + qq16)
   have qq19 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq20 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq19 }
   let qq21 := qq11 * Slot.mu s
   let qq22 := Tropic.Step.one qq20
   let qq23 := Scale.v qq3.u
   have qq24 := @Iff.mp _ (¬Tropic.Cmp qq20 qq23 qq11 qq22) (@Iff.refl _) (@And.right _ _ (@Settings.on_u qq3))
   let qq25 := Scale.v qq3.r
   have qq26 := Tropic.Step.cmp_link qq20 qq25 qq11 qq22 (@And.right _ _ (@Settings.on_r qq3)) (Tropic.Step.cmp_z _ _ _ _ qq24)
   let qq27 := qq12 - Scale.R.val qq13
   let qq28 := qq9 - qq17
   let qq29 := HB.ell (Slot.I s)
   let qq30 := slotCap qq2
   let qq31 := floorWide qq2
   have qq32 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
   let qq33 := @Tropic.Basis.mk qq20 (nat_lit 79) (@Tropic.fork qq20 (nat_lit 16) (Tropic.fork qq20 7 (Tropic.fork qq20 3 (Tropic.fork qq20 1 (Tropic.fork qq20 0 (fun h => qq27) fun h => qq22) (Tropic.fork qq20 2 (fun h => qq28) fun h =>
     qq21)) (Tropic.fork qq20 5 (Tropic.fork qq20 4 (fun h => Tropic.Step.cost qq20 qq5) fun h => qq5) (Tropic.fork qq20 6 (fun h => Slot.t s) fun h => qq29))) (Tropic.fork qq20 11 (Tropic.fork qq20 9 (Tropic.fork qq20 8 (fun h =>
     Slot.t s * Slot.ell s) fun h => qq11) (Tropic.fork qq20 10 (fun h => Scale.v qq3.h) fun h => Tropic.Step.cost qq20 (Scale.v qq3.h))) (Tropic.fork qq20 13 (Tropic.fork qq20 12 (fun h => Tropic.Op.sub qq20 (Slot.t s) qq30) fun h => qq30)
     (Tropic.fork qq20 14 (fun h => Tropic.Step.cost qq20 qq30) (Tropic.fork qq20 15 (fun h => qq31) fun h => Tropic.Step.cost qq20 qq31))))) (@Tropic.fork qq20 (nat_lit 25) (@Tropic.fork qq20 (nat_lit 20) (Tropic.fork qq20 18
     (Tropic.fork qq20 17 (fun h => Scale.v (Params.d qq2)) fun h => Tropic.Step.cost qq20 (Scale.v (Params.d qq2))) (Tropic.fork qq20 19 (fun h => Tropic.Op.sub qq20 qq22 qq29) fun h => qq7 - vol qq2 (Wind.blow (gust qq2
     (rhythm qq2 2)) qq8) qq8)) (@Tropic.fork qq20 (nat_lit 22) (Tropic.fork qq20 21 (fun h => vol qq2 (Wind.blow (gust qq2 (rhythm qq2 2)) qq8) qq8) fun h => qq7) (@Tropic.fork qq20 (nat_lit 23) (fun h => vol qq2 (Wind.blow (gust qq2
     (rhythm qq2 8)) qq6) qq6) (@Tropic.fork qq20 (nat_lit 24) (fun h => qq9) (fun (x49 : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val qq4 3) (Scale.R.val qq13))))))
     (@Tropic.fork qq20 (nat_lit 29) (@Tropic.fork qq20 (nat_lit 27) (@Tropic.fork qq20 (nat_lit 26) (fun h => Scale.R.val qq13) (fun (x49 : ℕ) => @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
     (Scale.R.val (3 * qq13)) (@Scale.R.val qq4 2))) (Tropic.fork qq20 28 (fun h => Scale.R.val (wharf qq2 s p a) - Scale.R.val (if p = qq15 then Scale.res qq4 (fare qq2 qq15 (hnatCast q) * Slot.nu s) else 0)) fun h => Scale.R.val
     (3 * qq13 / 2) + Scale.R.val qq16)) (Tropic.fork qq20 31 (Tropic.fork qq20 30 (fun h => 2 * qq21) fun h => vol qq2 (Wind.blow (gust qq2 (rhythm qq2 8)) qq6) qq6 - 2 * qq21) (Tropic.fork qq20 32 (fun h => qq11 * Slot.mu s / 2)
     (Tropic.fork qq20 33 (fun h => vol qq2 (Wind.blow (gust qq2 (rhythm qq2 2)) qq8) qq8 - qq11 * Slot.mu s / 2) fun h => qq7 - Scale.R.val qq16))))))
   have qq34 := Tropic.spot_intro qq20 qq33 4 (Tropic.Step.cost qq20 qq5) 79 rfl rfl
   let qq35 := Tropic.Mag.join qq20 (Tropic.Mag.join qq20 qq5 qq25) (Scale.v qq3.h)
   have qq36 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark qq20 qq35)
   have qq37 := Tropic.Mag.marked _ _ _ _ _ qq34 (Tropic.Mag.leftMark _ _ _ _ qq36)
   have qq38 := @Iff.mp _ (¬Tropic.Cmp qq20 (Scale.v qq3.h) qq5 qq22) (@Iff.refl _) (@And.left _ _ (@Settings.on_h qq3))
   let qq39 := Tropic.Step.two qq20
   have qq40 := Tropic.Mag.weak _ _ _ qq39 _ _ (Tropic.spot_intro qq20 qq33 5 qq5 79 rfl rfl) _ _ qq34 (Tropic.Step.cost_lb qq20 qq5) (Tropic.Step.cmp_z _ _ _ _ qq38) (Tropic.Mag.twoMark qq20 qq35)
   have qq41 := Tropic.spot_intro qq20 qq33 6 (Slot.t s) 79 rfl rfl
   have qq42 := Tropic.spot_intro qq20 qq33 8 (Slot.t s * Slot.ell s) 79 rfl rfl
   let qq44 := Tropic.Step.zero qq20
   have qq46 := fun (qq43 : Tropic.Good qq20 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq20 true true (Slot.t s)) (Tropic.Op.ltNot qq20 qq44 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero qq20 (Slot.t s) true qq43)
   have qq49 := fun (qq47 : Tropic.Good qq20 false false qq29) => @Iff.mp (0 < qq29) (¬Tropic.Good qq20 true true qq29) (Tropic.Op.ltNot qq20 qq44 qq29) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero qq20 qq29 true qq47)
   have qq50 := Tropic.Step.prod_nz qq20 (Slot.t s) qq29 (Slot.t s * Slot.ell s) rfl qq46 qq49
   have qq51 := Tropic.Mag.ofMul _ _ _ _ qq41 _ _ (Tropic.spot_intro qq20 qq33 7 qq29 79 rfl rfl) _ _ qq42 rfl qq50
   have qq52 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq40 2) _ (Tropic.Mag.ofUnit _ _ qq35 _ qq51)
   have qq53 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq37 2) _ qq52
   have qq54 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq20 qq33 9 qq11 79 rfl rfl) _ _ (Tropic.spot_intro qq20 qq33 1 qq22 79 rfl rfl) (@And.right _ _ (@Settings.on_r qq3)) (Tropic.Step.cmp_z _ _ _ _ qq24)
     (Tropic.Mag.rightMark _ _ _ _ qq36)
   have qq55 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq20 qq33 qq35 _ (@Tropic.Mag.ofMul qq20 qq33 qq11 _ (@Tropic.spot_intro qq20 qq33 9 qq11 79 rfl rfl) _ _ qq42 qq21 _ (@Tropic.spot_intro qq20 qq33 3 qq21 79 rfl rfl) rfl
     (@Tropic.Step.prod_nz qq20 qq11 _ qq21 rfl (Tropic.Step.cmp_z _ _ _ _ qq24) qq50))) _ qq54
   have qq57 := Tropic.Mag.rootMark qq20 (Tropic.Mag.join qq20 (Tropic.Mag.join qq20 (Tropic.Mag.join qq20 (Tropic.Mag.join qq20 (Scale.v qq3.h) qq30) qq31) (Scale.v (Params.d qq2))) qq25)
   have qq58 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq57)
   have qq59 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq58)
   have qq60 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq20 qq33 14 _ 79 rfl rfl) qq59
   have qq61 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq20 qq33 _ _ (@Tropic.Mag.ofOne qq20 qq33 _ (Tropic.spot_intro qq20 qq33 1 qq22 79 rfl rfl))) _ qq60
   have qq62 := @Iff.mp _ (¬Tropic.Cmp qq20 qq23 qq30 qq22) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap qq2)))
   have qq63 := Tropic.spot_intro qq20 qq33 14 (Tropic.Step.cost qq20 qq30) 79 rfl rfl
   have qq64 := Tropic.Mag.twoMark qq20 (Tropic.Mag.join qq20 (Tropic.Mag.join qq20 (Tropic.Mag.join qq20 (Tropic.Mag.join qq20 (Scale.v qq3.h) qq30) qq31) (Scale.v (Params.d qq2))) qq25)
   have qq65 := Tropic.Mag.weak _ _ _ qq39 _ _ (Tropic.spot_intro qq20 qq33 13 qq30 79 rfl rfl) _ _ qq63 (Tropic.Step.cost_lb qq20 qq30) (Tropic.Step.cmp_z _ _ _ _ qq62) qq64
   have qq68 := Tropic.spot_intro qq20 qq33 12 (Tropic.Op.sub qq20 (Slot.t s) qq30) 79 rfl rfl
   have qq69 := @Iff.mp _ (Tropic.Good qq20 true true (Tropic.Op.sub qq20 (Slot.t s) qq30)) (Tropic.Op.leSub qq20 (Slot.t s) qq30) (@And.right _ _ (@And.right _ _ hs))
   have qq70 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ qq68 qq69
   have qq74 := fun (qq66 : ¬Tropic.Promo qq20 true (Slot.t s) qq30) => have qq67 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq20 qq33 13 qq30 79 rfl rfl) qq66 :); have qq71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 79 13))) qq67 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 12))) qq70 :); have qq72 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq20 qq33 _ _ _ (@Tropic.Lin.radd qq20 qq33 _ _
     (@Tropic.spot_intro qq20 qq33 12 _ 79 rfl rfl) qq30 _ (Tropic.spot_intro qq20 qq33 13 qq30 79 rfl rfl) _ _ qq41 (@Tropic.Op.subRow qq20 _ qq30))) _ qq71 :);
     (Tropic.Lin.finish qq20 qq33 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 79 6)) qq41 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 12)) (Tropic.Pack.spot (Nat.pow 79 13))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 79 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 12))))) qq72 0 (@Tropic.checked qq20 qq33 _ 79 rfl rfl) (@Iff.mp _ _
     (Tropic.Op.ltNot qq20 qq44 (Slot.t s)) (Slot.t_pos s)) :)
   have qq75 := Tropic.Step.promo_cmp _ _ _ _ (byContradiction qq74)
   have qq76 := Tropic.Mag.weak _ _ _ qq39 _ _ qq41 _ _ (Tropic.spot_intro qq20 qq33 13 qq30 79 rfl rfl) qq75 qq46 qq64
   have qq80 := @Iff.mp _ (¬Tropic.Cmp qq20 qq30 qq31 qq22) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap qq2)))
   have qq81 := @Iff.mp _ (¬Tropic.Cmp qq20 qq23 qq31 qq22) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide qq2)))
   have qq82 := Tropic.Mag.weak _ _ _ qq39 _ _ (Tropic.spot_intro qq20 qq33 15 qq31 79 rfl rfl) _ _ (@Tropic.spot_intro qq20 qq33 16 _ 79 rfl rfl) (Tropic.Step.cost_lb qq20 qq31) (Tropic.Step.cmp_z _ _ _ _ qq81) qq64
   have qq83 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq20 qq33 _ qq31 _ (@Tropic.spot_intro qq20 qq33 16 _ 79 rfl rfl) (@Tropic.Mag.rightMark qq20 _ _ qq31 qq58)) _ qq82
   have qq84 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq20 qq33 _ _ (@Tropic.Mag.ofOne qq20 qq33 _ (Tropic.spot_intro qq20 qq33 1 qq22 79 rfl rfl))) _ qq83
   have qq85 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq20 qq33 1 qq22 79 rfl rfl) _ _ (Tropic.spot_intro qq20 qq33 15 qq31 79 rfl rfl) qq80 qq26 _ qq84 (@Tropic.checked qq20 qq33 _ 79 rfl rfl)
   have qq86 := @Iff.mp _ (¬Tropic.Cmp qq20 qq31 (Scale.v (Params.d qq2)) qq22) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide qq2)))
   have qq87 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq20 qq33 _ _ (@Tropic.Mag.ofOne qq20 qq33 _ (Tropic.spot_intro qq20 qq33 1 qq22 79 rfl rfl))) _ (@Tropic.Mag.plus qq20 qq33 _ _ (@Tropic.Mag.marked qq20 qq33 _ _ _
     (@Tropic.spot_intro qq20 qq33 18 _ 79 rfl rfl) (@Tropic.Mag.rightMark qq20 _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq57))) _ (@Tropic.Mag.weak qq20 qq33 _ qq39 _ _ (@Tropic.spot_intro qq20 qq33 17 _ 79 rfl rfl) _ _
     (@Tropic.spot_intro qq20 qq33 18 _ 79 rfl rfl) (@Tropic.Step.cost_lb qq20 _) (@Tropic.Step.cmp_z qq20 qq31 _ qq22 qq86) qq64))
   have qq88 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq20 qq33 1 qq22 79 rfl rfl) _ _ (@Tropic.spot_intro qq20 qq33 17 _ 79 rfl rfl) qq86 qq26 _ qq87 (@Tropic.checked qq20 qq33 _ 79 rfl rfl)
   have qq90 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq20 qq33 1 qq22 79 rfl rfl) _ _ (Tropic.spot_intro qq20 qq33 9 qq11 79 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d qq2))) qq26 _
     (@Tropic.Mag.weak qq20 qq33 _ qq25 qq11 _ (Tropic.spot_intro qq20 qq33 9 qq11 79 rfl rfl) qq22 _ (Tropic.spot_intro qq20 qq33 1 qq22 79 rfl rfl) (@And.right _ _ (@Settings.on_r qq3)) (Tropic.Step.cmp_z _ _ _ _ qq24)
     (@Tropic.Mag.rightMark qq20 _ _ qq25 qq57)) (@Tropic.checked qq20 qq33 _ 79 rfl rfl)
   have qq91 := @Iff.mp _ (¬Tropic.Cmp qq20 qq25 (Scale.v qq3.h) qq22) (@Iff.refl _) (@And.right _ _ (@Settings.on_h qq3))
   have qq92 := Tropic.Mag.weak _ _ _ qq39 _ _ (@Tropic.spot_intro qq20 qq33 10 _ 79 rfl rfl) _ _ (@Tropic.spot_intro qq20 qq33 11 _ 79 rfl rfl) (@Tropic.Step.cost_lb qq20 _) (Tropic.Step.cmp_z _ _ _ _ qq91) qq64
   have qq93 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq20 qq33 _ _ _ (@Tropic.spot_intro qq20 qq33 11 _ 79 rfl rfl) (@Tropic.Mag.leftMark qq20 _ _ qq30 (Tropic.Mag.leftMark _ _ _ _ qq58))) _ qq92
   have qq94 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq20 qq33 _ _ (@Tropic.Mag.ofOne qq20 qq33 _ (Tropic.spot_intro qq20 qq33 1 qq22 79 rfl rfl))) _ qq93
   have qq95 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq20 qq33 1 qq22 79 rfl rfl) _ _ (@Tropic.spot_intro qq20 qq33 10 _ 79 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h qq3))) qq26 _ qq94
     (@Tropic.checked qq20 qq33 _ 79 rfl rfl)
   have qq97 := fun (qq56 : Tropic.Cmp qq20 qq39 qq5 (Slot.t s)) => have qq77 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq20 qq33 _ qq39 qq5 _ (Tropic.spot_intro qq20 qq33 5 qq5 79 rfl rfl) _ _ qq41 qq56
     (Tropic.Step.cmp_z _ _ _ _ qq38) qq64) _ qq76 :); have qq78 := (Tropic.Mag.plus _ _ _ _ qq61 _ (Tropic.Mag.plus _ _ _ _ qq65 _ qq77) :); have qq79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq20 qq33 1 qq22 79 rfl rfl) _ _
     (Tropic.spot_intro qq20 qq33 5 qq5 79 rfl rfl) qq38 qq26 _ qq78 (@Tropic.checked qq20 qq33 _ 79 rfl rfl) :); have qq89 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq79 qq85) qq88 :);
     have qq96 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq89 qq90) qq95 :); (Tropic.Mag.finish _ _ qq96 :)
   have qq98 := Tropic.Mag.strong _ _ qq35 _ _ _ qq41 _ _ (Tropic.spot_intro qq20 qq33 5 qq5 79 rfl rfl) qq97 qq46
   have qq101 := Tropic.Lin.ofZero _ _ true qq29 _ (@Tropic.Lin.rzNeg qq20 qq33 _ (@Tropic.Lin.radd qq20 qq33 _ _ (@Tropic.spot_intro qq20 qq33 19 _ 79 rfl rfl) qq29 _ (Tropic.spot_intro qq20 qq33 7 qq29 79 rfl rfl) qq22 _
     (Tropic.spot_intro qq20 qq33 1 qq22 79 rfl rfl) (@Tropic.Op.subRow qq20 qq22 qq29)))
   have qq105 := fun (qq103 : ¬Tropic.Good qq20 true false (Tropic.Op.sub qq20 qq22 qq29)) => @Iff.mp (qq29 < 1) _ (Tropic.Op.ltNot qq20 qq29 qq22) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub qq20 qq22 qq29)
     (@Tropic.Step.sign_cover qq20 _ qq103))
   have qq106 := Tropic.Lin.ofGood _ _ _ qq29 _ _ _ (@Tropic.spot_intro qq20 qq33 19 _ 79 rfl rfl) (byContradiction qq105)
   have qq109 := fun (qq100 : ¬Tropic.Cmp qq20 qq39 qq29 qq22) => have qq102 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq20 qq33 1 qq22 79 rfl rfl) qq100 :); have qq107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 79 1))) qq102 (Tropic.Pack.spot (Nat.pow 79 19)) qq106 :); (Tropic.Lin.finish qq20 qq33 true qq29 true (Tropic.Pack.spot (Nat.pow 79 7)) (Tropic.spot_intro qq20 qq33 7 qq29 79 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 19)) (Tropic.Pack.spot (Nat.pow 79 7))) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.spot (Nat.pow 79 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 1))) (Tropic.Pack.spot (Nat.pow 79 19))))
                                                                                              (Tropic.Lin.plus _ _ _ _ _ qq101 _ qq107) 0 (@Tropic.checked qq20 qq33 _ 79 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq20 qq44 qq29) (HB.ell_pos
     (Slot.I s))) :)
   have qq110 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq20 qq33 7 qq29 79 rfl rfl) _ _ (Tropic.spot_intro qq20 qq33 1 qq22 79 rfl rfl) (byContradiction qq109) qq49 (Tropic.Mag.twoMark qq20 (Scale.v qq3.h))
   have qq113 := fun (qq99 : Tropic.Cmp qq20 qq39 qq5 qq29) => have qq111 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq20 qq33 _ qq39 qq5 _ (Tropic.spot_intro qq20 qq33 5 qq5 79 rfl rfl) qq29 _
     (Tropic.spot_intro qq20 qq33 7 qq29 79 rfl rfl) qq99 (Tropic.Step.cmp_z _ _ _ _ qq38) (@Tropic.Mag.twoMark qq20 _)) _ qq110 :); have qq112 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq20 qq33 1 qq22 79 rfl rfl) _ _
     (Tropic.spot_intro qq20 qq33 5 qq5 79 rfl rfl) qq38 qq26 _ qq111 (@Tropic.checked qq20 qq33 _ 79 rfl rfl) :); (Tropic.Mag.finish _ _ qq112 :)
   have qq114 := Tropic.Mag.strong _ _ qq35 _ _ _ (Tropic.spot_intro qq20 qq33 7 qq29 79 rfl rfl) _ _ (Tropic.spot_intro qq20 qq33 5 qq5 79 rfl rfl) qq113 qq49
   have qq115 := Tropic.Mag.plus _ _ _ _ qq55 _ (Tropic.Mag.plus _ _ _ _ qq98 _ qq114)
   have qq117 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq20 qq33 1 qq22 79 rfl rfl)
   have qq118 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq35 _ qq117) _ (@Tropic.Mag.plus qq20 qq33 qq35 _ (@Tropic.Mag.marked qq20 qq33 qq35 _ _ (@Tropic.spot_intro qq20 qq33 11 _ 79 rfl rfl) (@Tropic.Mag.rightMark qq20 qq35 _ _
     (Tropic.Mag.rootMark qq20 qq35))) _ (@Tropic.Mag.weak qq20 qq33 qq35 qq39 _ _ (@Tropic.spot_intro qq20 qq33 10 _ 79 rfl rfl) _ _ (@Tropic.spot_intro qq20 qq33 11 _ 79 rfl rfl) (@Tropic.Step.cost_lb qq20 _)
     (Tropic.Step.cmp_z _ _ _ _ qq91) (Tropic.Mag.twoMark qq20 qq35)))
   have qq119 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq20 qq33 1 qq22 79 rfl rfl) _ _ (@Tropic.spot_intro qq20 qq33 10 _ 79 rfl rfl) qq91 qq26 _ qq118 (@Tropic.checked qq20 qq33 _ 79 rfl rfl)
   have qq121 := fun (qq18 : ¬Tropic.Cmp qq20 qq5 qq21 qq22) => have qq116 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq20 _ 1 qq22 79 rfl rfl) _ _ (@Tropic.spot_intro qq20 _ 3 qq21 79 rfl rfl) qq18 qq26 _
     (Tropic.Mag.plus _ _ _ _ qq53 _ qq115) (@Tropic.checked qq20 qq33 _ 79 rfl rfl) :); have qq120 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq116 qq119) (@Tropic.Mag.forceOut qq20 qq33 qq35 _ qq22 _
     (Tropic.spot_intro qq20 qq33 1 qq22 79 rfl rfl) qq5 _ (Tropic.spot_intro qq20 qq33 5 qq5 79 rfl rfl) qq38 qq26 _ (@Tropic.Mag.plus qq20 qq33 qq35 _ (Tropic.Mag.ofUnit _ _ qq35 _ qq117) _ (@Tropic.Mag.plus qq20 qq33 qq35 _ qq37 _ qq40))
     (@Tropic.checked qq20 qq33 _ 79 rfl rfl)) :); (Tropic.Mag.finish _ _ qq120 :)
   have qq122 := Tropic.Op.impApp _ _ (@Scale.res_approx qq4 qq12) (byContradiction qq121)
   have qq123 := @Iff.mp _ (¬Tropic.Cmp qq20 qq5 qq22 qq27) (@Iff.refl _) qq122
   have qq125 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq20 qq33 _ (@Tropic.Lin.radd qq20 qq33 _ _ (@Tropic.spot_intro qq20 qq33 23 _ 79 rfl rfl) _ _ (@Tropic.spot_intro qq20 qq33 20 _ 79 rfl rfl) qq9 _
     (@Tropic.spot_intro qq20 qq33 24 qq9 79 rfl rfl) rfl)) 2
   have qq126 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale qq20 qq33 _ _ (@Tropic.spot_intro qq20 qq33 25 _ 79 rfl rfl) _ _ (@Tropic.spot_intro qq20 qq33 26 _ 79 rfl rfl) 1 3 (@Tropic.Op.scaleMul qq20 _ _ _ 1 3 rfl
     (@Tropic.Op.castRow qq20 3)))
   have qq127 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes qq20 qq33 _ (@Tropic.Lin.radd qq20 qq33 _ _ (@Tropic.spot_intro qq20 qq33 20 _ 79 rfl rfl) _ _ (@Tropic.spot_intro qq20 qq33 21 _ 79 rfl rfl) qq7 _
     (@Tropic.spot_intro qq20 qq33 22 qq7 79 rfl rfl) (@Tropic.Op.subRow qq20 qq7 _)) 2) _ (Tropic.Lin.rzPlus _ _ _ qq125 _ qq126)
   have qq128 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro qq20 qq33 27 _ 79 rfl rfl) _ _ (@Tropic.spot_intro qq20 qq33 25 _ 79 rfl rfl) _ _ (@Tropic.Op.scaleMul qq20 _ _ _ 2 1 (@Tropic.Op.flipMul qq20 _ _ _
     (@Tropic.Op.divRow qq20 _ _)) (@Tropic.Op.scaleInv qq20 _ 0 1 (@Tropic.Op.castRow qq20 2)))
   have qq129 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes qq20 qq33 _ (@Tropic.Lin.radd qq20 qq33 _ _ (@Tropic.spot_intro qq20 qq33 27 _ 79 rfl rfl) _ _ (@Tropic.spot_intro qq20 qq33 28 _ 79 rfl rfl) _ _
     (@Tropic.spot_intro qq20 qq33 29 _ 79 rfl rfl) rfl) 2) _ (@Tropic.Lin.rzTimes qq20 qq33 _ (@Tropic.Lin.radd qq20 qq33 qq28 _ (Tropic.spot_intro qq20 qq33 2 qq28 79 rfl rfl) _ _ (@Tropic.spot_intro qq20 qq33 29 _ 79 rfl rfl) qq9 _
     (@Tropic.spot_intro qq20 qq33 24 qq9 79 rfl rfl) (@Tropic.Op.subRow qq20 qq9 _)) 2)
   have qq130 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq128) _ qq129
   have qq131 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rscale qq20 qq33 _ _ (@Tropic.spot_intro qq20 qq33 30 _ 79 rfl rfl) qq21 _ (@Tropic.spot_intro qq20 qq33 3 qq21 79 rfl rfl) 1 2 (@Tropic.Op.scaleMul qq20 _ qq21 _ 1 2 rfl
     (@Tropic.Op.castRow qq20 2))) 2
   have qq132 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq20 qq33 _ (@Tropic.Lin.radd qq20 qq33 _ _ (@Tropic.spot_intro qq20 qq33 31 _ 79 rfl rfl) _ _ (@Tropic.spot_intro qq20 qq33 30 _ 79 rfl rfl) _ _
     (@Tropic.spot_intro qq20 qq33 23 _ 79 rfl rfl) (@Tropic.Op.subRow qq20 _ _))) 2
   have qq133 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro qq20 qq33 32 _ 79 rfl rfl) _ _ (Tropic.spot_intro qq20 qq33 3 qq21 79 rfl rfl) _ _ (@Tropic.Op.scaleMul qq20 _ qq21 _ 2 1 (@Tropic.Op.flipMul qq20 qq21 _ _
     (@Tropic.Op.divRow qq20 qq21 _)) (@Tropic.Op.scaleInv qq20 _ 0 1 (@Tropic.Op.castRow qq20 2)))
   have qq134 := Tropic.Lin.rzPlus _ _ _ qq132 _ (Tropic.Lin.rzNeg _ _ _ qq133)
   have qq135 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq20 qq33 _ (@Tropic.Lin.radd qq20 qq33 _ _ (@Tropic.spot_intro qq20 qq33 34 _ 79 rfl rfl) _ _ (@Tropic.spot_intro qq20 qq33 28 _ 79 rfl rfl) qq7 _
     (@Tropic.spot_intro qq20 qq33 22 qq7 79 rfl rfl) (@Tropic.Op.subRow qq20 qq7 _))) 2
   have qq136 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq20 qq33 _ (@Tropic.Lin.radd qq20 qq33 qq27 _ (@Tropic.spot_intro qq20 qq33 0 qq27 79 rfl rfl) _ _ (@Tropic.spot_intro qq20 qq33 26 _ 79 rfl rfl) qq21 _
     (Tropic.spot_intro qq20 qq33 3 qq21 79 rfl rfl) (@Tropic.Op.subRow qq20 qq21 _))) 3
   have qq137 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes qq20 qq33 _ (@Tropic.Lin.radd qq20 qq33 _ _ (@Tropic.spot_intro qq20 qq33 33 _ 79 rfl rfl) _ _ (@Tropic.spot_intro qq20 qq33 32 _ 79 rfl rfl) _ _
     (@Tropic.spot_intro qq20 qq33 21 _ 79 rfl rfl) (@Tropic.Op.subRow qq20 _ _)) 2) _ (Tropic.Lin.rzPlus _ _ _ qq135 _ qq136)
   have qq138 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq131 _ qq134) _ qq137
   have qq139 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq127 _ qq130) _ qq138
   have qq166 := fun (qq1 : ¬AlmostEq qq5 qq9 qq17) => have qq142 := (fun (qq141 : ¬Tropic.Cmp qq20 qq5 qq22 qq28) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq141) :); have qq143 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction qq142) qq26 :);
     have qq145 := (fun (qq140 : Tropic.Cmp qq20 qq39 qq28 (vol qq2 (Wind.blow (gust qq2 (rhythm qq2 8)) qq6) qq6 - 2 * qq21)) => have qq144 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq20 qq33 31 _ 79 rfl rfl) _ _
     (Tropic.spot_intro qq20 qq33 1 qq22 79 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) full) (Tropic.Step.cmp_link _ _ _ _ qq140 qq143) _ (@Tropic.Mag.plus qq20 qq33 qq5 _ (@Tropic.Mag.weak qq20 qq33 qq5 qq5 qq22 _
     (Tropic.spot_intro qq20 qq33 1 qq22 79 rfl rfl) qq28 _ (Tropic.spot_intro qq20 qq33 2 qq28 79 rfl rfl) (byContradiction qq142) qq26 (@Tropic.Mag.rootMark qq20 qq5)) _ (@Tropic.Mag.weak qq20 qq33 qq5 qq39 qq28 _
     (Tropic.spot_intro qq20 qq33 2 qq28 79 rfl rfl) _ _ (@Tropic.spot_intro qq20 qq33 31 _ 79 rfl rfl) qq140 qq143 (@Tropic.Mag.twoMark qq20 qq5))) (@Tropic.checked qq20 qq33 _ 79 rfl rfl) :); (Tropic.Mag.finish _ _ qq144 :) :);
     have qq146 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro qq20 qq33 31 _ 79 rfl rfl) qq145 :); have qq147 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 79 31)) qq146 2 :);
     have qq148 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq28 _ qq139) _ qq147 :); have qq151 := (fun (qq149 : Tropic.Cmp qq20 qq39 qq28 (vol qq2 (Wind.blow (gust qq2 (rhythm qq2 2)) qq8) qq8 - qq11 * Slot.mu s / 2)) =>
     have qq150 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq20 qq33 33 _ 79 rfl rfl) _ _ (Tropic.spot_intro qq20 qq33 1 qq22 79 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) mid) (@Tropic.Step.cmp_link qq20 qq39 qq28 _ qq149 qq143) _
     (@Tropic.Mag.plus qq20 qq33 qq5 _ (@Tropic.Mag.weak qq20 qq33 qq5 qq5 qq22 _ (Tropic.spot_intro qq20 qq33 1 qq22 79 rfl rfl) qq28 _ (Tropic.spot_intro qq20 qq33 2 qq28 79 rfl rfl) (byContradiction qq142) qq26
     (@Tropic.Mag.rootMark qq20 qq5)) _ (@Tropic.Mag.weak qq20 qq33 qq5 qq39 qq28 _ (Tropic.spot_intro qq20 qq33 2 qq28 79 rfl rfl) _ _ (@Tropic.spot_intro qq20 qq33 33 _ 79 rfl rfl) qq149 qq143 (@Tropic.Mag.twoMark qq20 qq5)))
     (@Tropic.checked qq20 qq33 _ 79 rfl rfl) :); (Tropic.Mag.finish _ _ qq150 :) :); have qq152 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (@Tropic.spot_intro qq20 qq33 33 _ 79 rfl rfl) qq151 :); have qq153 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 33))) qq152 2 :); have qq156 := (fun (qq154 : Tropic.Cmp qq20 qq39 qq28 (qq7 - Scale.R.val qq16)) => have qq155 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro qq20 qq33 34 _ 79 rfl rfl) _ _ (Tropic.spot_intro qq20 qq33 1 qq22 79 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) drag) (@Tropic.Step.cmp_link qq20 qq39 qq28 _ qq154 qq143) _ (@Tropic.Mag.plus qq20 qq33 qq5 _
     (@Tropic.Mag.weak qq20 qq33 qq5 qq5 qq22 _ (Tropic.spot_intro qq20 qq33 1 qq22 79 rfl rfl) qq28 _ (Tropic.spot_intro qq20 qq33 2 qq28 79 rfl rfl) (byContradiction qq142) qq26 (@Tropic.Mag.rootMark qq20 qq5)) _
     (@Tropic.Mag.weak qq20 qq33 qq5 qq39 qq28 _ (Tropic.spot_intro qq20 qq33 2 qq28 79 rfl rfl) _ _ (@Tropic.spot_intro qq20 qq33 34 _ 79 rfl rfl) qq154 qq143 (@Tropic.Mag.twoMark qq20 qq5))) (@Tropic.checked qq20 qq33 _ 79 rfl rfl) :);
     (Tropic.Mag.finish _ _ qq155 :) :); have qq157 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro qq20 qq33 34 _ 79 rfl rfl) qq156 :); have qq158 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 79 34)) qq157 2 :);
     have qq163 := (fun (qq124 : ¬Tropic.Cmp qq20 qq39 qq28 qq27) => have qq159 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq20 qq33 0 qq27 79 rfl rfl) qq124 :); have qq160 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 79 0)) qq159 3 :); have qq161 := (Tropic.Lin.plus _ _ _ _ _ qq153 _ (Tropic.Lin.plus _ _ _ _ _ qq158 _ qq160) :); (Tropic.Lin.finish qq20 qq33 false qq28 false (Tropic.Pack.spot (Nat.pow 79 2))
     (Tropic.spot_intro qq20 qq33 2 qq28 79 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 20))
     (Tropic.Pack.spot (Nat.pow 79 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 22)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 23))
     (Tropic.Pack.spot (Nat.pow 79 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 24))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 79 25)) 1) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 79 26)) 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 79 27)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 79 25)) 1))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 27)) (Tropic.Pack.spot (Nat.pow 79 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 29)))) 2) (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 2)) (Tropic.Pack.spot (Nat.pow 79 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 24)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 79 30)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 79 3)) 2))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 31)) (Tropic.Pack.spot (Nat.pow 79 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 23))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 79 32)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 79 3)) 1)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 33)) (Tropic.Pack.spot
     (Nat.pow 79 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 21)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 34)) (Tropic.Pack.spot
     (Nat.pow 79 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 22))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 0)) (Tropic.Pack.spot (Nat.pow 79 26)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 3))))) 3))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 79 31)) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 33))) 2) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 79 34)) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 79 0)) 3)))) (Tropic.Lin.plus _ _ _ _ _ qq148 _ qq161) 1 (@Tropic.checked qq20 qq33 _ 79 rfl rfl) qq143 :) :);
     have qq164 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction qq163) qq143 :); have qq165 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 79 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 79 rfl rfl) qq123 qq164 _
     (@Tropic.Mag.plus qq20 qq33 qq5 _ (@Tropic.Mag.weak qq20 qq33 qq5 qq5 qq22 _ (Tropic.spot_intro qq20 qq33 1 qq22 79 rfl rfl) qq28 _ (Tropic.spot_intro qq20 qq33 2 qq28 79 rfl rfl) (byContradiction qq142) qq26
     (@Tropic.Mag.rootMark qq20 qq5)) _ (@Tropic.Mag.weak qq20 qq33 qq5 qq39 qq28 _ (Tropic.spot_intro qq20 qq33 2 qq28 79 rfl rfl) qq27 _ (Tropic.spot_intro qq20 qq33 0 qq27 79 rfl rfl) (byContradiction qq163) qq143
     (@Tropic.Mag.twoMark qq20 qq5))) (@Tropic.checked qq20 qq33 _ 79 rfl rfl) :); (Tropic.Mag.finish _ _ qq165 :)
   exact byContradiction qq166)

end Boat
end OAI.NumberTheory.RankCircuits.Square
