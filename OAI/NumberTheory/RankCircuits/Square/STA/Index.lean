-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.STA.Swatch
public import OAI.NumberTheory.RankCircuits.Rectangle.Cinders
public import OAI.NumberTheory.RankCircuits.Square.Budget

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

namespace Station
open Params Chassis Sheets Plates Trial Factory


/-- Total volume shift. -/
def index (z : Station) (s : Slot) (M : Swatch) : z.G.R :=
  Scale.sumOn z.primes (fun p => z.cost s p (M p))

theorem legal_index (z : Station) : Legal z.index := by unfold index; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Scale.legal_sumOn J_1) (legal_auto hPrimes J_1))
                                                          (legal_auto z.primes J_1)) (plot_proof fun i => (fun z => Settings.g_small z.toSettings) z)) (plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (legal_cost z.toPlates J_2)
  (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) a_2) (Plot.app (Plot.app (Swatch.legal_atP J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
  (legal_ieval_const r_1 J_2) (plot_id J_2)))) a_2))

abbrev change (z : Station) (s : Slot) (M N : Swatch) (p : HPrime) :=
  z.changeY s p (M p) (N p)

theorem legal_change (z : Station) : Legal z.change := by unfold change; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Plot.app
                                                            (Plot.app (legal_changeY z.toPlates J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                            (legal_ieval_const r_2 J_3) (plot_id J_3)))))) a_3) (Plot.app (Plot.app (Swatch.legal_atP J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                            (legal_ieval_const r_2 J_3) (plot_id J_3))))) a_3)) (Plot.app (Plot.app (Swatch.legal_atP J_3) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3)
  (plot_id J_3)))) a_3)

variable (z : Station) {s : Slot} {M N : Swatch}

theorem index_canon (hs : z.Live s) : z.index s .canon = 0 := by
  simp only [index,Swatch.canon_at]
  rw [Scale.sumOn_congr _ (g:=fun _ => 0) (h:=fun p hp => z.cost_canon hs hp)]
  · simp
  exacts [fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_cost z.toPlates J) (legal_auto s J)) a) (legal_auto Mode.canon J), fun I => plot_fun fun J r x a => legal_auto 0 J]

theorem index_twist (hs : z.Live s) (hm : z.Worn M)
    {p e} (hp : z.Has p) (he : z.d.Mod (z.load e)) :
    z.index s (M.twist p e) = z.index s M - z.G.res (z.fare p e * s.nu) := by
  unfold index
  rw [← Scale.sumOn_spike z.primes hp (z.G.res (z.fare p e * s.nu)),← Scale.sumOn_sub (G := z.G) z.primes]
  · refine Scale.sumOn_congr (G := z.G) z.primes (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_cost z.toPlates J) (legal_auto s J)) a) (Plot.app (Plot.app (Swatch.legal_atP J) (legal_auto
      (Swatch.twist M p e) J)) a)) (by exact fun I => plot_fun (α := fun i => NSA.Obj.El hPrimes) (β := fun i x => Scale.R z.G) fun J r x a => Plot.app (α := fun i => Scale.R z.G) (β := fun i x => Scale.R z.G) (Plot.app (α := fun i =>
                                         Scale.R z.G) (β := fun i x => Scale.R z.G → Scale.R z.G) (Scale.legal_sub J) (Plot.app (α := fun i => Mode) (β := fun i x => Scale.R z.G) (Plot.app (α := fun i => HPrime) (β := fun i x =>
                                         Mode → Scale.R z.G) (Plot.app (α := fun i => Slot) (β := fun i x => HPrime → Mode → Scale.R z.G) (legal_cost z.toPlates J) (legal_auto s J)) a) (Plot.app (α := fun i => HPrime) (β := fun i x => Mode)
                                         (Plot.app (α := fun i => Swatch) (β := fun i x => HPrime → Mode) (Swatch.legal_atP J) (legal_auto M J)) a))) (x := fun i => ite (p = x i) (h := Classical.propDecidable (p = x i)) (Scale.res z.G
                                         (fare z.toParams p e * Slot.nu s)) 0) (@plot_ite _ (fun i => Scale.R z.G) _ _ (fun i => p = x i) (fun i => Classical.propDecidable (p = x i)) _ _ (Plot.app (α := fun i => NSA.Obj.El hPrimes)
      (β := fun i x => Prop) (f := fun i y => p = y) (Plot.app (α := fun i => NSA.Obj.El hPrimes) (β := fun i x => NSA.Obj.El hPrimes → Prop) (f := fun i x y => x = y) (Plot.app (α := fun i => Obj) (β := fun i x =>
      NSA.Obj.El x → NSA.Obj.El x → Prop) (f := fun x A x_1 y => x_1 = y) (legal_internal_eq J) (legal_auto hPrimes J)) (legal_auto p J)) a) (legal_auto (Scale.res z.G (fare z.toParams p e * Slot.nu s)) J) (legal_auto 0 J))) fun q _ => ?_
    split
    · subst q
      rw [Swatch.twist_at_self,z.cost_twist hs hp (hm p hp) he]
    · rw [Swatch.twist_at_ne _ (Ne.symm ‹_›),sub_zero]
  exacts [fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_cost z.toPlates J) (legal_auto s J)) a) (Plot.app (Plot.app (Swatch.legal_atP J) (legal_auto M J)) a), fun I => plot_fun (α := fun i => NSA.Obj.El hPrimes)
    (β := fun i x => Scale.R z.G) fun J r x a => @plot_ite _ (fun i => Scale.R z.G) _ _ (fun i => p = x i) (fun i => Classical.propDecidable (p = x i)) _ _ (Plot.app (α := fun i => NSA.Obj.El hPrimes) (β := fun i x => Prop) (f := fun i y =>
    p = y) (Plot.app (α := fun i => NSA.Obj.El hPrimes) (β := fun i x => NSA.Obj.El hPrimes → Prop) (f := fun i x y => x = y) (Plot.app (α := fun i => Obj) (β := fun i x => NSA.Obj.El x → NSA.Obj.El x → Prop) (f := fun x A x_1 y => x_1 = y)
    (legal_internal_eq J) (legal_auto hPrimes J)) (legal_auto p J)) a) (legal_auto (Scale.res z.G (fare z.toParams p e * Slot.nu s)) J) (legal_auto 0 J)]

theorem index_change (hs : z.Live s) (hm : z.Worn M) (hn : z.Worn N)
    (h : z.Under s M N) :
    z.index s N - z.index s M =
      Scale.sumOn z.primes (fun p => (⊤ : (z.Y s p (N p)).Sub).leak
        (z.changeY s p (M p) (N p)).range) := by
  unfold index
  rw [← Scale.sumOn_sub (G := z.G) z.primes]
  · refine Scale.sumOn_congr (G := z.G) z.primes (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Plot.app (Plot.app (legal_cost z.toPlates J) (legal_auto s J)) a) (Plot.app (Plot.app
                                                       (Swatch.legal_atP J) (legal_auto N J)) a))) (Plot.app (Plot.app (Plot.app (legal_cost z.toPlates J) (legal_auto s J)) a) (Plot.app (Plot.app (Swatch.legal_atP J) (legal_auto M J)) a)))
      (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sub.legal_leak J) (Plot.app (Plot.app (Plot.app (legal_Y z.toPlates J) (legal_auto s J)) a) (Plot.app (Plot.app (Swatch.legal_atP J) (legal_auto N J)) a)))
            (Plot.app (Sub.legal_top J) (Plot.app (Plot.app (Plot.app (legal_Y z.toPlates J) (legal_auto s J)) a) (Plot.app (Plot.app (Swatch.legal_atP J) (legal_auto N J)) a)))) (Plot.app (Plot.app (Plot.app (Hom.legal_range J) (Plot.app
      (Plot.app (Plot.app (legal_Y z.toPlates J) (legal_auto s J)) a) (Plot.app (Plot.app (Swatch.legal_atP J) (legal_auto M J)) a))) (Plot.app (Plot.app (Plot.app (legal_Y z.toPlates J) (legal_auto s J)) a) (Plot.app (Plot.app
      (Swatch.legal_atP J) (legal_auto N J)) a))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_changeY z.toPlates J) (legal_auto s J)) a) (Plot.app (Plot.app (Swatch.legal_atP J) (legal_auto M J)) a)) (Plot.app (Plot.app
      (Swatch.legal_atP J) (legal_auto N J)) a)))) fun p hp => ?_
    rw [Sub.leak,top_inf_eq,Sub.dim_top,(z.free_Y hs hp (hn p hp)).dim,
      z.dim_changeY hs hp (hm p hp) (hn p hp) (h p hp),sub_sub_cancel]
  exacts [fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_cost z.toPlates J) (legal_auto s J)) a) (Plot.app (Plot.app (Swatch.legal_atP J) (legal_auto N J)) a), fun I => plot_fun fun J r x a => Plot.app (Plot.app
    (Plot.app (legal_cost z.toPlates J) (legal_auto s J)) a) (Plot.app (Plot.app (Swatch.legal_atP J) (legal_auto M J)) a)]

theorem mod_index (hs : z.Live s) (hm : z.Worn M) :
    z.d.Mod (z.index s M) := by
  have : z.d.Light z.primes := ⟨by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 := z.toParams
                                    let q3 := d q2
                                    let q4 := q2.toSettings
                                    have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                    let q7 := Tropic.Step.one q6
                                    have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Tropic.Step.two q6) (Scale.v q4.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q4))
                                    have q9 := Tropic.Step.cmp_link q6 (Scale.v q4.sharp) (Scale.v q4.G) q7 (@And.right _ _ (@Settings.on_sharp q4)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                    have q10 := @Iff.mp _ (¬Tropic.Cmp q6 (floorWide q2) (Scale.v q3) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                    have q11 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Scale.v q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Scale.v q3)) fun h => hnatCast
                                      (HFinset.card q4.primes)) }) 1 (Scale.v q3) 7 rfl rfl
                                    have q12 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Scale.v q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Scale.v q3)) fun h => hnatCast
                                      (HFinset.card q4.primes)) }) 2 (Tropic.Step.cost q6 (Scale.v q3)) 7 rfl rfl
                                    have q13 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Scale.v q4.u) (Scale.v q3))
                                    have q14 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q6) _ _ q11 _ _ q12 (Tropic.Step.cost_lb q6 (Scale.v q3)) (Tropic.Step.cmp_z _ _ _ _ q10) q13
                                    have q15 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ (@Tropic.Mag.rootMark q6 _))) _ q14
                                    have q16 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 7 rfl rfl))) _ q15
                                    have q17 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Scale.v q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Scale.v q3)) fun h => hnatCast
                                      (HFinset.card q4.primes)) }) 0 q7 7 rfl rfl
                                    have q18 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q4.u) (Scale.v q3) q7) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                                    have q19 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Scale.v q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Scale.v q3)) fun h => hnatCast
                                      (HFinset.card q4.primes)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                    have q20 := Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ q11 q18 q9 _ q16 q19
                                    have q21 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Scale.v q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Scale.v q3)) fun h => hnatCast
                                      (HFinset.card q4.primes)) }) 3 (hnatCast (HFinset.card q4.primes)) 7 rfl rfl
                                    have q23 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Scale.v q4.u) (Scale.v q3))
                                    have q25 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Scale.v q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Scale.v q3)) fun h => hnatCast
                                      (HFinset.card q4.primes)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                                    have q28 := fun (q1 : ¬Scale.Mod q3 (hnatCast (HFinset.card q4.primes))) => have q22 := (Tropic.Step.cmp_z q6 (Scale.v q3) (hnatCast (HFinset.card q4.primes)) q7 q1 :);
                                      have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ q17 (@Scale.light_mod _ _ _ (Settings.small q4)) q22 (Tropic.Mag.leftMark _ _ _ _ q23) :);
                                      have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ q21 q1 q9 _ q24 q25 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q20 q26) :)
                                    exact Classical.byContradiction q28)⟩
  exact budget_sumOn (hf := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_cost z.toPlates J) (legal_auto s J)) a) (Plot.app (Plot.app (Swatch.legal_atP J) (legal_auto M J)) a)) z.primes (f := fun p =>
    z.cost s p (M p)) (G := z.G)
    (fun p hp => z.mod_cost hs hp (hm p hp))

lemma coal_lt (p : HPrime) : z.u.Mod (z.coal p) := by
  by_cases h : z.Has p
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := z.toParams
     let q3 := q2.toSettings
     let q4 := q3.u
     let q5 := coal q2 p
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Tropic.Step.one q7
     have q9 := @Iff.mp _ (¬Tropic.Cmp q7 (Tropic.Step.two q7) (Scale.v q3.G) q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
     have q10 := Tropic.Step.cmp_link q7 (Scale.v q3.sharp) (Scale.v q3.G) q8 (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q9)
     have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q13 := Tropic.spot_intro q7 ({ base := 27, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q5) (Tropic.fork q7 2 (fun h => NF.rd q2.k) fun h => NF.diff q2.k p)) (Tropic.fork q7 5
       (Tropic.fork q7 4 (fun h => HPrime.log p) fun h => NF.diff q2.k p + HPrime.log p) (Tropic.fork q7 6 (fun h => 2 * (NF.diff q2.k p + HPrime.log p)) (Tropic.fork q7 7 (fun h => Tropic.Op.sub q7 q5 (2 * (NF.diff q2.k p + HPrime.log p)))
       fun h => Tropic.Op.sub q7 (NF.diff q2.k p) (NF.rd q2.k)))) }) 6 (2 * (NF.diff q2.k p + HPrime.log p)) 27 rfl rfl
     have q14 := Tropic.spot_intro q7 ({ base := 27, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q5) (Tropic.fork q7 2 (fun h => NF.rd q2.k) fun h => NF.diff q2.k p)) (Tropic.fork q7 5
       (Tropic.fork q7 4 (fun h => HPrime.log p) fun h => NF.diff q2.k p + HPrime.log p) (Tropic.fork q7 6 (fun h => 2 * (NF.diff q2.k p + HPrime.log p)) (Tropic.fork q7 7 (fun h => Tropic.Op.sub q7 q5 (2 * (NF.diff q2.k p + HPrime.log p)))
       fun h => Tropic.Op.sub q7 (NF.diff q2.k p) (NF.rd q2.k)))) }) 5 (NF.diff q2.k p + HPrime.log p) 27 rfl rfl
     have q15 := Tropic.Op.scaleMul q7 2 (NF.diff q2.k p + HPrime.log p) (2 * (NF.diff q2.k p + HPrime.log p)) 1 2 rfl (Tropic.Op.castRow q7 2)
     have q16 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q13 _ _ q14 _ _ q15)
     have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q7 _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 3 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 4 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 5 _ 27 rfl rfl) rfl) 2) _ q16
     have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 7 _ 27 rfl rfl) _ _ q13 q5 _ (@Tropic.spot_intro q7 _ 1 q5 27 rfl rfl) (@Tropic.Op.subRow q7 q5 _)) _ (@Tropic.Lin.rzTimes q7 _ _
       (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 8 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 2 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 3 _ 27 rfl rfl) (@Tropic.Op.subRow q7 _ _)) 2)
     have q19 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18)
     have q22 := Tropic.spot_intro q7 ({ base := 27, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q5) (Tropic.fork q7 2 (fun h => NF.rd q2.k) fun h => NF.diff q2.k p)) (Tropic.fork q7 5
       (Tropic.fork q7 4 (fun h => HPrime.log p) fun h => NF.diff q2.k p + HPrime.log p) (Tropic.fork q7 6 (fun h => 2 * (NF.diff q2.k p + HPrime.log p)) (Tropic.fork q7 7 (fun h => Tropic.Op.sub q7 q5 (2 * (NF.diff q2.k p + HPrime.log p)))
       fun h => Tropic.Op.sub q7 (NF.diff q2.k p) (NF.rd q2.k)))) }) 4 (HPrime.log p) 27 rfl rfl
     have q23 := Tropic.spot_intro q7 ({ base := 27, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q5) (Tropic.fork q7 2 (fun h => NF.rd q2.k) fun h => NF.diff q2.k p)) (Tropic.fork q7 5
       (Tropic.fork q7 4 (fun h => HPrime.log p) fun h => NF.diff q2.k p + HPrime.log p) (Tropic.fork q7 6 (fun h => 2 * (NF.diff q2.k p + HPrime.log p)) (Tropic.fork q7 7 (fun h => Tropic.Op.sub q7 q5 (2 * (NF.diff q2.k p + HPrime.log p)))
       fun h => Tropic.Op.sub q7 (NF.diff q2.k p) (NF.rd q2.k)))) }) 0 q8 27 rfl rfl
     have q25 := Tropic.spot_intro q7 ({ base := 27, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q5) (Tropic.fork q7 2 (fun h => NF.rd q2.k) fun h => NF.diff q2.k p)) (Tropic.fork q7 5
       (Tropic.fork q7 4 (fun h => HPrime.log p) fun h => NF.diff q2.k p + HPrime.log p) (Tropic.fork q7 6 (fun h => 2 * (NF.diff q2.k p + HPrime.log p)) (Tropic.fork q7 7 (fun h => Tropic.Op.sub q7 q5 (2 * (NF.diff q2.k p + HPrime.log p)))
       fun h => Tropic.Op.sub q7 (NF.diff q2.k p) (NF.rd q2.k)))) }) 1 q5 27 rfl rfl
     have q30 := Tropic.spot_intro q7 ({ base := 27, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q5) (Tropic.fork q7 2 (fun h => NF.rd q2.k) fun h => NF.diff q2.k p)) (Tropic.fork q7 5
       (Tropic.fork q7 4 (fun h => HPrime.log p) fun h => NF.diff q2.k p + HPrime.log p) (Tropic.fork q7 6 (fun h => 2 * (NF.diff q2.k p + HPrime.log p)) (Tropic.fork q7 7 (fun h => Tropic.Op.sub q7 q5 (2 * (NF.diff q2.k p + HPrime.log p)))
       fun h => Tropic.Op.sub q7 (NF.diff q2.k p) (NF.rd q2.k)))) }) 7 (Tropic.Op.sub q7 q5 (2 * (NF.diff q2.k p + HPrime.log p))) 27 rfl rfl
     have q31 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q5 (2 * (NF.diff q2.k p + HPrime.log p)))) (@Tropic.Op.leSub q7 q5 _) (@And.right _ _ (@coal_bounds q2 p))
     have q32 := Tropic.spot_intro q7 ({ base := 27, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q5) (Tropic.fork q7 2 (fun h => NF.rd q2.k) fun h => NF.diff q2.k p)) (Tropic.fork q7 5
       (Tropic.fork q7 4 (fun h => HPrime.log p) fun h => NF.diff q2.k p + HPrime.log p) (Tropic.fork q7 6 (fun h => 2 * (NF.diff q2.k p + HPrime.log p)) (Tropic.fork q7 7 (fun h => Tropic.Op.sub q7 q5 (2 * (NF.diff q2.k p + HPrime.log p)))
       fun h => Tropic.Op.sub q7 (NF.diff q2.k p) (NF.rd q2.k)))) }) 8 (Tropic.Op.sub q7 (NF.diff q2.k p) (NF.rd q2.k)) 27 rfl rfl
     have q33 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (NF.diff q2.k p) (NF.rd q2.k))) (@Tropic.Op.leSub q7 _ _) (diff_le q2 p)
     have q34 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q32 q33) 2
     have q35 := Tropic.spot_intro q7 ({ base := 27, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q5) (Tropic.fork q7 2 (fun h => NF.rd q2.k) fun h => NF.diff q2.k p)) (Tropic.fork q7 5
       (Tropic.fork q7 4 (fun h => HPrime.log p) fun h => NF.diff q2.k p + HPrime.log p) (Tropic.fork q7 6 (fun h => 2 * (NF.diff q2.k p + HPrime.log p)) (Tropic.fork q7 7 (fun h => Tropic.Op.sub q7 q5 (2 * (NF.diff q2.k p + HPrime.log p)))
       fun h => Tropic.Op.sub q7 (NF.diff q2.k p) (NF.rd q2.k)))) }) 2 (NF.rd q2.k) 27 rfl rfl
     have q47 := Tropic.checked q7 ({ base := 27, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q5) (Tropic.fork q7 2 (fun h => NF.rd q2.k) fun h => NF.diff q2.k p)) (Tropic.fork q7 5 (Tropic.fork q7 4
       (fun h => HPrime.log p) fun h => NF.diff q2.k p + HPrime.log p) (Tropic.fork q7 6 (fun h => 2 * (NF.diff q2.k p + HPrime.log p)) (Tropic.fork q7 7 (fun h => Tropic.Op.sub q7 q5 (2 * (NF.diff q2.k p + HPrime.log p))) fun h =>
       Tropic.Op.sub q7 (NF.diff q2.k p) (NF.rd q2.k)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))))) 27 rfl rfl
     have q49 := fun (q1 : ¬Scale.Mod q4 q5) => have q28 := (fun (q20 : Tropic.Promo q7 true q5 (HPrime.log p)) => have q21 := (Tropic.Step.cmp_link _ (Tropic.Step.two q7) _ _ (Tropic.Step.promo_cmp _ _ _ _ q20)
       (@Tropic.Step.cmp_z q7 _ q5 q8 q1) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ q23 (Tropic.Op.impApp _ _ (Settings.on_p q3 p) h) q21 (Tropic.Mag.rootMark q7 (Scale.v q4)) :); have q26 := (Tropic.Mag.weak _ _ _
       (Tropic.Step.two q7) _ _ q25 _ _ q22 (Tropic.Step.promo_cmp _ _ _ _ q20) (Tropic.Step.cmp_z q7 (Scale.v q4) q5 q8 q1) (Tropic.Mag.twoMark q7 (Scale.v q4)) :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q7 _ 0 q8 27 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 1 q5 27 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q24 _ q26) (@Tropic.checked q7 _ _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q27 :) :);
       have q29 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q22 q28) 2 :); have q41 := (fun (q39 : Tropic.Good q7 true true q5) =>
       have q40 := (Tropic.Step.sign_zero q7 q5 (@And.left _ _ (@coal_bounds q2 p)) q39 :); (Tropic.Step.cmp_z q7 (Scale.v q4) q5 q8 q1 q40 :) :); have q43 := (fun (q11 : ¬Tropic.Cmp q7 (Tropic.Step.two q7) q5 (NF.rd q2.k)) =>
       have q36 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q35 q11) 2 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 27 7))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q30 q31) _ (Tropic.Lin.plus _ _ _ _ _ q36 _ q34) :); have q38 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q19 _ q29) _ q37 :); (Tropic.Lin.finish q7
       ({ base := 27, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q5) (Tropic.fork q7 2 (fun h => NF.rd q2.k) fun h => NF.diff q2.k p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => HPrime.log p)
       fun h => NF.diff q2.k p + HPrime.log p) (Tropic.fork q7 6 (fun h => 2 * (NF.diff q2.k p + HPrime.log p)) (Tropic.fork q7 7 (fun h => Tropic.Op.sub q7 q5 (2 * (NF.diff q2.k p + HPrime.log p))) fun h => Tropic.Op.sub q7
       (NF.diff q2.k p) (NF.rd q2.k)))) }) true q5 true (Tropic.Pack.spot (Nat.pow 27 1)) (@Tropic.spot_intro q7 _ 1 q5 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 27 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 5)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 27 3)))) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 27 2))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) 2)))) q38 0 (@Tropic.checked q7 _ _ 27 rfl rfl) q41 :) :); have q44 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q43) (Tropic.Step.cmp_z q7 (Scale.v q4) q5 q8 q1) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ q23 (mod_rd q2) q44 (Tropic.Mag.rootMark q7 (Scale.v q4)) :);
       have q46 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.weak q7 _ _ _ q5 _ q25 _ _ q35 (Classical.byContradiction q43) (Tropic.Step.cmp_z q7 (Scale.v q4) q5 q8 q1) (Tropic.Mag.twoMark q7 (Scale.v q4))) :);
       have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ q25 q1 q10 _ q46 q47 :); (Tropic.Mag.finish _ _ q48 :)
     exact Classical.byContradiction q49)
  · have a : z.k.diff p = 0 := z.k.diff_zero (mt (z.fits.ram p) h)
    have b : z.coal p = 0 := by (suffices q0 : ∀ (capture : StationField), ∀ (x6 : Nat.Primes), (@Eq ℝ (@diffLog capture.K _ (NF.diff._proof_1 ⟨⟨PUnit.unit, capture⟩, x6⟩) x6) 0) → @Eq ℝ (@ite ℝ (@Eq ℝ (@diffLog capture.K _ (coal._proof_1
                                   ⟨⟨PUnit.unit, capture⟩, x6⟩) x6) 0) _ 0 (@HMul.hMul ℝ ℝ ℝ _ (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ coal._proof_2)) (@HAdd.hAdd ℝ ℝ ℝ _ (@diffLog capture.K _ (coal._proof_1
                                   ⟨⟨PUnit.unit, capture⟩, x6⟩) x6) (Real.log (Nat.cast x6.val))))) 0 from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    let q4 := z.toParams
                                    let q5 := q4.k
                                    have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                      (fixed StationField) _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q20 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ =>
                                      Nat.Primes) hPrimes _ p _ q6 q8 q7 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.diff._proof_2 q5 p) _ q9 :); have q11 := (Transfer.tr_eq _ _ (NF.diff q5 p) _ _ _ q10
                                      (@Transfer.tr_std q1 ℝ 0) :); have q19 := (fun (q12 : Reidx q1) (q13 : ∀ (i : ShelfModel.Sample), diffLog (q2 (q12.run i)).K (q6 (q12.run i)) = 0) => have q14 := (Transfer.Prog.rep_read _ _ _ _ _
                                      (coal._proof_3 q4 p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q12))
                                      (@Rep.reidx q1 _ _ p q6 q7 q12)) :); have q15 := (Transfer.tr_eq _ _ (coal q4 p) _ _ _ q14 (@Transfer.tr_std q12.stage ℝ 0) :); have q17 := (fun (q16 : ShelfModel.Sample) => q0 _ _ (q13 q16) :);
                                      (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q15 q17) :) :); (Transfer.dischargeProof _ _ _ a _ q11 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q20 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q22 :)
                                    exact Transfer.doneClose _ _ q24); clear p h a; intro capture p a); rw [if_pos a]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := z.toParams
     let q3 := q2.u
     let q4 := coal q2 p
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     have q8 := fun (q5 : ¬Tropic.Cmp q7 (Scale.v q3) q4 (Tropic.Step.one q7)) => Tropic.Step.cmp_z _ _ _ _ q5 b
     have q9 := fun (q1 : ¬Scale.Mod q3 q4) => q1 (Classical.byContradiction q8)
     exact Classical.byContradiction q9)

def ash := 2 * hsumOn z.primes z.coal

theorem ash_bounds : 0 ≤ z.ash ∧ z.u.Mod z.ash := by
  have a : z.u.Mod (hsumOn z.primes z.coal) := by
    apply heval_mod
    · exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℝ) (fun ρ => if diffLog ρ.1.2.K ρ.2 = 0 then 0 else 2 * (diffLog ρ.1.2.K ρ.2 + Real.log ↑↑ρ.2))
        (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.toAmbient.1) J) a)
    · exact fun p _ => z.coal_lt p
  have b : 0 ≤ hsumOn z.primes z.coal := by
    unfold hsumOn
    rw [← heval_zero (μ := HMeasure.count z.primes)]
    exact heval_mono _ (by exact fun I => plot_fun fun J r x a => legal_auto 0 J) (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℝ) (fun ρ =>
                                                                                        if diffLog ρ.1.2.K ρ.2 = 0 then 0 else 2 * (diffLog ρ.1.2.K ρ.2 + Real.log ↑↑ρ.2)) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField) (fun ρ =>
      Nat.Primes) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.toAmbient.1) J) a)) (fun p => (z.coal_bounds p).1)
  unfold ash; (set_option backward.isDefEq.respectTransparency false in
               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
               let q3 := z.toParams
               let q4 := q3.toSettings
               let q5 := hsumOn q4.primes (coal q3)
               let q6 := 2 * q5
               let q7 := q4.u
               have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
               let q10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
               let q11 := Tropic.Step.one q10
               have q13 := Tropic.Op.scaleMul q10 2 q5 q6 1 2 rfl (Tropic.Op.castRow q10 2)
               let q14 : (Tropic.Basis q10) := { base := 7, env := Tropic.fork q10 0 (fun h => q11) (Tropic.fork q10 1 (fun h => q6) fun h => q5) }
               have q15 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q10 q14 1 q6 7 rfl rfl) _ _ (Tropic.spot_intro q10 q14 2 q5 7 rfl rfl) _ _ q13
               have q16 := Tropic.Lin.ofGood _ _ true q6 false _ _ (Tropic.spot_intro q10 q14 2 q5 7 rfl rfl) b
               have q17 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 2)) q16 2
               have q18 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q15) _ q17
               have q20 := fun (q12 : ¬Tropic.Good q10 true false q6) => Tropic.Lin.finish q10 q14 true q6 false (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q10 _ 1 q6 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 2)) 2))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 2)) 2)) q18 0
                 (@Tropic.checked q10 q14 _ 7 rfl rfl) q12
               have q23 := @Iff.mp _ (¬Tropic.Cmp q10 (Tropic.Step.two q10) (Scale.v q4.G) q11) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q4))
               have q24 := Tropic.Step.cmp_link q10 (Scale.v q4.sharp) (Scale.v q4.G) q11 (@And.right _ _ (@Settings.on_sharp q4)) (Tropic.Step.cmp_z _ _ _ _ q23)
               have q32 := Tropic.checked q10 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                 (Nat.pow 7 2)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) 2)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) 1))) 7 rfl rfl
               have q39 := fun (q1 : ¬(0 ≤ q6 ∧ Scale.Mod q7 q6)) => have q22 := (fun (q8 : Tropic.Cmp q10 (Scale.v q7) q6 q11) => have q21 := (@And.intro (0 ≤ q6) (Scale.Mod q7 q6) (Classical.byContradiction q20) q8 :); (q1 q21 :) :);
                 have q28 := (fun (q26 : Tropic.Good q10 true true q6) => have q27 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q20) q26 :); (Tropic.Step.cmp_z _ _ _ _ q22 q27 :) :); have q34 := (fun (q25 : ¬Tropic.Cmp q10
                 (Tropic.Step.two q10) q6 q5) => have q29 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q14 2 q5 7 rfl rfl) q25 :); have q30 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 7 2))) q29 2 :); have q31 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q14 _ q6 _ (@Tropic.Lin.rzNeg q10 q14 _ q15)) _ q30 :); (Tropic.Lin.finish q10 q14 true q6 true (Tropic.Pack.spot (Nat.pow 7 1))
                 (Tropic.spot_intro q10 q14 1 q6 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                 (Nat.pow 7 2)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) 2)) q31 0 q32 q28 :) :); have q35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34)
                 (@Tropic.Step.cmp_z q10 _ q6 q11 q22) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q14 2 q5 7 rfl rfl) _ _ (Tropic.spot_intro q10 q14 0 q11 7 rfl rfl) a q35 (@Tropic.Mag.rootMark q10 _) :);
                 have q37 := (Tropic.Mag.plus _ _ _ _ q36 _ (@Tropic.Mag.weak q10 q14 _ _ q6 _ (Tropic.spot_intro q10 q14 1 q6 7 rfl rfl) q5 _ (Tropic.spot_intro q10 q14 2 q5 7 rfl rfl) (Classical.byContradiction q34)
                 (@Tropic.Step.cmp_z q10 _ q6 q11 q22) (@Tropic.Mag.twoMark q10 _)) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q6 7 rfl rfl) q22 q24 _ q37
                 (@Tropic.checked q10 q14 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q38 :)
               exact Classical.byContradiction q39)

set_option maxHeartbeats 4000000 in
theorem index_sep (hs : z.Live s) :
    z.index s .sep ≤ z.G.res (s.t * s.nu * z.ash / 2) := by
  have : Legal (fun p => z.G.res (z.coal p)) :=
    Scale.legal_res_of_mod (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℝ) (fun ρ =>
                                 if diffLog ρ.1.2.K ρ.2 = 0 then 0 else 2 * (diffLog ρ.1.2.K ρ.2 + Real.log ↑↑ρ.2)) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) (legal_auto
      (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.toAmbient.1) J) a)) (
                                       fun p => by (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 := z.toParams
                                                    let q3 := q2.toSettings
                                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                    let q6 := Tropic.Step.one q5
                                                    have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (d q2)) q3.bar q6) (@Iff.refl _) (@And.right _ _ (@gaps_d q2))
                                                    let q8 := Scale.v q3.r
                                                    have q9 := Tropic.Step.cmp_link q5 q8 q3.bar q6 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                    let q10 := Scale.v q3.u
                                                    let q11 := slotCap q2
                                                    let q12 := floorWide q2
                                                    have q13 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v (d q2)) q8)
                                                      (Scale.v q3.h)) (Scale.v q3.G)) q10) q11) q12)
                                                    have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13)
                                                    have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                                                    have q16 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                                                    have q17 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3.bar) fun h => Scale.v q3.h))
                                                                                          (Tropic.fork q5 3 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4 (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q5
                                                                                          (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => coal q2 p) (Tropic.fork q5 7 (fun h => q11) fun h => Tropic.Step.cost q5 q11))
                                                      (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q12) fun h => Tropic.Step.cost q5 q12) (Tropic.fork q5 11 (fun h => Scale.v (d q2)) fun h => Tropic.Step.cost q5 (Scale.v
                                                      (d q2))))) }) 1 q3.bar 7 rfl rfl
                                                    have q18 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3.bar) fun h => Scale.v q3.h))
                                                                                          (Tropic.fork q5 3 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4 (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q5
                                                                                          (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => coal q2 p) (Tropic.fork q5 7 (fun h => q11) fun h => Tropic.Step.cost q5 q11))
                                                      (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q12) fun h => Tropic.Step.cost q5 q12) (Tropic.fork q5 11 (fun h => Scale.v (d q2)) fun h => Tropic.Step.cost q5 (Scale.v
                                                      (d q2))))) }) 0 q6 7 rfl rfl
                                                    have q19 := Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q18 (And.right (Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q7) q16
                                                    have q20 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                      (@gaps_d q2))) q9 _ q19 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                                    have q21 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                    have q22 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (Scale.v q3.h) q6) (@Iff.refl _) (And.left (And.right q21))
                                                    have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q18)) _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.marked q5 _ _ _ _
                                                      (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q15)) _ (@Tropic.Mag.weak q5 _ _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) _ _
                                                      (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) (@Tropic.Step.cost_lb q5 _) (@Tropic.Step.cmp_z q5 q8 _ q6 q22) (@Tropic.Mag.twoMark q5 _)))
                                                    have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q22 q9 _ q23 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                                    let q25 := Tropic.Step.two q5
                                                    have q26 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3.bar) fun h => Scale.v q3.h))
                                                                                          (Tropic.fork q5 3 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4 (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q5
                                                                                          (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => coal q2 p) (Tropic.fork q5 7 (fun h => q11) fun h => Tropic.Step.cost q5 q11))
                                                      (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q12) fun h => Tropic.Step.cost q5 q12) (Tropic.fork q5 11 (fun h => Scale.v (d q2)) fun h => Tropic.Step.cost q5 (Scale.v (d q2))))) }) 4
                                                      (Scale.v q3.G) 7 rfl rfl
                                                    have q27 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3.bar) fun h => Scale.v q3.h))
                                                                                          (Tropic.fork q5 3 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4 (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q5
                                                                                          (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => coal q2 p) (Tropic.fork q5 7 (fun h => q11) fun h => Tropic.Step.cost q5 q11))
                                                      (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q12) fun h => Tropic.Step.cost q5 q12) (Tropic.fork q5 11 (fun h => Scale.v (d q2)) fun h => Tropic.Step.cost q5 (Scale.v (d q2))))) }) 5
                                                      (Tropic.Step.cost q5 (Scale.v q3.G)) 7 rfl rfl
                                                    have q28 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q3.h) (Scale.v q3.G) q6) (@Iff.refl _) (@And.right _ _ (And.right q21))
                                                    have q29 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v (d q2)) q8)
                                                      (Scale.v q3.h)) (Scale.v q3.G)) q10) q11) q12)
                                                    have q30 := Tropic.Mag.weak _ _ _ q25 _ _ q26 _ _ q27 (Tropic.Step.cost_lb q5 (Scale.v q3.G)) (Tropic.Step.cmp_z _ _ _ _ q28) q29
                                                    have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14))) _ q30
                                                    have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q18)) _ q31
                                                    have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q5 _ 4 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q21))) q9 _ q32
                                                      (@Tropic.checked q5 _ _ 7 rfl rfl)
                                                    have q34 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q20 q24) q33
                                                    have q36 := @Iff.mp _ (¬Tropic.Cmp q5 q10 q11 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                    have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q18)) _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.marked q5 _ _ q11 _
                                                      (@Tropic.spot_intro q5 _ 8 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q11 (Tropic.Mag.leftMark _ _ _ _ q13))) _ (@Tropic.Mag.weak q5 _ _ q25 q11 _
                                                      (@Tropic.spot_intro q5 _ 7 q11 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 8 _ 7 rfl rfl) (@Tropic.Step.cost_lb q5 q11) (@Tropic.Step.cmp_z q5 q10 q11 q6 q36) q29))
                                                    have q38 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q5 _ 7 q11 7 rfl rfl) q36 q9 _ q37 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                                    have q39 := @Iff.mp _ (¬Tropic.Cmp q5 q11 q12 q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                    have q40 := @Iff.mp _ (¬Tropic.Cmp q5 q10 q12 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                    have q41 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3.bar) fun h => Scale.v q3.h))
                                                                                          (Tropic.fork q5 3 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4 (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q5
                                                                                          (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => coal q2 p) (Tropic.fork q5 7 (fun h => q11) fun h => Tropic.Step.cost q5 q11))
                                                      (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q12) fun h => Tropic.Step.cost q5 q12) (Tropic.fork q5 11 (fun h => Scale.v (d q2)) fun h => Tropic.Step.cost q5 (Scale.v
                                                      (d q2))))) }) 9 q12 7 rfl rfl
                                                    have q42 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3.bar) fun h => Scale.v q3.h))
                                                                                          (Tropic.fork q5 3 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4 (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q5
                                                                                          (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => coal q2 p) (Tropic.fork q5 7 (fun h => q11) fun h => Tropic.Step.cost q5 q11))
                                                      (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q12) fun h => Tropic.Step.cost q5 q12) (Tropic.fork q5 11 (fun h => Scale.v (d q2)) fun h => Tropic.Step.cost q5 (Scale.v (d q2))))) }) 10
                                                      (Tropic.Step.cost q5 q12) 7 rfl rfl
                                                    have q43 := Tropic.Mag.weak _ _ _ q25 _ _ q41 _ _ q42 (Tropic.Step.cost_lb q5 q12) (Tropic.Step.cmp_z _ _ _ _ q40) q29
                                                    have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q12 _ (@Tropic.spot_intro q5 _ 10 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q12 q13)) _ q43
                                                    have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q18)) _ q44
                                                    have q46 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q5 _ 9 q12 7 rfl rfl) q39 q9 _ q45 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                                    have q48 := @Iff.mp _ (¬Tropic.Cmp q5 q12 (Scale.v (d q2)) q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                    have q49 := @Iff.mp _ (¬Tropic.Cmp q5 q10 (Scale.v (d q2)) q6) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                                                    have q50 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3.bar) fun h => Scale.v q3.h))
                                                                                          (Tropic.fork q5 3 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4 (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q5
                                                                                          (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => coal q2 p) (Tropic.fork q5 7 (fun h => q11) fun h => Tropic.Step.cost q5 q11))
                                                      (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q12) fun h => Tropic.Step.cost q5 q12) (Tropic.fork q5 11 (fun h => Scale.v (d q2)) fun h => Tropic.Step.cost q5 (Scale.v (d q2))))) }) 11
                                                      (Scale.v (d q2)) 7 rfl rfl
                                                    have q51 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3.bar) fun h => Scale.v q3.h))
                                                                                          (Tropic.fork q5 3 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4 (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q5
                                                                                          (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => coal q2 p) (Tropic.fork q5 7 (fun h => q11) fun h => Tropic.Step.cost q5 q11))
                                                      (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q12) fun h => Tropic.Step.cost q5 q12) (Tropic.fork q5 11 (fun h => Scale.v (d q2)) fun h => Tropic.Step.cost q5 (Scale.v (d q2))))) }) 12
                                                      (Tropic.Step.cost q5 (Scale.v (d q2))) 7 rfl rfl
                                                    have q52 := Tropic.Mag.weak _ _ _ q25 _ _ q50 _ _ q51 (Tropic.Step.cost_lb q5 (Scale.v (d q2))) (Tropic.Step.cmp_z _ _ _ _ q49) q29
                                                    have q53 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 12 _ 7 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ q8 (Tropic.Mag.leftMark _ _ _ _ q15))) _ q52
                                                    have q54 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q18)) _ q53
                                                    have q55 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q5 _ 11 _ 7 rfl rfl) q48 q9 _ q54 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                                    have q57 := fun (q1 : ¬Scale.Mod q3.G (coal q2 p)) => have q35 := (Tropic.Mag.joinOut _ _ _ _ q34 (@Tropic.Mag.forceOut q5 _ _ _ q6 _ q18 _ _
                                                      (@Tropic.spot_intro q5 _ 6 _ 7 rfl rfl) q1 q9 _ (@Tropic.Mag.weak q5 _ _ q10 _ _ (@Tropic.spot_intro q5 _ 6 _ 7 rfl rfl) q6 _ q18 (@coal_lt z p) (@Tropic.Step.cmp_z q5 _ _ q6 q1)
                                                      (@Tropic.Mag.rightMark q5 _ _ q10 q14)) (@Tropic.checked q5 _ _ 7 rfl rfl)) :); have q47 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q35 q38) q46 :);
                                                      (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q47 q55) :)
                                                    exact Classical.byContradiction q57))
  have m := z.ash_bounds
  unfold ash at m ⊢
  rw [show s.t*s.nu*(2*hsumOn z.primes z.coal)/2=s.t*s.nu*hsumOn z.primes z.coal from by ring]
  rw [Scale.res_mul, ← Scale.sumOn_res, ← Scale.sumOn_mul (G := z.G) z.primes]
  · refine Scale.sumOn_mono (G := z.G) z.primes (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_cost z.toPlates J) (legal_auto s J)) a) (Plot.app (Plot.app (Swatch.legal_atP J) (legal_auto Swatch.sep J)) a))
      (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_mul J) (legal_auto (Scale.res z.G (Slot.t s * Slot.nu s)) J)) (Plot.app (this J) a)) fun p hp => ?_
    rw [Swatch.sep_at, ← Scale.res_mul (by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 := z.toParams
                                            let q3 := q2.toSettings
                                            let q4 := q3.G
                                            have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                            let q7 := Scale.v (d q2)
                                            let q8 := Tropic.Step.one q6
                                            have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q3.bar q8) (@Iff.refl _) (@And.right _ _ (@gaps_d q2))
                                            let q10 := Scale.v q3.r
                                            have q11 := Tropic.Step.cmp_link q6 q10 q3.bar q8 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                            let q13 := Tropic.Step.zero q6
                                            have q15 := fun (q12 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q13 (Slot.t s)) (Slot.t_pos s)
                                              (Tropic.Step.of_zero q6 (Slot.t s) true q12)
                                            let q17 := HB.ell (Slot.I s)
                                            have q19 := fun (q16 : Tropic.Good q6 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q6 true true q17) (Tropic.Op.ltNot q6 q13 q17) (HB.ell_pos (Slot.I s))
                                              (Tropic.Step.of_zero q6 q17 true q16)
                                            let q20 := Slot.t s * Slot.ell s
                                            have q21 := Tropic.Step.prod_nz q6 (Slot.t s) q17 q20 rfl q15 q19
                                            let q22 := (Slot.a s)⁻¹
                                            let q23 := Slot.mu s / Slot.a s
                                            let q24 := slotCap q2
                                            let q25 := Tropic.Op.sub q6 (Slot.nu s) q23
                                            let q26 := floorWide q2
                                            let q27 := Scale.v q3.h
                                            let q28 := Scale.v q4
                                            have q29 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                            let q30 := HB.b (Slot.I s)
                                            let q31 := HB.a (Slot.I s)
                                            let q32 : (Tropic.Basis q6) := { base := 35, env := Tropic.fork q6 17 (Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => Slot.t s * Slot.nu s)
                                                                               (Tropic.fork q6 2 (fun h => Slot.t s) fun h => Slot.nu s)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q17) fun h => q20) (Tropic.fork q6 6 (fun h => q22)
                                                                               (Tropic.fork q6 7 (fun h => q23) fun h => Tropic.Step.cost q6 q24)))) (Tropic.fork q6 12 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q24) fun h => Scale.v
                                                                               (Scale.of 2 Scale.instBot._proof_1)) (Tropic.fork q6 11 (fun h => q25) fun h => q26)) (Tropic.fork q6 14 (Tropic.fork q6 13 (fun h => Tropic.Step.cost q6 q26)
                                                                               fun h => q7) (Tropic.fork q6 15 (fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 16 (fun h => q3.bar) fun h => q27))))) (Tropic.fork q6 26 (Tropic.fork q6 21
                                              (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Tropic.Step.cost q6 q27) fun h => q28) (Tropic.fork q6 20 (fun h => Tropic.Step.cost q6 q28) fun h => 2)) (Tropic.fork q6 23 (Tropic.fork q6 22
                                              (fun h => Tropic.Op.sub q6 q8 q17) fun h => Tropic.Op.sub q6 (Scale.v ⊥) 2) (Tropic.fork q6 24 (fun h => Scale.v ⊥) (Tropic.fork q6 25 (fun h => Tropic.Op.sub q6 (Scale.v ⊥) (Scale.v
                                              (Scale.of 2 Scale.instBot._proof_1))) fun h => Tropic.Op.sub q6 (Slot.t s) q24)))) (Tropic.fork q6 30 (Tropic.fork q6 28 (Tropic.fork q6 27 (fun h => Tropic.Op.sub q6 q22 q24) fun h =>
                                              Tropic.Step.cost q6 q10) (Tropic.fork q6 29 (fun h => q10) fun h => Tropic.Op.sub q6 2 q10)) (Tropic.fork q6 32 (Tropic.fork q6 31 (fun h => Tropic.Op.sub q6 (Slot.mu s / Slot.b s) (Slot.nu s))
                                              fun h => Slot.mu s / Slot.b s) (Tropic.fork q6 33 (fun h => Tropic.Op.sub q6 q30 q31) (Tropic.fork q6 34 (fun h => q31) fun h => q30))))) }
                                            have q33 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q32 2 (Slot.t s) 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 4 q17 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 5 q20 35 rfl rfl) (@Eq.refl
                                              (NSA.Obj.El (fixed ℝ)) q20) q21
                                            let q34 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q28 q24) q26) q7) q10) q27
                                            have q35 := Tropic.spot_intro q6 q32 3 (Slot.nu s) 35 rfl rfl
                                            have q36 := Tropic.spot_intro q6 q32 1 (Slot.t s * Slot.nu s) 35 rfl rfl
                                            have q42 := fun (q40 : Tropic.Good q6 false false q22) => @Iff.mp (0 < q31) (¬Tropic.Good q6 true true q31) (Tropic.Op.ltNot q6 q13 q31) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                              (@Tropic.Step.inv_good q6 q31 q22 rfl _ _) (@Tropic.Step.of_zero q6 q22 _ q40))
                                            have q43 := Tropic.Step.prod_nz q6 q20 q22 q23 (Tropic.Op.divRow q6 q20 q31) q21 q42
                                            have q44 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q32 5 q20 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 6 q22 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 7 q23 35 rfl rfl)
                                              (Tropic.Op.divRow q6 q20 q31) q43
                                            have q45 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 q34 _ q10 (@Tropic.Mag.leftMark q6 q34 _ q27 (@Tropic.Mag.rootMark q6 q34)))
                                            have q46 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q45)
                                            have q47 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q32 8 _ 35 rfl rfl) q46
                                            let q48 := Scale.v q3.u
                                            have q49 := @Iff.mp _ (¬Tropic.Cmp q6 q48 q24 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                            let q50 := Tropic.Step.two q6
                                            have q51 := Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q6 q32 9 q24 35 rfl rfl) _ _ (@Tropic.spot_intro q6 q32 8 _ 35 rfl rfl) (Tropic.Step.cost_lb q6 q24) (Tropic.Step.cmp_z _ _ _ _ q49)
                                              (Tropic.Mag.twoMark q6 q34)
                                            have q52 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q47 3) _ (Tropic.Mag.times _ _ _ _ q51 3)
                                            have q53 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q44) _ q52
                                            have q54 := Tropic.spot_intro q6 q32 10 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 35 rfl rfl
                                            have q56 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q32 21 2 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 0 q8 35 rfl rfl) _ _ (Tropic.Op.castRow q6 2)
                                            have q57 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q32 _ (@Tropic.Lin.radd q6 q32 _ _ (@Tropic.spot_intro q6 q32 22 _ 35 rfl rfl) q17 _ (Tropic.spot_intro q6 q32 4 q17 35 rfl rfl) q8 _
                                              (Tropic.spot_intro q6 q32 0 q8 35 rfl rfl) (@Tropic.Op.subRow q6 q8 q17))) 2
                                            have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q32 _ (@Tropic.Lin.radd q6 q32 _ _ (@Tropic.spot_intro q6 q32 23 _ 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 21 2 35 rfl rfl) _ _
                                              (@Tropic.spot_intro q6 q32 24 _ 35 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.radd q6 q32 _ _ (@Tropic.spot_intro q6 q32 25 _ 35 rfl rfl) _ _ q54 _ _
                                              (@Tropic.spot_intro q6 q32 24 _ 35 rfl rfl) (@Tropic.Op.subRow q6 _ _))
                                            have q59 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q56 _ q57) _ q58
                                            have q62 := fun (q60 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q8 q17)) => @Iff.mp (q17 < 1) _ (Tropic.Op.ltNot q6 q17 q8) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q8 q17)
                                              (@Tropic.Step.sign_cover q6 _ q60))
                                            have q63 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q6 q32 22 _ 35 rfl rfl) (Classical.byContradiction q62)
                                            have q64 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 22)) q63 2
                                            have q65 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q59) _ q64
                                            have q66 := Tropic.spot_intro q6 q32 23 (Tropic.Op.sub q6 (Scale.v ⊥) 2) 35 rfl rfl
                                            have q67 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ _) Scale.v_bot)
                                            have q68 := Tropic.spot_intro q6 q32 25 (Tropic.Op.sub q6 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 35 rfl rfl
                                            have q69 := Tropic.Op.eqSub q6 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
                                            have q70 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) q69 rfl
                                            have q71 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ q68 (Tropic.Step.of_zero _ _ true q70)
                                            have q75 := fun (q55 : ¬Tropic.Promo q6 true q17 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))
                                              (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q54 q55) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 25))) q71 :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 23))
                                              (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q66 q67) _ q72 :); (Tropic.Lin.finish q6 q32 true q17 true (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.spot_intro q6 q32 4 q17 35 rfl rfl) (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 21)) 1)
                                                                                                       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 22)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                       (Nat.pow 35 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23))
                                                                                                       (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.spot (Nat.pow 35 25)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24))))))
                                                                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 22)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 25))))))
                                                                                                       (Tropic.Lin.plus _ _ _ _ _ q65 _ q73) 1 (@Tropic.checked q6 q32 _ 35 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q13 q17) (HB.ell_pos
                                              (Slot.I s))) :)
                                            have q76 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q75)
                                            have q77 := Tropic.Mag.weak _ _ _ q50 _ _ q54 _ _ (Tropic.spot_intro q6 q32 0 q8 35 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q50 _ _ q76 q19)
                                              (Tropic.Mag.twoMark q6 q34)
                                            have q78 := Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q6 q32 4 q17 35 rfl rfl) _ _ q54 q76 q19 (Tropic.Mag.twoMark q6 q34)
                                            have q80 := Tropic.Lin.ofZero _ _ false (Slot.nu s) _ (@Tropic.Lin.rzNeg q6 q32 _ (@Tropic.Lin.radd q6 q32 q25 _ (Tropic.spot_intro q6 q32 11 q25 35 rfl rfl) q23 _
                                              (Tropic.spot_intro q6 q32 7 q23 35 rfl rfl) _ _ q35 (@Tropic.Op.subRow q6 _ q23)))
                                            have q83 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q32 28 _ 35 rfl rfl) (@Tropic.Mag.rightMark q6 q34 _ q10 (@Tropic.Mag.leftMark q6 q34 _ q27 (@Tropic.Mag.rootMark q6 q34)))
                                            have q85 := Tropic.Lin.rzPlus _ _ _ q56 _ (@Tropic.Lin.rzPlus q6 q32 _ q57 _ (@Tropic.Lin.radd q6 q32 _ _ (@Tropic.spot_intro q6 q32 30 _ 35 rfl rfl) q10 _
                                              (Tropic.spot_intro q6 q32 29 q10 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 21 2 35 rfl rfl) (@Tropic.Op.subRow q6 _ q10)))
                                            have q88 := Tropic.spot_intro q6 q32 30 (Tropic.Op.sub q6 2 q10) 35 rfl rfl
                                            have q89 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 q10)) (Tropic.Op.leSub q6 2 q10) (@Scale.two_le _)
                                            have q90 := Tropic.Lin.plus _ _ _ _ _ q64 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 30))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q88 q89)
                                            have q92 := fun (q84 : ¬Tropic.Promo q6 true q17 q10) => have q86 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q32 29 q10 35 rfl rfl) q84 :); have q87 := (Tropic.Lin.plus _ _ _ _ _
                                              (Tropic.Lin.ofZero _ _ true q17 _ q85) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29))) q86 :);
                                              (Tropic.Lin.finish q6 q32 true q17 true (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.spot_intro q6 q32 4 q17 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 22)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))))) 2) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 30)) (Tropic.Pack.spot (Nat.pow 35 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 35 29)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 22)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 30))))) (Tropic.Lin.plus _ _ _ _ _ q87 _ q90) 1
                                                 (@Tropic.checked q6 q32 _ 35 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q13 q17) (HB.ell_pos (Slot.I s))) :)
                                            have q93 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q92)
                                            have q94 := Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q6 q32 29 q10 35 rfl rfl) _ _ (@Tropic.spot_intro q6 q32 28 _ 35 rfl rfl) (Tropic.Step.cost_lb q6 q10)
                                              (Tropic.Step.cmp_link _ q50 _ _ q93 q19) (Tropic.Mag.twoMark q6 q34)
                                            have q95 := Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q6 q32 4 q17 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 29 q10 35 rfl rfl) q93 q19 (Tropic.Mag.twoMark q6 q34)
                                            have q96 := Tropic.Mag.plus _ _ _ _ q83 _ (Tropic.Mag.plus _ _ _ _ q94 _ q95)
                                            have q104 := Tropic.spot_intro q6 q32 26 (Tropic.Op.sub q6 (Slot.t s) q24) 35 rfl rfl
                                            have q105 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.t s) q24)) (Tropic.Op.leSub q6 (Slot.t s) q24) (@And.right _ _ (@And.right _ _ hs))
                                            have q106 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q104 q105
                                            have q110 := fun (q102 : ¬Tropic.Promo q6 true (Slot.t s) q24) => have q103 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q32 9 q24 35 rfl rfl) q102 :);
                                              have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) q103 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 26))) q106 :);
                                              have q108 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q32 _ _ _ (@Tropic.Lin.radd q6 q32 _ _ (@Tropic.spot_intro q6 q32 26 _ 35 rfl rfl) q24 _
                                              (Tropic.spot_intro q6 q32 9 q24 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 2 (Slot.t s) 35 rfl rfl) (@Tropic.Op.subRow q6 _ q24))) _ q107 :);
                                              (Tropic.Lin.finish q6 q32 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q6 q32 2 (Slot.t s) 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 35 26)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 26))))) q108 0 (@Tropic.checked q6 q32 _ 35 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q13 (Slot.t s)) (Slot.t_pos s)) :)
                                            have q111 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q110)
                                            have q112 := Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q6 q32 2 (Slot.t s) 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 9 q24 35 rfl rfl) q111 q15 (Tropic.Mag.twoMark q6 q34)
                                            have q115 := Tropic.spot_intro q6 q32 27 (Tropic.Op.sub q6 q22 q24) 35 rfl rfl
                                            have q116 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q22 q24)) (Tropic.Op.leSub q6 q22 q24) (@And.left _ _ (@And.right _ _ hs))
                                            have q121 := fun (q119 : Tropic.Good q6 true true q22) => @Iff.mp (0 < q31) (¬Tropic.Good q6 true true q31) (Tropic.Op.ltNot q6 q13 q31) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                              (@Tropic.Step.inv_good q6 q31 q22 rfl _ _) q119)
                                            have q123 := fun (q113 : ¬Tropic.Cmp q6 q50 q22 q24) => have q114 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q32 9 q24 35 rfl rfl) q113 :);
                                              have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) q114 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 27)))
                                              (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q115 q116) :); have q118 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q32 _ q22 _ (@Tropic.Lin.radd q6 q32 _ _
                                              (@Tropic.spot_intro q6 q32 27 _ 35 rfl rfl) q24 _ (Tropic.spot_intro q6 q32 9 q24 35 rfl rfl) q22 _ (Tropic.spot_intro q6 q32 6 q22 35 rfl rfl) (@Tropic.Op.subRow q6 q22 q24))) _ q117 :);
                                              (Tropic.Lin.finish q6 q32 true q22 true (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.spot_intro q6 q32 6 q22 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 35 27)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 27))))) q118 0 (@Tropic.checked q6 q32 _ 35 rfl rfl) q121 :)
                                            have q124 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q32 6 q22 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 9 q24 35 rfl rfl) (Classical.byContradiction q123) q42
                                              (Tropic.Mag.twoMark q6 q34)
                                            have q125 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q112 2) _ q124
                                            have q128 := @Iff.mp _ (¬Tropic.Cmp q6 q24 q26 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                            have q129 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q32 0 q8 35 rfl rfl)
                                            have q130 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q32 13 _ 35 rfl rfl) (@Tropic.Mag.rightMark q6 q34 _ q26 q45)
                                            have q131 := @Iff.mp _ (¬Tropic.Cmp q6 q48 q26 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                            have q132 := Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q6 q32 12 q26 35 rfl rfl) _ _ (@Tropic.spot_intro q6 q32 13 _ 35 rfl rfl) (Tropic.Step.cost_lb q6 q26)
                                              (Tropic.Step.cmp_z _ _ _ _ q131) (Tropic.Mag.twoMark q6 q34)
                                            have q133 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q129) _ (Tropic.Mag.plus _ _ _ _ q130 _ q132)
                                            have q134 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 12 q26 35 rfl rfl) q128 q11 _ q133 (@Tropic.checked q6 q32 _ 35 rfl rfl)
                                            have q135 := @Iff.mp _ (¬Tropic.Cmp q6 q26 q7 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                            have q136 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q34 _ q10 (@Tropic.Mag.leftMark q6 q34 _ q27 (@Tropic.Mag.rootMark q6 q34)))
                                            have q137 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q32 15 _ 35 rfl rfl) q136
                                            have q138 := @Iff.mp _ (¬Tropic.Cmp q6 q48 q7 q8) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                                            have q139 := Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q6 q32 14 q7 35 rfl rfl) _ _ (@Tropic.spot_intro q6 q32 15 _ 35 rfl rfl) (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q138)
                                              (Tropic.Mag.twoMark q6 q34)
                                            have q140 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q129) _ (Tropic.Mag.plus _ _ _ _ q137 _ q139)
                                            have q141 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 14 q7 35 rfl rfl) q135 q11 _ q140 (@Tropic.checked q6 q32 _ 35 rfl rfl)
                                            have q143 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 q32 16 _ 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 0 q8 35 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                              (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q6 q34 _ q10 (@Tropic.Mag.leftMark q6 q34 _ q27 (@Tropic.Mag.rootMark q6 q34)))
                                            have q144 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q8 35 rfl rfl) _ _ (@Tropic.spot_intro q6 q32 16 _ 35 rfl rfl) q9 q11 _ q143 (@Tropic.checked q6 q32 _ 35 rfl rfl)
                                            have q145 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                            have q146 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q27 q8) (@Iff.refl _) (And.left (And.right q145))
                                            have q147 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q32 18 _ 35 rfl rfl) (@Tropic.Mag.rightMark q6 q34 _ q27 (@Tropic.Mag.rootMark q6 q34))
                                            have q148 := Tropic.Mag.plus _ _ _ _ q147 _ (@Tropic.Mag.weak q6 q32 q34 q50 q27 _ (Tropic.spot_intro q6 q32 17 q27 35 rfl rfl) _ _ (@Tropic.spot_intro q6 q32 18 _ 35 rfl rfl)
                                              (@Tropic.Step.cost_lb q6 q27) (@Tropic.Step.cmp_z q6 q10 q27 q8 q146) (Tropic.Mag.twoMark q6 q34))
                                            have q149 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q129) _ q148
                                            have q150 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 17 q27 35 rfl rfl) q146 q11 _ q149 (@Tropic.checked q6 q32 _ 35 rfl rfl)
                                            have q152 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q45)
                                            have q153 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q32 20 _ 35 rfl rfl) q152
                                            have q154 := @Iff.mp _ (¬Tropic.Cmp q6 q27 q28 q8) (@Iff.refl _) (@And.right _ _ (And.right q145))
                                            have q155 := Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q6 q32 19 q28 35 rfl rfl) _ _ (@Tropic.spot_intro q6 q32 20 _ 35 rfl rfl) (Tropic.Step.cost_lb q6 q28)
                                              (Tropic.Step.cmp_z _ _ _ _ q154) (Tropic.Mag.twoMark q6 q34)
                                            have q156 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q129) _ (Tropic.Mag.plus _ _ _ _ q153 _ q155)
                                            have q157 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 19 q28 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                              (And.right q145))) q11 _ q156 (@Tropic.checked q6 q32 _ 35 rfl rfl)
                                            have q168 := Tropic.Lin.ofZero _ _ true q25 _ (@Tropic.Lin.rzPlus q6 q32 _ (@Tropic.Lin.radd q6 q32 _ _ (@Tropic.spot_intro q6 q32 31 _ 35 rfl rfl) _ _ q35 _ _
                                              (@Tropic.spot_intro q6 q32 32 _ 35 rfl rfl) (@Tropic.Op.subRow q6 _ _)) _ (@Tropic.Lin.radd q6 q32 q25 _ (Tropic.spot_intro q6 q32 11 q25 35 rfl rfl) q23 _
                                              (Tropic.spot_intro q6 q32 7 q23 35 rfl rfl) _ _ q35 (@Tropic.Op.subRow q6 _ q23)))
                                            have q169 := Tropic.spot_intro q6 q32 32 (Slot.mu s / Slot.b s) 35 rfl rfl
                                            have q173 := fun (q171 : ¬Tropic.Good q6 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q13 (Slot.t s)) (Slot.t_pos s)
                                              (Tropic.Step.sign_cover _ _ q171)
                                            have q176 := fun (q174 : ¬Tropic.Good q6 true false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q6 true true q17) (Tropic.Op.ltNot q6 q13 q17) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q174)
                                            have q177 := Tropic.Step.prod_sign q6 (Slot.t s) q17 q20 rfl false false (Classical.byContradiction q173) (Classical.byContradiction q176)
                                            let q178 := Tropic.Op.inv q6 q30
                                            have q180 := Tropic.Lin.ofZero _ _ true q30 _ (@Tropic.Lin.rzNeg q6 q32 _ (@Tropic.Lin.radd q6 q32 _ _ (@Tropic.spot_intro q6 q32 33 _ 35 rfl rfl) q31 _
                                              (@Tropic.spot_intro q6 q32 34 q31 35 rfl rfl) q30 _ (Tropic.spot_intro q6 q32 35 q30 35 rfl rfl) (@Tropic.Op.subRow q6 q30 q31)))
                                            have q183 := fun (q181 : ¬Tropic.Good q6 true false q22) => @Iff.mp (0 < q31) (¬Tropic.Good q6 true true q31) (Tropic.Op.ltNot q6 q13 q31) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                              (@Tropic.Step.inv_good q6 q31 q22 rfl _ _) (@Tropic.Step.sign_cover q6 q22 q181))
                                            have q184 := Iff.mp (Tropic.Step.inv_good q6 q31 q22 rfl true false) (Classical.byContradiction q183)
                                            have q185 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro q6 q32 34 q31 35 rfl rfl) q184
                                            have q188 := fun (q186 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q30 q31)) => Iff.mp (Tropic.Op.ltNot q6 q31 q30) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q30 q31)
                                              (@Tropic.Step.sign_cover q6 _ q186))
                                            have q189 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (@Tropic.spot_intro q6 q32 33 _ 35 rfl rfl) (Classical.byContradiction q188)
                                            have q190 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 34)) q185 (Tropic.Pack.spot (Nat.pow 35 33)) q189
                                            have q192 := fun (q179 : ¬Tropic.Good q6 true false q30) => Tropic.Lin.finish q6 q32 true q30 false (Tropic.Pack.spot (Nat.pow 35 35)) (Tropic.spot_intro q6 q32 35 q30 35 rfl rfl)
                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 33)) (Tropic.Pack.spot (Nat.pow 35 34))) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 35 35))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 34)) (Tropic.Pack.spot (Nat.pow 35 33)))) (Tropic.Lin.plus _ _ _ _ _ q180 _ q190) 0 (@Tropic.checked q6 q32 _ 35 rfl rfl) q179
                                            have q193 := Iff.mpr (Tropic.Step.inv_good q6 q30 q178 rfl true false) (Classical.byContradiction q192)
                                            have q194 := Tropic.Step.prod_sign q6 q20 q178 (Slot.mu s / Slot.b s) (Tropic.Op.divRow q6 q20 q30) false false q177 q193
                                            have q195 := fun (q170 : Tropic.Promo q6 false q25 (Slot.mu s / Slot.b s)) => Tropic.Step.promo_sign _ _ _ _ q170 q194
                                            have q196 := Tropic.Lin.plus _ _ _ _ _ q168 (Tropic.Pack.spot (Nat.pow 35 32)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q169 q195)
                                            have q197 := Tropic.spot_intro q6 q32 31 (Tropic.Op.sub q6 (Slot.mu s / Slot.b s) (Slot.nu s)) 35 rfl rfl
                                            have q198 := Tropic.Op.leSub q6 (Slot.mu s / Slot.b s) (Slot.nu s)
                                            have q199 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.mu s / Slot.b s) (Slot.nu s))) q198 (And.left (Slot.nu_bounds s))
                                            have q212 := Tropic.checked q6 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7)))) (Tropic.Pack.plus (Tropic.Pack.times
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))) 3))))
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 35 3)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) 2) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 35 11))))))))) 35 rfl rfl
                                            have q217 := fun (q1 : ¬Scale.Mod q4 (Slot.t s * Slot.nu s)) => have q37 := (Tropic.Step.cmp_z q6 q28 (Slot.t s * Slot.nu s) q8 q1 :); have q38 := (Tropic.Mag.ofMul _ _ _ _
                                              (Tropic.spot_intro q6 q32 2 (Slot.t s) 35 rfl rfl) _ _ q35 _ _ q36 rfl q37 :); have q39 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q38) _ (Tropic.Mag.ofUnit _ _ q34 _ q33) :);
                                              have q82 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q32 q34 _ (@Tropic.Mag.ofUnit q6 q32 q34 _ (@Tropic.Mag.ofOne q6 q32 _ (Tropic.spot_intro q6 q32 0 q8 35 rfl rfl))) _ q39) _ q53 :);
                                              have q100 := (fun (q97 : Tropic.Good q6 false false (Slot.nu s)) => have q98 := (Tropic.Step.prod_right q6 (Slot.t s) (Slot.nu s) (Slot.t s * Slot.nu s) rfl q97 :); (Tropic.Step.cmp_z q6 q28
                                              (Slot.t s * Slot.nu s) q8 q1 q98 :) :); have q159 := (fun (q81 : Tropic.Cmp q6 q50 (Slot.nu s) q23) => have q101 := (Tropic.Mag.weak _ _ _ _ _ _ q35 _ _
                                              (Tropic.spot_intro q6 q32 7 q23 35 rfl rfl) q81 q100 (Tropic.Mag.twoMark q6 q34) :); have q126 := (Tropic.Mag.plus _ _ _ _ q96 _ (Tropic.Mag.plus _ _ _ _ q101 _ q125) :);
                                              have q127 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q8 35 rfl rfl) _ _ q36 q1 q11 _ (Tropic.Mag.plus _ _ _ _ q82 _ q126) (@Tropic.checked q6 q32 _ 35 rfl rfl) :);
                                              have q142 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q127 q134) q141 :); have q151 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q142 q144) q150 :);
                                              (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q151 q157) :) :); have q160 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q32 7 q23 35 rfl rfl) q159 :); have q164 := (fun
                                              (q79 : ¬Tropic.Cmp q6 q50 (Slot.nu s) q25) => have q161 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q32 11 q25 35 rfl rfl) q79 :); have q162 := (Tropic.Lin.plus _ _ _ _
                                              (Tropic.Pack.spot (Nat.pow 35 7)) q160 (Tropic.Pack.spot (Nat.pow 35 11)) q161 :); (Tropic.Lin.finish q6 q32 false (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 35 3)) q35 (Tropic.Pack.plus
                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))))
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 11)))) (Tropic.Lin.plus _ _ _ _ _ q80 _ q162) 0 (@Tropic.checked q6 q32 _ 35 rfl rfl) q100 :) :);
                                              have q165 := (Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ (Tropic.spot_intro q6 q32 11 q25 35 rfl rfl) (Classical.byContradiction q164) q100 (Tropic.Mag.twoMark q6 q34) :);
                                              have q166 := (Tropic.Mag.plus _ _ _ _ q77 _ (Tropic.Mag.plus _ _ _ _ q78 _ q165) :); have q205 := (fun (q202 : Tropic.Good q6 true false q25) => have q203 := (Tropic.Step.sign_zero _ _ q202
                                              (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ q23) (@And.right _ _ (Slot.nu_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q164) q100 q203 :) :); have q207 := (fun
                                              (q167 : ¬Tropic.Cmp q6 q50 q25 q23) => have q200 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q32 7 q23 35 rfl rfl) q167 :); have q201 := (Tropic.Lin.plus _ _ _ _
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 31))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q197 q199) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) q200 :);
                                              (Tropic.Lin.finish q6 q32 true q25 false (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.spot_intro q6 q32 11 q25 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 31)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 32)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.spot (Nat.pow 35 32))) (Tropic.Pack.plus
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))))) (Tropic.Lin.plus _ _ _ _ _ q196 _ q201) 0
                                              (@Tropic.checked q6 q32 _ 35 rfl rfl) q205 :) :); have q208 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q164) q100 :); have q209 := (Tropic.Mag.weak _ _ _ _ _ _
                                              (Tropic.spot_intro q6 q32 11 q25 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 7 q23 35 rfl rfl) (Classical.byContradiction q207) q208 (Tropic.Mag.twoMark q6 q34) :);
                                              have q210 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q112 2) _ (Tropic.Mag.plus _ _ _ _ q124 _ q209) :); have q211 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q39 _ q53) _
                                              (Tropic.Mag.plus _ _ _ _ q166 _ q210) :); have q213 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q8 35 rfl rfl) _ _ q36 q1 q11 _ q211 q212 :);
                                              have q214 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q213 q134) q141 :); have q215 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q214 q144) q150 :);
                                              (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q215 q157) :)
                                            exact Classical.byContradiction q217)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                        let q2 := z.toParams
                                                                                        let q3 := q2.toSettings
                                                                                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                        let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                        let q6 := Tropic.Step.one q5
                                                                                        have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (d q2)) q3.bar q6) (@Iff.refl _) (@And.right _ _ (@gaps_d q2))
                                                                                        let q8 := Scale.v q3.r
                                                                                        have q9 := Tropic.Step.cmp_link q5 q8 q3.bar q6 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                                                        let q10 := Scale.v q3.u
                                                                                        let q11 := slotCap q2
                                                                                        let q12 := floorWide q2
                                                                                        have q13 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5
                                                                                          (Tropic.Mag.join q5 (Scale.v (d q2)) q8) (Scale.v q3.h)) (Scale.v q3.G)) q10) q11) q12)
                                                                                        have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13)
                                                                                        have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                                                                                        have q16 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                                                                                        have q17 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h =>
                                                                                                                              q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q5 3 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4
                                                                                                                              (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q5 (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                                                                          (fun h => coal q2 p) (Tropic.fork q5 7 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q12) fun h =>
                                                                                          Tropic.Step.cost q5 q12) (Tropic.fork q5 11 (fun h => Scale.v (d q2)) fun h => Tropic.Step.cost q5 (Scale.v (d q2))))) }) 1 q3.bar 7 rfl rfl
                                                                                        have q18 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h =>
                                                                                                                              q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q5 3 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4
                                                                                                                              (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q5 (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                                                                          (fun h => coal q2 p) (Tropic.fork q5 7 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q12) fun h =>
                                                                                          Tropic.Step.cost q5 q12) (Tropic.fork q5 11 (fun h => Scale.v (d q2)) fun h => Tropic.Step.cost q5 (Scale.v (d q2))))) }) 0 q6 7 rfl rfl
                                                                                        have q19 := Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q18 (And.right (Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q7) q16
                                                                                        have q20 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                                          (@And.right _ _ (@gaps_d q2))) q9 _ q19 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                                                                        have q21 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                        have q22 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (Scale.v q3.h) q6) (@Iff.refl _) (And.left (And.right q21))
                                                                                        have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q18)) _ (@Tropic.Mag.plus q5 _ _ _
                                                                                          (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q15)) _ (@Tropic.Mag.weak q5 _ _ _ _ _
                                                                                          (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) (@Tropic.Step.cost_lb q5 _) (@Tropic.Step.cmp_z q5 q8 _ q6 q22)
                                                                                          (@Tropic.Mag.twoMark q5 _)))
                                                                                        have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q22 q9 _ q23 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                                                                        let q25 := Tropic.Step.two q5
                                                                                        have q26 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h =>
                                                                                                                              q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q5 3 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4
                                                                                                                              (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q5 (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                                                                          (fun h => coal q2 p) (Tropic.fork q5 7 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q12) fun h =>
                                                                                          Tropic.Step.cost q5 q12) (Tropic.fork q5 11 (fun h => Scale.v (d q2)) fun h => Tropic.Step.cost q5 (Scale.v (d q2))))) }) 4 (Scale.v q3.G) 7 rfl rfl
                                                                                        have q27 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h =>
                                                                                                                              q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q5 3 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4
                                                                                                                              (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q5 (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                                                                          (fun h => coal q2 p) (Tropic.fork q5 7 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q12) fun h =>
                                                                                          Tropic.Step.cost q5 q12) (Tropic.fork q5 11 (fun h => Scale.v (d q2)) fun h => Tropic.Step.cost q5 (Scale.v (d q2))))) }) 5 (Tropic.Step.cost q5
                                                                                          (Scale.v q3.G)) 7 rfl rfl
                                                                                        have q28 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q3.h) (Scale.v q3.G) q6) (@Iff.refl _) (@And.right _ _ (And.right q21))
                                                                                        have q29 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5
                                                                                          (Tropic.Mag.join q5 (Scale.v (d q2)) q8) (Scale.v q3.h)) (Scale.v q3.G)) q10) q11) q12)
                                                                                        have q30 := Tropic.Mag.weak _ _ _ q25 _ _ q26 _ _ q27 (Tropic.Step.cost_lb q5 (Scale.v q3.G)) (Tropic.Step.cmp_z _ _ _ _ q28) q29
                                                                                        have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _
                                                                                          (Tropic.Mag.leftMark _ _ _ _ q14))) _ q30
                                                                                        have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q18)) _ q31
                                                                                        have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q5 _ 4 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                                                          (And.right q21))) q9 _ q32 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                                                                        have q34 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q20 q24) q33
                                                                                        have q36 := @Iff.mp _ (¬Tropic.Cmp q5 q10 q11 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                                                        have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q18)) _ (@Tropic.Mag.plus q5 _ _ _
                                                                                          (@Tropic.Mag.marked q5 _ _ q11 _ (@Tropic.spot_intro q5 _ 8 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q11 (Tropic.Mag.leftMark _ _ _ _ q13))) _
                                                                                          (@Tropic.Mag.weak q5 _ _ q25 q11 _ (@Tropic.spot_intro q5 _ 7 q11 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 8 _ 7 rfl rfl) (@Tropic.Step.cost_lb q5 q11)
                                                                                          (@Tropic.Step.cmp_z q5 q10 q11 q6 q36) q29))
                                                                                        have q38 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q5 _ 7 q11 7 rfl rfl) q36 q9 _ q37 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                                                                        have q39 := @Iff.mp _ (¬Tropic.Cmp q5 q11 q12 q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                                                        have q40 := @Iff.mp _ (¬Tropic.Cmp q5 q10 q12 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                                                        have q41 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h =>
                                                                                                                              q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q5 3 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4
                                                                                                                              (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q5 (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                                                                          (fun h => coal q2 p) (Tropic.fork q5 7 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q12) fun h =>
                                                                                          Tropic.Step.cost q5 q12) (Tropic.fork q5 11 (fun h => Scale.v (d q2)) fun h => Tropic.Step.cost q5 (Scale.v (d q2))))) }) 9 q12 7 rfl rfl
                                                                                        have q42 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h =>
                                                                                                                              q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q5 3 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4
                                                                                                                              (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q5 (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                                                                          (fun h => coal q2 p) (Tropic.fork q5 7 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q12) fun h =>
                                                                                          Tropic.Step.cost q5 q12) (Tropic.fork q5 11 (fun h => Scale.v (d q2)) fun h => Tropic.Step.cost q5 (Scale.v (d q2))))) }) 10
                                                                                          (Tropic.Step.cost q5 q12) 7 rfl rfl
                                                                                        have q43 := Tropic.Mag.weak _ _ _ q25 _ _ q41 _ _ q42 (Tropic.Step.cost_lb q5 q12) (Tropic.Step.cmp_z _ _ _ _ q40) q29
                                                                                        have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q12 _ (@Tropic.spot_intro q5 _ 10 _ 7 rfl rfl)
                                                                                          (@Tropic.Mag.rightMark q5 _ _ q12 q13)) _ q43
                                                                                        have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q18)) _ q44
                                                                                        have q46 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q5 _ 9 q12 7 rfl rfl) q39 q9 _ q45 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                                                                        have q48 := @Iff.mp _ (¬Tropic.Cmp q5 q12 (Scale.v (d q2)) q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                                                        have q49 := @Iff.mp _ (¬Tropic.Cmp q5 q10 (Scale.v (d q2)) q6) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                                                                                        have q50 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h =>
                                                                                                                              q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q5 3 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4
                                                                                                                              (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q5 (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                                                                          (fun h => coal q2 p) (Tropic.fork q5 7 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q12) fun h =>
                                                                                          Tropic.Step.cost q5 q12) (Tropic.fork q5 11 (fun h => Scale.v (d q2)) fun h => Tropic.Step.cost q5 (Scale.v (d q2))))) }) 11 (Scale.v
                                                                                          (d q2)) 7 rfl rfl
                                                                                        have q51 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h =>
                                                                                                                              q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q5 3 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4
                                                                                                                              (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q5 (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                                                                          (fun h => coal q2 p) (Tropic.fork q5 7 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q12) fun h =>
                                                                                          Tropic.Step.cost q5 q12) (Tropic.fork q5 11 (fun h => Scale.v (d q2)) fun h => Tropic.Step.cost q5 (Scale.v (d q2))))) }) 12 (Tropic.Step.cost q5
                                                                                          (Scale.v (d q2))) 7 rfl rfl
                                                                                        have q52 := Tropic.Mag.weak _ _ _ q25 _ _ q50 _ _ q51 (Tropic.Step.cost_lb q5 (Scale.v (d q2))) (Tropic.Step.cmp_z _ _ _ _ q49) q29
                                                                                        have q53 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 12 _ 7 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ q8
                                                                                          (Tropic.Mag.leftMark _ _ _ _ q15))) _ q52
                                                                                        have q54 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q18)) _ q53
                                                                                        have q55 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q5 _ 11 _ 7 rfl rfl) q48 q9 _ q54 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                                                                        have q57 := fun (q1 : ¬Scale.Mod q3.G (coal q2 p)) => have q35 := (Tropic.Mag.joinOut _ _ _ _ q34 (@Tropic.Mag.forceOut q5 _ _ _ q6 _ q18 _ _
                                                                                          (@Tropic.spot_intro q5 _ 6 _ 7 rfl rfl) q1 q9 _ (@Tropic.Mag.weak q5 _ _ q10 _ _ (@Tropic.spot_intro q5 _ 6 _ 7 rfl rfl) q6 _ q18 (@coal_lt z p)
                                                                                          (@Tropic.Step.cmp_z q5 _ _ q6 q1) (@Tropic.Mag.rightMark q5 _ _ q10 q14)) (@Tropic.checked q5 _ _ 7 rfl rfl)) :);
                                                                                          have q47 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q35 q38) q46 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q47 q55) :)
                                                                                        exact Classical.byContradiction q57))]
    exact z.cost_sep_le hs hp
  all_goals first | (first | (exact fun I => plot_fun fun J r x a => (Plot.app (this J) a :)) | (exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℝ) (fun ρ =>
                                                                                                   if diffLog ρ.1.2.K ρ.2 = 0 then 0 else 2 * (diffLog ρ.1.2.K ρ.2 + Real.log ↑↑ρ.2)) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField)
                      (fun ρ => Nat.Primes) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.toAmbient.1) J) a))) | 
                            (first
                             | (set_option backward.isDefEq.respectTransparency false in
                                let q2 := z.toParams
                                let q3 := q2.toSettings
                                let q4 := q3.G
                                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                let q7 := Scale.v (d q2)
                                let q8 := Tropic.Step.one q6
                                have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q3.bar q8) (@Iff.refl _) (@And.right _ _ (@gaps_d q2))
                                let q10 := Scale.v q3.r
                                have q11 := Tropic.Step.cmp_link q6 q10 q3.bar q8 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                let q13 := Tropic.Step.zero q6
                                have q15 := fun (q12 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q13 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q6
                                  (Slot.t s) true q12)
                                let q17 := HB.ell (Slot.I s)
                                have q19 := fun (q16 : Tropic.Good q6 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q6 true true q17) (Tropic.Op.ltNot q6 q13 q17) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q6 q17 true q16)
                                let q20 := Slot.t s * Slot.ell s
                                have q21 := Tropic.Step.prod_nz q6 (Slot.t s) q17 q20 rfl q15 q19
                                let q22 := (Slot.a s)⁻¹
                                let q23 := Slot.mu s / Slot.a s
                                let q24 := slotCap q2
                                let q25 := Tropic.Op.sub q6 (Slot.nu s) q23
                                let q26 := floorWide q2
                                let q27 := Scale.v q3.h
                                let q28 := Scale.v q4
                                have q29 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                let q30 := HB.b (Slot.I s)
                                let q31 := HB.a (Slot.I s)
                                let q32 : (Tropic.Basis q6) := { base := 35, env := Tropic.fork q6 17 (Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => Slot.t s * Slot.nu s) (Tropic.fork q6 2
                                                                   (fun h => Slot.t s) fun h => Slot.nu s)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q17) fun h => q20) (Tropic.fork q6 6 (fun h => q22) (Tropic.fork q6 7 (fun h => q23)
                                                                   fun h => Tropic.Step.cost q6 q24)))) (Tropic.fork q6 12 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q24) fun h => Scale.v (Scale.of 2 Scale.instBot._proof_1))
                                                                   (Tropic.fork q6 11 (fun h => q25) fun h => q26)) (Tropic.fork q6 14 (Tropic.fork q6 13 (fun h => Tropic.Step.cost q6 q26) fun h => q7) (Tropic.fork q6 15 (fun h =>
                                                                   Tropic.Step.cost q6 q7) (Tropic.fork q6 16 (fun h => q3.bar) fun h => q27))))) (Tropic.fork q6 26 (Tropic.fork q6 21 (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h =>
                                  Tropic.Step.cost q6 q27) fun h => q28) (Tropic.fork q6 20 (fun h => Tropic.Step.cost q6 q28) fun h => 2)) (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => Tropic.Op.sub q6 q8 q17) fun h => Tropic.Op.sub q6
                                  (Scale.v ⊥) 2) (Tropic.fork q6 24 (fun h => Scale.v ⊥) (Tropic.fork q6 25 (fun h => Tropic.Op.sub q6 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) fun h => Tropic.Op.sub q6 (Slot.t s) q24))))
                                  (Tropic.fork q6 30 (Tropic.fork q6 28 (Tropic.fork q6 27 (fun h => Tropic.Op.sub q6 q22 q24) fun h => Tropic.Step.cost q6 q10) (Tropic.fork q6 29 (fun h => q10) fun h => Tropic.Op.sub q6 2 q10))
                                  (Tropic.fork q6 32 (Tropic.fork q6 31 (fun h => Tropic.Op.sub q6 (Slot.mu s / Slot.b s) (Slot.nu s)) fun h => Slot.mu s / Slot.b s) (Tropic.fork q6 33 (fun h => Tropic.Op.sub q6 q30 q31) (Tropic.fork q6 34
                                  (fun h => q31) fun h => q30))))) }
                                have q33 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q32 2 (Slot.t s) 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 4 q17 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 5 q20 35 rfl rfl) (@Eq.refl (NSA.Obj.El
                                  (fixed ℝ)) q20) q21
                                let q34 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q28 q24) q26) q7) q10) q27
                                have q35 := Tropic.spot_intro q6 q32 3 (Slot.nu s) 35 rfl rfl
                                have q36 := Tropic.spot_intro q6 q32 1 (Slot.t s * Slot.nu s) 35 rfl rfl
                                have q42 := fun (q40 : Tropic.Good q6 false false q22) => @Iff.mp (0 < q31) (¬Tropic.Good q6 true true q31) (Tropic.Op.ltNot q6 q13 q31) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                  (@Tropic.Step.inv_good q6 q31 q22 rfl _ _) (@Tropic.Step.of_zero q6 q22 _ q40))
                                have q43 := Tropic.Step.prod_nz q6 q20 q22 q23 (Tropic.Op.divRow q6 q20 q31) q21 q42
                                have q44 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q32 5 q20 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 6 q22 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 7 q23 35 rfl rfl)
                                  (Tropic.Op.divRow q6 q20 q31) q43
                                have q45 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 q34 _ q10 (@Tropic.Mag.leftMark q6 q34 _ q27 (@Tropic.Mag.rootMark q6 q34)))
                                have q46 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q45)
                                have q47 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q32 8 _ 35 rfl rfl) q46
                                let q48 := Scale.v q3.u
                                have q49 := @Iff.mp _ (¬Tropic.Cmp q6 q48 q24 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                let q50 := Tropic.Step.two q6
                                have q51 := Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q6 q32 9 q24 35 rfl rfl) _ _ (@Tropic.spot_intro q6 q32 8 _ 35 rfl rfl) (Tropic.Step.cost_lb q6 q24) (Tropic.Step.cmp_z _ _ _ _ q49)
                                  (Tropic.Mag.twoMark q6 q34)
                                have q52 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q47 3) _ (Tropic.Mag.times _ _ _ _ q51 3)
                                have q53 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q44) _ q52
                                have q54 := Tropic.spot_intro q6 q32 10 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 35 rfl rfl
                                have q56 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q32 21 2 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 0 q8 35 rfl rfl) _ _ (Tropic.Op.castRow q6 2)
                                have q57 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q32 _ (@Tropic.Lin.radd q6 q32 _ _ (@Tropic.spot_intro q6 q32 22 _ 35 rfl rfl) q17 _ (Tropic.spot_intro q6 q32 4 q17 35 rfl rfl) q8 _
                                  (Tropic.spot_intro q6 q32 0 q8 35 rfl rfl) (@Tropic.Op.subRow q6 q8 q17))) 2
                                have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q32 _ (@Tropic.Lin.radd q6 q32 _ _ (@Tropic.spot_intro q6 q32 23 _ 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 21 2 35 rfl rfl) _ _
                                  (@Tropic.spot_intro q6 q32 24 _ 35 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.radd q6 q32 _ _ (@Tropic.spot_intro q6 q32 25 _ 35 rfl rfl) _ _ q54 _ _ (@Tropic.spot_intro q6 q32 24 _ 35 rfl rfl)
                                  (@Tropic.Op.subRow q6 _ _))
                                have q59 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q56 _ q57) _ q58
                                have q62 := fun (q60 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q8 q17)) => @Iff.mp (q17 < 1) _ (Tropic.Op.ltNot q6 q17 q8) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q8 q17)
                                  (@Tropic.Step.sign_cover q6 _ q60))
                                have q63 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q6 q32 22 _ 35 rfl rfl) (Classical.byContradiction q62)
                                have q64 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 22)) q63 2
                                have q65 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q59) _ q64
                                have q66 := Tropic.spot_intro q6 q32 23 (Tropic.Op.sub q6 (Scale.v ⊥) 2) 35 rfl rfl
                                have q67 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ _) Scale.v_bot)
                                have q68 := Tropic.spot_intro q6 q32 25 (Tropic.Op.sub q6 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 35 rfl rfl
                                have q69 := Tropic.Op.eqSub q6 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
                                have q70 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) q69 rfl
                                have q71 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ q68 (Tropic.Step.of_zero _ _ true q70)
                                have q75 := fun (q55 : ¬Tropic.Promo q6 true q17 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))
                                  (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q54 q55) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 25))) q71 :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 23))
                                  (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q66 q67) _ q72 :); (Tropic.Lin.finish q6 q32 true q17 true (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.spot_intro q6 q32 4 q17 35 rfl rfl) (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 21)) 1) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                           (Nat.pow 35 22)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 35 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 25)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.spot (Nat.pow 35 24)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 22)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23))
                                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 25))))))
                                                                                           (Tropic.Lin.plus _ _ _ _ _ q65 _ q73) 1 (@Tropic.checked q6 q32 _ 35 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q13 q17) (HB.ell_pos (Slot.I s))) :)
                                have q76 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q75)
                                have q77 := Tropic.Mag.weak _ _ _ q50 _ _ q54 _ _ (Tropic.spot_intro q6 q32 0 q8 35 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q50 _ _ q76 q19)
                                  (Tropic.Mag.twoMark q6 q34)
                                have q78 := Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q6 q32 4 q17 35 rfl rfl) _ _ q54 q76 q19 (Tropic.Mag.twoMark q6 q34)
                                have q80 := Tropic.Lin.ofZero _ _ false (Slot.nu s) _ (@Tropic.Lin.rzNeg q6 q32 _ (@Tropic.Lin.radd q6 q32 q25 _ (Tropic.spot_intro q6 q32 11 q25 35 rfl rfl) q23 _
                                  (Tropic.spot_intro q6 q32 7 q23 35 rfl rfl) _ _ q35 (@Tropic.Op.subRow q6 _ q23)))
                                have q83 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q32 28 _ 35 rfl rfl) (@Tropic.Mag.rightMark q6 q34 _ q10 (@Tropic.Mag.leftMark q6 q34 _ q27 (@Tropic.Mag.rootMark q6 q34)))
                                have q85 := Tropic.Lin.rzPlus _ _ _ q56 _ (@Tropic.Lin.rzPlus q6 q32 _ q57 _ (@Tropic.Lin.radd q6 q32 _ _ (@Tropic.spot_intro q6 q32 30 _ 35 rfl rfl) q10 _ (Tropic.spot_intro q6 q32 29 q10 35 rfl rfl) _ _
                                  (Tropic.spot_intro q6 q32 21 2 35 rfl rfl) (@Tropic.Op.subRow q6 _ q10)))
                                have q88 := Tropic.spot_intro q6 q32 30 (Tropic.Op.sub q6 2 q10) 35 rfl rfl
                                have q89 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 q10)) (Tropic.Op.leSub q6 2 q10) (@Scale.two_le _)
                                have q90 := Tropic.Lin.plus _ _ _ _ _ q64 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 30))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q88 q89)
                                have q92 := fun (q84 : ¬Tropic.Promo q6 true q17 q10) => have q86 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q32 29 q10 35 rfl rfl) q84 :); have q87 := (Tropic.Lin.plus _ _ _ _ _
                                  (Tropic.Lin.ofZero _ _ true q17 _ q85) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29))) q86 :);
                                  (Tropic.Lin.finish q6 q32 true q17 true (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.spot_intro q6 q32 4 q17 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 22)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 35 30)) (Tropic.Pack.spot (Nat.pow 35 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29)))) (Tropic.Pack.plus
                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 22)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 30))))) (Tropic.Lin.plus _ _ _ _ _ q87 _ q90) 1 (@Tropic.checked q6 q32 _ 35 rfl rfl) (@Iff.mp _ _
                                  (Tropic.Op.ltNot q6 q13 q17) (HB.ell_pos (Slot.I s))) :)
                                have q93 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q92)
                                have q94 := Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q6 q32 29 q10 35 rfl rfl) _ _ (@Tropic.spot_intro q6 q32 28 _ 35 rfl rfl) (Tropic.Step.cost_lb q6 q10) (Tropic.Step.cmp_link _ q50 _ _ q93 q19)
                                  (Tropic.Mag.twoMark q6 q34)
                                have q95 := Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q6 q32 4 q17 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 29 q10 35 rfl rfl) q93 q19 (Tropic.Mag.twoMark q6 q34)
                                have q96 := Tropic.Mag.plus _ _ _ _ q83 _ (Tropic.Mag.plus _ _ _ _ q94 _ q95)
                                have q104 := Tropic.spot_intro q6 q32 26 (Tropic.Op.sub q6 (Slot.t s) q24) 35 rfl rfl
                                have q105 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.t s) q24)) (Tropic.Op.leSub q6 (Slot.t s) q24) (@And.right _ _ (@And.right _ _ hs))
                                have q106 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q104 q105
                                have q110 := fun (q102 : ¬Tropic.Promo q6 true (Slot.t s) q24) => have q103 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q32 9 q24 35 rfl rfl) q102 :); have q107 := (Tropic.Lin.plus _ _ _ _
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) q103 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 26))) q106 :); have q108 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q32 _ _ _
                                  (@Tropic.Lin.radd q6 q32 _ _ (@Tropic.spot_intro q6 q32 26 _ 35 rfl rfl) q24 _ (Tropic.spot_intro q6 q32 9 q24 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 2 (Slot.t s) 35 rfl rfl)
                                  (@Tropic.Op.subRow q6 _ q24))) _ q107 :); (Tropic.Lin.finish q6 q32 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q6 q32 2 (Slot.t s) 35 rfl rfl) (Tropic.Pack.plus
                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 26)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))
                                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 26))))) q108 0
                                                                               (@Tropic.checked q6 q32 _ 35 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q13 (Slot.t s)) (Slot.t_pos s)) :)
                                have q111 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q110)
                                have q112 := Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q6 q32 2 (Slot.t s) 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 9 q24 35 rfl rfl) q111 q15 (Tropic.Mag.twoMark q6 q34)
                                have q115 := Tropic.spot_intro q6 q32 27 (Tropic.Op.sub q6 q22 q24) 35 rfl rfl
                                have q116 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q22 q24)) (Tropic.Op.leSub q6 q22 q24) (@And.left _ _ (@And.right _ _ hs))
                                have q121 := fun (q119 : Tropic.Good q6 true true q22) => @Iff.mp (0 < q31) (¬Tropic.Good q6 true true q31) (Tropic.Op.ltNot q6 q13 q31) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                  (@Tropic.Step.inv_good q6 q31 q22 rfl _ _) q119)
                                have q123 := fun (q113 : ¬Tropic.Cmp q6 q50 q22 q24) => have q114 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q32 9 q24 35 rfl rfl) q113 :); have q117 := (Tropic.Lin.plus _ _ _ _
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) q114 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 27))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q115 q116) :); have q118 := (Tropic.Lin.plus _ _ _ _ _
                                  (@Tropic.Lin.ofZero q6 q32 _ q22 _ (@Tropic.Lin.radd q6 q32 _ _ (@Tropic.spot_intro q6 q32 27 _ 35 rfl rfl) q24 _ (Tropic.spot_intro q6 q32 9 q24 35 rfl rfl) q22 _
                                  (Tropic.spot_intro q6 q32 6 q22 35 rfl rfl) (@Tropic.Op.subRow q6 q22 q24))) _ q117 :);
                                  (Tropic.Lin.finish q6 q32 true q22 true (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.spot_intro q6 q32 6 q22 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 27))
                                     (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 35 27))))) q118 0 (@Tropic.checked q6 q32 _ 35 rfl rfl) q121 :)
                                have q124 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q32 6 q22 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 9 q24 35 rfl rfl) (Classical.byContradiction q123) q42 (Tropic.Mag.twoMark q6 q34)
                                have q125 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q112 2) _ q124
                                have q128 := @Iff.mp _ (¬Tropic.Cmp q6 q24 q26 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                have q129 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q32 0 q8 35 rfl rfl)
                                have q130 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q32 13 _ 35 rfl rfl) (@Tropic.Mag.rightMark q6 q34 _ q26 q45)
                                have q131 := @Iff.mp _ (¬Tropic.Cmp q6 q48 q26 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                have q132 := Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q6 q32 12 q26 35 rfl rfl) _ _ (@Tropic.spot_intro q6 q32 13 _ 35 rfl rfl) (Tropic.Step.cost_lb q6 q26) (Tropic.Step.cmp_z _ _ _ _ q131)
                                  (Tropic.Mag.twoMark q6 q34)
                                have q133 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q129) _ (Tropic.Mag.plus _ _ _ _ q130 _ q132)
                                have q134 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 12 q26 35 rfl rfl) q128 q11 _ q133 (@Tropic.checked q6 q32 _ 35 rfl rfl)
                                have q135 := @Iff.mp _ (¬Tropic.Cmp q6 q26 q7 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                have q136 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q34 _ q10 (@Tropic.Mag.leftMark q6 q34 _ q27 (@Tropic.Mag.rootMark q6 q34)))
                                have q137 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q32 15 _ 35 rfl rfl) q136
                                have q138 := @Iff.mp _ (¬Tropic.Cmp q6 q48 q7 q8) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                                have q139 := Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q6 q32 14 q7 35 rfl rfl) _ _ (@Tropic.spot_intro q6 q32 15 _ 35 rfl rfl) (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q138)
                                  (Tropic.Mag.twoMark q6 q34)
                                have q140 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q129) _ (Tropic.Mag.plus _ _ _ _ q137 _ q139)
                                have q141 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 14 q7 35 rfl rfl) q135 q11 _ q140 (@Tropic.checked q6 q32 _ 35 rfl rfl)
                                have q143 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 q32 16 _ 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 0 q8 35 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                  (@Tropic.Mag.rightMark q6 q34 _ q10 (@Tropic.Mag.leftMark q6 q34 _ q27 (@Tropic.Mag.rootMark q6 q34)))
                                have q144 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q8 35 rfl rfl) _ _ (@Tropic.spot_intro q6 q32 16 _ 35 rfl rfl) q9 q11 _ q143 (@Tropic.checked q6 q32 _ 35 rfl rfl)
                                have q145 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                have q146 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q27 q8) (@Iff.refl _) (And.left (And.right q145))
                                have q147 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q32 18 _ 35 rfl rfl) (@Tropic.Mag.rightMark q6 q34 _ q27 (@Tropic.Mag.rootMark q6 q34))
                                have q148 := Tropic.Mag.plus _ _ _ _ q147 _ (@Tropic.Mag.weak q6 q32 q34 q50 q27 _ (Tropic.spot_intro q6 q32 17 q27 35 rfl rfl) _ _ (@Tropic.spot_intro q6 q32 18 _ 35 rfl rfl) (@Tropic.Step.cost_lb q6 q27)
                                  (@Tropic.Step.cmp_z q6 q10 q27 q8 q146) (Tropic.Mag.twoMark q6 q34))
                                have q149 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q129) _ q148
                                have q150 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 17 q27 35 rfl rfl) q146 q11 _ q149 (@Tropic.checked q6 q32 _ 35 rfl rfl)
                                have q152 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q45)
                                have q153 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q32 20 _ 35 rfl rfl) q152
                                have q154 := @Iff.mp _ (¬Tropic.Cmp q6 q27 q28 q8) (@Iff.refl _) (@And.right _ _ (And.right q145))
                                have q155 := Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q6 q32 19 q28 35 rfl rfl) _ _ (@Tropic.spot_intro q6 q32 20 _ 35 rfl rfl) (Tropic.Step.cost_lb q6 q28) (Tropic.Step.cmp_z _ _ _ _ q154)
                                  (Tropic.Mag.twoMark q6 q34)
                                have q156 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q129) _ (Tropic.Mag.plus _ _ _ _ q153 _ q155)
                                have q157 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 19 q28 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                  (And.right q145))) q11 _ q156 (@Tropic.checked q6 q32 _ 35 rfl rfl)
                                have q168 := Tropic.Lin.ofZero _ _ true q25 _ (@Tropic.Lin.rzPlus q6 q32 _ (@Tropic.Lin.radd q6 q32 _ _ (@Tropic.spot_intro q6 q32 31 _ 35 rfl rfl) _ _ q35 _ _ (@Tropic.spot_intro q6 q32 32 _ 35 rfl rfl)
                                  (@Tropic.Op.subRow q6 _ _)) _ (@Tropic.Lin.radd q6 q32 q25 _ (Tropic.spot_intro q6 q32 11 q25 35 rfl rfl) q23 _ (Tropic.spot_intro q6 q32 7 q23 35 rfl rfl) _ _ q35 (@Tropic.Op.subRow q6 _ q23)))
                                have q169 := Tropic.spot_intro q6 q32 32 (Slot.mu s / Slot.b s) 35 rfl rfl
                                have q173 := fun (q171 : ¬Tropic.Good q6 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q13 (Slot.t s)) (Slot.t_pos s)
                                  (Tropic.Step.sign_cover _ _ q171)
                                have q176 := fun (q174 : ¬Tropic.Good q6 true false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q6 true true q17) (Tropic.Op.ltNot q6 q13 q17) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q174)
                                have q177 := Tropic.Step.prod_sign q6 (Slot.t s) q17 q20 rfl false false (Classical.byContradiction q173) (Classical.byContradiction q176)
                                let q178 := Tropic.Op.inv q6 q30
                                have q180 := Tropic.Lin.ofZero _ _ true q30 _ (@Tropic.Lin.rzNeg q6 q32 _ (@Tropic.Lin.radd q6 q32 _ _ (@Tropic.spot_intro q6 q32 33 _ 35 rfl rfl) q31 _ (@Tropic.spot_intro q6 q32 34 q31 35 rfl rfl) q30 _
                                  (Tropic.spot_intro q6 q32 35 q30 35 rfl rfl) (@Tropic.Op.subRow q6 q30 q31)))
                                have q183 := fun (q181 : ¬Tropic.Good q6 true false q22) => @Iff.mp (0 < q31) (¬Tropic.Good q6 true true q31) (Tropic.Op.ltNot q6 q13 q31) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                  (@Tropic.Step.inv_good q6 q31 q22 rfl _ _) (@Tropic.Step.sign_cover q6 q22 q181))
                                have q184 := Iff.mp (Tropic.Step.inv_good q6 q31 q22 rfl true false) (Classical.byContradiction q183)
                                have q185 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro q6 q32 34 q31 35 rfl rfl) q184
                                have q188 := fun (q186 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q30 q31)) => Iff.mp (Tropic.Op.ltNot q6 q31 q30) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q30 q31)
                                  (@Tropic.Step.sign_cover q6 _ q186))
                                have q189 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (@Tropic.spot_intro q6 q32 33 _ 35 rfl rfl) (Classical.byContradiction q188)
                                have q190 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 34)) q185 (Tropic.Pack.spot (Nat.pow 35 33)) q189
                                have q192 := fun (q179 : ¬Tropic.Good q6 true false q30) => Tropic.Lin.finish q6 q32 true q30 false (Tropic.Pack.spot (Nat.pow 35 35)) (Tropic.spot_intro q6 q32 35 q30 35 rfl rfl) (Tropic.Pack.plus
                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 33)) (Tropic.Pack.spot (Nat.pow 35 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 35))))) (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 35 34)) (Tropic.Pack.spot (Nat.pow 35 33)))) (Tropic.Lin.plus _ _ _ _ _ q180 _ q190) 0 (@Tropic.checked q6 q32 _ 35 rfl rfl) q179
                                have q193 := Iff.mpr (Tropic.Step.inv_good q6 q30 q178 rfl true false) (Classical.byContradiction q192)
                                have q194 := Tropic.Step.prod_sign q6 q20 q178 (Slot.mu s / Slot.b s) (Tropic.Op.divRow q6 q20 q30) false false q177 q193
                                have q195 := fun (q170 : Tropic.Promo q6 false q25 (Slot.mu s / Slot.b s)) => Tropic.Step.promo_sign _ _ _ _ q170 q194
                                have q196 := Tropic.Lin.plus _ _ _ _ _ q168 (Tropic.Pack.spot (Nat.pow 35 32)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q169 q195)
                                have q197 := Tropic.spot_intro q6 q32 31 (Tropic.Op.sub q6 (Slot.mu s / Slot.b s) (Slot.nu s)) 35 rfl rfl
                                have q198 := Tropic.Op.leSub q6 (Slot.mu s / Slot.b s) (Slot.nu s)
                                have q199 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.mu s / Slot.b s) (Slot.nu s))) q198 (And.left (Slot.nu_bounds s))
                                have q212 := Tropic.checked q6 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus
                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 35 8))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 35 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 35 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))
                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))))))))) 35 rfl rfl
                                have q217 := fun (q1 : ¬Scale.Mod q4 (Slot.t s * Slot.nu s)) => have q37 := (Tropic.Step.cmp_z q6 q28 (Slot.t s * Slot.nu s) q8 q1 :); have q38 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q32 2
                                  (Slot.t s) 35 rfl rfl) _ _ q35 _ _ q36 rfl q37 :); have q39 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q38) _ (Tropic.Mag.ofUnit _ _ q34 _ q33) :); have q82 := (Tropic.Mag.plus _ _ _ _
                                  (@Tropic.Mag.plus q6 q32 q34 _ (@Tropic.Mag.ofUnit q6 q32 q34 _ (@Tropic.Mag.ofOne q6 q32 _ (Tropic.spot_intro q6 q32 0 q8 35 rfl rfl))) _ q39) _ q53 :); have q100 := (fun (q97 : Tropic.Good q6 false false
                                  (Slot.nu s)) => have q98 := (Tropic.Step.prod_right q6 (Slot.t s) (Slot.nu s) (Slot.t s * Slot.nu s) rfl q97 :); (Tropic.Step.cmp_z q6 q28 (Slot.t s * Slot.nu s) q8 q1 q98 :) :); have q159 := (fun
                                  (q81 : Tropic.Cmp q6 q50 (Slot.nu s) q23) => have q101 := (Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ (Tropic.spot_intro q6 q32 7 q23 35 rfl rfl) q81 q100 (Tropic.Mag.twoMark q6 q34) :);
                                  have q126 := (Tropic.Mag.plus _ _ _ _ q96 _ (Tropic.Mag.plus _ _ _ _ q101 _ q125) :); have q127 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q8 35 rfl rfl) _ _ q36 q1 q11 _
                                  (Tropic.Mag.plus _ _ _ _ q82 _ q126) (@Tropic.checked q6 q32 _ 35 rfl rfl) :); have q142 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q127 q134) q141 :);
                                  have q151 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q142 q144) q150 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q151 q157) :) :);
                                  have q160 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q32 7 q23 35 rfl rfl) q159 :); have q164 := (fun (q79 : ¬Tropic.Cmp q6 q50 (Slot.nu s) q25) =>
                                  have q161 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q32 11 q25 35 rfl rfl) q79 :); have q162 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 7)) q160 (Tropic.Pack.spot
                                  (Nat.pow 35 11)) q161 :); (Tropic.Lin.finish q6 q32 false (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 35 3)) q35 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 11))))
                                  (Tropic.Lin.plus _ _ _ _ _ q80 _ q162) 0 (@Tropic.checked q6 q32 _ 35 rfl rfl) q100 :) :); have q165 := (Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ (Tropic.spot_intro q6 q32 11 q25 35 rfl rfl)
                                  (Classical.byContradiction q164) q100 (Tropic.Mag.twoMark q6 q34) :); have q166 := (Tropic.Mag.plus _ _ _ _ q77 _ (Tropic.Mag.plus _ _ _ _ q78 _ q165) :); have q205 := (fun
                                  (q202 : Tropic.Good q6 true false q25) => have q203 := (Tropic.Step.sign_zero _ _ q202 (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ q23) (@And.right _ _ (Slot.nu_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _
                                  (Classical.byContradiction q164) q100 q203 :) :); have q207 := (fun (q167 : ¬Tropic.Cmp q6 q50 q25 q23) => have q200 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                  (Tropic.spot_intro q6 q32 7 q23 35 rfl rfl) q167 :); have q201 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 31))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q197 q199)
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) q200 :); (Tropic.Lin.finish q6 q32 true q25 false (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.spot_intro q6 q32 11 q25 35 rfl rfl) (Tropic.Pack.plus
                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 31)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 32))))
                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.spot (Nat.pow 35 32)))
                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))))) (Tropic.Lin.plus _ _ _ _ _ q196 _ q201) 0
                                  (@Tropic.checked q6 q32 _ 35 rfl rfl) q205 :) :); have q208 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q164) q100 :); have q209 := (Tropic.Mag.weak _ _ _ _ _ _
                                  (Tropic.spot_intro q6 q32 11 q25 35 rfl rfl) _ _ (Tropic.spot_intro q6 q32 7 q23 35 rfl rfl) (Classical.byContradiction q207) q208 (Tropic.Mag.twoMark q6 q34) :); have q210 := (Tropic.Mag.plus _ _ _ _
                                  (Tropic.Mag.times _ _ _ _ q112 2) _ (Tropic.Mag.plus _ _ _ _ q124 _ q209) :); have q211 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q39 _ q53) _ (Tropic.Mag.plus _ _ _ _ q166 _ q210) :);
                                  have q213 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q8 35 rfl rfl) _ _ q36 q1 q11 _ q211 q212 :); have q214 := (Tropic.Mag.joinOut _ _ _ _
                                  (Tropic.Mag.joinOut _ _ _ _ q213 q134) q141 :); have q215 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q214 q144) q150 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q215 q157) :)
                                exact Classical.byContradiction q217)
                             | (set_option backward.isDefEq.respectTransparency false in
                                let q2 := z.toParams
                                let q3 := q2.toSettings
                                let q4 := hsumOn q3.primes (coal q2)
                                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                let q7 := Tropic.Step.one q6
                                have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (d q2)) q3.bar q7) (@Iff.refl _) (@And.right _ _ (@gaps_d q2))
                                let q9 := Scale.v q3.r
                                have q10 := Tropic.Step.cmp_link q6 q9 q3.bar q7 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                let q12 := Tropic.Step.two q6
                                have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                let q14 := slotCap q2
                                let q15 := floorWide q2
                                have q16 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q4) fun h => 2 * q4)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                                                      (fun h => q14) fun h => Tropic.Step.cost q6 q14) (Tropic.fork q6 5 (fun h => q15) fun h => Tropic.Step.cost q6 q15))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                  Scale.v (d q2)) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (Scale.v (d q2))) fun h => q3.bar)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q6 (Scale.v q3.h))
                                  (Tropic.fork q6 12 (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q6 (Scale.v q3.G)))) }) 2 (2 * q4) 7 rfl rfl
                                have q17 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q4) fun h => 2 * q4)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                                                      (fun h => q14) fun h => Tropic.Step.cost q6 q14) (Tropic.fork q6 5 (fun h => q15) fun h => Tropic.Step.cost q6 q15))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                  Scale.v (d q2)) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (Scale.v (d q2))) fun h => q3.bar)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q6 (Scale.v q3.h))
                                  (Tropic.fork q6 12 (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q6 (Scale.v q3.G)))) }) 1 q4 7 rfl rfl
                                have q18 := Tropic.Op.scaleMul q6 2 q4 (2 * q4) 1 2 rfl (Tropic.Op.castRow q6 2)
                                have q19 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q16 _ _ q17 _ _ q18)
                                let q24 := Scale.v q3.u
                                have q25 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q3.G) q24) q14) q15) (Scale.v (d q2))) q9)
                                  (Scale.v q3.h))
                                have q26 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q25)
                                have q27 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q26)
                                have q28 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q27)
                                have q29 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q4) fun h => 2 * q4)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                                                      (fun h => q14) fun h => Tropic.Step.cost q6 q14) (Tropic.fork q6 5 (fun h => q15) fun h => Tropic.Step.cost q6 q15))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                  Scale.v (d q2)) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (Scale.v (d q2))) fun h => q3.bar)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q6 (Scale.v q3.h))
                                  (Tropic.fork q6 12 (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q6 (Scale.v q3.G)))) }) 0 q7 7 rfl rfl
                                have q32 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q4) fun h => 2 * q4)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                                                   (fun h => q14) fun h => Tropic.Step.cost q6 q14) (Tropic.fork q6 5 (fun h => q15) fun h => Tropic.Step.cost q6 q15))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Scale.v
                                  (d q2)) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (Scale.v (d q2))) fun h => q3.bar)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q6 (Scale.v q3.h))
                                  (Tropic.fork q6 12 (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q6 (Scale.v q3.G)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                have q34 := @Iff.mp _ (¬Tropic.Cmp q6 q24 q14 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q29)) _ (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.marked q6 _ _ q14 _ (@Tropic.spot_intro q6 _ 4 _ 7 rfl rfl)
                                  (@Tropic.Mag.rightMark q6 _ _ q14 q27)) _ (@Tropic.Mag.weak q6 _ _ q12 q14 _ (@Tropic.spot_intro q6 _ 3 q14 7 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 _ 7 rfl rfl) (@Tropic.Step.cost_lb q6 q14)
                                  (@Tropic.Step.cmp_z q6 q24 q14 q7 q34) (@Tropic.Mag.twoMark q6 _)))
                                have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ (@Tropic.spot_intro q6 _ 3 q14 7 rfl rfl) q34 q10 _ q35 (@Tropic.checked q6 _ _ 7 rfl rfl)
                                have q37 := @Iff.mp _ (¬Tropic.Cmp q6 q14 q15 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                have q38 := @Iff.mp _ (¬Tropic.Cmp q6 q24 q15 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                have q39 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q4) fun h => 2 * q4)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                                                      (fun h => q14) fun h => Tropic.Step.cost q6 q14) (Tropic.fork q6 5 (fun h => q15) fun h => Tropic.Step.cost q6 q15))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                  Scale.v (d q2)) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (Scale.v (d q2))) fun h => q3.bar)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q6 (Scale.v q3.h))
                                  (Tropic.fork q6 12 (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q6 (Scale.v q3.G)))) }) 5 q15 7 rfl rfl
                                have q40 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q4) fun h => 2 * q4)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                                                      (fun h => q14) fun h => Tropic.Step.cost q6 q14) (Tropic.fork q6 5 (fun h => q15) fun h => Tropic.Step.cost q6 q15))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                  Scale.v (d q2)) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (Scale.v (d q2))) fun h => q3.bar)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q6 (Scale.v q3.h))
                                  (Tropic.fork q6 12 (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q6 (Scale.v q3.G)))) }) 6 (Tropic.Step.cost q6 q15) 7 rfl rfl
                                have q41 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q3.G) q24) q14) q15) (Scale.v (d q2))) q9)
                                  (Scale.v q3.h))
                                have q42 := Tropic.Mag.weak _ _ _ q12 _ _ q39 _ _ q40 (Tropic.Step.cost_lb q6 q15) (Tropic.Step.cmp_z _ _ _ _ q38) q41
                                have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ q15 _ (@Tropic.spot_intro q6 _ 6 _ 7 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q15 (Tropic.Mag.leftMark _ _ _ _ q26))) _ q42
                                have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q29)) _ q43
                                have q45 := Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ (@Tropic.spot_intro q6 _ 5 q15 7 rfl rfl) q37 q10 _ q44 (@Tropic.checked q6 _ _ 7 rfl rfl)
                                have q47 := @Iff.mp _ (¬Tropic.Cmp q6 q15 (Scale.v (d q2)) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                have q48 := @Iff.mp _ (¬Tropic.Cmp q6 q24 (Scale.v (d q2)) q7) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                                have q49 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q4) fun h => 2 * q4)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                                                      (fun h => q14) fun h => Tropic.Step.cost q6 q14) (Tropic.fork q6 5 (fun h => q15) fun h => Tropic.Step.cost q6 q15))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                  Scale.v (d q2)) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (Scale.v (d q2))) fun h => q3.bar)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q6 (Scale.v q3.h))
                                  (Tropic.fork q6 12 (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q6 (Scale.v q3.G)))) }) 7 (Scale.v (d q2)) 7 rfl rfl
                                have q50 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q4) fun h => 2 * q4)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                                                      (fun h => q14) fun h => Tropic.Step.cost q6 q14) (Tropic.fork q6 5 (fun h => q15) fun h => Tropic.Step.cost q6 q15))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                  Scale.v (d q2)) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (Scale.v (d q2))) fun h => q3.bar)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q6 (Scale.v q3.h))
                                  (Tropic.fork q6 12 (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q6 (Scale.v q3.G)))) }) 8 (Tropic.Step.cost q6 (Scale.v (d q2))) 7 rfl rfl
                                have q51 := Tropic.Mag.weak _ _ _ q12 _ _ q49 _ _ q50 (Tropic.Step.cost_lb q6 (Scale.v (d q2))) (Tropic.Step.cmp_z _ _ _ _ q48) q41
                                have q52 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 8 _ 7 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q26)) _ q51
                                have q53 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q29)) _ q52
                                have q54 := Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ (@Tropic.spot_intro q6 _ 7 _ 7 rfl rfl) q47 q10 _ q53 (@Tropic.checked q6 _ _ 7 rfl rfl)
                                have q55 := Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ (@Tropic.spot_intro q6 _ 9 _ 7 rfl rfl) q8 q10 _ (@Tropic.Mag.weak q6 _ _ q9 _ _ (@Tropic.spot_intro q6 _ 9 _ 7 rfl rfl) q7 _ q29 (@And.right _ _
                                  (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.rightMark q6 _ _ q9 (Tropic.Mag.leftMark _ _ _ _ q25))) (@Tropic.checked q6 _ _ 7 rfl rfl)
                                have q57 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                have q58 := @Iff.mp _ (¬Tropic.Cmp q6 q9 (Scale.v q3.h) q7) (@Iff.refl _) (And.left (And.right q57))
                                have q59 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q29)) _ (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 11 _ 7 rfl rfl)
                                  (@Tropic.Mag.rightMark q6 _ _ _ q25)) _ (@Tropic.Mag.weak q6 _ _ q12 _ _ (@Tropic.spot_intro q6 _ 10 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 11 _ 7 rfl rfl) (@Tropic.Step.cost_lb q6 _)
                                  (@Tropic.Step.cmp_z q6 q9 _ q7 q58) q41))
                                have q60 := Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ (@Tropic.spot_intro q6 _ 10 _ 7 rfl rfl) q58 q10 _ q59 (@Tropic.checked q6 _ _ 7 rfl rfl)
                                have q61 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q4) fun h => 2 * q4)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                                                      (fun h => q14) fun h => Tropic.Step.cost q6 q14) (Tropic.fork q6 5 (fun h => q15) fun h => Tropic.Step.cost q6 q15))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                  Scale.v (d q2)) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (Scale.v (d q2))) fun h => q3.bar)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q6 (Scale.v q3.h))
                                  (Tropic.fork q6 12 (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q6 (Scale.v q3.G)))) }) 12 (Scale.v q3.G) 7 rfl rfl
                                have q62 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q4) fun h => 2 * q4)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                                                      (fun h => q14) fun h => Tropic.Step.cost q6 q14) (Tropic.fork q6 5 (fun h => q15) fun h => Tropic.Step.cost q6 q15))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                  Scale.v (d q2)) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (Scale.v (d q2))) fun h => q3.bar)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q6 (Scale.v q3.h))
                                  (Tropic.fork q6 12 (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q6 (Scale.v q3.G)))) }) 13 (Tropic.Step.cost q6 (Scale.v q3.G)) 7 rfl rfl
                                have q63 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q3.h) (Scale.v q3.G) q7) (@Iff.refl _) (@And.right _ _ (And.right q57))
                                have q64 := Tropic.Mag.weak _ _ _ q12 _ _ q61 _ _ q62 (Tropic.Step.cost_lb q6 (Scale.v q3.G)) (Tropic.Step.cmp_z _ _ _ _ q63) q41
                                have q65 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 13 _ 7 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ q24 (Tropic.Mag.leftMark _ _ _ _ q27))) _ q64
                                have q66 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q29)) _ q65
                                have q67 := Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ (@Tropic.spot_intro q6 _ 12 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q57))) q10 _ q66 (@Tropic.checked q6 _ _ 7 rfl rfl)
                                have q69 := fun (q1 : ¬Scale.Mod q3.G q4) => have q22 := (fun (q11 : ¬Tropic.Cmp q6 q12 q4 (2 * q4)) => have q20 := (Tropic.Lin.plus q6
                                  ({ base := 7, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q4) fun h => 2 * q4)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q14) fun h =>
                                       Tropic.Step.cost q6 q14) (Tropic.fork q6 5 (fun h => q15) fun h => Tropic.Step.cost q6 q15))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Scale.v (d q2)) (Tropic.fork q6 8 (fun h =>
                                  Tropic.Step.cost q6 (Scale.v (d q2))) fun h => q3.bar)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q6 (Scale.v q3.h)) (Tropic.fork q6 12 (fun h => Scale.v q3.G)
                                  fun h => Tropic.Step.cost q6 (Scale.v q3.G)))) }) false q4 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                  (Nat.pow 7 1)) 2)))) (Tropic.Lin.ofZero _ _ false q4 _ q19) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q16 q11) :); (Tropic.Lin.finish _ _ _ _ false _
                                  (@Tropic.spot_intro q6 _ 1 q4 7 rfl rfl) _ q20 1 (@Tropic.checked q6 _ _ 7 rfl rfl) (@Tropic.Step.cmp_z q6 _ q4 q7 q1) :) :); have q23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22)
                                  (@Tropic.Step.cmp_z q6 _ q4 q7 q1) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ q29 (And.right m) q23 q28 :); have q31 := (Tropic.Mag.plus _ _ _ _ q30 _ (@Tropic.Mag.weak q6 _ _ q12 q4 _ q17 _ _ q16
                                  (Classical.byContradiction q22) (@Tropic.Step.cmp_z q6 _ q4 q7 q1) (@Tropic.Mag.twoMark q6 _)) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q17 q1 q10 _ q31 q32 :);
                                  have q46 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q36) q45 :); have q56 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q46 q54) q55 :);
                                  have q68 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q56 q60) q67 :); (Tropic.Mag.finish _ _ q68 :)
                                exact Classical.byContradiction q69)) | intro p _; (set_option backward.isDefEq.respectTransparency false in
                                                                                    let q2 := z.toParams
                                                                                    let q3 := q2.toSettings
                                                                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                    let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                    let q6 := Tropic.Step.one q5
                                                                                    have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (d q2)) q3.bar q6) (@Iff.refl _) (@And.right _ _ (@gaps_d q2))
                                                                                    let q8 := Scale.v q3.r
                                                                                    have q9 := Tropic.Step.cmp_link q5 q8 q3.bar q6 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                                                    let q10 := Scale.v q3.u
                                                                                    let q11 := slotCap q2
                                                                                    let q12 := floorWide q2
                                                                                    have q13 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5
                                                                                      (Scale.v (d q2)) q8) (Scale.v q3.h)) (Scale.v q3.G)) q10) q11) q12)
                                                                                    have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13)
                                                                                    have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                                                                                    have q16 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                                                                                    have q17 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3.bar)
                                                                                                                          fun h => Scale.v q3.h)) (Tropic.fork q5 3 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4 (fun h =>
                                                                                                                          Scale.v q3.G) fun h => Tropic.Step.cost q5 (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => coal q2 p)
                                                                                      (Tropic.fork q5 7 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q12) fun h => Tropic.Step.cost q5 q12)
                                                                                      (Tropic.fork q5 11 (fun h => Scale.v (d q2)) fun h => Tropic.Step.cost q5 (Scale.v (d q2))))) }) 1 q3.bar 7 rfl rfl
                                                                                    have q18 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3.bar)
                                                                                                                          fun h => Scale.v q3.h)) (Tropic.fork q5 3 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4 (fun h =>
                                                                                                                          Scale.v q3.G) fun h => Tropic.Step.cost q5 (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => coal q2 p)
                                                                                      (Tropic.fork q5 7 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q12) fun h => Tropic.Step.cost q5 q12)
                                                                                      (Tropic.fork q5 11 (fun h => Scale.v (d q2)) fun h => Tropic.Step.cost q5 (Scale.v (d q2))))) }) 0 q6 7 rfl rfl
                                                                                    have q19 := Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q18 (And.right (Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q7) q16
                                                                                    have q20 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                                      (@And.right _ _ (@gaps_d q2))) q9 _ q19 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                                                                    have q21 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                    have q22 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (Scale.v q3.h) q6) (@Iff.refl _) (And.left (And.right q21))
                                                                                    have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q18)) _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.marked q5 _ _ _ _
                                                                                      (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q15)) _ (@Tropic.Mag.weak q5 _ _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) _ _
                                                                                      (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) (@Tropic.Step.cost_lb q5 _) (@Tropic.Step.cmp_z q5 q8 _ q6 q22) (@Tropic.Mag.twoMark q5 _)))
                                                                                    have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q22 q9 _ q23 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                                                                    let q25 := Tropic.Step.two q5
                                                                                    have q26 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3.bar)
                                                                                                                          fun h => Scale.v q3.h)) (Tropic.fork q5 3 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4 (fun h =>
                                                                                                                          Scale.v q3.G) fun h => Tropic.Step.cost q5 (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => coal q2 p)
                                                                                      (Tropic.fork q5 7 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q12) fun h => Tropic.Step.cost q5 q12)
                                                                                      (Tropic.fork q5 11 (fun h => Scale.v (d q2)) fun h => Tropic.Step.cost q5 (Scale.v (d q2))))) }) 4 (Scale.v q3.G) 7 rfl rfl
                                                                                    have q27 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3.bar)
                                                                                                                          fun h => Scale.v q3.h)) (Tropic.fork q5 3 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4 (fun h =>
                                                                                                                          Scale.v q3.G) fun h => Tropic.Step.cost q5 (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => coal q2 p)
                                                                                      (Tropic.fork q5 7 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q12) fun h => Tropic.Step.cost q5 q12)
                                                                                      (Tropic.fork q5 11 (fun h => Scale.v (d q2)) fun h => Tropic.Step.cost q5 (Scale.v (d q2))))) }) 5 (Tropic.Step.cost q5 (Scale.v q3.G)) 7 rfl rfl
                                                                                    have q28 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q3.h) (Scale.v q3.G) q6) (@Iff.refl _) (@And.right _ _ (And.right q21))
                                                                                    have q29 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5
                                                                                      (Scale.v (d q2)) q8) (Scale.v q3.h)) (Scale.v q3.G)) q10) q11) q12)
                                                                                    have q30 := Tropic.Mag.weak _ _ _ q25 _ _ q26 _ _ q27 (Tropic.Step.cost_lb q5 (Scale.v q3.G)) (Tropic.Step.cmp_z _ _ _ _ q28) q29
                                                                                    have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _
                                                                                      (Tropic.Mag.leftMark _ _ _ _ q14))) _ q30
                                                                                    have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q18)) _ q31
                                                                                    have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q5 _ 4 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                                                      (And.right q21))) q9 _ q32 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                                                                    have q34 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q20 q24) q33
                                                                                    have q36 := @Iff.mp _ (¬Tropic.Cmp q5 q10 q11 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                                                    have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q18)) _ (@Tropic.Mag.plus q5 _ _ _
                                                                                      (@Tropic.Mag.marked q5 _ _ q11 _ (@Tropic.spot_intro q5 _ 8 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q11 (Tropic.Mag.leftMark _ _ _ _ q13))) _
                                                                                      (@Tropic.Mag.weak q5 _ _ q25 q11 _ (@Tropic.spot_intro q5 _ 7 q11 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 8 _ 7 rfl rfl) (@Tropic.Step.cost_lb q5 q11)
                                                                                      (@Tropic.Step.cmp_z q5 q10 q11 q6 q36) q29))
                                                                                    have q38 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q5 _ 7 q11 7 rfl rfl) q36 q9 _ q37 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                                                                    have q39 := @Iff.mp _ (¬Tropic.Cmp q5 q11 q12 q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                                                    have q40 := @Iff.mp _ (¬Tropic.Cmp q5 q10 q12 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                                                    have q41 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3.bar)
                                                                                                                          fun h => Scale.v q3.h)) (Tropic.fork q5 3 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4 (fun h =>
                                                                                                                          Scale.v q3.G) fun h => Tropic.Step.cost q5 (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => coal q2 p)
                                                                                      (Tropic.fork q5 7 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q12) fun h => Tropic.Step.cost q5 q12)
                                                                                      (Tropic.fork q5 11 (fun h => Scale.v (d q2)) fun h => Tropic.Step.cost q5 (Scale.v (d q2))))) }) 9 q12 7 rfl rfl
                                                                                    have q42 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3.bar)
                                                                                                                          fun h => Scale.v q3.h)) (Tropic.fork q5 3 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4 (fun h =>
                                                                                                                          Scale.v q3.G) fun h => Tropic.Step.cost q5 (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => coal q2 p)
                                                                                      (Tropic.fork q5 7 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q12) fun h => Tropic.Step.cost q5 q12)
                                                                                      (Tropic.fork q5 11 (fun h => Scale.v (d q2)) fun h => Tropic.Step.cost q5 (Scale.v (d q2))))) }) 10 (Tropic.Step.cost q5 q12) 7 rfl rfl
                                                                                    have q43 := Tropic.Mag.weak _ _ _ q25 _ _ q41 _ _ q42 (Tropic.Step.cost_lb q5 q12) (Tropic.Step.cmp_z _ _ _ _ q40) q29
                                                                                    have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q12 _ (@Tropic.spot_intro q5 _ 10 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q12 q13)) _ q43
                                                                                    have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q18)) _ q44
                                                                                    have q46 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q5 _ 9 q12 7 rfl rfl) q39 q9 _ q45 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                                                                    have q48 := @Iff.mp _ (¬Tropic.Cmp q5 q12 (Scale.v (d q2)) q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                                                    have q49 := @Iff.mp _ (¬Tropic.Cmp q5 q10 (Scale.v (d q2)) q6) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                                                                                    have q50 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3.bar)
                                                                                                                          fun h => Scale.v q3.h)) (Tropic.fork q5 3 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4 (fun h =>
                                                                                                                          Scale.v q3.G) fun h => Tropic.Step.cost q5 (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => coal q2 p)
                                                                                      (Tropic.fork q5 7 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q12) fun h => Tropic.Step.cost q5 q12)
                                                                                      (Tropic.fork q5 11 (fun h => Scale.v (d q2)) fun h => Tropic.Step.cost q5 (Scale.v (d q2))))) }) 11 (Scale.v (d q2)) 7 rfl rfl
                                                                                    have q51 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3.bar)
                                                                                                                          fun h => Scale.v q3.h)) (Tropic.fork q5 3 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4 (fun h =>
                                                                                                                          Scale.v q3.G) fun h => Tropic.Step.cost q5 (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => coal q2 p)
                                                                                      (Tropic.fork q5 7 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q12) fun h => Tropic.Step.cost q5 q12)
                                                                                      (Tropic.fork q5 11 (fun h => Scale.v (d q2)) fun h => Tropic.Step.cost q5 (Scale.v (d q2))))) }) 12 (Tropic.Step.cost q5 (Scale.v (d q2))) 7 rfl rfl
                                                                                    have q52 := Tropic.Mag.weak _ _ _ q25 _ _ q50 _ _ q51 (Tropic.Step.cost_lb q5 (Scale.v (d q2))) (Tropic.Step.cmp_z _ _ _ _ q49) q29
                                                                                    have q53 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 12 _ 7 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ q8
                                                                                      (Tropic.Mag.leftMark _ _ _ _ q15))) _ q52
                                                                                    have q54 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q18)) _ q53
                                                                                    have q55 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q5 _ 11 _ 7 rfl rfl) q48 q9 _ q54 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                                                                    have q57 := fun (q1 : ¬Scale.Mod q3.G (coal q2 p)) => have q35 := (Tropic.Mag.joinOut _ _ _ _ q34 (@Tropic.Mag.forceOut q5 _ _ _ q6 _ q18 _ _
                                                                                      (@Tropic.spot_intro q5 _ 6 _ 7 rfl rfl) q1 q9 _ (@Tropic.Mag.weak q5 _ _ q10 _ _ (@Tropic.spot_intro q5 _ 6 _ 7 rfl rfl) q6 _ q18 (@coal_lt z p)
                                                                                      (@Tropic.Step.cmp_z q5 _ _ q6 q1) (@Tropic.Mag.rightMark q5 _ _ q10 q14)) (@Tropic.checked q5 _ _ 7 rfl rfl)) :); have q47 := (Tropic.Mag.joinOut _ _ _ _
                                                                                      (Tropic.Mag.joinOut _ _ _ _ q35 q38) q46 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q47 q55) :)
                                                                                    exact Classical.byContradiction q57)

end Station
end OAI.NumberTheory.RankCircuits.Square
