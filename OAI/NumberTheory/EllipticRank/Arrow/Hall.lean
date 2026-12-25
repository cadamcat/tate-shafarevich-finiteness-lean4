-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Arrow.Score
public import OAI.NumberTheory.EllipticRank.FQ.Mill
public import OAI.NumberTheory.EllipticRank.Arrow.Chime

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
set_option synthInstance.maxSize 4096

open HX Obj
attribute [local implicit_reducible] Knobs.prod

variable (z : Performance) [z.Airy] (m : FQ.Mill z.input)
instance (z : Performance) : (no_index z.G).Light z.input.marks := z.input.marks_light

/-- Zone from mark. -/
def inscription (x : z.Mark) : m.C.Zone z.pairWire :=
  m.useOre _ (z.fine_note x)

theorem legal_inscription : Legal (z.inscription m) := by unfold inscription; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (FQ.Mill.legal_useOre m J) (legal_auto (pairWire z) J)) (Transfer.Prog.plot_read
                                                            ((ρ : (_ : PUnit.{1}) × Production) × Script.Mark (Program.script ρ.2.toProgram)) (fun ρ => Bundle (Script.cat (Program.script ρ.1.2.toProgram) (Production.shard ρ.1.2))
                                                            (Stage.Pair (Program.script ρ.1.2.toProgram).toStage (Production.shard ρ.1.2))) (fun ρ => Script.note (Program.script ρ.1.2.toProgram) (Production.shard ρ.1.2) ρ.2)
                                                            (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Production) (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Production)
                                                            (fixed Production) Transfer.Prog.empty z.1) J) ‹Plot x›))) (plot_proof fun i => fine_note z (x i))

theorem dim_inscription (x) :
    z.rate x =ₐ[z.G.v] (z.inscription m x).dim.val := by
  rw [← z.norm_note x]; exact m.dim_ingot (z.fine_note x)

theorem ht_inscription (x) :
    (m.ht (z.inscription m x)).val ≤ₐ[z.G.v] z.cost x := by
  rw [← z.fee_note x]; exact m.ht_ingot (z.fine_note x)

/-- First projection of full-pair inscription. Whole since full rate
(two volumes) forces this to saturate the volume bound. -/
@[implicit_reducible] def hall : m.C.Obj :=
  ((z.inscription m z.full).image (@Knobs.fst z.input.knobs z.padWire z.padWire)).obj

theorem cap (U : m.C.Zone z.padWire) :
    U.dim ≤ z.G.res z.volume := by
  rw [← z.pad_sz]; exact m.vol_bound _

private theorem hallVol :
    (z.hall m).num.dim = z.G.res z.volume := by
  let U := z.inscription m z.full
  let Y := U.image (@Knobs.snd z.input.knobs z.padWire z.padWire)
  have vd : U.dim = z.G.res z.volume + z.G.res z.volume := by
    have := z.dim_inscription m z.full
    rw [rate_full] at this
    dsimp [U]; (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1
                have q2 := FQ.Input.instLightGMarks (input z)
                let q3 := inscription z m (full z)
                let q4 := volume z
                let q5 := Scale.res z.G q4
                let q6 := q5 + q5
                have q7 := And.right (@And.right _ _ (@And.right _ _ (@dimensions z qi1)))
                have q8 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q4) q7
                have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                let q11 := Tropic.Step.one q10
                let q12 := Scale.R.val q5
                let q13 := q4 - q12
                have q14 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v z.G) q11 q13) (@Iff.refl _) q8
                let q16 := Tropic.Step.two q10
                let q17 := Scale.R.val (Zone.dim q3)
                let q18 := Tropic.Op.sub q10 q17 (q12 + q12)
                have q19 := Tropic.spot_intro q10 ({ base := 23, env := Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q13) fun h => q11) (Tropic.fork q10 2 (fun h => q18) fun h => q12)) (Tropic.fork q10 5
                  (Tropic.fork q10 4 (fun h => q12 + q12) fun h => q17) (Tropic.fork q10 6 (fun h => q4) (Tropic.fork q10 7 (fun h => q4 + q4) fun h => q4 + q4 - Scale.R.val (Zone.dim q3)))) }) 0 q13 23 rfl rfl
                have q20 := Tropic.spot_intro q10 ({ base := 23, env := Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q13) fun h => q11) (Tropic.fork q10 2 (fun h => q18) fun h => q12)) (Tropic.fork q10 5
                  (Tropic.fork q10 4 (fun h => q12 + q12) fun h => q17) (Tropic.fork q10 6 (fun h => q4) (Tropic.fork q10 7 (fun h => q4 + q4) fun h => q4 + q4 - Scale.R.val (Zone.dim q3)))) }) 3 q12 23 rfl rfl
                have q21 := Tropic.spot_intro q10 ({ base := 23, env := Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q13) fun h => q11) (Tropic.fork q10 2 (fun h => q18) fun h => q12)) (Tropic.fork q10 5
                  (Tropic.fork q10 4 (fun h => q12 + q12) fun h => q17) (Tropic.fork q10 6 (fun h => q4) (Tropic.fork q10 7 (fun h => q4 + q4) fun h => q4 + q4 - Scale.R.val (Zone.dim q3)))) }) 6 q4 23 rfl rfl
                have q22 := Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ q21 (Tropic.Op.subRow q10 q4 q12)
                have q23 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) 2
                have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 _ _ _ (@Tropic.spot_intro q10 _ 8 _ 23 rfl rfl) q17 _ (@Tropic.spot_intro q10 _ 5 q17 23 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 7 _ 23 rfl rfl)
                  (@Tropic.Op.subRow q10 _ q17)) _ q23
                have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 _ _ (@Tropic.Lin.radd q10 _ q4 _ (@Tropic.spot_intro q10 _ 6 q4 23 rfl rfl) q4 _ (@Tropic.spot_intro q10 _ 6 q4 23 rfl rfl) _ _
                  (@Tropic.spot_intro q10 _ 7 _ 23 rfl rfl) rfl)) _ q24
                have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 _ _ (@Tropic.Lin.radd q10 _ q12 _ (@Tropic.spot_intro q10 _ 3 q12 23 rfl rfl) q12 _ (@Tropic.spot_intro q10 _ 3 q12 23 rfl rfl) _ _
                  (@Tropic.spot_intro q10 _ 4 _ 23 rfl rfl) rfl) _ (@Tropic.Lin.radd q10 _ q18 _ (@Tropic.spot_intro q10 _ 2 q18 23 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 4 _ 23 rfl rfl) q17 _ (@Tropic.spot_intro q10 _ 5 q17 23 rfl rfl)
                  (@Tropic.Op.subRow q10 q17 _))) _ q25
                let q33 := Scale.R.val q6
                have q38 := Tropic.spot_intro q10 ({ base := 23, env := Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q13) fun h => q11) (Tropic.fork q10 2 (fun h => q18) fun h => q12)) (Tropic.fork q10 5
                  (Tropic.fork q10 4 (fun h => q12 + q12) fun h => q17) (Tropic.fork q10 6 (fun h => q4) (Tropic.fork q10 7 (fun h => q4 + q4) fun h => q4 + q4 - Scale.R.val (Zone.dim q3)))) }) 1 q11 23 rfl rfl
                have q39 := Tropic.spot_intro q10 ({ base := 23, env := Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q13) fun h => q11) (Tropic.fork q10 2 (fun h => q18) fun h => q12)) (Tropic.fork q10 5
                  (Tropic.fork q10 4 (fun h => q12 + q12) fun h => q17) (Tropic.fork q10 6 (fun h => q4) (Tropic.fork q10 7 (fun h => q4 + q4) fun h => q4 + q4 - Scale.R.val (Zone.dim q3)))) }) 2 q18 23 rfl rfl
                have q42 := Tropic.spot_intro q10 ({ base := 23, env := Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q13) fun h => q11) (Tropic.fork q10 2 (fun h => q18) fun h => q12)) (Tropic.fork q10 5
                  (Tropic.fork q10 4 (fun h => q12 + q12) fun h => q17) (Tropic.fork q10 6 (fun h => q4) (Tropic.fork q10 7 (fun h => q4 + q4) fun h => q4 + q4 - Scale.R.val (Zone.dim q3)))) }) 8 (q4 + q4 - Scale.R.val
                  (Zone.dim q3)) 23 rfl rfl
                have q43 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v z.G) q11 (q4 + q4 - Scale.R.val (Zone.dim q3))) (@Iff.refl _) this
                have q44 := Tropic.checked q10 ({ base := 23, env := Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q13) fun h => q11) (Tropic.fork q10 2 (fun h => q18) fun h => q12)) (Tropic.fork q10 5 (Tropic.fork q10 4
                  (fun h => q12 + q12) fun h => q17) (Tropic.fork q10 6 (fun h => q4) (Tropic.fork q10 7 (fun h => q4 + q4) fun h => q4 + q4 - Scale.R.val (Zone.dim q3)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
                have q54 := fun (q1 : ¬Zone.dim q3 = q6) => have q30 := (fun (q28 : Tropic.Good q10 false false q18) => q1 (@Iff.mpr _ _ (@RTrop.eq _ _ q6) (@Iff.mpr _ _ (@Tropic.Op.eqSub q10 q17 _) q28)) :); have q34 := (fun
                  (q32 : q17 = q33) => q1 (@Iff.mpr _ _ (@RTrop.eq _ _ q6) q32) :); have q35 := (Tropic.Op.impApp _ _ (@Scale.R.gap _ _ q6) (Iff.mpr (@Iff.refl _) q34) :); have q37 := (fun (q31 : ¬Tropic.Cmp q10 (Scale.v z.G) q11 q18) =>
                  @Iff.mp _ (¬¬Grow (Scale.v z.G) 1 (q17 - q33)) (@Iff.refl _) q35 (@Iff.mpr _ _ (@Iff.refl _) q31) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ q39 (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q14)
                  (Tropic.Mag.rootMark q10 (Scale.v z.G)) :); have q46 := (fun (q27 : Tropic.Cmp q10 q16 q18 (q4 + q4 - Scale.R.val (Zone.dim q3))) => have q41 := (Tropic.Mag.plus _ _ _ _ q40 _ (@Tropic.Mag.weak q10 _ _ q16 q18 _ q39 _ _
                  (@Tropic.spot_intro q10 _ 8 _ 23 rfl rfl) q27 q30 (@Tropic.Mag.twoMark q10 _)) :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ q42 _ _ q38 q43 (Tropic.Step.cmp_link _ _ _ _ q27 q30) _ q41 q44 :);
                  (Tropic.Mag.finish _ _ q45 :) :); have q51 := (fun (q15 : ¬Tropic.Cmp q10 q16 q18 q13) => have q47 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q19 q15) 2 :);
                  have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q42 q46) _ q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ _
                  (Tropic.Lin.ofZero _ _ false q18 _ q26) _ q48 :); (Tropic.Lin.finish q10 ({ base := 23, env := Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q13) fun h => q11) (Tropic.fork q10 2 (fun h => q18) fun h =>
                                                                                                q12)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => q12 + q12) fun h => q17) (Tropic.fork q10 6 (fun h => q4) (Tropic.fork q10 7 (fun h =>
                  q4 + q4) fun h => q4 + q4 - Scale.R.val (Zone.dim q3)))) }) false q18 false (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro q10 _ 2 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6))
                  (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 5)))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 23 6))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 2))) q49 0
                  (@Tropic.checked q10 _ _ 23 rfl rfl) q30 :) :); have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) q30 :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _
                  (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) q14 q52 _ (@Tropic.Mag.plus q10 _ _ _ q40 _ (@Tropic.Mag.weak q10 _ _ q16 q18 _ q39 q13 _ q19 (Classical.byContradiction q51) q30 (@Tropic.Mag.twoMark q10 _)))
                  (@Tropic.checked q10 _ _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q53 :)
                exact Classical.byContradiction q54)

  refine (z.cap m _).antisymm ?_
  have h : U ≤ (z.hall m).num.prod Y := by
    intro t a ha
    exact Zone.mem_prod.mpr ⟨Zone.act_mem_image _ ha,Zone.act_mem_image _ ha⟩
  have h := Zone.dim_mono h
  rw [vd, Zone.dim_prod] at h
  exact le_of_add_le_add_right (h.trans (by gcongr; exact z.cap m _))

instance : (z.hall m).Whole where
  den := rfl
  le V := by
    rw [← sup_eq_left]
    symm
    apply Zone.eq_of_le_of_dim_ge le_sup_left
    rw [hallVol]; exact z.cap m _

theorem dim_hall :
    (z.hall m).dim = z.G.res z.volume := (Lucid.dim _).trans (z.hallVol m)

theorem ht_hall :
    m.ht (z.hall m).num = 0 := by
  apply (m.ht_isWeight.nonneg _).antisymm'
  apply (m.ht_isWeight.image_le ..).trans
  have := z.ht_inscription m z.full
  rw [cost_full] at this
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := FQ.Input.instLightGMarks (input z)
   let q3 := m.ht (inscription z m (full z))
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Scale.R.val q3
   let q8 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q7 (@Scale.R.val ((input z).G) 0)
   let q9 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => max (q7 - 0) 0) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q8)) (Tropic.fork q6 3 (fun h => q7) (Tropic.fork q6 4 (fun h =>
     Tropic.Step.zero q6) fun h => Tropic.Op.sub q6 (max (q7 - 0) 0) q8)) }
   have q10 := Tropic.spot_intro q6 q9 4 (Tropic.Step.zero q6) 11 rfl rfl
   have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q9 2 q8 11 rfl rfl) _ _ q10 _ _ (Tropic.spot_intro q6 q9 3 q7 11 rfl rfl) (Tropic.Op.subRow q6 q7 (Tropic.Step.zero q6))
   have q12 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q9 _ _ (@Tropic.spot_intro q6 q9 5 _ 11 rfl rfl) q8 _ (Tropic.spot_intro q6 q9 2 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q9 0 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ q8))
   have q13 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12)
   have q14 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
   have q15 := Tropic.Lin.plus _ _ _ _ _ q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q10 q14)
   have q17 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q6 q9 5 _ 11 rfl rfl) (Tropic.Op.maxX q6 q8 (Tropic.Step.zero q6))
   let q27 := Tropic.Step.two q6
   have q28 := Tropic.spot_intro q6 q9 1 (Tropic.Step.one q6) 11 rfl rfl
   let q30 := Scale.v (input z).G
   have q39 := Tropic.checked q6 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) 1))) 11 rfl rfl
   have q44 := Tropic.spot_intro q6 q9 0 (max (q7 - 0) 0) 11 rfl rfl
   have q45 := @Iff.mp _ (¬Tropic.Cmp q6 q30 (Tropic.Step.one q6) (max (q7 - 0) 0)) (@Iff.refl _) this
   have q46 := Tropic.checked q6 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))) 11 rfl rfl
   have q48 := fun (q1 : ¬q3 ≤ 0) => have q20 := (fun (q19 : Tropic.Good q6 true true q7) => q1 (@Iff.mpr _ _ (@RTrop.le _ q3 _) q19) :); have q22 := (fun (q4 : ¬Tropic.Promo q6 true q7 (max (q7 - 0) 0)) =>
     have q16 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q9 0 _ 11 rfl rfl) q4 :); have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q16 (Tropic.Pack.spot (Nat.pow 11 5)) q17 :);
     (Tropic.Lin.finish q6 q9 true q7 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q6 _ 3 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 5))))
     (Tropic.Lin.plus _ _ _ _ _ q15 _ q18) 0 (@Tropic.checked q6 q9 _ 11 rfl rfl) q20 :) :); have q23 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q22) :); have q26 := (fun (q24 : Tropic.Good q6 false false q7) =>
     have q25 := (@Iff.mpr _ (Tropic.Good q6 true true q7) (@RTrop.le ((input z).G) q3 0) (Tropic.Step.of_zero q6 q7 true q24) :); (q1 q25 :) :); have q32 := (fun (q29 : ¬Tropic.Cmp q6 q30 (Tropic.Step.one q6) q8) => @Iff.mp _
     (¬¬Grow q30 1 q8) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.R.gap _ q3 _) (@Iff.mpr _ _ (@Iff.refl _) q26)) (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ q28 _ _
     (Tropic.spot_intro q6 q9 2 q8 11 rfl rfl) (Classical.byContradiction q32) (@Tropic.Step.cmp_z q6 q30 _ _ (@Iff.mp _ _ (@Iff.refl _) this)) (Tropic.Mag.rootMark q6 q30) :); have q35 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q32) (@Tropic.Step.cmp_z q6 q30 _ _ (@Iff.mp _ _ (@Iff.refl _) this)) :); have q41 := (fun (q34 : ¬Tropic.Cmp q6 q27 q8 q7) => have q36 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q6 q9 3 q7 11 rfl rfl) q34 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Lin.ofGood _ _ false q8 false _ _ q10 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q36 :);
     have q38 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q9 _ q8 _ (@Tropic.Lin.rzNeg q6 q9 _ q11)) _ q37 :); (Tropic.Lin.finish q6 q9 false q8 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q6 q9 2 q8 11 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q38 0 q39 q35 :) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q9 2 q8 11 rfl rfl) _ _ (Tropic.spot_intro q6 q9 3 q7 11 rfl rfl)
     (Classical.byContradiction q41) q35 (Tropic.Mag.twoMark q6 q30) :); have q43 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q9 q30 q27 q7 _ (Tropic.spot_intro q6 q9 3 q7 11 rfl rfl) _ _
     (@Tropic.spot_intro q6 q9 0 _ 11 rfl rfl) q23 q26 (@Tropic.Mag.twoMark q6 q30)) _ q42 :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ q28 q45 (Tropic.Step.cmp_link _ q27 _ _ q23 q26) _
     (Tropic.Mag.plus _ _ _ _ q33 _ q43) q46 :); (Tropic.Mag.finish _ _ q47 :)
   exact Classical.byContradiction q48)

/-- Mark as relation on hall. -/
def line (x : z.Mark) : (Du (z.hall m)).Sub :=
  (Du (z.hall m)).subzone (z.inscription m x)

theorem legal_line : Legal (z.line m) := by unfold line; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_subzone J) (legal_auto (Du (hall z m)) J)) (plot_proof fun i => (fun z [Airy z] m => instWholeProd) z m))
                                              (Plot.app (legal_inscription z m J) ‹Plot x›)

theorem zone_line (x) :
    (z.line m x).zone = m.ingot (z.note x) := rfl

theorem dim_line (x) :
    z.rate x =ₐ[z.G.v] (z.line m x).dim.val := by
  rw [Sub.dim_zone]; exact z.dim_inscription m x

end OAI.NumberTheory.EllipticRank.Casting.Performance
