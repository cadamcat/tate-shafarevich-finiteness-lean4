-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Reading
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Descent

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical ledgerD V O)

open ScaleSeq

namespace Plateau
variable {v} {tokens : V.Sector → Prop} (p : Plateau v tokens)

def loss (x : V.Sector × V.Sector) := p.space.dim - x.1.lo.leak x.2.hi

theorem len_loss (a) : (p.image a).dim ≤ p.loss (p.trimBy a) :=
  le_sub_iff_add_le.mpr (p.payLow _ (p.leaf a))

theorem span_tighten (a b c) : (p.strict a b c).1 ≤ p.h :=
  sup_le (sup_le inf_le_left inf_le_left) inf_le_left

theorem jam_weaken (a b c) : p.l ≤ (p.strict a b c).2 :=
  le_inf le_sup_left le_sup_left

theorem cover_loss (a b c) :
    p.space.dim - (p.image a ⊔ p.image b ⊔ p.image c).dim ≤ p.loss (p.strict a b c) := by
  have k x : (p.h ⊓ x).lo ≤ p.sector.up (p.image x) := by rw [p.read]; exact le_sup_left
  apply sub_le_sub_left
  apply (Sub.leak_anti_right _ (p.jam_weaken a b c).2).trans
  exact p.payHigh _ (sup_le_sup (sup_le_sup (k _) (k _)) (k _))

theorem intersection_loss (a b c) :
    (p.image a ⊓ p.image b).dim ≤ p.loss (p.strict a b c) := by
  apply le_sub_iff_add_le.mpr
  exact (add_le_add le_rfl (Sub.leak_mono_left (p.span_tighten a b c).1 _)).trans
    (p.payLow _ (inf_le_inf (p.leaf _) (p.leaf _)))

theorem rawBase : 0 < G.res (v.raw p.h p.l).val := by
  have h := p.flow_pos
  rw [F, flow, lt_div_iff₀ (dim_pos p.live),zero_mul] at h
  exact h

theorem rawLarge :
    G.Mod (v.raw p.h p.l).val ∧ 0 < v.raw p.h p.l ∧ ¬ G.Tiny (v.raw p.h p.l).val := by
  have m := v.raw_mod (bound_tight p.th) (bound_tight p.tl)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.R.val (raw v p.h p.l)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Scale.R.val (Scale.res G q2)
   let q7 := Tropic.Step.one q5
   let q8 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6
   let q9 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q2 - q6) (Tropic.fork q5 1 (fun h => q7) fun h => q8)) (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h => q2) fun h =>
     Tropic.Step.zero q5)) }
   have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q9 0 (q2 - q6) 9 rfl rfl) _ _ (Tropic.spot_intro q5 q9 3 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q9 4 q2 9 rfl rfl) (Tropic.Op.subRow q5 q2 q6)
   have q11 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzNeg _ _ _ q10)
   have q18 := fun (q16 : Tropic.Good q5 false false q6) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@Iff.mp _ _ (@RTrop.lt G _ _)
     (@rawBase G H κ C κ₂ E V O v tokens p)) (Tropic.Step.of_zero q5 q6 true q16)
   let q19 := Tropic.Step.two q5
   have q25 := fun (q22 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q6) => have q23 := (Tropic.Step.of_zero q5 q6 true (@Iff.mp _ _ (@Tropic.Op.eqZero q5 q6) q22) :);
     (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@Iff.mp _ _ (@RTrop.lt G _ _) (@rawBase G H κ C κ₂ E V O v tokens p)) q23 :)
   have q26 := Tropic.Op.impApp _ _ (@Scale.R.gap G _ _) (Iff.mpr (@Iff.refl _) q25)
   have q28 := fun (q21 : ¬Tropic.Cmp q5 (Scale.v G) q7 q8) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q8) (@Iff.refl _) q26 (@Iff.mpr _ _ (@Iff.refl _) q21)
   have q29 := Tropic.Step.cmp_link q5 (Scale.v G) q6 q7 (@Scale.R.mod G _) q18
   have q30 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q9 1 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q9 2 q8 9 rfl rfl) (Classical.byContradiction q28) q29 (Tropic.Mag.rootMark q5 (Scale.v G))
   have q33 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 q8 _ (Tropic.spot_intro q5 q9 2 q8 9 rfl rfl) q6 _ (Tropic.spot_intro q5 q9 3 q6 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 5 _ 9 rfl rfl)
     (@Tropic.Op.subRow q5 _ q6)))
   have q34 := Tropic.spot_intro q5 q9 5 (Tropic.Step.zero q5) 9 rfl rfl
   have q37 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q29
   have q39 := fun (q32 : ¬Tropic.Cmp q5 q19 q8 q6) => have q35 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q9 3 q6 9 rfl rfl) q32 :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ false q8 true _ _ q34 rfl) (Tropic.Pack.spot (Nat.pow 9 3)) q35 :);
     (Tropic.Lin.finish q5 q9 false q8 true (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q5 q9 2 q8 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot
        (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q36) 0
        (@Tropic.checked q5 q9 _ 9 rfl rfl) q37 :)
   have q40 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q9 2 q8 9 rfl rfl) _ _ (Tropic.spot_intro q5 q9 3 q6 9 rfl rfl) (Classical.byContradiction q39) q37 (Tropic.Mag.twoMark q5 (Scale.v G))
   have q56 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q7 (q2 - q6)) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) m)
   have q58 := Tropic.checked q5 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
   have q60 := fun (q1 : ¬(Scale.Mod G q2 ∧ 0 < raw v p.h p.l ∧ ¬Scale.Tiny G q2)) => have q50 := (fun (q12 : Tropic.Promo q5 true q6 q2) => have q20 := (Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.promo_cmp _ _ _ _ q12) q18 :);
     have q31 := (Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q5 q9 3 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q9 4 q2 9 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q12) q18 (Tropic.Mag.twoMark q5 (Scale.v G)) :);
     have q41 := (Tropic.Mag.plus _ _ _ _ q30 _ (Tropic.Mag.plus _ _ _ _ q31 _ q40) :); have q43 := (fun (q15 : ¬Tropic.Cmp q5 (Scale.v G) q7 q2) => have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q9 4 q2 9 rfl rfl) _ _
     (Tropic.spot_intro q5 q9 1 q7 9 rfl rfl) q15 q20 _ q41 (@Tropic.checked q5 q9 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q42 :) :); have q45 := (fun (q14 : ¬Grow (Scale.v G) 1 q2) => @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q7 q2)
     (@Iff.refl _) q14 (Classical.byContradiction q43) :); have q46 := (@Iff.mpr _ (¬¬Grow (Scale.v G) 1 q2) (Iff.refl (¬Scale.Tiny G q2)) q45 :); have q48 := (fun (q13 : ¬Tropic.Good q5 true true q2) => have q47 := (Iff.mpr (@RTrop.lt H 0
     (raw v p.h p.l)) (@Iff.mpr _ _ (@Tropic.Op.ltNot q5 _ q2) q13) :); (q1 (And.intro m (And.intro q47 q46)) :) :); (Tropic.Step.promo_sign _ _ _ _ q12 (Classical.byContradiction q48) :) :); have q51 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q5 q9 4 q2 9 rfl rfl) q50 :); have q54 := (fun (q3 : ¬Tropic.Promo q5 false q6 (q2 - q6)) => have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) q51 (Tropic.Pack.spot
     (Nat.pow 9 0)) (@Tropic.Lin.ofNotPromo q5 q9 q6 _ _ _ (Tropic.spot_intro q5 q9 0 (q2 - q6) 9 rfl rfl) q3) :); (Tropic.Lin.finish q5 q9 true q6 true (Tropic.Pack.spot (Nat.pow 9 3)) (@Tropic.spot_intro q5 _ 3 q6 9 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Lin.plus _ _ _ _ _ q11 _ q52) 0 (@Tropic.checked q5 q9 _ 9 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@Iff.mp _ _ (@RTrop.lt G _ _)
     (@rawBase G H κ C κ₂ E V O v tokens p))) :) :); have q55 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q54) :); have q57 := (Tropic.Mag.plus _ _ _ _ q30 _ (@Tropic.Mag.plus q5 q9 _ _ (@Tropic.Mag.weak q5 q9 _ q19 q6 _
     (Tropic.spot_intro q5 q9 3 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q9 0 (q2 - q6) 9 rfl rfl) q55 q18 (Tropic.Mag.twoMark q5 (Scale.v G))) _ q40) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q9 0
     (q2 - q6) 9 rfl rfl) _ _ (Tropic.spot_intro q5 q9 1 q7 9 rfl rfl) q56 (Tropic.Step.cmp_link _ q19 _ _ q55 q18) _ q57 q58 :); (Tropic.Mag.finish _ _ q59 :)
   exact Classical.byContradiction q60)

theorem space_pos : 0 < p.space.dim := by
  have g := p.rawLarge.2.1
  rw [raw,lt_div_iff₀ v.unit_pos,zero_mul,← p.room] at g
  exact g

theorem loss_ratio {x} (m : p.Near 5 x) :
    (p.loss x / p.space.dim).val =ₐ[G.v] (p.drop x).val := by
  have k := v.raw_mod (bound_tight m.t₁) (bound_tight m.t₂)
  have e : p.loss x / p.space.dim = 1 - v.raw x.1 x.2 / v.raw p.h p.l := by
    rw [loss,raw,raw,← p.room,div_div_div_cancel_right₀ v.unit_pos.ne',
      sub_div,div_self p.space_pos.ne']
  rw [e,drop,F,flow,flow,div_div_div_cancel_right₀ (dim_pos p.live).ne']
  obtain ⟨a,_,b⟩ := p.rawLarge
  rw [Scale.R.val_sub,Scale.R.val_one,Scale.R.val_div,
    ← Scale.res_div k a b,← Scale.res_one (G := G),← Scale.res_sub G.mod_one (by (set_option backward.isDefEq.respectTransparency false in
                                                                                  let q2 := Scale.R.val (raw v x.1 x.2)
                                                                                  let q3 := Scale.R.val (raw v p.h p.l)
                                                                                  let q4 := q2 / q3
                                                                                  have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                  let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                                  let q8 := Tropic.Step.one q7
                                                                                  have q13 := fun (q11 : ¬Tropic.Cmp q7 (Scale.v G) q8 q3) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q3) (@Iff.refl _) b (@Iff.mpr _ _ (@Iff.refl _) q11)
                                                                                  have q15 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => q3)
                                                                                    (Tropic.fork q7 3 (fun h => Tropic.Op.inv q7 q3) fun h => q2)) }) 2 q3 13 rfl rfl
                                                                                  have q16 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => q3)
                                                                                    (Tropic.fork q7 3 (fun h => Tropic.Op.inv q7 q3) fun h => q2)) }) 3 (Tropic.Op.inv q7 q3) 13 rfl rfl
                                                                                  have q17 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Op.inv q7 q3)
                                                                                  have q21 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => q3)
                                                                                    (Tropic.fork q7 3 (fun h => Tropic.Op.inv q7 q3) fun h => q2)) }) 0 q8 13 rfl rfl
                                                                                  have q22 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => q3)
                                                                                    (Tropic.fork q7 3 (fun h => Tropic.Op.inv q7 q3) fun h => q2)) }) 1 q4 13 rfl rfl
                                                                                  have q23 := Tropic.checked q7 ({ base := 13, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => q3)
                                                                                    (Tropic.fork q7 3 (fun h => Tropic.Op.inv q7 q3) fun h => q2)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap
                                                                                    (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                    (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                    (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                    (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))))))) 13 rfl rfl
                                                                                  have q25 := fun (q1 : ¬Scale.Mod G q4) => have q10 := (fun (q5 : Tropic.Good q7 false false q2) => Tropic.Step.cmp_z q7 (Scale.v G) q4 q8 q1
                                                                                    (@Tropic.Step.prod_left q7 q2 _ q4 (@Tropic.Op.divRow q7 q2 q3) q5) :); have q14 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q13)
                                                                                    (Tropic.Step.cmp_link q7 (Scale.v G) q2 q8 k q10) :); have q18 := (Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q15 _ _ q16 q17 q14) :);
                                                                                    have q19 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q8 13 rfl rfl))) _
                                                                                    (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q18) :); have q20 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofMul q7 _ q2 _
                                                                                    (@Tropic.spot_intro q7 _ 4 q2 13 rfl rfl) _ _ q16 q4 _ (@Tropic.spot_intro q7 _ 1 q4 13 rfl rfl) (@Tropic.Op.divRow q7 q2 q3)
                                                                                    (@Tropic.Step.cmp_z q7 _ q4 q8 q1))) _ (@Tropic.Mag.plus q7 _ _ _ (@Tropic.Mag.weak q7 _ _ _ q2 _ (@Tropic.spot_intro q7 _ 4 q2 13 rfl rfl) q8 _
                                                                                    (@Tropic.spot_intro q7 _ 0 q8 13 rfl rfl) k q10 (@Tropic.Mag.rootMark q7 _)) _ (@Tropic.Mag.weak q7 _ _ _ q8 _
                                                                                    (@Tropic.spot_intro q7 _ 0 q8 13 rfl rfl) q3 _ q15 (Classical.byContradiction q13) (Tropic.Step.cmp_link q7 (Scale.v G) q2 q8 k q10)
                                                                                    (@Tropic.Mag.rootMark q7 _))) :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q22 q1 (Tropic.Step.cmp_link q7 (Scale.v G) q2 q8 k q10) _
                                                                                    (Tropic.Mag.plus _ _ _ _ q19 _ q20) q23 :); (Tropic.Mag.finish _ _ q24 :)
                                                                                  exact Classical.byContradiction q25))]
  exact Scale.res_approx (by (set_option backward.isDefEq.respectTransparency false in
                              let q2 := Scale.R.val (raw v x.1 x.2)
                              let q3 := Scale.R.val (raw v p.h p.l)
                              let q4 := q2 / q3
                              let q5 := 1 - q4
                              have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                              let q9 := Tropic.Step.one q8
                              have q11 := fun (q6 : Tropic.Good q8 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q6)
                              have q14 := fun (q12 : ¬Tropic.Cmp q8 (Scale.v G) q9 q3) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q3) (@Iff.refl _) b (@Iff.mpr _ _ (@Iff.refl _) q12)
                              have q15 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) q11
                              have q16 := Tropic.spot_intro q8 ({ base := 15, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => q5) fun h => q3)) (Tropic.fork q8 3 (fun h => Tropic.Op.inv q8 q3)
                                (Tropic.fork q8 4 (fun h => q2) fun h => q4)) }) 2 q3 15 rfl rfl
                              have q17 := Tropic.spot_intro q8 ({ base := 15, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => q5) fun h => q3)) (Tropic.fork q8 3 (fun h => Tropic.Op.inv q8 q3)
                                (Tropic.fork q8 4 (fun h => q2) fun h => q4)) }) 3 (Tropic.Op.inv q8 q3) 15 rfl rfl
                              have q18 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Op.inv q8 q3)
                              have q19 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q16 _ _ q17 q18 q15)
                              let q21 := Tropic.Step.two q8
                              have q22 := Tropic.spot_intro q8 ({ base := 15, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => q5) fun h => q3)) (Tropic.fork q8 3 (fun h => Tropic.Op.inv q8 q3)
                                (Tropic.fork q8 4 (fun h => q2) fun h => q4)) }) 1 q5 15 rfl rfl
                              have q23 := Tropic.spot_intro q8 ({ base := 15, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => q5) fun h => q3)) (Tropic.fork q8 3 (fun h => Tropic.Op.inv q8 q3)
                                (Tropic.fork q8 4 (fun h => q2) fun h => q4)) }) 5 q4 15 rfl rfl
                              have q24 := Tropic.spot_intro q8 ({ base := 15, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => q5) fun h => q3)) (Tropic.fork q8 3 (fun h => Tropic.Op.inv q8 q3)
                                (Tropic.fork q8 4 (fun h => q2) fun h => q4)) }) 0 q9 15 rfl rfl
                              have q25 := Tropic.Lin.radd _ _ _ _ q22 _ _ q23 _ _ q24 (Tropic.Op.subRow q8 q9 q4)
                              have q26 := Tropic.Lin.ofZero _ _ false q5 _ (Tropic.Lin.rzNeg _ _ _ q25)
                              have q35 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q19
                              have q43 := Tropic.checked q8 ({ base := 15, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => q5) fun h => q3)) (Tropic.fork q8 3 (fun h => Tropic.Op.inv q8 q3)
                                (Tropic.fork q8 4 (fun h => q2) fun h => q4)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))))) 15 rfl rfl
                              have q45 := fun (q1 : ¬Scale.Mod G q5) => have q29 := (fun (q27 : Tropic.Cmp q8 q21 q5 q9) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q8 _ _ _ q9 _ q24 q5 _ q22 q1 q11 _
                                (@Tropic.Mag.weak q8 _ _ q21 q5 _ q22 q9 _ q24 q27 (@Tropic.Step.cmp_z q8 _ q5 q9 q1) (@Tropic.Mag.twoMark q8 _)) (@Tropic.checked q8 _ _ 15 rfl rfl)) :); have q32 := (fun (q20 : ¬Tropic.Cmp q8 q21 q5 q4) =>
                                have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q24 q29) (Tropic.Pack.spot (Nat.pow 15 5))
                                (Tropic.Lin.ofSmall _ _ false _ false _ _ q23 q20) :); (Tropic.Lin.finish q8
                                ({ base := 15, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => q5) fun h => q3)) (Tropic.fork q8 3 (fun h => Tropic.Op.inv q8 q3) (Tropic.fork q8 4 (fun h => q2) fun h =>
                                q4)) }) false q5 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q8 _ 1 q5 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
                                (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.spot (Nat.pow 15 5))))
                                (Tropic.Lin.plus _ _ _ _ _ q26 _ q30) 0 (@Tropic.checked q8 _ _ 15 rfl rfl) (Tropic.Step.cmp_z q8 (Scale.v G) q5 q9 q1) :) :); have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32)
                                (Tropic.Step.cmp_z q8 (Scale.v G) q5 q9 q1) :); have q34 := (Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q8 _ 4 q2 15 rfl rfl) _ _ q17 _ _ (@Tropic.spot_intro q8 _ 5 q4 15 rfl rfl)
                                (Tropic.Op.divRow q8 q2 q3) q33 :); have q36 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q34 :); have q37 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _
                                (@Tropic.spot_intro q8 _ 0 q9 15 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q35 _ q36) :); have q40 := (fun (q38 : Tropic.Good q8 false false q2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32)
                                (Tropic.Step.cmp_z q8 (Scale.v G) q5 q9 q1) (@Tropic.Step.prod_left q8 q2 _ q4 (Tropic.Op.divRow q8 q2 q3) q38) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _
                                (@Tropic.spot_intro q8 _ 4 q2 15 rfl rfl) _ _ q24 k q40 (Tropic.Mag.rootMark q8 (Scale.v G)) :); have q42 := (Tropic.Mag.plus _ _ _ _ q41 _ (@Tropic.Mag.plus q8 _ _ _
                                (@Tropic.Mag.weak q8 _ _ _ q9 _ q24 q3 _ q16 (Classical.byContradiction q14) q11 (Tropic.Mag.rootMark q8 (Scale.v G))) _ (@Tropic.Mag.weak q8 _ _ q21 q5 _ q22 q4 _ q23 (Classical.byContradiction q32)
                                (Tropic.Step.cmp_z q8 (Scale.v G) q5 q9 q1) (@Tropic.Mag.twoMark q8 _))) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q22 q1 q11 _ (Tropic.Mag.plus _ _ _ _ q37 _ q42) q43 :);
                                (Tropic.Mag.finish _ _ q44 :)
                              exact Classical.byContradiction q45))

variable {T : Scale} (lo : QS 100 ≤ T) (hi : T ≤ QS 509999900)
include lo hi

theorem len_rule {a} (ha : tokens a) :
    ((p.image a).dim / p.space.dim).val ≤ₐ[T.v] Q 0 * (v.mass a).val := by
  have u := p.label 2 ha
  have m : p.Near 5 (p.trimBy a) := (p.idle 5).mix (p.wide_near u).R
  have lt := div_le_div_of_nonneg_right (p.len_loss a) p.space_pos.le
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.R.val (Sub.dim (image p a) / dim (space p))
   let q3 := Q 0 * Scale.R.val (mass v a)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := q2 - q3
   let q8 := max q7 0
   let q9 := Tropic.Op.sub q6 q8 (Tropic.Step.zero q6)
   let q10 := Tropic.Step.one q6
   let q11 := Tropic.Step.cost q6 (Scale.v T)
   have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q13 : (Tropic.Basis q6) := { base := 29, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => max (Scale.R.val (drop p (trimBy p a)) - q3) 0) fun h => q10) (Tropic.fork q6 2 (fun h => q8) fun h =>
                                      q9)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q7) fun h => q3) (Tropic.fork q6 6 (fun h => Scale.R.val (Sub.dim (image p a)) / Scale.R.val (dim (space p))) (Tropic.fork q6 7 (fun h =>
                                      Tropic.Op.sub q6 q8 q7) fun h => Tropic.Step.zero q6)))) (Tropic.fork q6 13 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Tropic.Op.sub q6 (Scale.R.val (Sub.dim (image p a)) / Scale.R.val (dim
     (space p))) (Scale.R.val (loss p (trimBy p a)) / Scale.R.val (dim (space p)))) fun h => Scale.R.val (loss p (trimBy p a)) / Scale.R.val (dim (space p))) (Tropic.fork q6 11 (fun h => Scale.R.val (loss p (trimBy p a) / dim
     (space p)) - Scale.R.val (drop p (trimBy p a))) (Tropic.fork q6 12 (fun h => Scale.R.val (drop p (trimBy p a))) fun h => Scale.R.val (drop p (trimBy p a)) - q3))) (Tropic.fork q6 15 (Tropic.fork q6 14 (fun h => Tropic.Op.sub q6 (max
     (Scale.R.val (drop p (trimBy p a)) - q3) 0) (Scale.R.val (drop p (trimBy p a)) - q3)) fun h => q11) (Tropic.fork q6 16 (fun h => Scale.v T) (Tropic.fork q6 17 (fun h => 2) fun h => Tropic.Op.sub q6 2 (Scale.v T))))) }
   have q14 := Tropic.spot_intro q6 q13 7 (Tropic.Op.sub q6 q8 q7) 29 rfl rfl
   have q15 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro q6 q13 4 q7 29 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 q8 29 rfl rfl) (Tropic.Op.subRow q6 q8 q7)
   have q16 := Tropic.spot_intro q6 q13 8 (Tropic.Step.zero q6) 29 rfl rfl
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 3 q9 29 rfl rfl) _ _ q16 _ _ (Tropic.spot_intro q6 q13 2 q8 29 rfl rfl) (Tropic.Op.subRow q6 q8 (Tropic.Step.zero q6))
   have q18 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q17)
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ q7 _ (@Tropic.spot_intro q6 _ 4 q7 29 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 5 q3 29 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 6 _ 29 rfl rfl)
     (@Tropic.Op.subRow q6 _ q3))) _ q18
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 13 _ 29 rfl rfl) q3 _ (@Tropic.spot_intro q6 q13 5 q3 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 12 _ 29 rfl rfl) (@Tropic.Op.subRow q6 _ q3)) _
     (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 14 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 13 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 0 _ 29 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 9 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 10 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 6 _ 29 rfl rfl)
     (@Tropic.Op.subRow q6 _ _)) _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 11 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 12 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 10 _ 29 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ q20
   have q22 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q21)
   have q23 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
   let q26 := Tropic.Step.two q6
   have q33 := Tropic.checked q6 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 2)) 1))) 29 rfl rfl
   have q41 := Tropic.spot_intro q6 q13 9 (Tropic.Op.sub q6 (Scale.R.val (Sub.dim (image p a)) / Scale.R.val (dim (space p))) (Scale.R.val (loss p (trimBy p a)) / Scale.R.val (dim (space p)))) 29 rfl rfl
   have q42 := @Iff.mp (Scale.R.val (Sub.dim (image p a) / dim (space p)) ≤ Scale.R.val (loss p (trimBy p a) / dim (space p))) (Tropic.Good q6 true true (Tropic.Op.sub q6 (Scale.R.val (Sub.dim (image p a)) / Scale.R.val (dim (space p)))
     (Scale.R.val (loss p (trimBy p a)) / Scale.R.val (dim (space p))))) (@Tropic.Op.leSub q6 _ _) (@Iff.mp _ _ (@RTrop.le H _ _) lt)
   have q44 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q13 1 q10 29 rfl rfl)
   have q45 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q44)
   have q46 := Tropic.spot_intro q6 q13 16 (Scale.v T) 29 rfl rfl
   have q50 := fun (q48 : Tropic.Good q6 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q48)
   have q59 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzPlus q6 q13 _ (@Tropic.Lin.rscale q6 q13 _ _ (@Tropic.spot_intro q6 q13 17 _ 29 rfl rfl) q10 _ (Tropic.spot_intro q6 q13 1 q10 29 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _
     (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 18 _ 29 rfl rfl) _ _ q46 _ _ (@Tropic.spot_intro q6 q13 17 _ 29 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
   have q60 := Tropic.spot_intro q6 q13 18 (Tropic.Op.sub q6 2 (Scale.v T)) 29 rfl rfl
   have q61 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v T))) (Tropic.Op.leSub q6 2 (Scale.v T)) (Scale.two_le T)
   have q64 := fun (q58 : ¬Tropic.Promo q6 true q10 (Scale.v T)) => have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q46 q58) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 18))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q60 q61) :); (Tropic.Lin.finish q6 q13 true q10 true (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.spot_intro q6 q13 1 q10 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 1)) 2)))
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 18)) (Tropic.Pack.spot (Nat.pow 29 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 17)))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 18)))))
                                                                          (Tropic.Lin.plus _ _ _ _ _ q59 _ q62) 1 (@Tropic.checked q6 q13 _ 29 rfl rfl) (Tropic.Step.pos_one q6) :)
   have q65 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q64)
   have q66 := Tropic.Step.cmp_link _ q26 _ _ q65 (@Tropic.Step.cmp_z q6 _ q10 _ (@Iff.mp _ _ (@Iff.refl _) (@len_price G H κ C κ₂ E V O v tokens p T lo hi a u)))
   have q67 := Tropic.Mag.weak _ _ _ _ _ _ q46 _ _ (Tropic.spot_intro q6 q13 1 q10 29 rfl rfl) (@And.left _ _ (@budget G H κ C κ₂ E V O v tokens p T lo hi)) q66 (Tropic.Mag.rootMark q6 (Scale.v G))
   have q77 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q6 q13 14 _ 29 rfl rfl) (@Tropic.Op.maxX q6 _ _)
   have q90 := Tropic.spot_intro q6 q13 0 (max (Scale.R.val (drop p (trimBy p a)) - q3) 0) 29 rfl rfl
   have q91 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v T) q10 (max (Scale.R.val (drop p (trimBy p a)) - q3) 0)) (@Iff.refl _) (len_price _ lo hi u)
   have q92 := Tropic.checked q6 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))))) 29 rfl rfl
   have q94 := fun (q1 : ¬AlmostLE (Scale.v T) q2 q3) => have q28 := (fun (q27 : ¬Tropic.Cmp q6 (Scale.v T) q10 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q29 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28)
     (@Tropic.Step.cmp_z q6 _ q10 _ (@Iff.mp _ _ (@Iff.refl _) (@len_price G H κ C κ₂ E V O v tokens p T lo hi a u))) :); have q35 := (fun (q25 : ¬Tropic.Cmp q6 q26 q8 q9) => have q30 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q6 q13 3 q9 29 rfl rfl) q25 :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Lin.ofGood _ _ false q8 false _ _ q16 rfl) (Tropic.Pack.spot (Nat.pow 29 3)) q30 :);
     have q32 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q13 _ q8 _ (Tropic.Lin.rzNeg _ _ _ q17)) _ q31 :); (Tropic.Lin.finish q6 q13 false q8 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q6 q13 2 q8 29 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) q32 0 q33 q29 :) :); have q38 := (fun (q24 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q8 q7)) => have q36 := (Tropic.Op.maxComp q6 q7 (Tropic.Step.zero q6) q24 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q29 q36 :) :); have q39 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q38) :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8))
     (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q16 q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q14 q39) :); have q73 := (fun (q43 : Tropic.Promo q6 true q9 (Scale.R.val (loss p (trimBy p a) / dim
     (space p)) - Scale.R.val (drop p (trimBy p a)))) => have q56 := (fun (q47 : Tropic.Cmp q6 q26 q11 q10) => have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 15 q11 29 rfl rfl) _ _
     (Tropic.spot_intro q6 q13 1 q10 29 rfl rfl) q47 q50 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q52 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q13 15 q11 29 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q45 _ q51)
     (@Tropic.checked q6 q13 _ 29 rfl rfl) :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 1 q10 29 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 q8 29 rfl rfl) (Classical.byContradiction q28)
     (@Tropic.Step.cmp_z q6 _ q10 _ (@Iff.mp _ _ (@Iff.refl _) (@len_price G H κ C κ₂ E V O v tokens p T lo hi a u))) q52 :); have q54 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q6 q13 _ _ (@Tropic.Mag.weak q6 q13 _ q26 q8 _
     (Tropic.spot_intro q6 q13 2 q8 29 rfl rfl) q9 _ (Tropic.spot_intro q6 q13 3 q9 29 rfl rfl) (Classical.byContradiction q35) q29 (Tropic.Mag.twoMark q6 (Scale.v G))) _ (@Tropic.Mag.weak q6 q13 _ q26 q9 _
     (Tropic.spot_intro q6 q13 3 q9 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 11 _ 29 rfl rfl) (@Tropic.Step.promo_cmp q6 q9 _ _ q43) (@Tropic.Step.cmp_link q6 q26 q8 q9 (Classical.byContradiction q35) q29) (Tropic.Mag.twoMark q6
     (Scale.v G)))) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q13 11 _ 29 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 q10 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@loss_ratio G H κ C κ₂ E V O v tokens p _ m))
     (@Tropic.Step.cmp_link q6 q26 q9 _ (@Tropic.Step.promo_cmp q6 q9 _ _ q43) (@Tropic.Step.cmp_link q6 q26 q8 q9 (Classical.byContradiction q35) q29)) _ q54 (@Tropic.checked q6 q13 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q55 :) :);
     have q57 := (Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q6 q13 15 q11 29 rfl rfl) _ _ q46 (Tropic.Step.cost_ub _ _ q56) q50 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q68 := (Tropic.Mag.plus _ _ _ _ q45 _
     (Tropic.Mag.plus _ _ _ _ q57 _ q67) :); have q69 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q13 15 q11 29 rfl rfl) _ q68 (@Tropic.checked q6 q13 _ 29 rfl rfl) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q13 1 q10 29 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 q8 29 rfl rfl) (Classical.byContradiction q28) (@Tropic.Step.cmp_z q6 _ q10 _ (@Iff.mp _ _ (@Iff.refl _)
     (@len_price G H κ C κ₂ E V O v tokens p T lo hi a u))) q69 :); have q71 := (Tropic.Mag.plus _ _ _ _ q70 _ (@Tropic.Mag.plus q6 q13 _ _ (@Tropic.Mag.weak q6 q13 _ q26 q8 _ (Tropic.spot_intro q6 q13 2 q8 29 rfl rfl) q9 _
     (Tropic.spot_intro q6 q13 3 q9 29 rfl rfl) (Classical.byContradiction q35) q29 (Tropic.Mag.twoMark q6 (Scale.v G))) _ (@Tropic.Mag.weak q6 q13 _ q26 q9 _ (Tropic.spot_intro q6 q13 3 q9 29 rfl rfl) _ _
     (@Tropic.spot_intro q6 q13 11 _ 29 rfl rfl) (@Tropic.Step.promo_cmp q6 q9 _ _ q43) (@Tropic.Step.cmp_link q6 q26 q8 q9 (Classical.byContradiction q35) q29) (Tropic.Mag.twoMark q6 (Scale.v G)))) :);
     have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q13 11 _ 29 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 q10 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@loss_ratio G H κ C κ₂ E V O v tokens p _ m))
     (@Tropic.Step.cmp_link q6 q26 q9 _ (@Tropic.Step.promo_cmp q6 q9 _ _ q43) (@Tropic.Step.cmp_link q6 q26 q8 q9 (Classical.byContradiction q35) q29)) _ q71 (@Tropic.checked q6 q13 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q72 :) :);
     have q74 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q13 11 _ 29 rfl rfl) q73 :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q41 q42)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) q74 :); have q83 := (fun (q80 : Tropic.Good q6 true true q9) => have q81 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q6 q7 (Tropic.Step.zero q6)) q80 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q29 q81 :) :); have q85 := (fun (q4 : ¬Tropic.Promo q6 true q9 (max (Scale.R.val (drop p (trimBy p a)) - q3) 0)) => have q76 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro q6 q13 0 _ 29 rfl rfl) q4 :); have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) q76 (Tropic.Pack.spot (Nat.pow 29 14)) q77 :); have q79 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q22 _ q40) _ (Tropic.Lin.plus _ _ _ _ _ q75 _ q78) :); (Tropic.Lin.finish q6 q13 true q9 true (Tropic.Pack.spot (Nat.pow 29 3)) (@Tropic.spot_intro q6 _ 3 q9 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot
     (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.spot
     (Nat.pow 29 14))))) q79 0 (@Tropic.checked q6 q13 _ 29 rfl rfl) q83 :) :); have q86 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q85) :); have q87 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q29 :);
     have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 1 q10 29 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 q8 29 rfl rfl) (Classical.byContradiction q28) (@Tropic.Step.cmp_z q6 _ q10 _ (@Iff.mp _ _ (@Iff.refl _)
     (@len_price G H κ C κ₂ E V O v tokens p T lo hi a u))) (Tropic.Mag.rootMark q6 (Scale.v T)) :); have q89 := (Tropic.Mag.plus _ _ _ _ q88 _ (@Tropic.Mag.plus q6 q13 _ _ (@Tropic.Mag.weak q6 q13 _ q26 q8 _
     (Tropic.spot_intro q6 q13 2 q8 29 rfl rfl) q9 _ (Tropic.spot_intro q6 q13 3 q9 29 rfl rfl) (Classical.byContradiction q35) q29 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q13 _ q26 q9 _
     (Tropic.spot_intro q6 q13 3 q9 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 0 _ 29 rfl rfl) q86 q87 (@Tropic.Mag.twoMark q6 _))) :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ q90 _ _ (Tropic.spot_intro q6 q13 1 q10 29 rfl rfl) q91
     (Tropic.Step.cmp_link _ q26 _ _ q86 q87) _ q89 q92 :); (Tropic.Mag.finish _ _ q93 :)
   exact Classical.byContradiction q94)

theorem direct_rule {a b c}
    (u : p.Label 2 a) (w : p.Label 2 b) (z : p.Label 2 c)
    (ta : T.Tiny (1 - v.mass (a ⊔ b ⊔ c)).val)
    (tb : T.Tiny (v.mass (a ⊓ b)).val)
    (tc : T.Tiny (v.mass ((a ⊔ b) ⊓ c)).val) :
    T.Tiny ((p.space.dim - (p.image a ⊔ p.image b ⊔ p.image c).dim) / p.space.dim).val ∧
    T.Tiny ((p.image a ⊓ p.image b).dim / p.space.dim).val := by
  have m : p.Near 5 (p.strict a b c) := (p.span_near u w z).mix (p.jam_near u w)
  have k {e} (n : 0 ≤ e) (l : e ≤ p.loss (p.strict a b c)) :
      T.Tiny (e / p.space.dim).val := by
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := dim (space p)
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Scale.R.val e / Scale.R.val q2
     let q7 := loss p (strict p a b c)
     let q8 := Scale.R.val (drop p (strict p a b c))
     let q9 := Tropic.Step.cost q5 (Scale.v T)
     let q10 := Tropic.Step.one q5
     have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q12 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q10) fun h => Scale.v T)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => Scale.R.val
                                        (q7 / q2) - q8) fun h => q6) (Tropic.fork q5 5 (fun h => Tropic.Op.sub q5 q6 (Scale.R.val q7 / Scale.R.val q2)) fun h => Scale.R.val q7 / Scale.R.val q2))) (Tropic.fork q5 9 (Tropic.fork q5 7
       (fun h => q8) (Tropic.fork q5 8 (fun h => q8 - 0) fun h => Tropic.Step.zero q5)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => Tropic.Op.sub q5 (max (q8 - 0) 0) (q8 - 0)) fun h => max (q8 - 0) 0) (Tropic.fork q5 12 (fun h => 2)
       fun h => Tropic.Op.sub q5 2 (Scale.v T)))) }
     have q13 := Tropic.spot_intro q5 q12 5 (Tropic.Op.sub q5 q6 (Scale.R.val q7 / Scale.R.val q2)) 11 rfl rfl
     have q14 := Tropic.spot_intro q5 q12 6 (Scale.R.val q7 / Scale.R.val q2) 11 rfl rfl
     have q15 := Tropic.Op.subRow q5 q6 (Scale.R.val q7 / Scale.R.val q2)
     have q16 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ (Tropic.spot_intro q5 q12 4 q6 11 rfl rfl) q15
     have q17 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q12 3 _ 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 7 q8 11 rfl rfl) _ _ q14 (@Tropic.Op.subRow q5 _ q8)
     have q18 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
     have q19 := @IsStrictOrderedRing.toMulPosStrictMono _ _ _ (@Scale.instIsStrictOrderedRingR H)
     have q20 := @MulPosReflectLE.toMulPosReflectLT _ _ _ (@MulPosStrictMono.toMulPosReflectLE _ _ _ _ q19)
     have q21 := LT.lt.le (@space_pos G H κ C κ₂ E V O v tokens p)
     have q22 := @div_le_div_of_nonneg_right _ _ _ q20 _ _ _ l q21
     have q23 := @Iff.mp (Scale.R.val (e / q2) ≤ Scale.R.val (q7 / q2)) (Tropic.Good q5 true true (Tropic.Op.sub q5 q6 (Scale.R.val q7 / Scale.R.val q2))) (@Tropic.Op.leSub q5 q6 _) (Iff.mp (@RTrop.le H _ _) q22)
     have q24 := Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q13 q23)
     have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 8 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 9 _ 11 rfl rfl) q8 _ (Tropic.spot_intro q5 q12 7 q8 11 rfl rfl) (@Tropic.Op.subRow q5 q8 _)) _
       (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 10 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 8 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 11 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
     have q28 := Tropic.spot_intro q5 q12 9 (Tropic.Step.zero q5) 11 rfl rfl
     have q29 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
     have q30 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q27) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q28 q29)
     have q32 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q5 q12 10 _ 11 rfl rfl) (@Tropic.Op.maxX q5 _ _)
     let q40 := Tropic.Step.two q5
     have q49 := @IsStrictOrderedRing.toPosMulStrictMono _ _ _ (@Scale.instIsStrictOrderedRingR H)
     have q50 := @PosMulReflectLE.toPosMulReflectLT _ _ _ (@PosMulStrictMono.toPosMulReflectLE _ _ _ _ q49)
     have q51 := @Iff.mp _ (Tropic.Good q5 true false q6) (@RTrop.le H 0 (e / q2)) (@div_nonneg _ _ _ q50 _ _ n q21)
     have q57 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q12 1 q10 11 rfl rfl)
     have q58 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q57)
     have q59 := Tropic.spot_intro q5 q12 2 (Scale.v T) 11 rfl rfl
     have q63 := fun (q61 : Tropic.Good q5 false false q9) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q61)
     have q72 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzPlus q5 q12 _ (@Tropic.Lin.rscale q5 q12 _ _ (@Tropic.spot_intro q5 q12 12 _ 11 rfl rfl) q10 _ (Tropic.spot_intro q5 q12 1 q10 11 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _
       (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 13 _ 11 rfl rfl) _ _ q59 _ _ (@Tropic.spot_intro q5 q12 12 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
     have q73 := Tropic.spot_intro q5 q12 13 (Tropic.Op.sub q5 2 (Scale.v T)) 11 rfl rfl
     have q74 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v T))) (Tropic.Op.leSub q5 2 (Scale.v T)) (Scale.two_le T)
     have q77 := fun (q71 : ¬Tropic.Promo q5 true q10 (Scale.v T)) => have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q59 q71) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 13))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q73 q74) :); (Tropic.Lin.finish q5 q12 true q10 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q12 1 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 13)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12)))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13)))))
                                                                            (Tropic.Lin.plus _ _ _ _ _ q72 _ q75) 1 (@Tropic.checked q5 q12 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
     have q78 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q77)
     have q79 := Tropic.Step.cmp_link _ q40 _ _ q78 (@Tropic.Step.cmp_z q5 _ q10 _ (@Iff.mp _ _ (@Iff.refl _) (@channel G H κ C κ₂ E V O v tokens p T lo hi a b c u w z ta tb tc)))
     have q80 := Tropic.Mag.weak _ _ _ _ _ _ q59 _ _ (Tropic.spot_intro q5 q12 1 q10 11 rfl rfl) (@And.left _ _ (@budget G H κ C κ₂ E V O v tokens p T lo hi)) q79 (Tropic.Mag.rootMark q5 (Scale.v G))
     have q85 := Tropic.spot_intro q5 q12 3 (Scale.R.val (q7 / q2) - q8) 11 rfl rfl
     have q86 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q10 (Scale.R.val (q7 / q2) - q8)) (@Iff.refl _) (loss_ratio _ m)
     have q87 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) 11 rfl rfl
     have q89 := fun (q1 : ¬Scale.Tiny T (Scale.R.val (e / q2))) => have q38 := (fun (q37 : ¬Tropic.Cmp q5 (Scale.v T) q10 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q37) :); have q39 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q38) (@Tropic.Step.cmp_z q5 _ q10 _ (@Iff.mp _ _ (@Iff.refl _) (@channel G H κ C κ₂ E V O v tokens p T lo hi a b c u w z ta tb tc))) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q12 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q6 11 rfl rfl) (Classical.byContradiction q38) (@Tropic.Step.cmp_z q5 _ q10 _ (@Iff.mp _ _ (@Iff.refl _)
       (@channel G H κ C κ₂ E V O v tokens p T lo hi a b c u w z ta tb tc))) (Tropic.Mag.rootMark q5 (Scale.v T)) :); have q45 := (fun (q25 : Tropic.Promo q5 true q6 q8) => have q35 := (fun (q26 : ¬Tropic.Promo q5 true q8 (max
       (q8 - 0) 0)) => have q31 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q12 11 _ 11 rfl rfl) q26 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))) q31 (Tropic.Pack.spot
       (Nat.pow 11 10)) q32 :); (Tropic.Lin.finish q5 q12 true q8 true (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.spot_intro q5 q12 7 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.spot
       (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))) (Tropic.Pack.spot
       (Nat.pow 11 10)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q33) 0 (@Tropic.checked q5 q12 _ 11 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q25) :) :); have q36 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q35) :);
       have q41 := (Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q25) q39 :); have q43 := (Tropic.Mag.plus _ _ _ _ q42 _ (@Tropic.Mag.plus q5 q12 _ _ (@Tropic.Mag.weak q5 q12 _ q40 q6 _
       (Tropic.spot_intro q5 q12 4 q6 11 rfl rfl) q8 _ (Tropic.spot_intro q5 q12 7 q8 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q25) q39 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q12 _ q40 q8 _
       (Tropic.spot_intro q5 q12 7 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 11 _ 11 rfl rfl) q36 q41 (@Tropic.Mag.twoMark q5 _))) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q12 11 _ 11 rfl rfl) _ _
       (Tropic.spot_intro q5 q12 1 q10 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@channel G H κ C κ₂ E V O v tokens p T lo hi a b c u w z ta tb tc)) (Tropic.Step.cmp_link _ q40 _ _ q36 q41) _ q43 (@Tropic.checked q5 q12 _ 11 rfl rfl) :);
       (Tropic.Mag.finish _ _ q44 :) :); have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q12 7 q8 11 rfl rfl) q45 :); have q53 := (fun (q48 : Tropic.Good q5 true true q6) => Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q38) (@Tropic.Step.cmp_z q5 _ q10 _ (@Iff.mp _ _ (@Iff.refl _) (@channel G H κ C κ₂ E V O v tokens p T lo hi a b c u w z ta tb tc))) (Tropic.Step.sign_zero _ _ q51 q48) :); have q55 := (fun
       (q3 : ¬Tropic.Promo q5 true q6 (Scale.R.val (q7 / q2) - q8)) => have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) q46 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
       (@Tropic.Lin.ofNotPromo q5 q12 q6 _ _ _ (@Tropic.spot_intro q5 q12 3 _ 11 rfl rfl) q3) :); (Tropic.Lin.finish q5 q12 true q6 true (Tropic.Pack.spot (Nat.pow 11 4)) (@Tropic.spot_intro q5 _ 4 q6 11 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q47) 0 (@Tropic.checked q5 q12 _ 11 rfl rfl) q53 :) :); have q56 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q55) :); have q69 := (fun (q60 : Tropic.Cmp q5 q40 q9 q10) => have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q10 11 rfl rfl) q60 q63
       (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q65 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q9 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q58 _ q64) (@Tropic.checked q5 q12 _ 11 rfl rfl) :);
       have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q6 11 rfl rfl) (Classical.byContradiction q38) (@Tropic.Step.cmp_z q5 _ q10 _ (@Iff.mp _ _ (@Iff.refl _)
       (@channel G H κ C κ₂ E V O v tokens p T lo hi a b c u w z ta tb tc))) q65 :); have q67 := (Tropic.Mag.plus _ _ _ _ q66 _ (@Tropic.Mag.weak q5 q12 _ q40 q6 _ (Tropic.spot_intro q5 q12 4 q6 11 rfl rfl) _ _
       (@Tropic.spot_intro q5 q12 3 _ 11 rfl rfl) q56 q39 (Tropic.Mag.twoMark q5 (Scale.v G))) :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q12 3 _ 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q10 11 rfl rfl)
       (@Iff.mp _ _ (@Iff.refl _) (@loss_ratio G H κ C κ₂ E V O v tokens p _ m)) (Tropic.Step.cmp_link _ q40 _ _ q56 q39) _ q67 (@Tropic.checked q5 q12 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :) :);
       have q70 := (Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q5 q12 0 q9 11 rfl rfl) _ _ q59 (Tropic.Step.cost_ub _ _ q69) q63 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q81 := (Tropic.Mag.plus _ _ _ _ q58 _
       (Tropic.Mag.plus _ _ _ _ q70 _ q80) :); have q82 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q9 11 rfl rfl) _ q81 (@Tropic.checked q5 q12 _ 11 rfl rfl) :); have q83 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q12 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q6 11 rfl rfl) (Classical.byContradiction q38) (@Tropic.Step.cmp_z q5 _ q10 _ (@Iff.mp _ _ (@Iff.refl _)
       (@channel G H κ C κ₂ E V O v tokens p T lo hi a b c u w z ta tb tc))) q82 :); have q84 := (Tropic.Mag.plus _ _ _ _ q83 _ (@Tropic.Mag.weak q5 q12 _ q40 q6 _ (Tropic.spot_intro q5 q12 4 q6 11 rfl rfl) _ _
       (@Tropic.spot_intro q5 q12 3 _ 11 rfl rfl) q56 q39 (Tropic.Mag.twoMark q5 (Scale.v G))) :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ q85 _ _ (Tropic.spot_intro q5 q12 1 q10 11 rfl rfl) q86
       (Tropic.Step.cmp_link _ q40 _ _ q56 q39) _ q84 q87 :); (Tropic.Mag.finish _ _ q88 :)
     exact Classical.byContradiction q89)
  exact ⟨k (sub_nonneg.mpr (Sub.dim_le _)) (p.cover_loss ..),
    k (Sub.dim_nonneg _) (p.intersection_loss ..)⟩

end Plateau
end OAI.NumberTheory.RankCircuits.XTR.Vertical
