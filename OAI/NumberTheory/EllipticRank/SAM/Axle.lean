-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Fill
public import OAI.NumberTheory.EllipticRank.XTR.Grade.Pack
public import OAI.NumberTheory.RankCircuits.Flags.Via
public import OAI.NumberTheory.RankCircuits.HX.Join

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open Flag
variable {X Y : C.Obj} {I : NSA.Obj.{0}} [G.Small I] {A : I → C.Obj}
variable {l : Legal A} {x y : ∀ i, (A i).Flag} {lx : Legal x} {ly : Legal y}

theorem via_eval (i) : (Flag.pi x l lx).Via (Hom.eval A i) (x i) := by
  intro t; rw [Hom.image_le]
  intro _ _ h; rw [Hom.mem_preimage,Hom.eval_apply]; exact Sub.eval_mem h i

theorem via_single (i) : (x i).Via (Hom.single A i) (Flag.pi x l lx) := by
  intro t; rw [Hom.image_le,cut_pi,Hom.preimage_single_pi (hA := by exact fun I => l I)
    (hU := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (legal_cut J) (Plot.app (l J) ‹Plot x_1›)) (Plot.app (lx J) ‹Plot x_1›)) (legal_auto t J))]

theorem plus_pi : Flag.pi x l lx + Flag.pi y l ly = Flag.pi (lx := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Flag.legal_add J) (Plot.app (l J) ‹Plot x_1›)) (Plot.app (lx J) ‹Plot x_1›)) (Plot.app
  (ly J) ‹Plot x_1›)) (fun i => x i + y i) l := by
  apply le_antisymm
  · intro t; refine Sub.le_iff.mpr fun _ h => ?_
    rw [cut_pi,Sub.mem_pi (hA := by exact fun I => l I) (hU := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (legal_cut J) (Plot.app (l J) ‹Plot x_1›)) (Plot.app (Plot.app (Plot.app (Flag.legal_add J) (Plot.app
                                                                    (l J) ‹Plot x_1›)) (Plot.app (lx J) ‹Plot x_1›)) (Plot.app (ly J) ‹Plot x_1›))) (legal_auto t J))]; intro i
    rw [←Hom.eval_apply]
    exact ((via_eval i).plus (via_eval i)) t (Hom.mem_image_of_mem _ h)
  · intro t
    rw [cut_pi,Sub.pi_eq_join (hA := by exact fun I => l I) (hU := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (legal_cut J) (Plot.app (l J) ‹Plot x_1›)) (Plot.app (Plot.app (Plot.app (Flag.legal_add J)
                                                                        (Plot.app (l J) ‹Plot x_1›)) (Plot.app (lx J) ‹Plot x_1›)) (Plot.app (ly J) ‹Plot x_1›))) (legal_auto t J))]
    refine Sub.join_le (hU := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (Plot.app (l J) ‹Plot x_1›)) (legal_auto (Πₕ (j : NSA.Obj.El I), A j) J)) (Plot.app (Plot.app (Plot.app
                                   (Plot.app (Hom.legal_single J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (l J)) ‹Plot x_1›)) (Plot.app (Plot.app (Plot.app (legal_cut J) (Plot.app (l J) ‹Plot x_1›)) (Plot.app (Plot.app
      (Plot.app (Flag.legal_add J) (Plot.app (l J) ‹Plot x_1›)) (Plot.app (lx J) ‹Plot x_1›)) (Plot.app (ly J) ‹Plot x_1›))) (legal_auto t J))) ?_
    intro i; exact ((via_single i).plus (via_single i)) t

theorem via_sum {x : X.Flag} {y : Y.Flag} {f : I → (X ⟶ₕ Y)}
    (h : ∀ i, x.Via (f i) y) (lf : Legal f) :
    x.Via (∑ₕ i, f i) y := by
  intro t; rw [Hom.image_le]
  refine Sub.le_iff.mpr fun _ hx => ?_
  rw [Hom.mem_preimage,Hom.sum_apply (hf := by exact fun I => lf I)]
  exact Sub.sum_mem (hx := by rename_i p4_1 p4_2; exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_apply J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (lf J) ‹Plot x›)) (legal_auto p4_2 J)) _
    fun i => h i t (Hom.mem_image_of_mem _ hx)

theorem via_copi {f : ∀ i, (A i) ⟶ₕ Y} {g : Y.Flag}
    (h : ∀ i, (x i).Via (f i) g) (lf : Legal f) :
    (Flag.pi x l lx).Via (Hom.copi f) g := by
  intro t; rw [cut_pi,Hom.image_copi_pi (hA := by exact fun I => l I) (hf := by exact fun I => lf I)
    (hU := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (legal_cut J) (Plot.app (l J) ‹Plot x_1›)) (Plot.app (lx J) ‹Plot x_1›)) (legal_auto t J))]; exact Sub.join_le
    (hU := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (Plot.app (l J) ‹Plot x_1›)) (legal_auto Y J)) (Plot.app (lf J) ‹Plot x_1›)) (Plot.app (Plot.app (Plot.app (legal_cut J)
    (Plot.app (l J) ‹Plot x_1›)) (Plot.app (lx J) ‹Plot x_1›)) (legal_auto t J))) fun i => h i t

theorem Axis.pi (h : ∀ i, Axis (x i) (y i)) : Axis (Flag.pi x l lx) (Flag.pi y l ly) := by
  rw [Axis,plus_pi]
  simp only [fun i => (h i).add,pi_zero]

theorem leak_fee {X : V.Flag} {y : Y.Flag} {f : V ⟶ₕ Y}
    {e : ℝˢ} {m : G.Mod e}
    (h : (X.shift (-e) m.neg).Via f y) (n : 0 ≤ e) :
    X.leak f y ≤ G.res e * V.dim := by
  apply (X.leak_triangle f y (X.shift (-e) m.neg) y).trans
  rw [h.leak,over_self,add_zero,add_zero]
  conv_rhs => rw [←max_eq_left (show 0 ≤ G.res e by (set_option backward.isDefEq.respectTransparency false in
                                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                     let q5 := Scale.R.val (Scale.res G e)
                                                     let q6 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q5
                                                     let q7 : (Tropic.Basis q4) := { base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => e - q5) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3
                                                       (fun h => q5) (Tropic.fork q4 4 (fun h => e) fun h => Tropic.Step.zero q4)) }
                                                     have q8 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q7 0 (e - q5) 9 rfl rfl) _ _ (Tropic.spot_intro q4 q7 3 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q7 4 e 9 rfl rfl)
                                                       (Tropic.Op.subRow q4 e q5)
                                                     have q9 := Tropic.Lin.ofGood _ _ true q5 false _ _ (Tropic.spot_intro q4 q7 4 e 9 rfl rfl) n
                                                     let q21 := Tropic.Step.two q4
                                                     have q22 := Tropic.spot_intro q4 q7 1 (Tropic.Step.one q4) 9 rfl rfl
                                                     have q24 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q5))
                                                     have q32 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) (e - q5)) (@Iff.refl _) (Tropic.Op.impApp _ _ (@Scale.res_approx G e) m)
                                                     have q36 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzNeg q4 q7 _ (@Tropic.Lin.radd q4 q7 q6 _ (Tropic.spot_intro q4 q7 2 q6 9 rfl rfl) q5 _
                                                       (Tropic.spot_intro q4 q7 3 q5 9 rfl rfl) _ _ (@Tropic.spot_intro q4 q7 5 _ 9 rfl rfl) (@Tropic.Op.subRow q4 _ q5)))
                                                     have q37 := Tropic.spot_intro q4 q7 5 (Tropic.Step.zero q4) 9 rfl rfl
                                                     have q45 := Tropic.checked q4 q7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                                                     have q47 := fun (q1 : ¬0 ≤ Scale.res G e) => have q14 := (fun (q13 : Tropic.Good q4 true false q5) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) q13) :); have q16 := (fun
                                                       (q2 : ¬Tropic.Promo q4 true q5 (e - q5)) => have q10 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q7 0 (e - q5) 9 rfl rfl) q2 :); have q11 := (Tropic.Lin.plus _ _ _ _
                                                       (Tropic.Pack.spot (Nat.pow 9 4)) q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) q10 :); have q12 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q8) _ q11 :);
                                                       (Tropic.Lin.finish q4 q7 true q5 false (Tropic.Pack.spot (Nat.pow 9 3)) (@Tropic.spot_intro q4 _ 3 q5 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 9 0))))) q12 0 (@Tropic.checked q4 q7 _ 9 rfl rfl) q14 :) :); have q17 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q16) :); have q20 := (fun
                                                       (q18 : Tropic.Good q4 false false q5) => have q19 := (@Iff.mpr _ (Tropic.Good q4 true false q5) (@RTrop.le G 0 (Scale.res G e)) (Tropic.Step.of_zero q4 q5 false q18) :); (q1 q19 :) :);
                                                       have q28 := (fun (q25 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q5) => have q26 := (Tropic.Step.of_zero q4 q5 false (@Iff.mp _ _ (@Tropic.Op.eqZero q4 q5) q25) :);
                                                       have q27 := (@Iff.mpr _ (Tropic.Good q4 true false q5) (@RTrop.le G 0 (Scale.res G e)) q26 :); (q1 q27 :) :); have q29 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 (Scale.res G e))
                                                       (Iff.mpr q24 q28) :); have q31 := (fun (q23 : ¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) q6) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q6) (@Iff.refl _) q29 (@Iff.mpr _ _
                                                       (@Iff.refl _) q23) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ (Tropic.spot_intro q4 q7 2 q6 9 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q32)
                                                       (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q34 := (Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q4 q7 3 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q7 0 (e - q5) 9 rfl rfl) q17 q20
                                                       (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q40 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q32) :); have q42 := (fun
                                                       (q35 : ¬Tropic.Cmp q4 q21 q6 q5) => have q38 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q7 3 q5 9 rfl rfl) q35 :); have q39 := (Tropic.Lin.plus _ _ _ _
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ false q6 true _ _ q37 rfl) (Tropic.Pack.spot (Nat.pow 9 3)) q38 :); (Tropic.Lin.finish q4 q7 false q6 true
                                                       (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q4 q7 2 q6 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
                                                       (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.spot
                                                       (Nat.pow 9 3)))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q39) 0 (@Tropic.checked q4 q7 _ 9 rfl rfl) q40 :) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _
                                                       (Tropic.spot_intro q4 q7 2 q6 9 rfl rfl) _ _ (Tropic.spot_intro q4 q7 3 q5 9 rfl rfl) (Classical.byContradiction q42) q40 (Tropic.Mag.twoMark q4 (Scale.v G)) :);
                                                       have q44 := (Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.plus _ _ _ _ q34 _ q43) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q7 0
                                                       (e - q5) 9 rfl rfl) _ _ q22 q32 (Tropic.Step.cmp_link _ q21 _ _ q17 q20) _ q44 q45 :); (Tropic.Mag.finish _ _ q46 :)
                                                     exact Classical.byContradiction q47))]
  exact over_le_of_le_shift (ma:=m) (by simp)

variable (x y z : V.Flag) (a b : ℝˢ) (m : G.Mod a) (n : G.Mod b)

theorem add_shift : x + y.shift a m = (x+y).shift a m := by
  rw [plus_comm,shift_add,y.plus_comm]

theorem cancel_shift : x.shift a m + y.shift (-a) m.neg = x + y := by
  rw [shift_add,add_shift,shift_shift]; simp

theorem cancel_ring :
    ringBack (x.shift a m) (y.shift (-a) m.neg) z = ringBack x y z := by
  rw [ringBack,add_shift z,cancel_shift]; rfl

end OAI.NumberTheory.EllipticRank.SAM
