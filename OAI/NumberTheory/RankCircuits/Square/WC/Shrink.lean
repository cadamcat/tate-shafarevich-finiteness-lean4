-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Pole

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
open scoped HX.Sizes

set_option synthInstance.maxSize 4096

namespace Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y Z R : C.Obj} {X' Y' Z' R' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'} {e : W.Bundle R R'}

variable {X₀ Y₀ : HPrime → H.Obj}
  {a₀ : W.Bundle X X₀} {b₀ : W.Bundle Y Y₀}
  {i : ∀ p, X₀ p ⟶ₕ X' p} {j : ∀ p, Y₀ p ⟶ₕ Y' p}
  {s : Scale}

/-- Wear through a smaller hot lattice. -/
def wear (a : W.Bundle X X') (i : ∀ p, X₀ p ⟶ₕ X' p) (U : X.Sub) (p : HPrime) : G.R :=
  (a.red p U).leak (i p).range

def fee (a : W.Bundle X X') (i : ∀ p, X₀ p ⟶ₕ X' p) (U : X.Sub) : G.R :=
  Scale.sumOn t.pays (a.wear i U)

theorem legal_wear : Legal (@wear G _ C _ H t W) := by unfold wear; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                                         fun J_5 r_4 x_5 a => plot_fun fun J_6 r_5 x_6 a => Plot.app (Plot.app (Plot.app (Sub.legal_leak J_6) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_1› J_6) (Plot.app
                                                         (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6)
                                                         (plot_id J_6))))))) ‹Plot x_6›)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_red J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app
                                                         (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6)
                                                         (plot_id J_6))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6)
                                                         (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_6) (Plot.app (legal_ieval_const r_3 J_6)
                                                         (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))) ‹Plot x_6›) (Plot.app (Plot.asLegal ‹Plot x_5› J_6) (Plot.app
                                                         (legal_ieval_const r_5 J_6) (plot_id J_6))))) (Plot.app (Plot.app (Plot.app (Hom.legal_range J_6) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_2› J_6) (Plot.app
  (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))) ‹Plot x_6›)) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_1› J_6) (Plot.app
  (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))) ‹Plot x_6›)) (Plot.app (Plot.app
  (Plot.asLegal ‹Plot x_4› J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))) ‹Plot x_6›))
theorem legal_fee : Legal (@fee G _ C _ H t W) := by unfold fee; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                                       fun J_5 r_4 x_5 a => Plot.app (Plot.app (Plot.app (Plot.app (Scale.legal_sumOn J_5) (legal_auto hPrimes J_5)) (legal_auto t.pays J_5)) (plot_proof fun i => Roof.pays_light t)) (Plot.app
  (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_wear J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
  (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
  (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app
  (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_5) (Plot.app
  (legal_ieval_const r_4 J_5) (plot_id J_5)))) ‹Plot x_5›)

/-- A smaller-lattice label on the same cold object, specialising via
`i`, with sharp volume change. Asymptotics through `s` (default `r`). -/
structure Shrink (a : W.Bundle X X') (a₀ : W.Bundle X X₀) (i : ∀ p, X₀ p ⟶ₕ X' p)
    (s : Scale := t.r) : Prop where
  le : @LE.le Scale _ s t.r
  legal_i : Legal i
  spec {p : HPrime} : p ∈ t.pays → a₀.Spec a p (Hom.id X) (i p)
  pole_zero : a₀.pole a (Hom.id X) =ₐ[s.v] 0
  volume : a₀.vol =ₐ[s.v] a.vol - a.fee i ⊤

theorem legal_wear_p (a : W.Bundle X X') (hx : Legal X₀) (hi : Legal i) (U : X.Sub) :
    Legal (a.wear i U) := by
  have hx' : Legal X' := a.legal_hot
  exact fun I =>
          Plot.app
            (Plot.app
              (Plot.app (Plot.app (Plot.app (Plot.app (legal_wear I) (legal_auto X I)) (hx' I)) (hx I))
                (legal_auto a I))
              (hi I))
            (legal_auto U I)

theorem wear_nonneg (a : W.Bundle X X') (i : ∀ p, X₀ p ⟶ₕ X' p) (U : X.Sub) (p : HPrime) :
    0 ≤ a.wear i U p := Sub.leak_nonneg ..

theorem fee_nonneg (a : W.Bundle X X') (hx : Legal X₀) (hi : Legal i) (U : X.Sub) :
    0 ≤ a.fee i U :=
  Scale.sumOn_nonneg t.pays (a.legal_wear_p hx hi U) (fun _ _ => wear_nonneg ..)

theorem wear_top [W.Sound] (a : W.Bundle X X') (i : ∀ p, X₀ p ⟶ₕ X' p) (hp : p ∈ t.primes) :
    a.wear i ⊤ p = (X' p).dim - (i p).range.dim := by
  simp [wear, a.red_top hp]

theorem fee_vanish (a : W.Bundle X X') (hx : Legal X₀) (hi : Legal i) (U : X.Sub)
    (h : ∀ p ∈ t.pays, a.red p U ≤ (i p).range) : a.fee i U = 0 := by
  symm
  rw [← reval_zero (HMeasure.count t.pays)]
  refine Scale.sumOn_congr t.pays ?_ (a.legal_wear_p hx hi U) ?_
  · exact fun I => plot_fun fun J r x a => legal_auto 0 J
  · exact fun p hp => (Sub.leak_eq_zero.mpr (h p hp)).symm

theorem fee_id (a : W.Bundle X X') (U : X.Sub) : a.fee (fun p => Hom.id (X' p)) U = 0 := by
  have h : Legal X' := a.legal_hot
  refine a.fee_vanish h ?_ U ?_
  · exact fun I => plot_fun fun J r x a => Plot.app (Hom.legal_id J) (Plot.app (h J) ‹Plot x›)
  · intro p hp s x _
    simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]

theorem range_prod_eq (f : X ⟶ₕ Y) (g : Z ⟶ₕ R) :
    (f.prod g).range = f.range.prod g.range := by
  ext
  simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom,El.exists_pair,El.ext_iff]

theorem wear_prod [W.Sound] (a : W.Bundle X X') (b : W.Bundle Y Y')
    (i : ∀ p, X₀ p ⟶ₕ X' p) (j : ∀ p, Y₀ p ⟶ₕ Y' p)
    (U : X.Sub) (V : Y.Sub) (hp : p ∈ t.primes) :
    (a ×ᵥ b).wear (fun p => (i p).prod (j p)) (U.prod V) p =
      a.wear i U p + b.wear j V p := by
  simp [wear,range_prod_eq,a.red_prod b hp,Sub.leak_prod]

theorem fee_prod [W.Sound] (a : W.Bundle X X') (b : W.Bundle Y Y')
    (hx : Legal X₀) (hy : Legal Y₀) (hi : Legal i) (hj : Legal j)
    (U : X.Sub) (V : Y.Sub) :
    (a ×ᵥ b).fee (fun p => (i p).prod (j p)) (U.prod V) =
      a.fee i U + b.fee j V := by
  have ha : Legal X' := a.legal_hot
  have hb : Legal Y' := b.legal_hot
  unfold fee
  rw [← Scale.sumOn_add t.pays (a.legal_wear_p hx hi U) (b.legal_wear_p hy hj V)]
  (refine Scale.sumOn_congr t.pays ?_ ?_ (fun p hp => a.wear_prod b i j U V (t.only hp)); exacts [fun I => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_wear I) (legal_auto (X ×ₕ Y) I)) (plot_fun fun J r x a => Plot.app
     (Plot.app (Obj.legal_prod J) (Plot.app (ha J) ‹Plot x›)) (Plot.app (hb J) ‹Plot x›))) (plot_fun fun J r x a => Plot.app (Plot.app (Obj.legal_prod J) (Plot.app (hx J) ‹Plot x›)) (Plot.app (hy J) ‹Plot x›))) (legal_auto (a ×ᵥ b) I))
     (plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_prod J) (Plot.app (hx J) ‹Plot x›)) (Plot.app (ha J) ‹Plot x›)) (Plot.app (hy J) ‹Plot x›)) (Plot.app (hb J) ‹Plot x›)) (Plot.app
     (hi J) ‹Plot x›)) (Plot.app (hj J) ‹Plot x›))) (legal_auto (Sub.prod U V) I), fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_add J) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
     (legal_wear J) (legal_auto X J)) (ha J)) (hx J)) (legal_auto a J)) (hi J)) (legal_auto U J)) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_wear J) (legal_auto Y J)) (hb J)) (hy J))
     (legal_auto b J)) (hj J)) (legal_auto V J)) ‹Plot x›)])

namespace Shrink

theorem mono (h : a.Shrink a₀ i s) {s' : Scale} (hs : s' ≤ s) :
    a.Shrink a₀ i s' :=
  ⟨hs.trans h.le, h.legal_i, h.spec, by (set_option backward.isDefEq.respectTransparency false in
                                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                         let q5 := Tropic.Step.one q4
                                         let q6 := Scale.R.val (pole a₀ a (Hom.id X)) - 0
                                         have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v s) q5 q6) (@Iff.refl _) (pole_zero h)
                                         let q10 := Tropic.Step.cost q4 (Scale.v s')
                                         have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         let q12 := Tropic.Op.sub q4 2 (Scale.v s')
                                         let q13 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v s')) (Tropic.fork q4 3 (fun h => q6)
                                           (Tropic.fork q4 4 (fun h => 2) fun h => q12)) }
                                         have q14 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q13 1 q5 11 rfl rfl)
                                         have q15 := Tropic.Mag.ofUnit _ _ (Scale.v s) _ (Tropic.Mag.negUnit _ _ _ q14)
                                         have q16 := Tropic.spot_intro q4 q13 2 (Scale.v s') 11 rfl rfl
                                         let q18 := Tropic.Step.two q4
                                         have q21 := fun (q19 : Tropic.Good q4 false false q10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q19)
                                         have q29 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 q13 _ (@Tropic.Lin.rscale q4 q13 _ _ (@Tropic.spot_intro q4 q13 4 _ 11 rfl rfl) q5 _ (Tropic.spot_intro q4 q13 1 q5 11 rfl rfl) 1 2
                                           (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q13 q12 _ (@Tropic.spot_intro q4 q13 5 q12 11 rfl rfl) _ _ q16 _ _ (@Tropic.spot_intro q4 q13 4 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                         have q30 := @Iff.mp _ (Tropic.Good q4 true true q12) (Tropic.Op.leSub q4 2 (Scale.v s')) (Scale.two_le s')
                                         have q31 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q4 q13 5 q12 11 rfl rfl) q30
                                         have q34 := fun (q28 : ¬Tropic.Promo q4 true q5 (Scale.v s')) => have q32 := (Tropic.Lin.plus q4 q13 true q5 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                           (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q16 q28) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q31 :);
                                           (Tropic.Lin.finish q4 q13 true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q13 1 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                              (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
                                              (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q32) 1 (@Tropic.checked q4 q13 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                                         have q35 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q34)
                                         have q36 := Tropic.Step.cmp_link _ q18 _ _ q35 (Tropic.Step.cmp_z _ _ _ _ q8)
                                         have q37 := Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ (Tropic.spot_intro q4 q13 1 q5 11 rfl rfl) hs q36 (Tropic.Mag.rootMark q4 (Scale.v s))
                                         have q41 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                                         have q43 := fun (q1 : ¬AlmostEq (Scale.v s') (Scale.R.val (pole a₀ a (Hom.id X))) 0) => have q7 := (fun (q2 : ¬Tropic.Cmp q4 (Scale.v s') q5 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q2) :);
                                           have q9 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q7) (Tropic.Step.cmp_z _ _ _ _ q8) :); have q26 := (fun (q17 : Tropic.Cmp q4 q18 q10 q5) =>
                                           have q22 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q5 11 rfl rfl) q17 q21 (Tropic.Mag.twoMark q4 (Scale.v s)) :);
                                           have q23 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q13 0 q10 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q15 _ q22) (@Tropic.checked q4 q13 _ 11 rfl rfl) :);
                                           have q24 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 3 q6 11 rfl rfl) (Classical.byContradiction q7)
                                           (Tropic.Step.cmp_z _ _ _ _ q8) q23 :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 3 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q5 11 rfl rfl) q8 q9 _ q24
                                           (@Tropic.checked q4 q13 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q25 :) :); have q27 := (Tropic.Mag.weak q4 q13 (Scale.v s) q18 q10 (Tropic.Pack.spot (Nat.pow 11 0))
                                           (Tropic.spot_intro q4 q13 0 q10 11 rfl rfl) (Scale.v s') (Tropic.Pack.spot (Nat.pow 11 2)) q16 (Tropic.Step.cost_ub _ _ q26) q21 (Tropic.Mag.twoMark q4 (Scale.v s)) :);
                                           have q38 := (Tropic.Mag.plus _ _ _ _ q15 _ (Tropic.Mag.plus _ _ _ _ q27 _ q37) :); have q39 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl) _ q38
                                           (@Tropic.checked q4 q13 _ 11 rfl rfl) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 3 q6 11 rfl rfl)
                                           (Classical.byContradiction q7) (Tropic.Step.cmp_z _ _ _ _ q8) q39 :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 3 q6 11 rfl rfl) _ _
                                           (Tropic.spot_intro q4 q13 1 q5 11 rfl rfl) q8 q9 _ q40 q41 :); (Tropic.Mag.finish _ _ q42 :)
                                         exact Classical.byContradiction q43), by (set_option backward.isDefEq.respectTransparency false in
                                                                                   let q2 := Scale.R.val (vol a) - Scale.R.val (fee a i ⊤)
                                                                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                   let q6 := Tropic.Step.one q5
                                                                                   let q7 := Scale.R.val (vol a₀) - q2
                                                                                   have q9 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v s) q6 q7) (@Iff.refl _) (volume h)
                                                                                   let q11 := Tropic.Step.cost q5 (Scale.v s')
                                                                                   have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                   let q13 := Tropic.Op.sub q5 2 (Scale.v s')
                                                                                   let q14 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q11) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.v s'))
                                                                                                                      (Tropic.fork q5 3 (fun h => q7) (Tropic.fork q5 4 (fun h => 2) fun h => q13)) }
                                                                                   have q15 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl)
                                                                                   have q16 := Tropic.Mag.ofUnit _ _ (Scale.v s) _ (Tropic.Mag.negUnit _ _ _ q15)
                                                                                   have q17 := Tropic.spot_intro q5 q14 2 (Scale.v s') 11 rfl rfl
                                                                                   let q19 := Tropic.Step.two q5
                                                                                   have q22 := fun (q20 : Tropic.Good q5 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q20)
                                                                                   have q30 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.rscale q5 q14 _ _ (@Tropic.spot_intro q5 q14 4 _ 11 rfl rfl) q6 _
                                                                                     (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q14 q13 _
                                                                                     (@Tropic.spot_intro q5 q14 5 q13 11 rfl rfl) _ _ q17 _ _ (@Tropic.spot_intro q5 q14 4 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                                                                                   have q31 := @Iff.mp _ (Tropic.Good q5 true true q13) (Tropic.Op.leSub q5 2 (Scale.v s')) (Scale.two_le s')
                                                                                   have q32 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q5 q14 5 q13 11 rfl rfl) q31
                                                                                   have q35 := fun (q29 : ¬Tropic.Promo q5 true q6 (Scale.v s')) => have q33 := (Tropic.Lin.plus q5 q14 true q6 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                     (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q17 q29) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q32 :);
                                                                                     (Tropic.Lin.finish q5 q14 true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))
                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                        (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
                                                                                        (Tropic.Lin.plus _ _ _ _ _ q30 _ q33) 1 (@Tropic.checked q5 q14 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
                                                                                   have q36 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q35)
                                                                                   have q37 := Tropic.Step.cmp_link _ q19 _ _ q36 (Tropic.Step.cmp_z _ _ _ _ q9)
                                                                                   have q38 := Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl) hs q37 (Tropic.Mag.rootMark q5 (Scale.v s))
                                                                                   have q42 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))
                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                                                                                   have q44 := fun (q1 : ¬AlmostEq (Scale.v s') (Scale.R.val (vol a₀)) q2) => have q8 := (fun (q3 : ¬Tropic.Cmp q5 (Scale.v s') q6 q7) => q1 (@Iff.mpr _ _
                                                                                     (@Iff.refl _) q3) :); have q10 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q8) (Tropic.Step.cmp_z _ _ _ _ q9) :); have q27 := (fun
                                                                                     (q18 : Tropic.Cmp q5 q19 q11 q6) => have q23 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q11 11 rfl rfl) _ _
                                                                                     (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl) q18 q22 (Tropic.Mag.twoMark q5 (Scale.v s)) :); have q24 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                                     (Tropic.spot_intro q5 q14 0 q11 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q16 _ q23) (@Tropic.checked q5 q14 _ 11 rfl rfl) :);
                                                                                     have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 q7 11 rfl rfl)
                                                                                     (Classical.byContradiction q8) (Tropic.Step.cmp_z _ _ _ _ q9) q24 :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                     (Tropic.spot_intro q5 q14 3 q7 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl) q9 q10 _ q25 (@Tropic.checked q5 q14 _ 11 rfl rfl) :);
                                                                                     (Tropic.Mag.finish _ _ q26 :) :); have q28 := (Tropic.Mag.weak q5 q14 (Scale.v s) q19 q11 (Tropic.Pack.spot (Nat.pow 11 0))
                                                                                     (Tropic.spot_intro q5 q14 0 q11 11 rfl rfl) (Scale.v s') (Tropic.Pack.spot (Nat.pow 11 2)) q17 (Tropic.Step.cost_ub _ _ q27) q22 (Tropic.Mag.twoMark q5
                                                                                     (Scale.v s)) :); have q39 := (Tropic.Mag.plus _ _ _ _ q16 _ (Tropic.Mag.plus _ _ _ _ q28 _ q38) :); have q40 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                                     (@Tropic.spot_intro q5 _ 0 _ 11 rfl rfl) _ q39 (@Tropic.checked q5 q14 _ 11 rfl rfl) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                     (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 q7 11 rfl rfl) (Classical.byContradiction q8)
                                                                                     (Tropic.Step.cmp_z _ _ _ _ q9) q40 :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 3 q7 11 rfl rfl) _ _
                                                                                     (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl) q9 q10 _ q41 q42 :); (Tropic.Mag.finish _ _ q43 :)
                                                                                   exact Classical.byContradiction q44)⟩

theorem legal_wear_p (h : a.Shrink a₀ i s) (U : X.Sub) : Legal (a.wear i U) :=
  a.legal_wear_p a₀.legal_hot h.legal_i U

variable [C.Compact] [W.Graded]

theorem refl (a : W.Bundle X X') :
    a.Shrink a (fun _ => Hom.id _) where
  le := le_rfl
  legal_i := by
    have : Legal X' := a.legal_hot
    exact fun I => plot_fun fun J r x a => Plot.app (Hom.legal_id J) (Plot.app (this J) ‹Plot x›)
  spec hp := a.spec_id (t.only hp)
  pole_zero := by (set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1 qi2
                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                   let q4 := Tropic.Step.one q3
                   have q5 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v t.r) (Scale.v t.h) q4) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Roof.gaps_h G t)))
                   have q6 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v t.h) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v t.h)) fun h => Scale.R.val (pole a a
                     (Hom.id X)) - 0) }) 2 (Tropic.Step.cost q3 (Scale.v t.h)) 7 rfl rfl
                   have q7 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (Scale.v t.r) (Scale.v t.h))
                   have q8 := Tropic.Mag.marked _ _ _ _ _ q6 (Tropic.Mag.rightMark _ _ _ _ q7)
                   have q9 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v t.h) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v t.h)) fun h => Scale.R.val (pole a a
                     (Hom.id X)) - 0) }) 1 (Scale.v t.h) 7 rfl rfl
                   have q10 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (Scale.v t.r) (Scale.v t.h))
                   have q11 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q3) _ _ q9 _ _ q6 (Tropic.Step.cost_lb q3 (Scale.v t.h)) (Tropic.Step.cmp_z _ _ _ _ q5) q10
                   have q12 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 0 q4 7 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q8 _ q11)
                   have q13 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v t.h) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v t.h)) fun h => Scale.R.val (pole a a
                     (Hom.id X)) - 0) }) 0 q4 7 rfl rfl
                   have q14 := @pole_nonneg _ _ _ _ _ _ _ X X X' X' a a qi1 qi2 (Hom.id X) (Roof.fast t)
                   have q15 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v t.h) q4 (max (0 - Scale.R.val (pole a a (Hom.id X))) 0)) (@Iff.refl _) q14
                   have q16 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v t.h) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v t.h)) fun h => Scale.R.val (pole a a
                     (Hom.id X)) - 0) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                   have q17 := Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q9 q5 (Tropic.Step.cmp_z _ _ _ _ q15) _ q12 q16
                   have q23 := fun (q1 : ¬AlmostEq (Scale.v t.r) (Scale.R.val (pole a a (Hom.id X))) 0) => have q19 := (fun (q18 : ¬Tropic.Cmp q3 (Scale.v t.r) q4 (Scale.R.val (pole a a (Hom.id X)) - 0)) => q1 (@Iff.mpr _ _
                     (@Iff.refl _) q18) :); have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) (Tropic.Step.cmp_z _ _ _ _ q15) :); have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _
                     (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) _ _ q13 (@Iff.mp _ _ (@Iff.refl _) (@pole_id G κC C κH H t W X X' a qi1 qi2 _)) q20 _ (@Tropic.Mag.weak q3 _ _ _ q4 _ q13 _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl)
                     (Classical.byContradiction q19) (Tropic.Step.cmp_z _ _ _ _ q15) (@Tropic.Mag.leftMark q3 _ _ _ q7)) (@Tropic.checked q3 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q17 q21) :)
                   exact Classical.byContradiction q23)
  volume := by rw [fee_id]; (set_option backward.isDefEq.respectTransparency false in
                             let q2 := Scale.R.val (vol a)
                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                             let q5 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q2 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val G 0))
                             have q6 := Tropic.spot_intro q4 (@Tropic.Basis.mk q4 9 (@Tropic.fork q4 1 (@Tropic.fork q4 0 (fun (h : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q2
                               (@Scale.R.val G 0)) (fun h => Tropic.Step.zero q4)) (Tropic.fork q4 2 (fun h => q2) fun h => q5))) 0 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q2
                               (@Scale.R.val G 0)) 9 rfl rfl
                             have q7 := Tropic.spot_intro q4 (@Tropic.Basis.mk q4 9 (@Tropic.fork q4 1 (@Tropic.fork q4 0 (fun (h : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q2
                               (@Scale.R.val G 0)) (fun h => Tropic.Step.zero q4)) (Tropic.fork q4 2 (fun h => q2) fun h => q5))) 1 (Tropic.Step.zero q4) 9 rfl rfl
                             have q8 := Tropic.spot_intro q4 (@Tropic.Basis.mk q4 9 (@Tropic.fork q4 1 (@Tropic.fork q4 0 (fun (h : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q2
                               (@Scale.R.val G 0)) (fun h => Tropic.Step.zero q4)) (Tropic.fork q4 2 (fun h => q2) fun h => q5))) 2 q2 9 rfl rfl
                             have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.subRow q4 q2 (Tropic.Step.zero q4))
                             have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ q5 _ (@Tropic.spot_intro q4 _ 3 q5 9 rfl rfl) _ _ q6 q2 _ q8 (@Tropic.Op.subRow q4 q2 _))
                             have q11 := Tropic.Lin.ofZero _ _ false q5 _ (Tropic.Lin.rzPlus _ _ _ q9 _ q10)
                             have q12 := Tropic.Lin.plus _ _ _ _ _ q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Lin.ofGood _ _ false q5 true _ _ q7 rfl)
                             let q14 := Tropic.Step.one q4
                             have q18 := fun (q16 : Tropic.Good q4 false false q14) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q16)
                             have q21 := fun (q1 : @Not (@AlmostEq (NSA.Obj.El (fixed ℝ)) _ _ (Scale.v t.r) q2 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val G 0)))) => have q15 := (fun
                               (q13 : ¬Tropic.Cmp q4 (Scale.v t.r) q14 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q13) :); have q19 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) q18 :);
                               (Tropic.Lin.finish q4 (@Tropic.Basis.mk q4 9 (@Tropic.fork q4 1 (@Tropic.fork q4 0 (fun (h : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val G 0))
                                  (fun h => Tropic.Step.zero q4)) (Tropic.fork q4 2 (fun h => q2) fun h => q5))) false q5 true (Tropic.Pack.spot (Nat.pow 9 3)) (@Tropic.spot_intro _ _ 3 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) q12 0
                                  (@Tropic.checked q4 _ _ 9 rfl rfl) q19 :)
                             exact Classical.byContradiction q21)

set_option maxHeartbeats 4000000 in
theorem prod (h : a.Shrink a₀ i s) (k : b.Shrink b₀ j s) :
    (a ×ᵥ b).Shrink (a₀ ×ᵥ b₀) (fun p => (i p).prod (j p)) s := by
  have eid : (Hom.id X).prod (Hom.id Y) = Hom.id _ := by ext <;> simp
  refine ⟨h.le, ?_, fun hp => by rw [← eid]; exact (h.spec hp).prod (k.spec hp), ?_, ?_⟩
  · have hx : Legal X₀ := a₀.legal_hot
    have hy : Legal Y₀ := b₀.legal_hot
    have ha : Legal X' := a.legal_hot
    have hb : Legal Y' := b.legal_hot
    have hi : Legal i := h.legal_i
    have hj : Legal j := k.legal_i
    exact fun I =>
            plot_fun fun J r x a =>
              Plot.app
                (Plot.app
                  (Plot.app
                    (Plot.app
                      (Plot.app (Plot.app (Hom.legal_prod J) (Plot.app (hx J) ‹Plot x›))
                        (Plot.app (ha J) ‹Plot x›))
                      (Plot.app (hy J) ‹Plot x›))
                    (Plot.app (hb J) ‹Plot x›))
                  (Plot.app (hi J) ‹Plot x›))
                (Plot.app (hj J) ‹Plot x›)
  · rw [← eid]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q2 := Scale.R.val (pole (Bundle.prod a₀ b₀) (Bundle.prod a b) (Hom.prod (Hom.id X) (Hom.id Y)))
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Step.two q5
     let q7 := q2 - 0
     let q8 := Scale.R.val (pole b₀ b (Hom.id Y))
     let q9 := q8 - 0
     let q10 := Tropic.Step.zero q5
     let q11 := Tropic.Step.one q5
     let q12 := Scale.R.val (pole a₀ a (Hom.id X))
     let q13 := q12 + q8
     let q14 := q2 - q13
     let q15 := q12 - 0
     let q16 := Tropic.Step.cost q5 (Scale.v s)
     let q17 := Scale.v t.h
     let q18 : (Tropic.Basis q5) := { base := 21, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q11) fun h => q7)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q10) fun h => q2)
                                        (Tropic.fork q5 5 (fun h => q12) fun h => q8))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q13) (Tropic.fork q5 8 (fun h => q14) fun h => q15)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q16)
       fun h => Scale.v s) (Tropic.fork q5 12 (fun h => q17) fun h => Tropic.Step.cost q5 q17))) }
     have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q18 2 q7 21 rfl rfl) _ _ (Tropic.spot_intro q5 q18 3 q10 21 rfl rfl) _ _ (Tropic.spot_intro q5 q18 4 q2 21 rfl rfl) (Tropic.Op.subRow q5 q2 q10)
     have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q18 5 q12 21 rfl rfl) _ _ (Tropic.spot_intro q5 q18 6 q8 21 rfl rfl) _ _ (Tropic.spot_intro q5 q18 7 q13 21 rfl rfl) (@Eq.refl (Hy ℝ) q13)
     have q21 := Tropic.Lin.rzNeg q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))) q20
     have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q18 _ (@Tropic.Lin.radd q5 q18 q15 _ (@Tropic.spot_intro q5 q18 9 q15 21 rfl rfl) q10 _ (Tropic.spot_intro q5 q18 3 q10 21 rfl rfl) q12 _
       (Tropic.spot_intro q5 q18 5 q12 21 rfl rfl) (@Tropic.Op.subRow q5 q12 q10))) _ (@Tropic.Lin.rzNeg q5 q18 _ (@Tropic.Lin.radd q5 q18 q9 _ (@Tropic.spot_intro q5 q18 0 q9 21 rfl rfl) q10 _
       (Tropic.spot_intro q5 q18 3 q10 21 rfl rfl) q8 _ (Tropic.spot_intro q5 q18 6 q8 21 rfl rfl) (@Tropic.Op.subRow q5 q8 q10)))
     have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q18 _ (@Tropic.Lin.radd q5 q18 q14 _ (@Tropic.spot_intro q5 q18 8 q14 21 rfl rfl) q13 _ (Tropic.spot_intro q5 q18 7 q13 21 rfl rfl) q2 _
       (Tropic.spot_intro q5 q18 4 q2 21 rfl rfl) (@Tropic.Op.subRow q5 q2 q13))) _ q22
     have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q21) _ q23
     have q25 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q5 q18 3 q10 21 rfl rfl) rfl
     have q26 := Tropic.Lin.plus q5 q18 false q7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 21 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot
       (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))))))) (Tropic.Lin.ofZero _ _ false q7 _ q24) (Tropic.Pack.spot (Nat.pow 21 3)) q25
     have q30 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v s) q11 q9) (@Iff.refl _) (pole_zero k)
     have q32 := Tropic.spot_intro q5 q18 11 (Scale.v s) 21 rfl rfl
     have q34 := Tropic.Mag.ofOne q5 q18 (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.spot_intro q5 q18 1 q11 21 rfl rfl)
     have q35 := Tropic.Mag.negUnit q5 q18 (Tropic.Pack.spot (Nat.pow 21 1)) q34
     have q38 := fun (q36 : Tropic.Good q5 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q36)
     have q40 := Tropic.Mag.ofUnit _ _ q17 _ q35
     let q46 := Tropic.Mag.join q5 q17 (Scale.v t.r)
     have q49 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q46)
     have q55 := @pole_prod _ _ _ _ _ _ _ X X Y Y X₀ X' Y₀ Y' a₀ a b₀ b qi1 qi2 (Hom.id X) (Hom.id Y) (Roof.fast t)
     have q56 := @Iff.mp _ (¬Tropic.Cmp q5 q17 q11 q14) (@Iff.refl _) q55
     have q57 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) 21 rfl rfl
     have q59 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v t.r) q17 q11) (@Iff.refl _) (And.left (And.right (@Roof.gaps G t)))
     have q60 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q46 _ q34) _ (@Tropic.Mag.plus q5 q18 q46 _ (@Tropic.Mag.marked q5 q18 q46 q17 _ (@Tropic.spot_intro q5 q18 13 _ 21 rfl rfl) (@Tropic.Mag.leftMark q5 q46 q17 _
       (Tropic.Mag.rootMark q5 q46))) _ (@Tropic.Mag.weak q5 q18 q46 q6 q17 _ (Tropic.spot_intro q5 q18 12 q17 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 13 _ 21 rfl rfl) (@Tropic.Step.cost_lb q5 q17) (@Tropic.Step.cmp_z q5 _ q17 q11 q59)
       (Tropic.Mag.twoMark q5 q46)))
     have q61 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q11 21 rfl rfl) _ _ (Tropic.spot_intro q5 q18 12 q17 21 rfl rfl) q59 (Tropic.Step.cmp_z _ _ _ _ q30) _ q60 (@Tropic.checked q5 q18 _ 21 rfl rfl)
     have q77 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) 21 rfl rfl
     have q79 := fun (q1 : ¬AlmostEq (Scale.v s) q2 0) => have q29 := (fun (q28 : ¬Tropic.Cmp q5 (Scale.v s) q11 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q28) :); have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29)
       (Tropic.Step.cmp_z _ _ _ _ q30) :); have q63 := (fun (q27 : Tropic.Cmp q5 q6 q7 q14) => have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 2 q7 21 rfl rfl) _ _ (Tropic.spot_intro q5 q18 8 q14 21 rfl rfl) q27 q31
       (Tropic.Mag.twoMark q5 q17) :); have q45 := (fun (q33 : Tropic.Cmp q5 q6 q16 q11) => have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 10 q16 21 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q11 21 rfl rfl) q33 q38
       (Tropic.Mag.twoMark q5 q17) :); have q41 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q18 10 q16 21 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q40 _ q39) (@Tropic.checked q5 q18 _ 21 rfl rfl) :);
       have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q11 21 rfl rfl) _ _ (Tropic.spot_intro q5 q18 2 q7 21 rfl rfl) (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q30) q41 :);
       have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 8 q14 21 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q11 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
       (@pole_prod G κC C κH H t W X X Y Y X₀ X' Y₀ Y' a₀ a b₀ b qi1 qi2 _ _ _)) (Tropic.Step.cmp_link _ _ _ _ q27 q31) _ (Tropic.Mag.plus _ _ _ _ q42 _ q43) (@Tropic.checked q5 q18 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q44 :) :);
       have q47 := (Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q18 10 q16 21 rfl rfl) _ _ q32 (Tropic.Step.cost_ub _ _ q45) q38 (Tropic.Mag.twoMark q5 q46) :); have q48 := (Tropic.Step.cmp_link _ q6 _ _
       (Tropic.Step.cost_ub _ _ q45) q38 :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ (Tropic.spot_intro q5 q18 1 q11 21 rfl rfl) (le h) q48 q49 :); have q51 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q18 _ _
       (@Tropic.Mag.negUnit q5 q18 _ (@Tropic.Mag.ofOne q5 q18 _ (Tropic.spot_intro q5 q18 1 q11 21 rfl rfl)))) _ (Tropic.Mag.plus _ _ _ _ q47 _ q50) :); have q52 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q5 q18 10 q16 21 rfl rfl) _ q51 (@Tropic.checked q5 q18 _ 21 rfl rfl) :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q11 21 rfl rfl) _ _ (Tropic.spot_intro q5 q18 2 q7 21 rfl rfl)
       (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q30) q52 :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 2 q7 21 rfl rfl) _ _ (Tropic.spot_intro q5 q18 8 q14 21 rfl rfl) q27 q31
       (Tropic.Mag.twoMark q5 q46) :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 8 q14 21 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q11 21 rfl rfl) q56 (Tropic.Step.cmp_link _ _ _ _ q27 q31) _
       (Tropic.Mag.plus _ _ _ _ q53 _ q54) q57 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q58 q61) :) :); have q64 := (Tropic.Lin.ofSmall q5 q18 false q7 false q14 (Tropic.Pack.spot (Nat.pow 21 8))
       (Tropic.spot_intro q5 q18 8 q14 21 rfl rfl) q63 :); have q67 := (fun (q65 : Tropic.Cmp q5 q6 q7 q15) => have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 9 q15 21 rfl rfl) _ _
       (Tropic.spot_intro q5 q18 1 q11 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@pole_zero G κC C κH H t W X X' X₀ a a₀ i s h)) (Tropic.Step.cmp_link _ _ _ _ q65 q31) _ (@Tropic.Mag.plus q5 q18 _ _ (@Tropic.Mag.weak q5 q18 _ _ q11 _
       (Tropic.spot_intro q5 q18 1 q11 21 rfl rfl) q7 _ (Tropic.spot_intro q5 q18 2 q7 21 rfl rfl) (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q30) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 q18 _ q6 q7 _
       (Tropic.spot_intro q5 q18 2 q7 21 rfl rfl) q15 _ (Tropic.spot_intro q5 q18 9 q15 21 rfl rfl) q65 q31 (@Tropic.Mag.twoMark q5 _))) (@Tropic.checked q5 q18 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :) :);
       have q68 := (Tropic.Lin.ofSmall q5 q18 false q7 false q15 (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.spot_intro q5 q18 9 q15 21 rfl rfl) q67 :); have q73 := (fun (q3 : ¬Tropic.Cmp q5 q6 q7 q9) =>
       have q69 := (Tropic.Lin.ofSmall q5 q18 false q7 false q9 (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.spot_intro q5 q18 0 q9 21 rfl rfl) q3 :); have q70 := (Tropic.Lin.plus q5 q18 false q7 (Tropic.Pack.spot (Nat.pow 21 9)) q68
       (Tropic.Pack.spot (Nat.pow 21 0)) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 8)) q64 _ q70 :); (Tropic.Lin.finish q5 q18 false q7 false (Tropic.Pack.spot (Nat.pow 21 2))
       (@Tropic.spot_intro q5 _ 2 q7 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 3)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))))))) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 0))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q71) 0 (@Tropic.checked q5 q18 _ 21 rfl rfl) q31 :) :); have q74 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q73) q31 :);
       have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q11 21 rfl rfl) _ _ (Tropic.spot_intro q5 q18 2 q7 21 rfl rfl) (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.rootMark q5
       (Scale.v s)) :); have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 2 q7 21 rfl rfl) _ _ (Tropic.spot_intro q5 q18 0 q9 21 rfl rfl) (Classical.byContradiction q73) q31 (Tropic.Mag.twoMark q5 (Scale.v s)) :);
       have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q9 21 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q11 21 rfl rfl) q30 q74 _ (Tropic.Mag.plus _ _ _ _ q75 _ q76) q77 :); (Tropic.Mag.finish _ _ q78 :)
     exact Classical.byContradiction q79)
  · have etop : (⊤ : X.Sub).prod (⊤ : Y.Sub) = ⊤ := by ext; simp
    rw [← etop,a.fee_prod b a₀.legal_hot b₀.legal_hot h.legal_i k.legal_i]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q2 := Scale.R.val (vol (Bundle.prod a₀ b₀))
     let q3 := Scale.R.val (vol (Bundle.prod a b)) - Scale.R.val (fee a i ⊤ + fee b j ⊤)
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Tropic.Step.two q6
     let q8 := q2 - q3
     let q9 := Scale.R.val (vol b₀) - (Scale.R.val (vol b) - Scale.R.val (fee b j ⊤))
     let q10 := Tropic.Step.one q6
     let q11 := Scale.R.val (vol a) + Scale.R.val (vol b)
     let q12 := Tropic.Step.cost q6 (Scale.v s)
     let q13 := Scale.v t.h
     have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q15 := Tropic.Op.sub q6 2 (Scale.v s)
     let q16 : (Tropic.Basis q6) := { base := 39, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q9) (Tropic.fork q6 1 (fun h => q10) fun h => q8)) (Tropic.fork q6 3 (fun h => Scale.R.val
                                        (fee a i ⊤)) (Tropic.fork q6 4 (fun h => Scale.R.val (fee b j ⊤)) fun h => Scale.R.val (fee a i ⊤) + Scale.R.val (fee b j ⊤)))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q3) (Tropic.fork q6 7
                                        (fun h => Scale.R.val (vol (Bundle.prod a b))) fun h => q2)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Scale.R.val (vol a)) fun h => Scale.R.val (vol b)) (Tropic.fork q6 11 (fun h => q11)
                                        fun h => Scale.R.val (vol (Bundle.prod a b)) - q11)))) (Tropic.fork q6 18 (Tropic.fork q6 15 (Tropic.fork q6 13 (fun h => Scale.R.val (vol a₀)) (Tropic.fork q6 14 (fun h => Scale.R.val (vol b₀))
       fun h => Scale.R.val (vol a₀) + Scale.R.val (vol b₀))) (Tropic.fork q6 16 (fun h => q2 - (Scale.R.val (vol a₀) + Scale.R.val (vol b₀))) (Tropic.fork q6 17 (fun h => Scale.R.val (vol a) - Scale.R.val (fee a i ⊤)) fun h => Scale.R.val
       (vol a₀) - (Scale.R.val (vol a) - Scale.R.val (fee a i ⊤))))) (Tropic.fork q6 21 (Tropic.fork q6 19 (fun h => Scale.R.val (vol b) - Scale.R.val (fee b j ⊤)) (Tropic.fork q6 20 (fun h => q12) fun h => Scale.v s)) (Tropic.fork q6 23
       (Tropic.fork q6 22 (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 24 (fun h => 2) fun h => q15)))) }
     have q17 := Tropic.spot_intro q6 q16 9 (Scale.R.val (vol a)) 39 rfl rfl
     have q18 := Tropic.spot_intro q6 q16 10 (Scale.R.val (vol b)) 39 rfl rfl
     have q19 := Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ (Tropic.spot_intro q6 q16 11 q11 39 rfl rfl) (@Eq.refl (Hy ℝ) q11)
     have q20 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 12 _ 39 rfl rfl) q11 _ (Tropic.spot_intro q6 q16 11 q11 39 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 7 _ 39 rfl rfl) (@Tropic.Op.subRow q6 _ q11))
     have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q20
     have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ q8 _ (@Tropic.spot_intro q6 _ 2 q8 39 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 6 q3 39 rfl rfl) q2 _ (@Tropic.spot_intro q6 _ 8 q2 39 rfl rfl)
       (@Tropic.Op.subRow q6 q2 q3))) _ q21
     have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 3 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 5 _ 39 rfl rfl) rfl) _
       (@Tropic.Lin.radd q6 _ q3 _ (@Tropic.spot_intro q6 _ 6 q3 39 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 5 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 7 _ 39 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ q22
     have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 16 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 15 _ 39 rfl rfl) q2 _ (@Tropic.spot_intro q6 q16 8 q2 39 rfl rfl)
       (@Tropic.Op.subRow q6 q2 _)) _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 17 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 3 _ 39 rfl rfl) _ _ q17 (@Tropic.Op.subRow q6 _ _)))
     have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 13 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 14 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 15 _ 39 rfl rfl) rfl) _ q24
     have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 19 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 4 _ 39 rfl rfl) _ _ q18 (@Tropic.Op.subRow q6 _ _))) _
       (@Tropic.Lin.radd q6 q16 q9 _ (@Tropic.spot_intro q6 q16 0 q9 39 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 19 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 14 _ 39 rfl rfl) (@Tropic.Op.subRow q6 _ _))
     have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 18 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 17 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 13 _ 39 rfl rfl)
       (@Tropic.Op.subRow q6 _ _)) _ q26
     have q28 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q27)
     have q30 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v t.r) q13 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Roof.gaps_r G t)))
     have q33 := fun (q31 : Tropic.Good q6 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 2) (Tropic.Step.of_zero _ _ true q31)
     have q34 := Tropic.Step.cmp_link q6 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 2 q10 (And.right (Scale.v_of _ Scale.instBot._proof_1)) q33
     have q35 := Tropic.spot_intro q6 q16 23 (Tropic.Step.cost q6 q13) 39 rfl rfl
     let q36 := Tropic.Mag.join q6 (Scale.v t.r) q13
     have q37 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q36)
     have q38 := Tropic.Mag.weak q6 q16 q36 q7 q13 (Tropic.Pack.spot (Nat.pow 39 22)) (Tropic.spot_intro q6 q16 22 q13 39 rfl rfl) (Tropic.Step.cost q6 q13) (Tropic.Pack.spot (Nat.pow 39 23)) q35 (Tropic.Step.cost_lb q6 q13)
       (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.twoMark q6 q36)
     have q39 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q35 q37) _ q38
     have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q16 _ _ (@Tropic.Mag.ofOne q6 q16 _ (Tropic.spot_intro q6 q16 1 q10 39 rfl rfl))) _ q39
     have q41 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q10 39 rfl rfl) _ _ (Tropic.spot_intro q6 q16 22 q13 39 rfl rfl) q30 q34 _ q40 (@Tropic.checked q6 q16 _ 39 rfl rfl)
     have q45 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q16 1 q10 39 rfl rfl)
     have q46 := Tropic.Mag.ofUnit _ _ q36 _ (Tropic.Mag.negUnit _ _ _ q45)
     have q47 := Tropic.spot_intro q6 q16 21 (Scale.v s) 39 rfl rfl
     have q49 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q45)
     have q52 := fun (q50 : Tropic.Good q6 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q50)
     have q61 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzPlus q6 q16 _ (@Tropic.Lin.rscale q6 q16 _ _ (@Tropic.spot_intro q6 q16 24 _ 39 rfl rfl) q10 _ (Tropic.spot_intro q6 q16 1 q10 39 rfl rfl) 1 2 (Tropic.Op.castRow q6 2)) _
       (@Tropic.Lin.radd q6 q16 q15 _ (@Tropic.spot_intro q6 q16 25 q15 39 rfl rfl) _ _ q47 _ _ (@Tropic.spot_intro q6 q16 24 _ 39 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
     have q62 := @Iff.mp _ (Tropic.Good q6 true true q15) (Tropic.Op.leSub q6 2 (Scale.v s)) (Scale.two_le s)
     have q63 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q16 25 q15 39 rfl rfl) q62
     have q66 := fun (q60 : ¬Tropic.Promo q6 true q10 (Scale.v s)) => have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 21))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q47 q60) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 39 25))) q63 :); (Tropic.Lin.finish q6 q16 true q10 true (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.spot_intro q6 q16 1 q10 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                    (Tropic.Pack.spot (Nat.pow 39 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 25)) (Tropic.Pack.spot
                                    (Nat.pow 39 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 24))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 25)))))
                                    (Tropic.Lin.plus _ _ _ _ _ q61 _ q64) 1 (@Tropic.checked q6 q16 _ 39 rfl rfl) (Tropic.Step.pos_one q6) :)
     have q67 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q66)
     have q68 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q36)
     have q69 := Tropic.Mag.weak _ _ _ _ _ _ q47 _ _ (Tropic.spot_intro q6 q16 1 q10 39 rfl rfl) (le h) (Tropic.Step.cmp_link _ q7 _ _ q67 q34) q68
     have q104 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v s) q10 q9) (@Iff.refl _) (volume k)
     have q107 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))))) 39 rfl rfl
     have q109 := fun (q1 : ¬AlmostEq (Scale.v s) q2 q3) => have q43 := (fun (q42 : ¬Tropic.Cmp q6 (Scale.v s) q10 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q42) :); have q44 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q43) q34 :); have q76 := (fun (q29 : Tropic.Cmp q6 q7 q8 (Scale.R.val (vol (Bundle.prod a b)) - q11)) => have q58 := (fun (q48 : Tropic.Cmp q6 q7 q12 q10) => have q53 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q6 q16 20 q12 39 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q10 39 rfl rfl) q48 q52 (Tropic.Mag.twoMark q6 q13) :); have q54 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q16 20 q12 39 rfl rfl) _
       (Tropic.Mag.plus _ _ _ _ q49 _ q53) (@Tropic.checked q6 q16 _ 39 rfl rfl) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q10 39 rfl rfl) _ _ (Tropic.spot_intro q6 q16 2 q8 39 rfl rfl)
       (Classical.byContradiction q43) q34 q54 :); have q56 := (Tropic.Mag.plus _ _ _ _ q55 _ (@Tropic.Mag.weak q6 q16 q13 q7 q8 _ (Tropic.spot_intro q6 q16 2 q8 39 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 12 _ 39 rfl rfl) q29 q44
       (Tropic.Mag.twoMark q6 q13)) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q16 12 _ 39 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q10 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
       (@vol_prod G κC C κH H t W X Y X' Y' qi1 qi2 a b _)) (Tropic.Step.cmp_link _ _ _ _ q29 q44) _ q56 (@Tropic.checked q6 q16 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q57 :) :); have q59 := (Tropic.Mag.weak _ _ _ q7 _ _
       (Tropic.spot_intro q6 q16 20 q12 39 rfl rfl) _ _ q47 (Tropic.Step.cost_ub _ _ q58) q52 (Tropic.Mag.twoMark q6 q36) :); have q70 := (Tropic.Mag.plus _ _ _ _ q46 _ (Tropic.Mag.plus _ _ _ _ q59 _ q69) :);
       have q71 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q16 20 q12 39 rfl rfl) _ q70 (@Tropic.checked q6 q16 _ 39 rfl rfl) :); have q72 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q10 39 rfl rfl) _ _
       (Tropic.spot_intro q6 q16 2 q8 39 rfl rfl) (Classical.byContradiction q43) q34 q71 :); have q73 := (Tropic.Mag.plus _ _ _ _ q72 _ (@Tropic.Mag.weak q6 q16 q36 q7 q8 _ (Tropic.spot_intro q6 q16 2 q8 39 rfl rfl) _ _
       (@Tropic.spot_intro q6 q16 12 _ 39 rfl rfl) q29 q44 (Tropic.Mag.twoMark q6 q36)) :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q16 12 _ 39 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q10 39 rfl rfl)
       (@Iff.mp _ _ (@Iff.refl _) (@vol_prod G κC C κH H t W X Y X' Y' qi1 qi2 a b _)) (Tropic.Step.cmp_link _ _ _ _ q29 q44) _ q73 (@Tropic.checked q6 q16 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q41 q74) :) :);
       have q77 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q6 q16 12 _ 39 rfl rfl) q76 :); have q78 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q28) (Tropic.Pack.spot (Nat.pow 39 12)) q77 :);
       have q92 := (fun (q79 : Tropic.Cmp q6 q7 q8 (q2 - (Scale.R.val (vol a₀) + Scale.R.val (vol b₀)))) => have q84 := (fun (q80 : Tropic.Cmp q6 q7 q12 q10) => have q81 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q6 q16 1 q10 39 rfl rfl) _ _ (Tropic.spot_intro q6 q16 2 q8 39 rfl rfl) (Classical.byContradiction q43) q34 (@Tropic.Mag.forceMark q6 q16 q13 _ _ (Tropic.spot_intro q6 q16 20 q12 39 rfl rfl) _
       (@Tropic.Mag.plus q6 q16 q13 _ q49 _ (@Tropic.Mag.weak q6 q16 q13 q7 q12 _ (Tropic.spot_intro q6 q16 20 q12 39 rfl rfl) q10 _ (Tropic.spot_intro q6 q16 1 q10 39 rfl rfl) q80 q52 (Tropic.Mag.twoMark q6 q13)))
       (@Tropic.checked q6 q16 _ 39 rfl rfl)) :); have q82 := (Tropic.Mag.plus _ _ _ _ q81 _ (@Tropic.Mag.weak q6 q16 q13 q7 q8 _ (Tropic.spot_intro q6 q16 2 q8 39 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 16 _ 39 rfl rfl) q79 q44
       (Tropic.Mag.twoMark q6 q13)) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q16 16 _ 39 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q10 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
       (@vol_prod G κC C κH H t W X Y X₀ Y₀ qi1 qi2 a₀ b₀ _)) (@Tropic.Step.cmp_link q6 q7 q8 _ q79 q44) _ q82 (@Tropic.checked q6 q16 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q83 :) :); have q85 := (Tropic.Mag.weak _ _ _ q7 _ _
       (Tropic.spot_intro q6 q16 20 q12 39 rfl rfl) _ _ q47 (Tropic.Step.cost_ub _ _ q84) q52 (Tropic.Mag.twoMark q6 q36) :); have q86 := (Tropic.Mag.plus _ _ _ _ q46 _ (Tropic.Mag.plus _ _ _ _ q85 _ q69) :);
       have q87 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q16 20 q12 39 rfl rfl) _ q86 (@Tropic.checked q6 q16 _ 39 rfl rfl) :); have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q10 39 rfl rfl) _ _
       (Tropic.spot_intro q6 q16 2 q8 39 rfl rfl) (Classical.byContradiction q43) q34 q87 :); have q89 := (Tropic.Mag.plus _ _ _ _ q88 _ (@Tropic.Mag.weak q6 q16 q36 q7 q8 _ (Tropic.spot_intro q6 q16 2 q8 39 rfl rfl) _ _
       (@Tropic.spot_intro q6 q16 16 _ 39 rfl rfl) q79 q44 (Tropic.Mag.twoMark q6 q36)) :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q16 16 _ 39 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q10 39 rfl rfl)
       (@Iff.mp _ _ (@Iff.refl _) (@vol_prod G κC C κH H t W X Y X₀ Y₀ qi1 qi2 a₀ b₀ _)) (@Tropic.Step.cmp_link q6 q7 q8 _ q79 q44) _ q89 (@Tropic.checked q6 q16 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q41 q90) :) :); have q93 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (@Tropic.spot_intro q6 q16 16 _ 39 rfl rfl) q92 :); have q96 := (fun (q94 : Tropic.Cmp q6 q7 q8 (Scale.R.val (vol a₀) - (Scale.R.val
       (vol a) - Scale.R.val (fee a i ⊤)))) => have q95 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q16 18 _ 39 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q10 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
       (@volume G κC C κH H t W X X' X₀ a a₀ i s h)) (@Tropic.Step.cmp_link q6 q7 q8 _ q94 q44) _ (@Tropic.Mag.plus q6 q16 _ _ (@Tropic.Mag.weak q6 q16 _ _ q10 _ (Tropic.spot_intro q6 q16 1 q10 39 rfl rfl) q8 _
       (Tropic.spot_intro q6 q16 2 q8 39 rfl rfl) (Classical.byContradiction q43) q34 (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 q16 _ q7 q8 _ (Tropic.spot_intro q6 q16 2 q8 39 rfl rfl) _ _
       (@Tropic.spot_intro q6 q16 18 _ 39 rfl rfl) q94 q44 (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q16 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q95 :) :); have q97 := (Tropic.Lin.ofSmall _ _ false _ true _ _
       (@Tropic.spot_intro q6 q16 18 _ 39 rfl rfl) q96 :); have q102 := (fun (q4 : ¬Tropic.Cmp q6 q7 q8 q9) => have q98 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q16 0 q9 39 rfl rfl) q4 :);
       have q99 := (Tropic.Lin.plus q6 q16 false q8 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18))) q97 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))) q98 :); have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 39 16))) q93 _ q99 :); (Tropic.Lin.finish q6 q16 false q8 true (Tropic.Pack.spot (Nat.pow 39 2)) (@Tropic.spot_intro q6 _ 2 q8 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2))
       (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 10)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 12)) (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 39 7)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.Pack.spot (Nat.pow 39 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.Pack.spot (Nat.pow 39 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 39 17)) (Tropic.Pack.spot (Nat.pow 39 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 18)) (Tropic.Pack.spot
       (Nat.pow 39 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 19)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 39 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.spot (Nat.pow 39 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 14)))))))) (Tropic.Pack.spot
       (Nat.pow 39 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))))))
       (Tropic.Lin.plus _ _ _ _ _ q78 _ q100) 0 (@Tropic.checked q6 q16 _ 39 rfl rfl) q44 :) :); have q103 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q102) q44 :); have q105 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q6 q16 1 q10 39 rfl rfl) _ _ (Tropic.spot_intro q6 q16 2 q8 39 rfl rfl) (Classical.byContradiction q43) q34 (Tropic.Mag.rootMark q6 (Scale.v s)) :); have q106 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q6 q16 2 q8 39 rfl rfl) _ _ (Tropic.spot_intro q6 q16 0 q9 39 rfl rfl) (Classical.byContradiction q102) q44 (Tropic.Mag.twoMark q6 (Scale.v s)) :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q6 q16 0 q9 39 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q10 39 rfl rfl) q104 q103 _ (Tropic.Mag.plus _ _ _ _ q105 _ q106) q107 :); (Tropic.Mag.finish _ _ q108 :)
     exact Classical.byContradiction q109)

variable (h : a.Shrink a₀ i s)
include h

omit [C.Compact] in
theorem fee_le_rebate (U : X.Sub) :
    a.fee i U ≤ a₀.rebate a (Hom.id X) U ⊥ := by
  unfold fee rebate
  refine Scale.sumOn_mono t.pays (h.legal_wear_p U) (a₀.legal_refund_p a (Hom.id X) U ⊥) ?_
  intro p hp
  rw [(h.spec hp).refund_eq,Hom.id_pass,sup_bot_eq,a.red_bot (t.only hp),Hom.pass_bot]
  exact Sub.leak_anti_right _ ((i p).image_le_range _)

omit [C.Compact] in
theorem fee_top_sub (U : X.Sub) :
    a.fee i ⊤ - a.fee i U = a₀.rebate a (Hom.id X) ⊤ U := by
  unfold fee rebate
  rw [← Scale.sumOn_sub t.pays (h.legal_wear_p ⊤) (h.legal_wear_p U)]
  refine Scale.sumOn_congr t.pays ?_ (a₀.legal_refund_p a (Hom.id X) ⊤ U) ?_
  · have h₁ : Legal (a.wear i ⊤) := h.legal_wear_p ⊤
    have h₂ : Legal (a.wear i U) := h.legal_wear_p U
    exact fun I =>
            plot_fun fun J r x a_1 =>
              Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (h₁ J) ‹Plot x›)) (Plot.app (h₂ J) ‹Plot x›)
  · intro p hp
    rw [a.wear_top _ (t.only hp),wear,Sub.leak_eq,
      (h.spec hp).refund_eq_pass,Hom.id_pass,top_sup_eq,a.red_top (t.only hp),
      a₀.red_top (t.only hp),Hom.pass,Hom.image_top,sup_comm,Sub.dim_top]
    abel

set_option maxHeartbeats 4000000 in
theorem mod_degree (U : X.Sub) :
    t.r.Mod (a₀.d U) ↔ t.r.Mod (a.d U) := by
  have low := a₀.grade a (Hom.id X) ⊤ U
  have high := a₀.grade a (Hom.id X) U ⊥
  rw [Hom.id_stop,top_inf_eq,Hom.id_pass,top_sup_eq,d_top _ _,d_top _ _] at low
  rw [Hom.id_stop,inf_bot_eq,Hom.id_pass,sup_bot_eq,d_bot _ _,d_bot _ _] at high
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (d a₀ U)
   let q3 := Scale.R.val (d a U)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q11 := @mod_cap _ _ _ _ _ _ _ X X' a qi1 (@Graded.toSound _ _ _ _ _ _ _ qi2)
   let q13 := Tropic.Op.sub q6 q3 (Scale.R.val (cap a))
   let q14 := Tropic.Op.sub q6 q2 (Scale.R.val (cap a₀))
   let q15 := Scale.R.val (pole a₀ a (Hom.id X))
   let q16 := q15 - 0
   let q17 := @Tropic.Basis.mk q6 31 (@Tropic.fork q6 11 (@Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q2) fun h => Scale.R.val (cap a))) (Tropic.fork q6 3 (fun h => q13) (Tropic.fork q6 4
     (fun h => q14) fun h => q3))) (@Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q16) (Tropic.fork q6 7 (fun h => Tropic.Step.zero q6) fun h => q15)) (@Tropic.fork q6 9 (fun (x43 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val G 0)) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q3) q15)) 0) (@Tropic.fork q6 10 (fun h => Scale.R.val (cap a₀)) (fun (x43 : ℕ) => @HAdd.hAdd (NSA.Obj.El
     (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val G 0)))))) (@Tropic.fork q6 17 (@Tropic.fork q6 14 (@Tropic.fork q6 12 (fun (x43 : ℕ) => @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
     (fixed ℝ)) _ (@Scale.R.val G 0) q3) (@Tropic.fork q6 13 (fun (x43 : ℕ) => @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
     (fixed ℝ)) _ (@Scale.R.val G 0) q3) q15) (fun (x43 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q2
     (@Scale.R.val G 0)) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q3) q15))))
     (@Tropic.fork q6 15 (fun (x43 : ℕ) => @Tropic.Op.sub q6 (@max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val G 0)) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
     (@Scale.R.val G 0) q3) q15)) 0) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val G 0)) (@HAdd.hAdd
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q3) q15))) (Tropic.fork q6 16 (fun h => Scale.R.val (vol a₀))
     fun h => Scale.R.val (vol a₀) + q3))) (Tropic.fork q6 20 (Tropic.fork q6 18 (fun h => Scale.R.val (vol a)) (Tropic.fork q6 19 (fun h => q2 + Scale.R.val (vol a)) fun h => q2 + Scale.R.val (vol a) + q15)) (Tropic.fork q6 21 (fun h =>
     Scale.R.val (vol a₀) + q3 - (q2 + Scale.R.val (vol a) + q15)) (Tropic.fork q6 22 (fun h => Tropic.Op.sub q6 (max (Scale.R.val (vol a₀) + q3 - (q2 + Scale.R.val (vol a) + q15)) 0) (Scale.R.val (vol a₀) + q3 - (q2 + Scale.R.val
     (vol a) + q15))) fun h => max (Scale.R.val (vol a₀) + q3 - (q2 + Scale.R.val (vol a) + q15)) 0)))))
   have q18 := Tropic.spot_intro q6 q17 7 (Tropic.Step.zero q6) 31 rfl rfl
   have q19 := Tropic.spot_intro q6 q17 11 (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val G 0)) 31 rfl rfl
   have q20 := @Eq.refl (Hy ℝ) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val G 0))
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 1 q2 31 rfl rfl) _ _ q18 _ _ q19 q20
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q17 _ _ q18 q3 _ (@Tropic.spot_intro q6 q17 5 q3 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 12 _ 31 rfl rfl) rfl) _ (@Tropic.Lin.radd q6 q17 _ _
     (@Tropic.spot_intro q6 q17 12 _ 31 rfl rfl) q15 _ (@Tropic.spot_intro q6 q17 8 q15 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 13 _ 31 rfl rfl) rfl)
   have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ q22
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 14 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 13 _ 31 rfl rfl) _ _ q19 (@Tropic.Op.subRow q6 _ _)) _ (@Tropic.Lin.rzNeg q6 q17 _
     (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 15 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 14 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 9 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
   have q25 := Tropic.spot_intro q6 q17 2 (Scale.R.val (cap a)) 31 rfl rfl
   have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 3 q13 31 rfl rfl) _ _ q25 _ _ (Tropic.spot_intro q6 q17 5 q3 31 rfl rfl) (Tropic.Op.subRow q6 q3 (Scale.R.val (cap a)))
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q14 _ (@Tropic.spot_intro q6 q17 4 q14 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 10 _ 31 rfl rfl) q2 _ (Tropic.spot_intro q6 q17 1 q2 31 rfl rfl)
     (@Tropic.Op.subRow q6 q2 _))) _ q26
   have q28 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q27)
   have q31 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
   let q39 := Tropic.Step.two q6
   have q44 := @pole_nonneg _ _ _ _ _ _ _ X X X₀ X' a₀ a qi1 qi2 (Hom.id X) (Roof.fast t)
   have q45 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v t.h) q7 (max (0 - q15) 0)) (@Iff.refl _) q44
   have q46 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))))) 31 rfl rfl
   have q72 := Tropic.spot_intro q6 q17 10 (Scale.R.val (cap a₀)) 31 rfl rfl
   have q74 := @mod_cap _ _ _ _ _ _ _ X X₀ a₀ qi1 (@Graded.toSound _ _ _ _ _ _ _ qi2)
   have q80 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q6 q17 15 _ 31 rfl rfl) (@Tropic.Op.maxX q6 _ _)
   have q117 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))))) 31 rfl rfl
   have q126 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 16 _ 31 rfl rfl) q3 _ (Tropic.spot_intro q6 q17 5 q3 31 rfl rfl) _ _
     (@Tropic.spot_intro q6 q17 17 _ 31 rfl rfl) rfl)) _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.radd q6 q17 q2 _ (Tropic.spot_intro q6 q17 1 q2 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 18 _ 31 rfl rfl) _ _
     (@Tropic.spot_intro q6 q17 19 _ 31 rfl rfl) rfl) _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 19 _ 31 rfl rfl) q15 _ (Tropic.spot_intro q6 q17 8 q15 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 20 _ 31 rfl rfl) rfl))
   have q127 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 21 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 20 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 17 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ _)) _
     (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 22 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 21 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 23 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
   have q128 := Tropic.Lin.rzPlus _ _ _ q127 _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.radd q6 q17 q14 _ (Tropic.spot_intro q6 q17 4 q14 31 rfl rfl) _ _ q72 q2 _ (Tropic.spot_intro q6 q17 1 q2 31 rfl rfl) (@Tropic.Op.subRow q6 q2 _)) _
     (@Tropic.Lin.rzNeg q6 q17 _ q26))
   have q129 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q126 _ q128)
   have q130 := Tropic.spot_intro q6 q17 16 (Scale.R.val (vol a₀)) 31 rfl rfl
   have q132 := @mod_vol _ _ _ _ _ _ _ X X₀ a₀ qi1 (@Graded.toSound _ _ _ _ _ _ _ qi2) (Roof.fast t)
   have q152 := Tropic.spot_intro q6 q17 18 (Scale.R.val (vol a)) 31 rfl rfl
   have q154 := @mod_vol _ _ _ _ _ _ _ X X' a qi1 (@Graded.toSound _ _ _ _ _ _ _ qi2) (Roof.fast t)
   have q179 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q6 q17 22 _ 31 rfl rfl) (@Tropic.Op.maxX q6 _ _)
   have q224 := fun (q1 : ¬(Scale.Mod t.r q2 ↔ Scale.Mod t.r q3)) => have q119 := (fun (q4 : Tropic.Cmp q6 (Scale.v t.r) q2 q7) => have q10 := (fun (q8 : Tropic.Cmp q6 (Scale.v t.r) q3 q7) => have q9 := (Tropic.Op.iffPos (Scale.Mod t.r q2)
     (Scale.Mod t.r q3) q4 q8 :); (q1 q9 :) :); have q48 := (fun (q40 : Tropic.Cmp q6 q39 q3 (Scale.R.val (cap a))) => have q41 := (Tropic.Step.cmp_link _ _ _ _ q40 (Tropic.Step.cmp_z _ _ _ _ q10) :);
     have q42 := (Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) q11 q41 (Tropic.Mag.rootMark q6 (Scale.v t.r)) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q17 5 q3 31 rfl rfl) _ _ q25 q40 (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.twoMark q6 (Scale.v t.r)) :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) _ _
     (Tropic.spot_intro q6 q17 5 q3 31 rfl rfl) q10 (Tropic.Step.cmp_z _ _ _ _ q45) _ (Tropic.Mag.plus _ _ _ _ q42 _ q43) q46 :); (Tropic.Mag.finish _ _ q47 :) :); have q53 := (fun (q38 : ¬Tropic.Cmp q6 q39 q3 q13) =>
     have q49 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q17 3 q13 31 rfl rfl) q38 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))
     (Tropic.Lin.ofSmall _ _ false _ true _ _ q25 q48) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q17 _ q3 _ q26) _ q50 :);
     (Tropic.Lin.finish q6 q17 false q3 true (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.spot_intro q6 q17 5 q3 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot
     (Nat.pow 31 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))) q51 0
     (@Tropic.checked q6 q17 _ 31 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q10) :) :); have q54 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q53) (Tropic.Step.cmp_z _ _ _ _ q10) :); have q56 := (Tropic.Mag.strong _ _
     (Scale.v s) _ _ _ (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 5 q3 31 rfl rfl) q10 (Tropic.Step.cmp_z _ _ _ _ q45) :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 5 q3 31 rfl rfl) _ _
     (Tropic.spot_intro q6 q17 3 q13 31 rfl rfl) (Classical.byContradiction q53) (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.twoMark q6 (Scale.v s)) :); have q62 := (fun (q29 : Tropic.Promo q6 true q13 q15) => have q36 := (fun
     (q30 : ¬Tropic.Promo q6 true q15 q16) => have q32 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 6 q16 31 rfl rfl) q30 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))
     (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q18 q31) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q17 _ q15 _ (@Tropic.Lin.radd q6 q17 q16 _
     (Tropic.spot_intro q6 q17 6 q16 31 rfl rfl) _ _ q18 q15 _ (Tropic.spot_intro q6 q17 8 q15 31 rfl rfl) (@Tropic.Op.subRow q6 q15 _))) _ q33 :); (Tropic.Lin.finish q6 q17 true q15 true (Tropic.Pack.spot (Nat.pow 31 8))
     (Tropic.spot_intro q6 q17 8 q15 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) q34 0 (@Tropic.checked q6 q17 _ 31 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q29) :) :);
     have q37 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q36) :); have q55 := (Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q29) q54 :); have q58 := (Tropic.Mag.weak _ _ _ q39 _ _
     (Tropic.spot_intro q6 q17 3 q13 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 8 q15 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q29) q54 (Tropic.Mag.twoMark q6 (Scale.v s)) :); have q59 := (Tropic.Mag.weak _ _ _ q39 _ _
     (Tropic.spot_intro q6 q17 8 q15 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 6 q16 31 rfl rfl) q37 q55 (Tropic.Mag.twoMark q6 (Scale.v s)) :); have q60 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q56 _ q57) _
     (Tropic.Mag.plus _ _ _ _ q58 _ q59) :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 6 q16 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@pole_zero G κC C κH H t W X X' X₀ a a₀ i s h)) (Tropic.Step.cmp_link _ q39 _ _ q37 q55) _ q60 (@Tropic.checked q6 q17 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q61 :) :); have q63 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q17 8 q15 31 rfl rfl) q62 :); have q65 := (Tropic.Mag.strong _ _ (Scale.v t.h) _ _ _ (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 5 q3 31 rfl rfl) q10
     (Tropic.Step.cmp_z _ _ _ _ q45) :); have q68 := (fun (q64 : @Tropic.Promo q6 true q13 (@max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val G 0)) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
     (fixed ℝ)) _ (@Scale.R.val G 0) q3) q15)) 0)) => have q66 := (Tropic.Mag.plus _ _ _ _ q65 _ (@Tropic.Mag.plus q6 q17 _ _ (@Tropic.Mag.weak q6 q17 _ q39 q3 _ (Tropic.spot_intro q6 q17 5 q3 31 rfl rfl) q13 _
     (Tropic.spot_intro q6 q17 3 q13 31 rfl rfl) (Classical.byContradiction q53) (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q17 _ q39 q13 _ (Tropic.spot_intro q6 q17 3 q13 31 rfl rfl) _ _
     (@Tropic.spot_intro q6 q17 9 _ 31 rfl rfl) (@Tropic.Step.promo_cmp q6 q13 _ _ q64) q54 (@Tropic.Mag.twoMark q6 _))) :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q17 9 _ 31 rfl rfl) _ _
     (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) high) (@Tropic.Step.cmp_link q6 q39 q13 _ (@Tropic.Step.promo_cmp q6 q13 _ _ q64) q54) _ q66 (@Tropic.checked q6 q17 _ 31 rfl rfl) :);
     (Tropic.Mag.finish _ _ q67 :) :); have q69 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q17 9 _ 31 rfl rfl) q68 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) q63
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q28) _ q70 :); have q79 := (fun (q73 : Tropic.Promo q6 false q13 (Scale.R.val (cap a₀))) =>
     have q75 := (Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q73) q54 :); have q76 := (Tropic.Mag.weak _ _ _ _ _ _ q72 _ _ (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) q74 q75 (Tropic.Mag.rootMark q6 (Scale.v t.r)) :);
     have q77 := (Tropic.Mag.plus _ _ _ _ q76 _ (@Tropic.Mag.plus q6 q17 _ _ (@Tropic.Mag.weak q6 q17 _ q39 q3 _ (Tropic.spot_intro q6 q17 5 q3 31 rfl rfl) q13 _ (Tropic.spot_intro q6 q17 3 q13 31 rfl rfl) (Classical.byContradiction q53)
     (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.twoMark q6 (Scale.v t.r))) _ (@Tropic.Mag.weak q6 q17 _ q39 q13 _ (Tropic.spot_intro q6 q17 3 q13 31 rfl rfl) _ _ q72 (Tropic.Step.promo_cmp _ _ _ _ q73) q54 (Tropic.Mag.twoMark q6
     (Scale.v t.r)))) :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 5 q3 31 rfl rfl) q10 (Tropic.Step.cmp_z _ _ _ _ q45) _ q77
     (@Tropic.checked q6 q17 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q78 :) :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 15)) q80 (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q72 q79) :);
     have q87 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 5 q3 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 3 q13 31 rfl rfl) (Classical.byContradiction q53) (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.twoMark q6
     (Scale.v t.r)) :); have q104 := (fun (q82 : Tropic.Cmp q6 q39 q13 q14) => have q90 := (fun (q84 : Tropic.Promo q6 false q14 q2) => have q85 := (Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q84)
     (Tropic.Step.cmp_link _ _ _ _ q82 q54) :); have q86 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q2 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) q4 q85 (Tropic.Mag.rootMark q6 (Scale.v t.r)) :);
     have q88 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q86 _ q87) _ (@Tropic.Mag.plus q6 q17 _ _ (@Tropic.Mag.weak q6 q17 _ q39 q13 _ (Tropic.spot_intro q6 q17 3 q13 31 rfl rfl) q14 _
     (Tropic.spot_intro q6 q17 4 q14 31 rfl rfl) q82 q54 (Tropic.Mag.twoMark q6 (Scale.v t.r))) _ (@Tropic.Mag.weak q6 q17 _ q39 q14 _ (Tropic.spot_intro q6 q17 4 q14 31 rfl rfl) q2 _ (Tropic.spot_intro q6 q17 1 q2 31 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q84) (Tropic.Step.cmp_link _ _ _ _ q82 q54) (Tropic.Mag.twoMark q6 (Scale.v t.r)))) :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) _ _
     (Tropic.spot_intro q6 q17 5 q3 31 rfl rfl) q10 (Tropic.Step.cmp_z _ _ _ _ q45) _ q88 (@Tropic.checked q6 q17 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q89 :) :); have q91 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q17 1 q2 31 rfl rfl) q90 :); have q96 := (fun (q94 : Tropic.Good q6 true false q14) => have q95 := (Tropic.Step.sign_zero _ _ q94 (@Iff.mp _ _ (@Tropic.Op.leSub q6 q2 _) (@Iff.mp _ _ (@RTrop.le G _ _)
     (@d_le_cap G κC C κH H t W X X₀ a₀ qi1 (@Graded.toSound _ _ _ _ _ _ _ qi2) U _))) :); (Tropic.Step.cmp_link _ _ _ _ q82 q54 q95 :) :); have q98 := (fun (q83 : ¬Tropic.Promo q6 true q14 (Scale.R.val (cap a₀))) =>
     have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 1)) q91 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q72 q83) :); have q93 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q6 q17 _ q14 _ (@Tropic.Lin.radd q6 q17 q14 _ (Tropic.spot_intro q6 q17 4 q14 31 rfl rfl) _ _ q72 q2 _ (Tropic.spot_intro q6 q17 1 q2 31 rfl rfl) (@Tropic.Op.subRow q6 q2 _))) _ q92 :);
     (Tropic.Lin.finish q6 q17 true q14 false (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro q6 q17 4 q14 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot
     (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))))) q93 0 (@Tropic.checked q6 q17 _ 31 rfl rfl) q96 :) :);
     have q99 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q98) :); have q100 := (Tropic.Step.cmp_link _ q39 _ _ q99 (Tropic.Step.cmp_link _ _ _ _ q82 q54) :); have q101 := (Tropic.Mag.weak _ _ _ _ _ _ q72 _ _
     (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) q74 q100 (Tropic.Mag.rootMark q6 (Scale.v t.r)) :); have q102 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q101 _ q87) _ (@Tropic.Mag.plus q6 q17 _ _
     (@Tropic.Mag.weak q6 q17 _ q39 q13 _ (Tropic.spot_intro q6 q17 3 q13 31 rfl rfl) q14 _ (Tropic.spot_intro q6 q17 4 q14 31 rfl rfl) q82 q54 (Tropic.Mag.twoMark q6 (Scale.v t.r))) _ (@Tropic.Mag.weak q6 q17 _ q39 q14 _
     (Tropic.spot_intro q6 q17 4 q14 31 rfl rfl) _ _ q72 q99 (Tropic.Step.cmp_link _ _ _ _ q82 q54) (Tropic.Mag.twoMark q6 (Scale.v t.r)))) :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) _ _
     (Tropic.spot_intro q6 q17 5 q3 31 rfl rfl) q10 (Tropic.Step.cmp_z _ _ _ _ q45) _ q102 (@Tropic.checked q6 q17 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q103 :) :); have q105 := (Tropic.Lin.ofSmall _ _ true _ false _ _
     (Tropic.spot_intro q6 q17 4 q14 31 rfl rfl) q104 :); have q111 := (fun (q108 : Tropic.Good q6 true false q13) => have q109 := (Tropic.Step.sign_zero _ _ q108 (@Iff.mp _ _ (@Tropic.Op.leSub q6 q3 _) (@Iff.mp _ _ (@RTrop.le G _ _)
     (@d_le_cap G κC C κH H t W X X' a qi1 (@Graded.toSound _ _ _ _ _ _ _ qi2) U _))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q53) (Tropic.Step.cmp_z _ _ _ _ q10) q109 :) :); have q113 := (fun
     (q12 : ¬Tropic.Promo q6 true q13 (Scale.R.val (cap a))) => have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 4)) q105 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q25 q12) :); have q107 := (Tropic.Lin.plus _ _ _ _ _ q71 _ (Tropic.Lin.plus _ _ _ _ _ q81 _ q106) :); (Tropic.Lin.finish q6 q17 true q13 false (Tropic.Pack.spot (Nat.pow 31 3))
     (@Tropic.spot_intro q6 _ 3 q13 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.spot
     (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15))
     (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 10)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) q107 0 (@Tropic.checked q6 q17 _ 31 rfl rfl) q111 :) :); have q114 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q113) :);
     have q115 := (Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) q11 (Tropic.Step.cmp_link _ q39 _ _ q114 q54) (Tropic.Mag.rootMark q6 (Scale.v t.r)) :); have q116 := (Tropic.Mag.plus _ _ _ _ q115 _
     (@Tropic.Mag.plus q6 q17 _ _ q87 _ (@Tropic.Mag.weak q6 q17 _ q39 q13 _ (Tropic.spot_intro q6 q17 3 q13 31 rfl rfl) _ _ q25 q114 q54 (Tropic.Mag.twoMark q6 (Scale.v t.r)))) :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 5 q3 31 rfl rfl) q10 (Tropic.Step.cmp_z _ _ _ _ q45) _ q116 q117 :); (Tropic.Mag.finish _ _ q118 :) :); have q124 := (fun (q122 : ¬Tropic.Cmp q6
     (Scale.v t.r) q3 q7) => have q123 := (Tropic.Op.iffNeg (Scale.Mod t.r q2) (Scale.Mod t.r q3) q119 q122 :); (q1 q123 :) :); have q139 := (fun (q134 : Tropic.Cmp q6 q39 q2 (Scale.R.val (cap a₀))) =>
     have q135 := (Tropic.Step.cmp_link _ _ _ _ q134 (Tropic.Step.cmp_z _ _ _ _ q119) :); have q136 := (Tropic.Mag.weak _ _ _ _ _ _ q72 _ _ (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) q74 q135 (Tropic.Mag.rootMark q6 (Scale.v t.r)) :);
     have q137 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q2 31 rfl rfl) _ _ q72 q134 (Tropic.Step.cmp_z _ _ _ _ q119) (Tropic.Mag.twoMark q6 (Scale.v t.r)) :); have q138 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q2 31 rfl rfl) q119 (Tropic.Step.cmp_z _ _ _ _ q45) _ (Tropic.Mag.plus _ _ _ _ q136 _ q137) (@Tropic.checked q6 q17 _ 31 rfl rfl) :);
     (Tropic.Mag.finish _ _ q138 :) :); have q144 := (fun (q133 : ¬Tropic.Cmp q6 q39 q2 q14) => have q140 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q17 4 q14 31 rfl rfl) q133 :); have q141 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q72 q139) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) q140 :); have q142 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q6 q17 _ q2 _ (@Tropic.Lin.radd q6 q17 q14 _ (Tropic.spot_intro q6 q17 4 q14 31 rfl rfl) _ _ q72 q2 _ (Tropic.spot_intro q6 q17 1 q2 31 rfl rfl) (@Tropic.Op.subRow q6 q2 _))) _ q141 :);
     (Tropic.Lin.finish q6 q17 false q2 true (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.spot_intro q6 q17 1 q2 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot
     (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) q142 0
     (@Tropic.checked q6 q17 _ 31 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q119) :) :); have q145 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q144) (Tropic.Step.cmp_z _ _ _ _ q119) :); have q150 := (fun
     (q131 : Tropic.Promo q6 false q14 (Scale.R.val (vol a₀))) => have q146 := (Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q131) q145 :); have q147 := (Tropic.Mag.weak _ _ _ _ _ _ q130 _ _
     (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) q132 q146 (Tropic.Mag.rootMark q6 (Scale.v t.r)) :); have q148 := (Tropic.Mag.plus _ _ _ _ q147 _ (@Tropic.Mag.plus q6 q17 _ _ (@Tropic.Mag.weak q6 q17 _ q39 q2 _
     (Tropic.spot_intro q6 q17 1 q2 31 rfl rfl) q14 _ (Tropic.spot_intro q6 q17 4 q14 31 rfl rfl) (Classical.byContradiction q144) (Tropic.Step.cmp_z _ _ _ _ q119) (Tropic.Mag.twoMark q6 (Scale.v t.r))) _
     (@Tropic.Mag.weak q6 q17 _ q39 q14 _ (Tropic.spot_intro q6 q17 4 q14 31 rfl rfl) _ _ q130 (Tropic.Step.promo_cmp _ _ _ _ q131) q145 (Tropic.Mag.twoMark q6 (Scale.v t.r)))) :); have q149 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q2 31 rfl rfl) q119 (Tropic.Step.cmp_z _ _ _ _ q45) _ q148 (@Tropic.checked q6 q17 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q149 :) :);
     have q151 := (Tropic.Lin.plus _ _ _ _ _ q129 (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q130 q150) :); have q159 := (fun (q153 : Tropic.Promo q6 true q14 (Scale.R.val (vol a))) =>
     have q155 := (Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q153) q145 :); have q156 := (Tropic.Mag.weak _ _ _ _ _ _ q152 _ _ (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) q154 q155 (Tropic.Mag.rootMark q6
     (Scale.v t.r)) :); have q157 := (Tropic.Mag.plus _ _ _ _ q156 _ (@Tropic.Mag.plus q6 q17 _ _ (@Tropic.Mag.weak q6 q17 _ q39 q2 _ (Tropic.spot_intro q6 q17 1 q2 31 rfl rfl) q14 _ (Tropic.spot_intro q6 q17 4 q14 31 rfl rfl)
     (Classical.byContradiction q144) (Tropic.Step.cmp_z _ _ _ _ q119) (Tropic.Mag.twoMark q6 (Scale.v t.r))) _ (@Tropic.Mag.weak q6 q17 _ q39 q14 _ (Tropic.spot_intro q6 q17 4 q14 31 rfl rfl) _ _ q152
     (Tropic.Step.promo_cmp _ _ _ _ q153) q145 (Tropic.Mag.twoMark q6 (Scale.v t.r)))) :); have q158 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q2 31 rfl rfl) q119
     (Tropic.Step.cmp_z _ _ _ _ q45) _ q157 (@Tropic.checked q6 q17 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q158 :) :); have q170 := (fun (q160 : Tropic.Promo q6 true q14 q15) => have q166 := (fun (q161 : ¬Tropic.Promo q6 true q15 q16) =>
     have q162 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 6 q16 31 rfl rfl) q161 :); have q163 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q18 q31)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) q162 :); have q164 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q17 _ q15 _ (@Tropic.Lin.radd q6 q17 q16 _ (Tropic.spot_intro q6 q17 6 q16 31 rfl rfl) _ _ q18 q15 _
     (Tropic.spot_intro q6 q17 8 q15 31 rfl rfl) (@Tropic.Op.subRow q6 q15 _))) _ q163 :); (Tropic.Lin.finish q6 q17 true q15 true (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.spot_intro q6 q17 8 q15 31 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) q164 0 (@Tropic.checked q6 q17 _ 31 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q160) :) :); have q167 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q166) :);
     have q168 := (Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q160) q145 :); have q169 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 6 q16 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@pole_zero G κC C κH H t W X X' X₀ a a₀ i s h)) (Tropic.Step.cmp_link _ q39 _ _ q167 q168) _ (@Tropic.Mag.plus q6 q17 _ _ (@Tropic.Mag.plus q6 q17 _ _ (@Tropic.Mag.strong q6 q17 _ _ q7 _
     (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) q2 _ (Tropic.spot_intro q6 q17 1 q2 31 rfl rfl) q119 (Tropic.Step.cmp_z _ _ _ _ q45)) _ (@Tropic.Mag.weak q6 q17 _ q39 q15 _ (Tropic.spot_intro q6 q17 8 q15 31 rfl rfl) q16 _
     (Tropic.spot_intro q6 q17 6 q16 31 rfl rfl) q167 q168 (Tropic.Mag.twoMark q6 (Scale.v s)))) _ (@Tropic.Mag.plus q6 q17 _ _ (@Tropic.Mag.weak q6 q17 _ q39 q2 _ (Tropic.spot_intro q6 q17 1 q2 31 rfl rfl) q14 _
     (Tropic.spot_intro q6 q17 4 q14 31 rfl rfl) (Classical.byContradiction q144) (Tropic.Step.cmp_z _ _ _ _ q119) (Tropic.Mag.twoMark q6 (Scale.v s))) _ (@Tropic.Mag.weak q6 q17 _ q39 q14 _ (Tropic.spot_intro q6 q17 4 q14 31 rfl rfl) q15 _
     (Tropic.spot_intro q6 q17 8 q15 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q160) q145 (Tropic.Mag.twoMark q6 (Scale.v s))))) (@Tropic.checked q6 q17 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q169 :) :);
     have q171 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 8 q15 31 rfl rfl) q170 :); have q172 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q152 q159) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) q171 :); have q174 := (Tropic.Mag.strong _ _ (Scale.v t.h) _ _ _ (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) _ _
     (Tropic.spot_intro q6 q17 1 q2 31 rfl rfl) q119 (Tropic.Step.cmp_z _ _ _ _ q45) :); have q177 := (fun (q173 : Tropic.Promo q6 true q14 (max (Scale.R.val (vol a₀) + q3 - (q2 + Scale.R.val (vol a) + q15)) 0)) =>
     have q175 := (Tropic.Mag.plus _ _ _ _ q174 _ (@Tropic.Mag.plus q6 q17 _ _ (@Tropic.Mag.weak q6 q17 _ q39 q2 _ (Tropic.spot_intro q6 q17 1 q2 31 rfl rfl) q14 _ (Tropic.spot_intro q6 q17 4 q14 31 rfl rfl) (Classical.byContradiction q144)
     (Tropic.Step.cmp_z _ _ _ _ q119) (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q17 _ q39 q14 _ (Tropic.spot_intro q6 q17 4 q14 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 23 _ 31 rfl rfl)
     (@Tropic.Step.promo_cmp q6 q14 _ _ q173) q145 (@Tropic.Mag.twoMark q6 _))) :); have q176 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q17 23 _ 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) low) (@Tropic.Step.cmp_link q6 q39 q14 _ (@Tropic.Step.promo_cmp q6 q14 _ _ q173) q145) _ q175 (@Tropic.checked q6 q17 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q176 :) :); have q178 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro q6 q17 23 _ 31 rfl rfl) q177 :); have q180 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 23))) q178 (Tropic.Pack.spot (Nat.pow 31 22)) q179 :); have q186 := (fun
     (q181 : Tropic.Promo q6 true q14 (Scale.R.val (cap a₀))) => have q182 := (Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q181) q145 :); have q183 := (Tropic.Mag.weak _ _ _ _ _ _ q72 _ _
     (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) q74 q182 (Tropic.Mag.rootMark q6 (Scale.v t.r)) :); have q184 := (Tropic.Mag.plus _ _ _ _ q183 _ (@Tropic.Mag.plus q6 q17 _ _ (@Tropic.Mag.weak q6 q17 _ q39 q14 _
     (Tropic.spot_intro q6 q17 4 q14 31 rfl rfl) _ _ q72 (Tropic.Step.promo_cmp _ _ _ _ q181) q145 (Tropic.Mag.twoMark q6 (Scale.v t.r))) _ (@Tropic.Mag.weak q6 q17 _ q39 q2 _ (Tropic.spot_intro q6 q17 1 q2 31 rfl rfl) q14 _
     (Tropic.spot_intro q6 q17 4 q14 31 rfl rfl) (Classical.byContradiction q144) (Tropic.Step.cmp_z _ _ _ _ q119) (Tropic.Mag.twoMark q6 (Scale.v t.r)))) :); have q185 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q2 31 rfl rfl) q119 (Tropic.Step.cmp_z _ _ _ _ q45) _ q184 (@Tropic.checked q6 q17 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q185 :) :); have q192 := (fun
     (q187 : Tropic.Promo q6 false q14 (Scale.R.val (cap a))) => have q188 := (Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q187) q145 :); have q189 := (Tropic.Mag.weak _ _ _ _ _ _ q25 _ _
     (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) q11 q188 (Tropic.Mag.rootMark q6 (Scale.v t.r)) :); have q190 := (Tropic.Mag.plus _ _ _ _ q189 _ (@Tropic.Mag.plus q6 q17 _ _ (@Tropic.Mag.weak q6 q17 _ q39 q2 _
     (Tropic.spot_intro q6 q17 1 q2 31 rfl rfl) q14 _ (Tropic.spot_intro q6 q17 4 q14 31 rfl rfl) (Classical.byContradiction q144) (Tropic.Step.cmp_z _ _ _ _ q119) (Tropic.Mag.twoMark q6 (Scale.v t.r))) _
     (@Tropic.Mag.weak q6 q17 _ q39 q14 _ (Tropic.spot_intro q6 q17 4 q14 31 rfl rfl) _ _ q25 (Tropic.Step.promo_cmp _ _ _ _ q187) q145 (Tropic.Mag.twoMark q6 (Scale.v t.r)))) :); have q191 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q2 31 rfl rfl) q119 (Tropic.Step.cmp_z _ _ _ _ q45) _ q190 (@Tropic.checked q6 q17 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q191 :) :); have q200 := (fun
     (q197 : Tropic.Good q6 true false q14) => have q198 := (Tropic.Step.sign_zero _ _ q197 (@Iff.mp _ _ (@Tropic.Op.leSub q6 q2 _) (@Iff.mp _ _ (@RTrop.le G _ _) (@d_le_cap G κC C κH H t W X X₀ a₀ qi1
     (@Graded.toSound _ _ _ _ _ _ _ qi2) U _))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q144) (Tropic.Step.cmp_z _ _ _ _ q119) q198 :) :); have q202 := (fun (q125 : ¬Tropic.Cmp q6 q39 q14 q13) =>
     have q193 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q17 3 q13 31 rfl rfl) q125 :); have q194 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q25 q192)
     (Tropic.Pack.spot (Nat.pow 31 3)) q193 :); have q195 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q72 q186) _ q194 :); have q196 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q151 _ q172) _ (Tropic.Lin.plus _ _ _ _ _ q180 _ q195) :); (Tropic.Lin.finish q6 q17 true q14 false (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro q6 q17 4 q14 31 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.spot (Nat.pow 31 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 31 19)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 21))
     (Tropic.Pack.spot (Nat.pow 31 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 22)) (Tropic.Pack.spot (Nat.pow 31 21))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 23)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))))))) (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 23))) (Tropic.Pack.spot (Nat.pow 31 22))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 3)))))) q196 0 (@Tropic.checked q6 q17 _ 31 rfl rfl) q200 :) :);
     have q203 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q202) q145 :); have q206 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q2 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 4 q14 31 rfl rfl)
     (Classical.byContradiction q144) (Tropic.Step.cmp_z _ _ _ _ q119) (Tropic.Mag.twoMark q6 (Scale.v t.r)) :); have q209 := (fun (q121 : Tropic.Promo q6 false q13 q3) => have q204 := (Tropic.Step.cmp_link _ q39 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q121) q203 :); have q205 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 5 q3 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) (Classical.byContradiction q124) q204
     (Tropic.Mag.rootMark q6 (Scale.v t.r)) :); have q207 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q205 _ q206) _ (@Tropic.Mag.plus q6 q17 _ _ (@Tropic.Mag.weak q6 q17 _ q39 q14 _
     (Tropic.spot_intro q6 q17 4 q14 31 rfl rfl) q13 _ (Tropic.spot_intro q6 q17 3 q13 31 rfl rfl) (Classical.byContradiction q202) q145 (Tropic.Mag.twoMark q6 (Scale.v t.r))) _ (@Tropic.Mag.weak q6 q17 _ q39 q13 _
     (Tropic.spot_intro q6 q17 3 q13 31 rfl rfl) q3 _ (Tropic.spot_intro q6 q17 5 q3 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q121) q203 (Tropic.Mag.twoMark q6 (Scale.v t.r)))) :); have q208 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q2 31 rfl rfl) q119 (Tropic.Step.cmp_z _ _ _ _ q45) _ q207 (@Tropic.checked q6 q17 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q208 :) :);
     have q210 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 5 q3 31 rfl rfl) q209 :); have q216 := (fun (q213 : Tropic.Good q6 true false q13) => have q214 := (Tropic.Step.sign_zero _ _ q213 (@Iff.mp _ _
     (@Tropic.Op.leSub q6 q3 _) (@Iff.mp _ _ (@RTrop.le G _ _) (@d_le_cap G κC C κH H t W X X' a qi1 (@Graded.toSound _ _ _ _ _ _ _ qi2) U _))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q202) q145 q214 :) :);
     have q218 := (fun (q120 : ¬Tropic.Promo q6 true q13 (Scale.R.val (cap a))) => have q211 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 5)) q210 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q25 q120) :); have q212 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q17 _ q13 _ q26) _ q211 :); (Tropic.Lin.finish q6 q17 true q13 false (Tropic.Pack.spot (Nat.pow 31 3))
     (Tropic.spot_intro q6 q17 3 q13 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) q212 0 (@Tropic.checked q6 q17 _ 31 rfl rfl) q216 :) :); have q219 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q218) :); have q220 := (Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q6 q17 0 q7 31 rfl rfl) q11 (Tropic.Step.cmp_link _ q39 _ _ q219 q203) (Tropic.Mag.rootMark q6 (Scale.v t.r)) :);
     have q221 := (Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q6 q17 3 q13 31 rfl rfl) _ _ q25 q219 q203 (Tropic.Mag.twoMark q6 (Scale.v t.r)) :); have q222 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q220 _ q221) _
     (@Tropic.Mag.plus q6 q17 _ _ q206 _ (@Tropic.Mag.weak q6 q17 _ q39 q14 _ (Tropic.spot_intro q6 q17 4 q14 31 rfl rfl) q13 _ (Tropic.spot_intro q6 q17 3 q13 31 rfl rfl) (Classical.byContradiction q202) q145 (Tropic.Mag.twoMark q6
     (Scale.v t.r)))) :); have q223 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 31 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q2 31 rfl rfl) q119 (Tropic.Step.cmp_z _ _ _ _ q45) _ q222
     (@Tropic.checked q6 q17 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q223 :)
   exact Classical.byContradiction q224)

set_option maxHeartbeats 4000000 in
theorem degree {U : X.Sub} (u : t.r.Mod (a.d U)) :
    a₀.d U =ₐ[s.v] a.d U - a.fee i U := by
  have pp : t.r.Mod (a₀.pole a (Hom.id X)) := by (set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qi1 qi2
                                                  let q2 := Scale.R.val (pole a₀ a (Hom.id X))
                                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                  have q6 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q2 - 0) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q2) fun h =>
                                                    Tropic.Step.zero q5) }) 0 (q2 - 0) 7 rfl rfl
                                                  have q7 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q2 - 0) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q2) fun h =>
                                                    Tropic.Step.zero q5) }) 3 (Tropic.Step.zero q5) 7 rfl rfl
                                                  have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q2 - 0) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q2) fun h =>
                                                    Tropic.Step.zero q5) }) 2 q2 7 rfl rfl
                                                  have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.subRow q5 q2 (Tropic.Step.zero q5))
                                                  have q10 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q9)
                                                  have q16 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q2 - 0) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q2) fun h =>
                                                    Tropic.Step.zero q5) }) 1 (Tropic.Step.one q5) 7 rfl rfl
                                                  have q17 := @pole_nonneg _ _ _ _ _ _ _ X X X₀ X' a₀ a qi1 qi2 (Hom.id X) (Roof.fast t)
                                                  have q18 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v t.h) (Tropic.Step.one q5) (max (0 - q2) 0)) (@Iff.refl _) q17
                                                  have q21 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v s) (Tropic.Step.one q5) (q2 - 0)) (@Iff.refl _) (pole_zero h)
                                                  have q22 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q2 - 0) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q2) fun h =>
                                                    Tropic.Step.zero q5) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 7 2)))))) 7 rfl rfl
                                                  have q24 := fun (q1 : ¬Scale.Mod t.r q2) => have q12 := (Tropic.Step.cmp_z q5 (Scale.v t.r) q2 (Tropic.Step.one q5) q1 :); have q14 := (fun (q3 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2
                                                    (q2 - 0)) => have q11 := (Tropic.Lin.plus q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q2 - 0) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q2) fun h =>
                                                    Tropic.Step.zero q5) }) false q2 (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofGood _ _ false q2 false _ _ q7 rfl) (Tropic.Pack.spot (Nat.pow 7 0))
                                                    (Tropic.Lin.ofSmall _ _ false _ false _ _ q6 q3) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q5 _ 2 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q10 _ q11) 0
                                                    (@Tropic.checked q5 _ _ 7 rfl rfl) q12 :) :); have q15 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) q12 :); have q19 := (Tropic.Mag.strong _ _
                                                    (Scale.v s) _ _ _ q16 _ _ q8 q1 (Tropic.Step.cmp_z _ _ _ _ q18) :); have q20 := (Tropic.Mag.plus _ _ _ _ q19 _ (@Tropic.Mag.weak q5 _ _ _ q2 _ q8 _ _ q6 (Classical.byContradiction q14) q12
                                                    (@Tropic.Mag.twoMark q5 _)) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q16 q21 q15 _ q20 q22 :); (Tropic.Mag.finish _ _ q23 :)
                                                  exact Classical.byContradiction q24)
  have low := a₀.grade_rebate a (Hom.id X) ⊤ U (by simp; (set_option backward.isDefEq.respectTransparency false in
                                                          rename_i qi1 qi2
                                                          have q2 := @mod_vol _ _ _ _ _ _ _ X X₀ a₀ qi1 (@Graded.toSound _ _ _ _ _ _ _ qi2) (Roof.fast t)
                                                          have q3 := fun (q1 : ¬Scale.Mod t.r (Scale.R.val (vol a₀))) => q1 q2
                                                          exact Classical.byContradiction q3)) u pp
  have high := a₀.grade_rebate a (Hom.id X) U ⊥ ((h.mod_degree _).mpr u)
    (by simp; (set_option backward.isDefEq.respectTransparency false in
               have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
               let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
               have q5 := fun (q1 : ¬Scale.Mod t.r 0) => Tropic.Step.cmp_z q3 (Scale.v t.r) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 (@Eq.refl (Hy ℝ) (Tropic.Step.zero q3))
               exact Classical.byContradiction q5)) pp
  rw [Hom.id_stop,top_inf_eq,Hom.id_pass,top_sup_eq,d_top _ _,d_top _ _] at low
  rw [Hom.id_stop,inf_bot_eq,Hom.id_pass,sup_bot_eq,d_bot _ _,d_bot _ _] at high
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Scale.R.val (d a₀ U)
   let q3 := Scale.R.val (d a U)
   let q4 := Scale.R.val (fee a i U)
   let q5 := q3 - q4
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Scale.R.val (rebate a₀ a (Hom.id X) U ⊥)
   let q10 := Tropic.Op.sub q8 q4 q9
   let q11 := Scale.R.val (vol a₀) - (Scale.R.val (vol a) - Scale.R.val (fee a i ⊤))
   let q12 := Tropic.Step.one q8
   let q13 := q2 - q5
   let q14 := Scale.R.val (vol a₀) + q3
   let q15 := Scale.R.val (rebate a₀ a (Hom.id X) ⊤ U)
   let q16 := Scale.R.val (pole a₀ a (Hom.id X))
   let q17 := max (q14 + q15 - (q2 + Scale.R.val (vol a) + q16)) 0
   let q18 := Tropic.Step.zero q8
   let q19 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val G 0)) q9) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
     (@Scale.R.val G 0) q3) q16)
   let q20 := max q19 0
   let q21 := Tropic.Op.sub q8 q20 q19
   let q22 := q16 - 0
   let q23 := Tropic.Step.cost q8 (Scale.v s)
   let q24 := @Tropic.Basis.mk q8 69 (@Tropic.fork q8 17 (Tropic.fork q8 8 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q11) fun h => q12) (Tropic.fork q8 2 (fun h => q13) fun h => q10)) (Tropic.fork q8 5
     (Tropic.fork q8 4 (fun h => Scale.R.val (vol a₀)) fun h => q3) (Tropic.fork q8 6 (fun h => q14) (Tropic.fork q8 7 (fun h => q15) fun h => q14 + q15)))) (Tropic.fork q8 12 (Tropic.fork q8 10 (Tropic.fork q8 9 (fun h => q2) fun h =>
     Scale.R.val (vol a)) (Tropic.fork q8 11 (fun h => q2 + Scale.R.val (vol a)) fun h => q16)) (Tropic.fork q8 14 (Tropic.fork q8 13 (fun h => q2 + Scale.R.val (vol a) + q16) fun h => q14 + q15 - (q2 + Scale.R.val (vol a) + q16))
     (Tropic.fork q8 15 (fun h => Tropic.Op.sub q8 q17 (q14 + q15 - (q2 + Scale.R.val (vol a) + q16))) (Tropic.fork q8 16 (fun h => q17) fun h => q18))))) (@Tropic.fork q8 26 (@Tropic.fork q8 21 (@Tropic.fork q8 19 (@Tropic.fork q8 18 (fun
     (x56 : ℕ) => @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val G 0)) (fun h => q9)) (@Tropic.fork q8 20 (fun (x56 : ℕ) => @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val G 0)) q9) (fun (x56 : ℕ) => @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
     (@Scale.R.val G 0) q3))) (@Tropic.fork q8 23 (@Tropic.fork q8 22 (fun (x56 : ℕ) => @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
     (fixed ℝ)) _ (@Scale.R.val G 0) q3) q16) (fun h => q19)) (Tropic.fork q8 24 (fun h => q21) (Tropic.fork q8 25 (fun h => q20) fun h => q22)))) (Tropic.fork q8 30 (Tropic.fork q8 28 (Tropic.fork q8 27 (fun h => Scale.R.val
     (fee a i ⊤) - q4) fun h => q4) (Tropic.fork q8 29 (fun h => Scale.R.val (fee a i ⊤)) fun h => Tropic.Op.sub q8 (Scale.R.val (fee a i ⊤) - q4) q15)) (Tropic.fork q8 32 (Tropic.fork q8 31 (fun h => Scale.R.val (vol a) - Scale.R.val
     (fee a i ⊤)) fun h => q5) (Tropic.fork q8 33 (fun h => q23) (Tropic.fork q8 34 (fun h => Scale.v s) fun h => Tropic.Op.sub q8 q20 q18))))))
   have q25 := Tropic.spot_intro q8 q24 4 (Scale.R.val (vol a₀)) 69 rfl rfl
   have q26 := Tropic.Lin.radd _ _ _ _ q25 _ _ (Tropic.spot_intro q8 q24 5 q3 69 rfl rfl) _ _ (Tropic.spot_intro q8 q24 6 q14 69 rfl rfl) (@Eq.refl (Hy ℝ) q14)
   have q27 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q8 q24 q14 _ (Tropic.spot_intro q8 q24 6 q14 69 rfl rfl) q15 _ (@Tropic.spot_intro q8 q24 7 q15 69 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 8 _ 69 rfl rfl) rfl)
   have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q26) _ q27
   have q29 := Tropic.Lin.rzPlus _ _ _ q28 _ (@Tropic.Lin.rzPlus q8 q24 _ (@Tropic.Lin.radd q8 q24 q2 _ (@Tropic.spot_intro q8 q24 9 q2 69 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 10 _ 69 rfl rfl) _ _
     (@Tropic.spot_intro q8 q24 11 _ 69 rfl rfl) rfl) _ (@Tropic.Lin.radd q8 q24 _ _ (@Tropic.spot_intro q8 q24 11 _ 69 rfl rfl) q16 _ (@Tropic.spot_intro q8 q24 12 q16 69 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 13 _ 69 rfl rfl) rfl))
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q24 _ _ (@Tropic.spot_intro q8 q24 14 _ 69 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 13 _ 69 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 8 _ 69 rfl rfl) (@Tropic.Op.subRow q8 _ _)) _
     (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 _ _ (@Tropic.spot_intro q8 q24 15 _ 69 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 14 _ 69 rfl rfl) q17 _ (@Tropic.spot_intro q8 q24 16 q17 69 rfl rfl) (@Tropic.Op.subRow q8 q17 _)))
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 _ _ (@Tropic.spot_intro q8 q24 18 _ 69 rfl rfl) q9 _ (@Tropic.spot_intro q8 q24 19 q9 69 rfl rfl) _ _
     (@Tropic.spot_intro q8 q24 20 _ 69 rfl rfl) rfl)) _ (@Tropic.Lin.radd q8 q24 q18 _ (@Tropic.spot_intro q8 q24 17 q18 69 rfl rfl) q3 _ (Tropic.spot_intro q8 q24 5 q3 69 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 21 _ 69 rfl rfl) rfl)
   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 q2 _ (@Tropic.spot_intro q8 q24 9 q2 69 rfl rfl) q18 _ (@Tropic.spot_intro q8 q24 17 q18 69 rfl rfl) _ _
     (@Tropic.spot_intro q8 q24 18 _ 69 rfl rfl) rfl)) _ q31
   have q33 := Tropic.Lin.rzPlus _ _ _ q29 _ (Tropic.Lin.rzPlus _ _ _ q30 _ q32)
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 q21 _ (@Tropic.spot_intro q8 q24 24 q21 69 rfl rfl) q19 _ (@Tropic.spot_intro q8 q24 23 q19 69 rfl rfl) q20 _
     (@Tropic.spot_intro q8 q24 25 q20 69 rfl rfl) (@Tropic.Op.subRow q8 q20 q19))) _ (@Tropic.Lin.rzTimes q8 q24 _ (@Tropic.Lin.radd q8 q24 q22 _ (@Tropic.spot_intro q8 q24 26 q22 69 rfl rfl) q18 _
     (@Tropic.spot_intro q8 q24 17 q18 69 rfl rfl) q16 _ (@Tropic.spot_intro q8 q24 12 q16 69 rfl rfl) (@Tropic.Op.subRow q8 q16 q18)) 2)
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q8 q24 _ (@Tropic.Lin.radd q8 q24 _ _ (@Tropic.spot_intro q8 q24 21 _ 69 rfl rfl) q16 _ (@Tropic.spot_intro q8 q24 12 q16 69 rfl rfl) _ _
     (@Tropic.spot_intro q8 q24 22 _ 69 rfl rfl) rfl) _ (@Tropic.Lin.radd q8 q24 q19 _ (@Tropic.spot_intro q8 q24 23 q19 69 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 22 _ 69 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 20 _ 69 rfl rfl)
     (@Tropic.Op.subRow q8 _ _))) _ q34
   have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q24 3 q10 69 rfl rfl) _ _ (Tropic.spot_intro q8 q24 19 q9 69 rfl rfl) _ _ (Tropic.spot_intro q8 q24 28 q4 69 rfl rfl) (Tropic.Op.subRow q8 q4 q9)
   have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q24 _ _ (@Tropic.spot_intro q8 q24 31 _ 69 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 29 _ 69 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 10 _ 69 rfl rfl) (@Tropic.Op.subRow q8 _ _)) _
     (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 q11 _ (@Tropic.spot_intro q8 q24 0 q11 69 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 31 _ 69 rfl rfl) _ _ q25 (@Tropic.Op.subRow q8 _ _)))
   have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q8 q24 _ (@Tropic.Lin.radd q8 q24 _ _ (@Tropic.spot_intro q8 q24 27 _ 69 rfl rfl) q4 _ (@Tropic.spot_intro q8 q24 28 q4 69 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 29 _ 69 rfl rfl)
     (@Tropic.Op.subRow q8 _ q4)) _ (@Tropic.Lin.radd q8 q24 _ _ (@Tropic.spot_intro q8 q24 30 _ 69 rfl rfl) q15 _ (@Tropic.spot_intro q8 q24 7 q15 69 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 27 _ 69 rfl rfl) (@Tropic.Op.subRow q8 _ q15))) _
     (Tropic.Lin.rzPlus _ _ _ q36 _ q37)
   have q39 := Tropic.Lin.rzPlus _ _ _ q33 _ (Tropic.Lin.rzPlus _ _ _ q35 _ q38)
   have q40 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q18)
   have q41 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q8 q24 17 q18 69 rfl rfl) q40
   have q42 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 17))) q41 2
   have q43 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q39) _ q42
   let q45 := Tropic.Step.two q8
   have q47 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q24 32 q5 69 rfl rfl) _ _ (Tropic.spot_intro q8 q24 28 q4 69 rfl rfl) _ _ (Tropic.spot_intro q8 q24 5 q3 69 rfl rfl) (Tropic.Op.subRow q8 q3 q4)
   have q48 := Tropic.Lin.rzPlus _ _ _ q47 _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 q13 _ (Tropic.spot_intro q8 q24 2 q13 69 rfl rfl) q5 _ (Tropic.spot_intro q8 q24 32 q5 69 rfl rfl) q2 _
     (@Tropic.spot_intro q8 q24 9 q2 69 rfl rfl) (@Tropic.Op.subRow q8 q2 q5)))
   have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 q21 _ (@Tropic.spot_intro q8 q24 24 q21 69 rfl rfl) q19 _ (@Tropic.spot_intro q8 q24 23 q19 69 rfl rfl) q20 _
     (@Tropic.spot_intro q8 q24 25 q20 69 rfl rfl) (@Tropic.Op.subRow q8 q20 q19))) _ (@Tropic.Lin.rzPlus q8 q24 _ (@Tropic.Lin.radd q8 q24 q22 _ (@Tropic.spot_intro q8 q24 26 q22 69 rfl rfl) q18 _
     (Tropic.spot_intro q8 q24 17 q18 69 rfl rfl) q16 _ (@Tropic.spot_intro q8 q24 12 q16 69 rfl rfl) (@Tropic.Op.subRow q8 q16 q18)) _ q36)
   have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q8 q24 _ (@Tropic.Lin.radd q8 q24 _ _ (@Tropic.spot_intro q8 q24 21 _ 69 rfl rfl) q16 _ (@Tropic.spot_intro q8 q24 12 q16 69 rfl rfl) _ _
     (@Tropic.spot_intro q8 q24 22 _ 69 rfl rfl) rfl) _ (@Tropic.Lin.radd q8 q24 q19 _ (@Tropic.spot_intro q8 q24 23 q19 69 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 22 _ 69 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 20 _ 69 rfl rfl)
     (@Tropic.Op.subRow q8 _ _))) _ q49
   have q51 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q48 _ q32) _ q50
   have q52 := Tropic.Lin.ofGood _ _ false q13 true _ _ (Tropic.spot_intro q8 q24 17 q18 69 rfl rfl) rfl
   have q56 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v s) q12 q11) (@Iff.refl _) (volume h)
   have q58 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q24 1 q12 69 rfl rfl)
   have q59 := Tropic.Mag.ofUnit _ _ (Scale.v t.r) _ (Tropic.Mag.negUnit _ _ _ q58)
   have q60 := Tropic.spot_intro q8 q24 34 (Scale.v s) 69 rfl rfl
   have q64 := fun (q62 : Tropic.Good q8 false false q23) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q62)
   have q101 := Tropic.Lin.ofGood _ _ true q21 false _ _ (@Tropic.spot_intro q8 q24 15 _ 69 rfl rfl) (@Tropic.Op.maxX q8 _ q18)
   have q103 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q8 q24 17 q18 69 rfl rfl) q40
   have q104 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 17))) q103 2
   have q105 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q24 _ q21 _ q39) _ q104
   have q107 := Tropic.Lin.ofZero _ _ false q20 _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 _ _ (@Tropic.spot_intro q8 q24 35 _ 69 rfl rfl) q18 _ (Tropic.spot_intro q8 q24 17 q18 69 rfl rfl) q20 _
     (Tropic.spot_intro q8 q24 25 q20 69 rfl rfl) (@Tropic.Op.subRow q8 q20 q18)))
   have q108 := Tropic.Lin.ofGood _ _ false q20 false _ _ (Tropic.spot_intro q8 q24 17 q18 69 rfl rfl) rfl
   have q125 := @Iff.mp (Scale.R.val (fee a i ⊤ - fee a i U) = q15) (Tropic.Good q8 false false (Tropic.Op.sub q8 (Scale.R.val (fee a i ⊤) - q4) q15)) (@Tropic.Op.eqSub q8 _ q15) (@Iff.mp _ _ (@RTrop.eq G _ _)
     (@fee_top_sub G κC C κH H t W X X' a X₀ a₀ i s qi1 h U))
   have q126 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro q8 q24 30 _ 69 rfl rfl) (Tropic.Step.of_zero _ _ true q125)
   have q127 := @Iff.mp _ (Tropic.Good q8 true true q10) (Tropic.Op.leSub q8 q4 q9) (@Iff.mp _ _ (@RTrop.le G _ _) (@fee_le_rebate G κC C κH H t W X X' a X₀ a₀ i s qi1 h U))
   have q128 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q8 q24 3 q10 69 rfl rfl) q127
   have q169 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q8 q24 15 _ 69 rfl rfl) (@Tropic.Op.maxX q8 _ q18)
   have q176 := Tropic.Lin.ofGood _ _ true q10 false _ _ (Tropic.spot_intro q8 q24 24 q21 69 rfl rfl) (Tropic.Op.maxX q8 q19 q18)
   have q196 := Tropic.checked q8 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 3))))))) 69 rfl rfl
   have q198 := fun (q1 : ¬AlmostEq (Scale.v s) q2 q5) => have q55 := (fun (q54 : ¬Tropic.Cmp q8 (Scale.v s) q12 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q54) :); have q57 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55)
     (Tropic.Step.cmp_z _ _ _ _ q56) :); have q78 := (fun (q53 : Tropic.Cmp q8 q45 q13 q20) => have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 2 q13 69 rfl rfl) _ _ (Tropic.spot_intro q8 q24 25 q20 69 rfl rfl) q53 q57
     (Tropic.Mag.twoMark q8 (Scale.v t.r)) :); have q70 := (fun (q61 : Tropic.Cmp q8 q45 q23 q12) => have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 33 q23 69 rfl rfl) _ _
     (Tropic.spot_intro q8 q24 1 q12 69 rfl rfl) q61 q64 (Tropic.Mag.twoMark q8 (Scale.v t.r)) :); have q66 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q24 33 q23 69 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q59 _ q65)
     (@Tropic.checked q8 q24 _ 69 rfl rfl) :); have q67 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 1 q12 69 rfl rfl) _ _ (Tropic.spot_intro q8 q24 2 q13 69 rfl rfl) (Classical.byContradiction q55)
     (Tropic.Step.cmp_z _ _ _ _ q56) q66 :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 25 q20 69 rfl rfl) _ _ (Tropic.spot_intro q8 q24 1 q12 69 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) high)
     (Tropic.Step.cmp_link _ _ _ _ q53 q57) _ (Tropic.Mag.plus _ _ _ _ q67 _ q68) (@Tropic.checked q8 q24 _ 69 rfl rfl) :); (Tropic.Mag.finish _ _ q69 :) :); have q71 := (Tropic.Mag.weak _ _ _ q45 _ _
     (Tropic.spot_intro q8 q24 33 q23 69 rfl rfl) _ _ q60 (Tropic.Step.cost_ub _ _ q70) q64 (Tropic.Mag.twoMark q8 (Scale.v t.r)) :); have q72 := (Tropic.Step.cmp_link _ q45 _ _ (Tropic.Step.cost_ub _ _ q70) q64 :);
     have q73 := (Tropic.Mag.weak _ _ _ _ _ _ q60 _ _ (Tropic.spot_intro q8 q24 1 q12 69 rfl rfl) (le h) q72 (Tropic.Mag.rootMark q8 (Scale.v t.r)) :); have q74 := (Tropic.Mag.plus _ _ _ _ q59 _ (Tropic.Mag.plus _ _ _ _ q71 _ q73) :);
     have q75 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q24 33 q23 69 rfl rfl) _ q74 (@Tropic.checked q8 q24 _ 69 rfl rfl) :); have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 1 q12 69 rfl rfl) _ _
     (Tropic.spot_intro q8 q24 2 q13 69 rfl rfl) (Classical.byContradiction q55) (Tropic.Step.cmp_z _ _ _ _ q56) q75 :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 25 q20 69 rfl rfl) _ _
     (Tropic.spot_intro q8 q24 1 q12 69 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) high) (Tropic.Step.cmp_link _ _ _ _ q53 q57) _ (Tropic.Mag.plus _ _ _ _ q76 _ q68) (@Tropic.checked q8 q24 _ 69 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :) :);
     have q79 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q24 25 q20 69 rfl rfl) q78 :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 17))) q52 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 69 25))) q79 :); have q81 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q13 _ q51) _ q80 :); have q118 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 1 q12 69 rfl rfl) _ _
     (Tropic.spot_intro q8 q24 2 q13 69 rfl rfl) (Classical.byContradiction q55) (Tropic.Step.cmp_z _ _ _ _ q56) (Tropic.Mag.rootMark q8 (Scale.v s)) :); have q142 := (fun (q82 : Tropic.Cmp q8 q45 q13 q21) => have q99 := (fun
     (q84 : Tropic.Cmp q8 q45 q21 q17) => have q85 := (Tropic.Step.cmp_link _ _ _ _ q84 (Tropic.Step.cmp_link _ _ _ _ q82 q57) :); have q90 := (fun (q86 : Tropic.Cmp q8 q45 q23 q12) => have q87 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q24 1 q12 69 rfl rfl) _ _ (Tropic.spot_intro q8 q24 2 q13 69 rfl rfl) (Classical.byContradiction q55) (Tropic.Step.cmp_z _ _ _ _ q56) (@Tropic.Mag.forceMark q8 q24 _ _ _
     (Tropic.spot_intro q8 q24 33 q23 69 rfl rfl) _ (@Tropic.Mag.plus q8 q24 _ _ q59 _ (@Tropic.Mag.weak q8 q24 _ q45 q23 _ (Tropic.spot_intro q8 q24 33 q23 69 rfl rfl) q12 _ (Tropic.spot_intro q8 q24 1 q12 69 rfl rfl) q86 q64
     (Tropic.Mag.twoMark q8 (Scale.v t.r)))) (@Tropic.checked q8 q24 _ 69 rfl rfl)) :); have q88 := (Tropic.Mag.plus _ _ _ _ q87 _ (@Tropic.Mag.plus q8 q24 _ _ (@Tropic.Mag.weak q8 q24 _ q45 q13 _
     (Tropic.spot_intro q8 q24 2 q13 69 rfl rfl) q21 _ (Tropic.spot_intro q8 q24 24 q21 69 rfl rfl) q82 q57 (Tropic.Mag.twoMark q8 (Scale.v t.r))) _ (@Tropic.Mag.weak q8 q24 _ q45 q21 _ (Tropic.spot_intro q8 q24 24 q21 69 rfl rfl) q17 _
     (Tropic.spot_intro q8 q24 16 q17 69 rfl rfl) q84 (Tropic.Step.cmp_link _ _ _ _ q82 q57) (Tropic.Mag.twoMark q8 (Scale.v t.r)))) :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 16 q17 69 rfl rfl) _ _
     (Tropic.spot_intro q8 q24 1 q12 69 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) low) q85 _ q88 (@Tropic.checked q8 q24 _ 69 rfl rfl) :); (Tropic.Mag.finish _ _ q89 :) :); have q91 := (Tropic.Mag.weak _ _ _ q45 _ _
     (Tropic.spot_intro q8 q24 33 q23 69 rfl rfl) _ _ q60 (Tropic.Step.cost_ub _ _ q90) q64 (Tropic.Mag.twoMark q8 (Scale.v t.r)) :); have q92 := (Tropic.Step.cmp_link _ q45 _ _ (Tropic.Step.cost_ub _ _ q90) q64 :);
     have q93 := (Tropic.Mag.weak _ _ _ _ _ _ q60 _ _ (Tropic.spot_intro q8 q24 1 q12 69 rfl rfl) (le h) q92 (Tropic.Mag.rootMark q8 (Scale.v t.r)) :); have q94 := (Tropic.Mag.plus _ _ _ _ q59 _ (Tropic.Mag.plus _ _ _ _ q91 _ q93) :);
     have q95 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q24 33 q23 69 rfl rfl) _ q94 (@Tropic.checked q8 q24 _ 69 rfl rfl) :); have q96 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 1 q12 69 rfl rfl) _ _
     (Tropic.spot_intro q8 q24 2 q13 69 rfl rfl) (Classical.byContradiction q55) (Tropic.Step.cmp_z _ _ _ _ q56) q95 :); have q97 := (Tropic.Mag.plus _ _ _ _ q96 _ (@Tropic.Mag.plus q8 q24 _ _ (@Tropic.Mag.weak q8 q24 _ q45 q13 _
     (Tropic.spot_intro q8 q24 2 q13 69 rfl rfl) q21 _ (Tropic.spot_intro q8 q24 24 q21 69 rfl rfl) q82 q57 (Tropic.Mag.twoMark q8 (Scale.v t.r))) _ (@Tropic.Mag.weak q8 q24 _ q45 q21 _ (Tropic.spot_intro q8 q24 24 q21 69 rfl rfl) q17 _
     (Tropic.spot_intro q8 q24 16 q17 69 rfl rfl) q84 (Tropic.Step.cmp_link _ _ _ _ q82 q57) (Tropic.Mag.twoMark q8 (Scale.v t.r)))) :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 16 q17 69 rfl rfl) _ _
     (Tropic.spot_intro q8 q24 1 q12 69 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) low) q85 _ q97 (@Tropic.checked q8 q24 _ 69 rfl rfl) :); (Tropic.Mag.finish _ _ q98 :) :); have q100 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q8 q24 16 q17 69 rfl rfl) q99 :); have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 16))) q100 (Tropic.Pack.spot (Nat.pow 69 15)) q101 :);
     have q109 := (Tropic.Op.maxComp q8 q19 q18 (Tropic.Step.cmp_link _ _ _ _ q82 q57) :); have q110 := (Tropic.Lin.ofGood _ _ false q20 false _ _ (@Tropic.spot_intro q8 q24 35 _ 69 rfl rfl) q109 :); have q111 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 69 17)) q108 (Tropic.Pack.spot (Nat.pow 69 35)) q110 :); have q113 := (fun (q106 : ¬Tropic.Good q8 false false q20) => Tropic.Lin.finish q8 q24 false q20 false (Tropic.Pack.spot (Nat.pow 69 25))
     (Tropic.spot_intro q8 q24 25 q20 69 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 35)) (Tropic.Pack.spot (Nat.pow 69 17))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 69 25))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 17)) (Tropic.Pack.spot (Nat.pow 69 35)))) (Tropic.Lin.plus _ _ _ _ _ q107 _ q111) 0 (@Tropic.checked q8 q24 _ 69 rfl rfl) q106 :);
     have q114 := (Tropic.Step.of_zero q8 q20 true (Classical.byContradiction q113) :); have q115 := (Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q8 q24 25 q20 69 rfl rfl) q114 :); have q121 := (fun
     (q116 : Tropic.Promo q8 true q21 q22) => have q117 := (Tropic.Step.cmp_link _ q45 _ _ (Tropic.Step.promo_cmp _ _ _ _ q116) (Tropic.Step.cmp_link _ _ _ _ q82 q57) :); have q119 := (Tropic.Mag.plus _ _ _ _ q118 _
     (@Tropic.Mag.plus q8 q24 _ _ (@Tropic.Mag.weak q8 q24 _ q45 q13 _ (Tropic.spot_intro q8 q24 2 q13 69 rfl rfl) q21 _ (Tropic.spot_intro q8 q24 24 q21 69 rfl rfl) q82 q57 (@Tropic.Mag.twoMark q8 _)) _ (@Tropic.Mag.weak q8 q24 _ q45 q21 _
     (Tropic.spot_intro q8 q24 24 q21 69 rfl rfl) q22 _ (Tropic.spot_intro q8 q24 26 q22 69 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q116) (Tropic.Step.cmp_link _ _ _ _ q82 q57) (@Tropic.Mag.twoMark q8 _))) :);
     have q120 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 26 q22 69 rfl rfl) _ _ (Tropic.spot_intro q8 q24 1 q12 69 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@pole_zero G κC C κH H t W X X' X₀ a a₀ i s h)) q117 _ q119
     (@Tropic.checked q8 q24 _ 69 rfl rfl) :); (Tropic.Mag.finish _ _ q120 :) :); have q122 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q24 26 q22 69 rfl rfl) q121 :); have q123 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 69 26))) q122 2 :); have q124 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 25))) q115 _ q123 :); have q135 := (fun (q133 : Tropic.Good q8 true true q21) =>
     have q134 := (Tropic.Step.sign_zero _ q21 (Tropic.Op.maxX q8 q19 q18) q133 :); (Tropic.Step.cmp_link _ _ _ _ q82 q57 q134 :) :); have q137 := (fun (q83 : ¬Tropic.Promo q8 false q21 q11) =>
     have q129 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q24 0 q11 69 rfl rfl) q83 :); have q130 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 3))) q128 (Tropic.Pack.spot
     (Nat.pow 69 0)) q129 :); have q131 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 30))) q126 _ q130 :); have q132 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q105 _ q102) _
     (Tropic.Lin.plus _ _ _ _ _ q124 _ q131) :); (Tropic.Lin.finish q8 q24 true q21 true (Tropic.Pack.spot (Nat.pow 69 24)) (Tropic.spot_intro q8 q24 24 q21 69 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 4)) (Tropic.Pack.spot (Nat.pow 69 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 6)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 6)) (Tropic.Pack.spot (Nat.pow 69 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 69 9)) (Tropic.Pack.spot (Nat.pow 69 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 11)) (Tropic.Pack.spot (Nat.pow 69 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 14)) (Tropic.Pack.spot (Nat.pow 69 13))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 69 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 15)) (Tropic.Pack.spot (Nat.pow 69 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 16)))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 9)) (Tropic.Pack.spot (Nat.pow 69 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 18))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 69 18)) (Tropic.Pack.spot (Nat.pow 69 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 17)) (Tropic.Pack.spot (Nat.pow 69 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 21)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 21)) (Tropic.Pack.spot (Nat.pow 69 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 23)) (Tropic.Pack.spot (Nat.pow 69 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 20))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 24)) (Tropic.Pack.spot (Nat.pow 69 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 25))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 69 26)) (Tropic.Pack.spot (Nat.pow 69 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 12)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 69 27)) (Tropic.Pack.spot (Nat.pow 69 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 29)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 30)) (Tropic.Pack.spot (Nat.pow 69 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 69 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 3)) (Tropic.Pack.spot (Nat.pow 69 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 28)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 31)) (Tropic.Pack.spot (Nat.pow 69 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 69 0)) (Tropic.Pack.spot (Nat.pow 69 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 4)))))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 17))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 69 16))) (Tropic.Pack.spot (Nat.pow 69 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 25))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 69 26))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 30))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 3))) (Tropic.Pack.spot (Nat.pow 69 0)))))) q132 0
     (@Tropic.checked q8 q24 _ 69 rfl rfl) q135 :) :); have q138 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q137) :); have q139 := (Tropic.Step.cmp_link _ q45 _ _ q138 (Tropic.Step.cmp_link _ _ _ _ q82 q57) :);
     have q140 := (Tropic.Mag.plus _ _ _ _ q118 _ (@Tropic.Mag.plus q8 q24 _ _ (@Tropic.Mag.weak q8 q24 _ q45 q13 _ (Tropic.spot_intro q8 q24 2 q13 69 rfl rfl) q21 _ (Tropic.spot_intro q8 q24 24 q21 69 rfl rfl) q82 q57
     (@Tropic.Mag.twoMark q8 _)) _ (@Tropic.Mag.weak q8 q24 _ q45 q21 _ (Tropic.spot_intro q8 q24 24 q21 69 rfl rfl) q11 _ (Tropic.spot_intro q8 q24 0 q11 69 rfl rfl) q138 (Tropic.Step.cmp_link _ _ _ _ q82 q57)
     (@Tropic.Mag.twoMark q8 _))) :); have q141 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 0 q11 69 rfl rfl) _ _ (Tropic.spot_intro q8 q24 1 q12 69 rfl rfl) q56 q139 _ q140 (@Tropic.checked q8 q24 _ 69 rfl rfl) :);
     (Tropic.Mag.finish _ _ q141 :) :); have q143 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q24 24 q21 69 rfl rfl) q142 :); have q146 := (fun (q144 : Tropic.Cmp q8 q45 q13 q22) =>
     have q145 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 26 q22 69 rfl rfl) _ _ (Tropic.spot_intro q8 q24 1 q12 69 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@pole_zero G κC C κH H t W X X' X₀ a a₀ i s h))
     (Tropic.Step.cmp_link _ _ _ _ q144 q57) _ (@Tropic.Mag.plus q8 q24 _ _ q118 _ (@Tropic.Mag.weak q8 q24 _ q45 q13 _ (Tropic.spot_intro q8 q24 2 q13 69 rfl rfl) q22 _ (Tropic.spot_intro q8 q24 26 q22 69 rfl rfl) q144 q57
     (@Tropic.Mag.twoMark q8 _))) (@Tropic.checked q8 q24 _ 69 rfl rfl) :); (Tropic.Mag.finish _ _ q145 :) :); have q147 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q24 26 q22 69 rfl rfl) q146 :); have q152 := (fun
     (q46 : ¬Tropic.Cmp q8 q45 q13 q10) => have q148 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q24 3 q10 69 rfl rfl) q46 :); have q149 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 69 26))) q147 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 3))) q148 :); have q150 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 69 24)) q143 _ q149 :); (Tropic.Lin.finish q8 q24 false q13 true (Tropic.Pack.spot
     (Nat.pow 69 2)) (Tropic.spot_intro q8 q24 2 q13 69 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 32))
     (Tropic.Pack.spot (Nat.pow 69 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 2)) (Tropic.Pack.spot (Nat.pow 69 32))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 69 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 9)) (Tropic.Pack.spot (Nat.pow 69 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 18)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 18)) (Tropic.Pack.spot (Nat.pow 69 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 20))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 69 17)) (Tropic.Pack.spot (Nat.pow 69 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 21))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 21))
     (Tropic.Pack.spot (Nat.pow 69 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 23)) (Tropic.Pack.spot (Nat.pow 69 22))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 69 20))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 24)) (Tropic.Pack.spot (Nat.pow 69 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 25)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 26)) (Tropic.Pack.spot (Nat.pow 69 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 69 3)) (Tropic.Pack.spot (Nat.pow 69 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 28)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 17))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 69 25))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 24)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 3))))))
     (Tropic.Lin.plus _ _ _ _ _ q81 _ q150) 0 (@Tropic.checked q8 q24 _ 69 rfl rfl) q57 :) :); have q153 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q152) q57 :); have q167 := (fun (q44 : Tropic.Cmp q8 q45 q10 q17) =>
     have q158 := (fun (q154 : Tropic.Cmp q8 q45 q23 q12) => have q155 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 1 q12 69 rfl rfl) _ _ (Tropic.spot_intro q8 q24 2 q13 69 rfl rfl) (Classical.byContradiction q55)
     (Tropic.Step.cmp_z _ _ _ _ q56) (@Tropic.Mag.forceMark q8 q24 _ _ _ (Tropic.spot_intro q8 q24 33 q23 69 rfl rfl) _ (@Tropic.Mag.plus q8 q24 _ _ q59 _ (@Tropic.Mag.weak q8 q24 _ q45 q23 _
     (Tropic.spot_intro q8 q24 33 q23 69 rfl rfl) q12 _ (Tropic.spot_intro q8 q24 1 q12 69 rfl rfl) q154 q64 (Tropic.Mag.twoMark q8 (Scale.v t.r)))) (@Tropic.checked q8 q24 _ 69 rfl rfl)) :); have q156 := (Tropic.Mag.plus _ _ _ _ q155 _
     (@Tropic.Mag.plus q8 q24 _ _ (@Tropic.Mag.weak q8 q24 _ q45 q13 _ (Tropic.spot_intro q8 q24 2 q13 69 rfl rfl) q10 _ (Tropic.spot_intro q8 q24 3 q10 69 rfl rfl) (Classical.byContradiction q152) q57 (Tropic.Mag.twoMark q8
     (Scale.v t.r))) _ (@Tropic.Mag.weak q8 q24 _ q45 q10 _ (Tropic.spot_intro q8 q24 3 q10 69 rfl rfl) q17 _ (Tropic.spot_intro q8 q24 16 q17 69 rfl rfl) q44 q153 (Tropic.Mag.twoMark q8 (Scale.v t.r)))) :);
     have q157 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 16 q17 69 rfl rfl) _ _ (Tropic.spot_intro q8 q24 1 q12 69 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) low) (Tropic.Step.cmp_link _ _ _ _ q44 q153) _ q156
     (@Tropic.checked q8 q24 _ 69 rfl rfl) :); (Tropic.Mag.finish _ _ q157 :) :); have q159 := (Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q8 q24 33 q23 69 rfl rfl) _ _ q60 (Tropic.Step.cost_ub _ _ q158) q64 (Tropic.Mag.twoMark q8
     (Scale.v t.r)) :); have q160 := (Tropic.Step.cmp_link _ q45 _ _ (Tropic.Step.cost_ub _ _ q158) q64 :); have q161 := (Tropic.Mag.weak _ _ _ _ _ _ q60 _ _ (Tropic.spot_intro q8 q24 1 q12 69 rfl rfl) (le h) q160 (Tropic.Mag.rootMark q8
     (Scale.v t.r)) :); have q162 := (Tropic.Mag.plus _ _ _ _ q59 _ (Tropic.Mag.plus _ _ _ _ q159 _ q161) :); have q163 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q24 33 q23 69 rfl rfl) _ q162
     (@Tropic.checked q8 q24 _ 69 rfl rfl) :); have q164 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 1 q12 69 rfl rfl) _ _ (Tropic.spot_intro q8 q24 2 q13 69 rfl rfl) (Classical.byContradiction q55)
     (Tropic.Step.cmp_z _ _ _ _ q56) q163 :); have q165 := (Tropic.Mag.plus _ _ _ _ q164 _ (@Tropic.Mag.plus q8 q24 _ _ (@Tropic.Mag.weak q8 q24 _ q45 q13 _ (Tropic.spot_intro q8 q24 2 q13 69 rfl rfl) q10 _
     (Tropic.spot_intro q8 q24 3 q10 69 rfl rfl) (Classical.byContradiction q152) q57 (Tropic.Mag.twoMark q8 (Scale.v t.r))) _ (@Tropic.Mag.weak q8 q24 _ q45 q10 _ (Tropic.spot_intro q8 q24 3 q10 69 rfl rfl) q17 _
     (Tropic.spot_intro q8 q24 16 q17 69 rfl rfl) q44 q153 (Tropic.Mag.twoMark q8 (Scale.v t.r)))) :); have q166 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 16 q17 69 rfl rfl) _ _
     (Tropic.spot_intro q8 q24 1 q12 69 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) low) (Tropic.Step.cmp_link _ _ _ _ q44 q153) _ q165 (@Tropic.checked q8 q24 _ 69 rfl rfl) :); (Tropic.Mag.finish _ _ q166 :) :);
     have q168 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q24 16 q17 69 rfl rfl) q167 :); have q170 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 16))) q168 (Tropic.Pack.spot
     (Nat.pow 69 15)) q169 :); have q174 := (fun (q171 : Tropic.Promo q8 true q10 q20) => have q172 := (Tropic.Step.cmp_link _ q45 _ _ (Tropic.Step.promo_cmp _ _ _ _ q171) q153 :); have q173 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q24 25 q20 69 rfl rfl) _ _ (Tropic.spot_intro q8 q24 2 q13 69 rfl rfl) q78 q172 _ (@Tropic.Mag.plus q8 q24 q45 _ (@Tropic.Mag.weak q8 q24 q45 q45 q13 _ (Tropic.spot_intro q8 q24 2 q13 69 rfl rfl) q10 _
     (Tropic.spot_intro q8 q24 3 q10 69 rfl rfl) (Classical.byContradiction q152) q57 (@Tropic.Mag.rootMark q8 q45)) _ (@Tropic.Mag.weak q8 q24 q45 q45 q10 _ (Tropic.spot_intro q8 q24 3 q10 69 rfl rfl) q20 _
     (Tropic.spot_intro q8 q24 25 q20 69 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q171) q153 (@Tropic.Mag.rootMark q8 q45))) (@Tropic.checked q8 q24 _ 69 rfl rfl) :); (Tropic.Mag.finish _ _ q173 :) :);
     have q175 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q24 25 q20 69 rfl rfl) q174 :); have q177 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 25))) q175 (Tropic.Pack.spot
     (Nat.pow 69 24)) q176 :); have q182 := (fun (q178 : Tropic.Promo q8 true q10 q22) => have q179 := (Tropic.Step.cmp_link _ q45 _ _ (Tropic.Step.promo_cmp _ _ _ _ q178) q153 :); have q180 := (Tropic.Mag.plus _ _ _ _ q118 _
     (@Tropic.Mag.plus q8 q24 _ _ (@Tropic.Mag.weak q8 q24 _ q45 q13 _ (Tropic.spot_intro q8 q24 2 q13 69 rfl rfl) q10 _ (Tropic.spot_intro q8 q24 3 q10 69 rfl rfl) (Classical.byContradiction q152) q57 (@Tropic.Mag.twoMark q8 _)) _
     (@Tropic.Mag.weak q8 q24 _ q45 q10 _ (Tropic.spot_intro q8 q24 3 q10 69 rfl rfl) q22 _ (Tropic.spot_intro q8 q24 26 q22 69 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q178) q153 (@Tropic.Mag.twoMark q8 _))) :);
     have q181 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 26 q22 69 rfl rfl) _ _ (Tropic.spot_intro q8 q24 1 q12 69 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@pole_zero G κC C κH H t W X X' X₀ a a₀ i s h)) q179 _ q180
     (@Tropic.checked q8 q24 _ 69 rfl rfl) :); (Tropic.Mag.finish _ _ q181 :) :); have q183 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q24 26 q22 69 rfl rfl) q182 :); have q184 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 69 26))) q183 2 :); have q191 := (fun (q189 : Tropic.Good q8 true false q10) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q152) q57 (Tropic.Step.sign_zero _ _ q189 q127) :); have q193 := (fun
     (q6 : ¬Tropic.Promo q8 false q10 q11) => have q185 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q24 0 q11 69 rfl rfl) q6 :); have q186 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 30)))
     (@Tropic.Lin.ofGood q8 q24 _ q10 _ _ _ (@Tropic.spot_intro q8 q24 30 _ 69 rfl rfl) (Tropic.Step.of_zero _ _ true q125)) (Tropic.Pack.spot (Nat.pow 69 0)) q185 :); have q187 := (Tropic.Lin.plus _ _ _ _ _ q177 _
     (Tropic.Lin.plus _ _ _ _ _ q184 _ q186) :); have q188 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q43 _ q170) _ q187 :); (Tropic.Lin.finish q8 q24 true q10 false (Tropic.Pack.spot (Nat.pow 69 3))
     (@Tropic.spot_intro q8 _ 3 q10 69 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 69 4)) (Tropic.Pack.spot (Nat.pow 69 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 6)) (Tropic.Pack.spot
     (Nat.pow 69 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 9)) (Tropic.Pack.spot (Nat.pow 69 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 69 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 11)) (Tropic.Pack.spot (Nat.pow 69 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 14)) (Tropic.Pack.spot (Nat.pow 69 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 69 15)) (Tropic.Pack.spot (Nat.pow 69 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 16)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 9)) (Tropic.Pack.spot
     (Nat.pow 69 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 18))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 18)) (Tropic.Pack.spot (Nat.pow 69 19))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 69 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 17)) (Tropic.Pack.spot (Nat.pow 69 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 21)))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 21)) (Tropic.Pack.spot (Nat.pow 69 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 22)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 69 23)) (Tropic.Pack.spot (Nat.pow 69 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 20))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 24))
     (Tropic.Pack.spot (Nat.pow 69 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 25))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 26)) (Tropic.Pack.spot (Nat.pow 69 17))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 69 12)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 27)) (Tropic.Pack.spot (Nat.pow 69 28))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 69 29)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 30)) (Tropic.Pack.spot (Nat.pow 69 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 69 3)) (Tropic.Pack.spot (Nat.pow 69 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 28)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 31)) (Tropic.Pack.spot
     (Nat.pow 69 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 0)) (Tropic.Pack.spot (Nat.pow 69 31))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 69 4)))))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 17))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 16))) (Tropic.Pack.spot (Nat.pow 69 15)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 25))) (Tropic.Pack.spot (Nat.pow 69 24))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 26))) 2) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 30))) (Tropic.Pack.spot (Nat.pow 69 0)))))) q188 0 (@Tropic.checked q8 q24 _ 69 rfl rfl) q191 :) :); have q194 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q193) :);
     have q195 := (Tropic.Mag.plus _ _ _ _ q118 _ (@Tropic.Mag.plus q8 q24 _ _ (@Tropic.Mag.weak q8 q24 _ q45 q13 _ (Tropic.spot_intro q8 q24 2 q13 69 rfl rfl) q10 _ (Tropic.spot_intro q8 q24 3 q10 69 rfl rfl)
     (Classical.byContradiction q152) q57 (@Tropic.Mag.twoMark q8 _)) _ (@Tropic.Mag.weak q8 q24 _ q45 q10 _ (Tropic.spot_intro q8 q24 3 q10 69 rfl rfl) q11 _ (Tropic.spot_intro q8 q24 0 q11 69 rfl rfl) q194 q153
     (@Tropic.Mag.twoMark q8 _))) :); have q197 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 0 q11 69 rfl rfl) _ _ (Tropic.spot_intro q8 q24 1 q12 69 rfl rfl) q56 (Tropic.Step.cmp_link _ q45 _ _ q194 q153) _ q195 q196 :);
     (Tropic.Mag.finish _ _ q197 :)
   exact Classical.byContradiction q198)

end Shrink


section

variable [C.Compact] [W.Graded]

omit [C.Compact] in
theorem rebate_top (hi : Legal i) (hs : ∀ {p}, p ∈ t.pays → a₀.Spec a p (Hom.id X) (i p)) :
    a₀.rebate a (Hom.id X) ⊤ ⊥ = a.fee i ⊤ := by
  unfold rebate fee
  refine Scale.sumOn_congr t.pays (a₀.legal_refund_p a _ _ _) (a.legal_wear_p a₀.legal_hot hi ⊤) ?_
  intro p hp
  rw [(hs hp).refund_eq,wear,Hom.id_pass,sup_bot_eq,
    a.red_bot (t.only hp),Hom.pass_bot,a₀.red_top (t.only hp),Hom.image_top]

set_option maxHeartbeats 4000000 in
theorem Shrink.of_le (he : s ≤ t.r) (hi : Legal i)
    (hs : ∀ {p}, p ∈ t.pays → a₀.Spec a p (Hom.id X) (i p))
    (pole : a₀.pole a (Hom.id X) =ₐ[s.v] 0)
    (vol : a.vol ≤ₐ[s.v] a₀.vol + a.fee i ⊤) :
    a.Shrink a₀ i s := by
  refine ⟨he,hi,hs,pole,?_⟩
  have v := a₀.grade_rebate a (Hom.id X) ⊤ ⊥ (by simp; (set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qi1 qi2
                                                        have q2 := @mod_vol _ _ _ _ _ _ _ X X₀ a₀ qi1 (@Graded.toSound _ _ _ _ _ _ _ qi2) (Roof.fast t)
                                                        have q3 := fun (q1 : ¬Scale.Mod t.r (Scale.R.val (Bundle.vol a₀))) => q1 q2
                                                        exact Classical.byContradiction q3)) (by simp; (set_option backward.isDefEq.respectTransparency false in
                                                                                                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                        let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                                        have q5 := fun (q1 : ¬Scale.Mod t.r 0) => Tropic.Step.cmp_z q3 (Scale.v t.r) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 (@Eq.refl
                                                                                                          (Hy ℝ) (Tropic.Step.zero q3))
                                                                                                        exact Classical.byContradiction q5))
    (by (set_option backward.isDefEq.respectTransparency false in
         rename_i qi1 qi2
         let q2 := Scale.R.val (Bundle.pole a₀ a (Hom.id X))
         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
         have q6 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q2 - 0) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q2) fun h => Tropic.Step.zero q5) }) 0 (q2 - 0) 7 rfl rfl
         have q7 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q2 - 0) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q2) fun h => Tropic.Step.zero q5) }) 3
           (Tropic.Step.zero q5) 7 rfl rfl
         have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q2 - 0) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q2) fun h => Tropic.Step.zero q5) }) 2 q2 7 rfl rfl
         have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.subRow q5 q2 (Tropic.Step.zero q5))
         have q10 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q9)
         have q16 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q2 - 0) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q2) fun h => Tropic.Step.zero q5) }) 1
           (Tropic.Step.one q5) 7 rfl rfl
         have q17 := @pole_nonneg _ _ _ _ _ _ _ X X X₀ X' a₀ a qi1 qi2 (Hom.id X) (Roof.fast t)
         have q18 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v t.h) (Tropic.Step.one q5) (max (0 - q2) 0)) (@Iff.refl _) q17
         have q21 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v s) (Tropic.Step.one q5) (q2 - 0)) (@Iff.refl _) pole
         have q22 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q2 - 0) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q2) fun h => Tropic.Step.zero q5) }) (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))
           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
         have q24 := fun (q1 : ¬Scale.Mod t.r q2) => have q12 := (Tropic.Step.cmp_z q5 (Scale.v t.r) q2 (Tropic.Step.one q5) q1 :); have q14 := (fun (q3 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (q2 - 0)) => have q11 := (Tropic.Lin.plus q5
           ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q2 - 0) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q2) fun h => Tropic.Step.zero q5) }) false q2 (Tropic.Pack.spot (Nat.pow 7 3))
           (Tropic.Lin.ofGood _ _ false q2 false _ _ q7 rfl) (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q6 q3) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q5 _ 2 q2 7 rfl rfl) _
           (Tropic.Lin.plus _ _ _ _ _ q10 _ q11) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q12 :) :); have q15 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) q12 :); have q19 := (Tropic.Mag.strong _ _
           (Scale.v s) _ _ _ q16 _ _ q8 q1 (Tropic.Step.cmp_z _ _ _ _ q18) :); have q20 := (Tropic.Mag.plus _ _ _ _ q19 _ (@Tropic.Mag.weak q5 _ _ _ q2 _ q8 _ _ q6 (Classical.byContradiction q14) q12 (@Tropic.Mag.twoMark q5 _)) :);
           have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q16 q21 q15 _ q20 q22 :); (Tropic.Mag.finish _ _ q23 :)
         exact Classical.byContradiction q24))
  rw [Hom.id_stop, inf_bot_eq, Hom.id_pass, sup_bot_eq, d_top _ _, d_top _ _,
    d_bot _ _, d_bot _ _, rebate_top hi hs] at v
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.R.val (Bundle.vol a₀)
   let q3 := Scale.R.val (Bundle.vol a) - Scale.R.val (fee a i ⊤)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Scale.R.val (Bundle.vol a) - (q2 + Scale.R.val (fee a i ⊤))
   let q8 := max q7 0
   let q9 := Tropic.Op.sub q6 q8 q7
   let q10 := Scale.R.val (Bundle.pole a₀ a (Hom.id X)) - 0
   let q11 := Tropic.Step.one q6
   let q12 := q2 - q3
   let q13 := Tropic.Step.zero q6
   let q14 := @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val G 0)
   let q15 := Tropic.Op.sub q6 q8 q13
   let q16 := Tropic.Step.cost q6 (Scale.v s)
   let q17 := @Tropic.Basis.mk q6 41 (@Tropic.fork q6 10 (@Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q11) (Tropic.fork q6 2 (fun h => q12) (Tropic.fork q6 3 (fun h => q9) fun h => q2))) (@Tropic.fork q6 7
     (Tropic.fork q6 5 (fun h => q13) (Tropic.fork q6 6 (fun h => q14) fun h => Scale.R.val (fee a i ⊤))) (@Tropic.fork q6 8 (fun h => q14 + Scale.R.val (fee a i ⊤)) (@Tropic.fork q6 9 (fun h => Scale.R.val (Bundle.vol a)) (fun (h : ℕ) =>
     @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (Bundle.vol a))))))) (@Tropic.fork q6 16 (@Tropic.fork q6 13 (@Tropic.fork q6 11 (fun h => Scale.R.val (Bundle.pole a₀ a
     (Hom.id X))) (@Tropic.fork q6 12 (fun (h : ℕ) => @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0)
     (Scale.R.val (Bundle.vol a))) (Scale.R.val (Bundle.pole a₀ a (Hom.id X)))) (fun (h : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (q14 + Scale.R.val (fee a i ⊤)) (@HAdd.hAdd (NSA.Obj.El
     (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (Bundle.vol a))) (Scale.R.val (Bundle.pole a₀ a
     (Hom.id X))))))) (@Tropic.fork q6 14 (fun (h : ℕ) => @Tropic.Op.sub q6 (@max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (q14 + Scale.R.val (fee a i ⊤)) (@HAdd.hAdd
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (Bundle.vol a))) (Scale.R.val (Bundle.pole a₀ a
     (Hom.id X))))) 0) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (q14 + Scale.R.val (fee a i ⊤)) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (Bundle.vol a))) (Scale.R.val (Bundle.pole a₀ a (Hom.id X)))))) (@Tropic.fork q6 15 (fun (h : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _
     (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (q14 + Scale.R.val (fee a i ⊤)) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (Bundle.vol a))) (Scale.R.val (Bundle.pole a₀ a (Hom.id X))))) 0) (fun h => q2 + Scale.R.val (fee a i ⊤))))) (Tropic.fork q6 19 (Tropic.fork q6 17
     (fun h => q7) (Tropic.fork q6 18 (fun h => q8) fun h => q15)) (Tropic.fork q6 20 (fun h => q3) (Tropic.fork q6 21 (fun h => q16) fun h => Scale.v s)))))
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 4 q2 41 rfl rfl) _ _ (Tropic.spot_intro q6 q17 5 q13 41 rfl rfl) _ _ (Tropic.spot_intro q6 q17 6 q14 41 rfl rfl) (@Eq.refl (Hy ℝ) q14)
   have q19 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q17 q14 _ (Tropic.spot_intro q6 q17 6 q14 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 7 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 8 _ 41 rfl rfl) rfl)
   have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q19
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q17 q13 _ (Tropic.spot_intro q6 q17 5 q13 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 9 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 10 _ 41 rfl rfl) rfl) _
     (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 10 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 11 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 12 _ 41 rfl rfl) rfl) _ (@Tropic.Lin.radd q6 q17 _ _
     (@Tropic.spot_intro q6 q17 13 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 12 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 8 _ 41 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 14 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 13 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 15 _ 41 rfl rfl)
     (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.radd q6 q17 q10 _ (@Tropic.spot_intro q6 q17 0 q10 41 rfl rfl) q13 _ (Tropic.spot_intro q6 q17 5 q13 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 11 _ 41 rfl rfl)
     (@Tropic.Op.subRow q6 _ q13)) _ (@Tropic.Lin.radd q6 q17 q2 _ (Tropic.spot_intro q6 q17 4 q2 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 7 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 16 _ 41 rfl rfl) rfl))
   have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 19 q15 41 rfl rfl) _ _ (Tropic.spot_intro q6 q17 5 q13 41 rfl rfl) _ _ (Tropic.spot_intro q6 q17 18 q8 41 rfl rfl) (Tropic.Op.subRow q6 q8 q13)
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q9 _ (@Tropic.spot_intro q6 q17 3 q9 41 rfl rfl) q7 _ (@Tropic.spot_intro q6 q17 17 q7 41 rfl rfl) q8 _ (@Tropic.spot_intro q6 q17 18 q8 41 rfl rfl)
     (@Tropic.Op.subRow q6 q8 q7))) _ q23
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q17 q7 _ (@Tropic.spot_intro q6 q17 17 q7 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 16 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 9 _ 41 rfl rfl)
     (@Tropic.Op.subRow q6 _ _)) _ q24
   have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21) _ (Tropic.Lin.rzPlus _ _ _ q22 _ q25)
   have q27 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q13)
   have q28 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q6 q17 5 q13 41 rfl rfl) q27
   have q29 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5))) q28 2
   let q32 := Tropic.Step.two q6
   have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 2 q12 41 rfl rfl) _ _ (Tropic.spot_intro q6 q17 20 q3 41 rfl rfl) _ _ (Tropic.spot_intro q6 q17 4 q2 41 rfl rfl) (Tropic.Op.subRow q6 q2 q3)
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q3 _ (@Tropic.spot_intro q6 q17 20 q3 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 7 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 9 _ 41 rfl rfl)
     (@Tropic.Op.subRow q6 _ _))) _ q33
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q17 q7 _ (@Tropic.spot_intro q6 q17 17 q7 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 16 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 9 _ 41 rfl rfl) (@Tropic.Op.subRow q6 _ _)) _
     (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q9 _ (@Tropic.spot_intro q6 q17 3 q9 41 rfl rfl) q7 _ (@Tropic.spot_intro q6 q17 17 q7 41 rfl rfl) q8 _ (Tropic.spot_intro q6 q17 18 q8 41 rfl rfl) (@Tropic.Op.subRow q6 q8 q7)))
   have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q17 q2 _ (Tropic.spot_intro q6 q17 4 q2 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 7 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 16 _ 41 rfl rfl) rfl) _ q35
   have q37 := Tropic.Lin.ofZero _ _ false q12 _ (Tropic.Lin.rzPlus _ _ _ q34 _ q36)
   have q41 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v s) q11 q8) (@Iff.refl _) vol
   have q52 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q17 1 q11 41 rfl rfl)
   have q53 := Tropic.Mag.ofUnit _ _ (Scale.v t.r) _ (Tropic.Mag.negUnit _ _ _ q52)
   have q54 := Tropic.spot_intro q6 q17 22 (Scale.v s) 41 rfl rfl
   have q58 := fun (q56 : Tropic.Good q6 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q56)
   have q81 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q6 q17 14 _ 41 rfl rfl) (@Tropic.Op.maxX q6 _ q13)
   have q92 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v s) q11 q10) (@Iff.refl _) pole
   have q93 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3))))))) 41 rfl rfl
   have q95 := fun (q1 : ¬AlmostEq (Scale.v s) q2 q3) => have q40 := (fun (q39 : ¬Tropic.Cmp q6 (Scale.v s) q11 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q39) :); have q42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40)
     (Tropic.Step.cmp_z _ _ _ _ q41) :); have q44 := (fun (q38 : Tropic.Cmp q6 q32 q12 q8) => have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 18 q8 41 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q11 41 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) vol) (Tropic.Step.cmp_link _ _ _ _ q38 q42) _ (@Tropic.Mag.plus q6 q17 _ _ (@Tropic.Mag.weak q6 q17 _ _ q11 _ (Tropic.spot_intro q6 q17 1 q11 41 rfl rfl) q12 _ (Tropic.spot_intro q6 q17 2 q12 41 rfl rfl)
     (Classical.byContradiction q40) (Tropic.Step.cmp_z _ _ _ _ q41) (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 q17 _ q32 q12 _ (Tropic.spot_intro q6 q17 2 q12 41 rfl rfl) q8 _ (Tropic.spot_intro q6 q17 18 q8 41 rfl rfl) q38 q42
     (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q17 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q43 :) :); have q45 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q17 18 q8 41 rfl rfl) q44 :); have q49 := (fun
     (q31 : ¬Tropic.Cmp q6 q32 q12 q9) => have q46 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q17 3 q9 41 rfl rfl) q31 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 41 18))) q45 (Tropic.Pack.spot (Nat.pow 41 3)) q46 :); (Tropic.Lin.finish q6 q17 false q12 false (Tropic.Pack.spot (Nat.pow 41 2)) (Tropic.spot_intro q6 q17 2 q12 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 20)) (Tropic.Pack.spot (Nat.pow 41 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 41 2)) (Tropic.Pack.spot (Nat.pow 41 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.Pack.spot
     (Nat.pow 41 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 17)) (Tropic.Pack.spot (Nat.pow 41 16))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 41 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 3)) (Tropic.Pack.spot (Nat.pow 41 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18)))))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18))) (Tropic.Pack.spot (Nat.pow 41 3)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q47) 0 (@Tropic.checked q6 q17 _ 41 rfl rfl) q42 :) :); have q50 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q49) q42 :); have q73 := (fun (q30 : @Tropic.Promo q6 true q9 (@max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (q14 + Scale.R.val (fee a i ⊤))
     (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (Bundle.vol a))) (Scale.R.val
     (Bundle.pole a₀ a (Hom.id X))))) 0)) => have q51 := (Tropic.Step.cmp_link _ q32 _ _ (@Tropic.Step.promo_cmp q6 q9 _ _ q30) q50 :); have q64 := (fun (q55 : Tropic.Cmp q6 q32 q16 q11) => have q59 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q17 21 q16 41 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q11 41 rfl rfl) q55 q58 (Tropic.Mag.twoMark q6 (Scale.v t.r)) :); have q60 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q17 21 q16 41 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q53 _ q59) (@Tropic.checked q6 q17 _ 41 rfl rfl) :); have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q11 41 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q12 41 rfl rfl)
     (Classical.byContradiction q40) (Tropic.Step.cmp_z _ _ _ _ q41) q60 :); have q62 := (Tropic.Mag.plus _ _ _ _ q61 _ (@Tropic.Mag.plus q6 q17 _ _ (@Tropic.Mag.weak q6 q17 _ q32 q12 _ (Tropic.spot_intro q6 q17 2 q12 41 rfl rfl) q9 _
     (Tropic.spot_intro q6 q17 3 q9 41 rfl rfl) (Classical.byContradiction q49) q42 (Tropic.Mag.twoMark q6 (Scale.v t.r))) _ (@Tropic.Mag.weak q6 q17 _ q32 q9 _ (Tropic.spot_intro q6 q17 3 q9 41 rfl rfl) _ _
     (@Tropic.spot_intro q6 q17 15 _ 41 rfl rfl) (@Tropic.Step.promo_cmp q6 q9 _ _ q30) q50 (Tropic.Mag.twoMark q6 (Scale.v t.r)))) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q17 15 _ 41 rfl rfl) _ _
     (Tropic.spot_intro q6 q17 1 q11 41 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) v) q51 _ q62 (@Tropic.checked q6 q17 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :) :); have q65 := (Tropic.Mag.weak _ _ _ q32 _ _
     (Tropic.spot_intro q6 q17 21 q16 41 rfl rfl) _ _ q54 (Tropic.Step.cost_ub _ _ q64) q58 (Tropic.Mag.twoMark q6 (Scale.v t.r)) :); have q66 := (Tropic.Step.cmp_link _ q32 _ _ (Tropic.Step.cost_ub _ _ q64) q58 :);
     have q67 := (Tropic.Mag.weak _ _ _ _ _ _ q54 _ _ (Tropic.spot_intro q6 q17 1 q11 41 rfl rfl) he q66 (Tropic.Mag.rootMark q6 (Scale.v t.r)) :); have q68 := (Tropic.Mag.plus _ _ _ _ q53 _ (Tropic.Mag.plus _ _ _ _ q65 _ q67) :);
     have q69 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q17 21 q16 41 rfl rfl) _ q68 (@Tropic.checked q6 q17 _ 41 rfl rfl) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q11 41 rfl rfl) _ _
     (Tropic.spot_intro q6 q17 2 q12 41 rfl rfl) (Classical.byContradiction q40) (Tropic.Step.cmp_z _ _ _ _ q41) q69 :); have q71 := (Tropic.Mag.plus _ _ _ _ q70 _ (@Tropic.Mag.plus q6 q17 _ _ (@Tropic.Mag.weak q6 q17 _ q32 q12 _
     (Tropic.spot_intro q6 q17 2 q12 41 rfl rfl) q9 _ (Tropic.spot_intro q6 q17 3 q9 41 rfl rfl) (Classical.byContradiction q49) q42 (Tropic.Mag.twoMark q6 (Scale.v t.r))) _ (@Tropic.Mag.weak q6 q17 _ q32 q9 _
     (Tropic.spot_intro q6 q17 3 q9 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 15 _ 41 rfl rfl) (@Tropic.Step.promo_cmp q6 q9 _ _ q30) q50 (Tropic.Mag.twoMark q6 (Scale.v t.r)))) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q6 q17 15 _ 41 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q11 41 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) v) q51 _ q71 (@Tropic.checked q6 q17 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q72 :) :);
     have q74 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q17 15 _ 41 rfl rfl) q73 :); have q75 := (Tropic.Lin.plus _ _ _ _ _ q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15))) q74 :);
     have q76 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q26) _ q75 :); have q78 := (Tropic.Step.of_zero _ q15 true (Tropic.Op.maxComp q6 q7 q13 q50) :); have q79 := (Tropic.Lin.ofGood q6 q17 true q9 true q15
     (Tropic.Pack.spot (Nat.pow 41 19)) (Tropic.spot_intro q6 q17 19 q15 41 rfl rfl) q78 :); have q86 := (fun (q83 : Tropic.Good q6 true true q9) => have q84 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxX q6 q7 q13) q83 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q42 q84 :) :); have q88 := (fun (q4 : ¬Tropic.Promo q6 true q9 q10) => have q77 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q10 41 rfl rfl) q4 :);
     have q80 := (Tropic.Lin.plus q6 q17 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0))) q77 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 19))) q79 :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 41 14)) q81 _ q80 :); (Tropic.Lin.finish q6 q17 true q9 true (Tropic.Pack.spot (Nat.pow 41 3)) (@Tropic.spot_intro q6 _ 3 q9 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.Pack.spot (Nat.pow 41 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 41 6)) (Tropic.Pack.spot (Nat.pow 41 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Pack.spot
     (Nat.pow 41 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 10)) (Tropic.Pack.spot (Nat.pow 41 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 41 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 13)) (Tropic.Pack.spot (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.Pack.spot (Nat.pow 41 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.spot (Nat.pow 41 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.Pack.spot (Nat.pow 41 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 17)) (Tropic.Pack.spot (Nat.pow 41 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 3)) (Tropic.Pack.spot (Nat.pow 41 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 41 19)) (Tropic.Pack.spot (Nat.pow 41 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18)))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5))) 2)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 41 19)))))) (Tropic.Lin.plus _ _ _ _ _ q76 _ q82) 0 (@Tropic.checked q6 q17 _ 41 rfl rfl) q86 :) :); have q89 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q88) :); have q90 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q17 1 q11 41 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q12 41 rfl rfl) (Classical.byContradiction q40) (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Mag.rootMark q6 (Scale.v s)) :);
     have q91 := (Tropic.Mag.plus _ _ _ _ q90 _ (@Tropic.Mag.plus q6 q17 _ _ (@Tropic.Mag.weak q6 q17 _ q32 q12 _ (Tropic.spot_intro q6 q17 2 q12 41 rfl rfl) q9 _ (Tropic.spot_intro q6 q17 3 q9 41 rfl rfl)
     (Classical.byContradiction q49) q42 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q17 _ q32 q9 _ (Tropic.spot_intro q6 q17 3 q9 41 rfl rfl) q10 _ (Tropic.spot_intro q6 q17 0 q10 41 rfl rfl) q89 q50 (@Tropic.Mag.twoMark q6 _))) :);
     have q94 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q10 41 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q11 41 rfl rfl) q92 (Tropic.Step.cmp_link _ q32 _ _ q89 q50) _ q91 q93 :); (Tropic.Mag.finish _ _ q94 :)
   exact Classical.byContradiction q95)

set_option maxHeartbeats 4000000 in
/-- For an identity arrow, clipping contracts volume difference. -/
theorem Arrow.volume_gap (h : a₀.Arrow a (Hom.id X) i) (k : t.Speed := t.fast) :
    a.vol k - a₀.vol k ≤ₐ[t.h.v] a.mark ⊤ - a₀.mark ⊤ := by
  obtain ⟨U,hu⟩ := a.best ⊤ k
  obtain ⟨V,hv⟩ := a₀.best ⊥ k
  have up := Graded.grade_mark h ⊤ U (by (set_option backward.isDefEq.respectTransparency false in
                                          rename_i qi1
                                          have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                          let q4 := Tropic.Step.one q3
                                          have q5 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v t.r) (Scale.v t.h) q4) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Roof.gaps_r G t)))
                                          have q6 := @mark_top _ _ _ _ _ _ _ (@Graded.toSound _ _ _ _ _ _ _ qi1) X X₀ a₀
                                          have q9 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v t.h) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v t.h)) fun h =>
                                            Scale.R.val (mark a₀ ⊤)) }) 2 (Tropic.Step.cost q3 (Scale.v t.h)) 7 rfl rfl
                                          have q10 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (Scale.v t.r) (Scale.v t.h))
                                          have q11 := Tropic.Mag.marked _ _ _ _ _ q9 (Tropic.Mag.rightMark _ _ _ _ q10)
                                          have q12 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v t.h) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v t.h)) fun h =>
                                            Scale.R.val (mark a₀ ⊤)) }) 1 (Scale.v t.h) 7 rfl rfl
                                          have q13 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (Scale.v t.r) (Scale.v t.h))
                                          have q14 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q3) _ _ q12 _ _ q9 (Tropic.Step.cost_lb q3 (Scale.v t.h)) (Tropic.Step.cmp_z _ _ _ _ q5) q13
                                          have q15 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 0 q4 7 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q11 _ q14)
                                          have q17 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v t.h) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v t.h)) fun h =>
                                            Scale.R.val (mark a₀ ⊤)) }) 0 q4 7 rfl rfl
                                          have q18 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v t.h) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v t.h)) fun h =>
                                            Scale.R.val (mark a₀ ⊤)) }) 3 (Scale.R.val (mark a₀ ⊤)) 7 rfl rfl
                                          have q20 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v t.h) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v t.h)) fun h =>
                                            Scale.R.val (mark a₀ ⊤)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                                          have q23 := fun (q1 : ¬Scale.Mod t.h (Scale.R.val (mark a₀ ⊤))) => have q7 := (Tropic.Step.cmp_z q3 (Scale.v t.h) (Scale.R.val (mark a₀ ⊤)) q4 q1 :); have q8 := (Tropic.Step.cmp_link q3
                                            (Scale.v t.r) (Scale.R.val (mark a₀ ⊤)) q4 q6 q7 :); have q16 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) q5 q8 _ q15
                                            (@Tropic.checked q3 _ _ 7 rfl rfl) :); have q19 := (Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ q17 q6 q7 (@Tropic.Mag.leftMark q3 _ _ _ q10) :);
                                            have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ q18 q1 q8 _ q19 q20 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q16 q21) :)
                                          exact Classical.byContradiction q23)) hu.affordable
  have lo := Graded.grade_mark h V ⊥ hv.affordable (by rw [mark_bot]; (set_option backward.isDefEq.respectTransparency false in
                                                                       have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                       let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                       have q5 := fun (q1 : @Not (@Scale.Mod t.h (@Scale.R.val G 0))) => Tropic.Step.cmp_z q3 (Scale.v t.h) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 (@Eq.refl (Hy ℝ)
                                                                         (Tropic.Step.zero q3))
                                                                       exact Classical.byContradiction q5))
  rw [Hom.id_stop,top_inf_eq,Hom.id_pass,top_sup_eq] at up
  rw [Hom.id_stop,inf_bot_eq,Hom.id_pass,sup_bot_eq,mark_bot,mark_bot] at lo
  unfold vol d
  rw [hu.clip, hv.clip]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   let q2 := k.rate * Sub.delta ⊤ U
   let q3 := k.rate * Sub.delta ⊥ V
   let q4 := Scale.R.val (mark a U - q2 - clip a ⊥ k) - Scale.R.val (clip a₀ ⊤ k - (mark a₀ V - q3))
   let q5 := Scale.R.val (mark a₀ ⊤)
   let q6 := Scale.R.val (mark a ⊤) - q5
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Tropic.Step.zero q8
   let q10 := Scale.R.val (rebate a₀ a (Hom.id X) V ⊥)
   let q11 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q10
   let q12 := q4 - q6
   let q13 := max q12 0
   let q14 := Tropic.Op.sub q8 q13 q9
   let q15 := Scale.R.val (rebate a₀ a (Hom.id X) ⊤ U)
   let q16 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q15
   let q17 := Tropic.Op.sub q8 (Scale.R.val (mark a₀ U) - Scale.R.val q2) (Scale.R.val (clip a₀ ⊤ k))
   let q18 := Tropic.Op.sub q8 (Scale.R.val (mark a V) - Scale.R.val q3) (Scale.R.val (clip a ⊥ k))
   let q19 := Tropic.Step.one q8
   let q20 := @Tropic.Basis.mk q8 89 (@Tropic.fork q8 20 (Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q11) fun h => q10) (Tropic.fork q8 2 (fun h => q9) (Tropic.fork q8 3 (fun h => Scale.R.val
     (mark a U) - Scale.R.val q2) fun h => Scale.R.val k.rate * Scale.R.val (Sub.delta ⊤ U)))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => Scale.R.val (mark a U)) fun h => Scale.R.val (mark a U - q2) - Scale.R.val (clip a ⊥ k))
     (Tropic.fork q8 7 (fun h => Scale.R.val (clip a ⊥ k)) (Tropic.fork q8 8 (fun h => Scale.R.val (mark a₀ V) - Scale.R.val q3) fun h => Scale.R.val k.rate * Scale.R.val (Sub.delta ⊥ V))))) (Tropic.fork q8 14 (Tropic.fork q8 11
     (Tropic.fork q8 10 (fun h => Scale.R.val (mark a₀ V)) fun h => Scale.R.val (clip a₀ ⊤ k) - Scale.R.val (mark a₀ V - q3)) (Tropic.fork q8 12 (fun h => Scale.R.val (clip a₀ ⊤ k)) (Tropic.fork q8 13 (fun h => q4) fun h => q6)))
     (Tropic.fork q8 17 (Tropic.fork q8 15 (fun h => q5) (Tropic.fork q8 16 (fun h => Scale.R.val (mark a ⊤)) fun h => q12)) (Tropic.fork q8 18 (fun h => Tropic.Op.sub q8 q13 q12) (Tropic.fork q8 19 (fun h => q13) fun h => q14)))))
     (@Tropic.fork q8 30 (@Tropic.fork q8 25 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q5 + Scale.R.val (mark a U)) fun h => q15) (Tropic.fork q8 23 (fun h => q5 + Scale.R.val (mark a U) + q15) (Tropic.fork q8 24 (fun h => Scale.R.val
     (mark a₀ U)) fun h => Scale.R.val (mark a₀ U) + Scale.R.val (mark a ⊤)))) (@Tropic.fork q8 27 (Tropic.fork q8 26 (fun h => q5 + Scale.R.val (mark a U) + q15 - (Scale.R.val (mark a₀ U) + Scale.R.val (mark a ⊤))) fun h =>
     Tropic.Op.sub q8 (max (q5 + Scale.R.val (mark a U) + q15 - (Scale.R.val (mark a₀ U) + Scale.R.val (mark a ⊤))) 0) (q5 + Scale.R.val (mark a U) + q15 - (Scale.R.val (mark a₀ U) + Scale.R.val (mark a ⊤)))) (@Tropic.fork q8 28 (fun h =>
     max (q5 + Scale.R.val (mark a U) + q15 - (Scale.R.val (mark a₀ U) + Scale.R.val (mark a ⊤))) 0) (@Tropic.fork q8 29 (fun (x52 : ℕ) => @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val
     (mark a₀ V)) (@Scale.R.val G 0)) (fun (x52 : ℕ) => @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val
     (mark a₀ V)) (@Scale.R.val G 0)) q10))))) (@Tropic.fork q8 35 (@Tropic.fork q8 32 (@Tropic.fork q8 31 (fun h => Scale.R.val (mark a V)) (fun (x52 : ℕ) => @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
     (@Scale.R.val G 0) (Scale.R.val (mark a V)))) (@Tropic.fork q8 33 (fun (x52 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
     (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (mark a₀ V)) (@Scale.R.val G 0)) q10) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
     (@Scale.R.val G 0) (Scale.R.val (mark a V)))) (@Tropic.fork q8 34 (fun (x52 : ℕ) => @Tropic.Op.sub q8 (@max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (mark a₀ V)) (@Scale.R.val G 0)) q10) (@HAdd.hAdd (NSA.Obj.El
     (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (mark a V)))) 0) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (mark a₀ V)) (@Scale.R.val G 0)) q10) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
     (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (mark a V))))) (fun (x52 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (mark a₀ V)) (@Scale.R.val G 0)) q10) (@HAdd.hAdd (NSA.Obj.El
     (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (mark a V)))) 0)))) (Tropic.fork q8 38 (Tropic.fork q8 36 (fun h => q16) (Tropic.fork q8 37 (fun h => Scale.R.val (mark a₀ U) - Scale.R.val q2)
     fun h => q17)) (Tropic.fork q8 39 (fun h => Scale.R.val (mark a V) - Scale.R.val q3) (Tropic.fork q8 40 (fun h => q18) fun h => q19))))))
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q20 0 q11 89 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q10 89 rfl rfl) _ _ (Tropic.spot_intro q8 q20 2 q9 89 rfl rfl) (Tropic.Op.subRow q8 q9 q10)
   have q22 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzNeg _ _ _ q21)
   have q23 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q9)
   have q24 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q8 q20 2 q9 89 rfl rfl) q23
   have q25 := @rebate_nonneg G κC C κH H t W X X X₀ X' a₀ a (Hom.id X) V ⊥
   have q26 := @Iff.mp _ (Tropic.Good q8 true false q10) (@RTrop.le G 0 (rebate a₀ a (Hom.id X) V ⊥)) q25
   have q27 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q8 q20 1 q10 89 rfl rfl) q26
   have q28 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 2))) q24 (Tropic.Pack.spot (Nat.pow 89 1)) q27
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 6 _ 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 7 _ 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 3 _ 89 rfl rfl)
     (@Tropic.Op.subRow q8 _ _))) _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 8 _ 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 9 _ 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 10 _ 89 rfl rfl)
     (@Tropic.Op.subRow q8 _ _)))
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 3 _ 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 4 _ 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 5 _ 89 rfl rfl)
     (@Tropic.Op.subRow q8 _ _))) _ q30
   have q32 := Tropic.spot_intro q8 q20 16 (Scale.R.val (mark a ⊤)) 89 rfl rfl
   have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q20 14 q6 89 rfl rfl) _ _ (Tropic.spot_intro q8 q20 15 q5 89 rfl rfl) _ _ q32 (Tropic.Op.subRow q8 (Scale.R.val (mark a ⊤)) q5)
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 q4 _ (@Tropic.spot_intro q8 q20 13 q4 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 11 _ 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 6 _ 89 rfl rfl)
     (@Tropic.Op.subRow q8 _ _))) _ q33
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 11 _ 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 8 _ 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 12 _ 89 rfl rfl) (@Tropic.Op.subRow q8 _ _)) _ q34
   have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 18 _ 89 rfl rfl) q12 _ (@Tropic.spot_intro q8 q20 17 q12 89 rfl rfl) q13 _ (@Tropic.spot_intro q8 q20 19 q13 89 rfl rfl)
     (@Tropic.Op.subRow q8 q13 q12)) _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 q14 _ (Tropic.spot_intro q8 q20 20 q14 89 rfl rfl) q9 _ (Tropic.spot_intro q8 q20 2 q9 89 rfl rfl) q13 _
     (@Tropic.spot_intro q8 q20 19 q13 89 rfl rfl) (@Tropic.Op.subRow q8 q13 q9)))
   have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 q12 _ (@Tropic.spot_intro q8 q20 17 q12 89 rfl rfl) q6 _ (Tropic.spot_intro q8 q20 14 q6 89 rfl rfl) q4 _
     (@Tropic.spot_intro q8 q20 13 q4 89 rfl rfl) (@Tropic.Op.subRow q8 q4 q6))) _ q36
   have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 21 _ 89 rfl rfl) q15 _ (@Tropic.spot_intro q8 q20 22 q15 89 rfl rfl) _ _
     (@Tropic.spot_intro q8 q20 23 _ 89 rfl rfl) rfl)) _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 24 _ 89 rfl rfl) _ _ q32 _ _ (@Tropic.spot_intro q8 q20 25 _ 89 rfl rfl) rfl)
   have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 q5 _ (Tropic.spot_intro q8 q20 15 q5 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 5 _ 89 rfl rfl) _ _
     (@Tropic.spot_intro q8 q20 21 _ 89 rfl rfl) rfl)) _ q38
   have q40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q31 _ q35) _ (Tropic.Lin.rzPlus _ _ _ q37 _ q39)
   have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 27 _ 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 26 _ 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 28 _ 89 rfl rfl)
     (@Tropic.Op.subRow q8 _ _))) _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 10 _ 89 rfl rfl) q9 _ (Tropic.spot_intro q8 q20 2 q9 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 29 _ 89 rfl rfl) rfl))
   have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 26 _ 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 25 _ 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 23 _ 89 rfl rfl)
     (@Tropic.Op.subRow q8 _ _)) _ q41
   have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 29 _ 89 rfl rfl) q10 _ (Tropic.spot_intro q8 q20 1 q10 89 rfl rfl) _ _
     (@Tropic.spot_intro q8 q20 30 _ 89 rfl rfl) rfl)) _ (@Tropic.Lin.rzPlus q8 q20 _ (@Tropic.Lin.radd q8 q20 q9 _ (Tropic.spot_intro q8 q20 2 q9 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 31 _ 89 rfl rfl) _ _
     (@Tropic.spot_intro q8 q20 32 _ 89 rfl rfl) rfl) _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 33 _ 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 32 _ 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 30 _ 89 rfl rfl)
     (@Tropic.Op.subRow q8 _ _)))
   have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 34 _ 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 33 _ 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 35 _ 89 rfl rfl)
     (@Tropic.Op.subRow q8 _ _))) _ (@Tropic.Lin.rzPlus q8 q20 _ (@Tropic.Lin.radd q8 q20 q16 _ (@Tropic.spot_intro q8 q20 36 q16 89 rfl rfl) q15 _ (@Tropic.spot_intro q8 q20 22 q15 89 rfl rfl) q9 _
     (Tropic.spot_intro q8 q20 2 q9 89 rfl rfl) (@Tropic.Op.subRow q8 q9 q15)) _ q21)
   have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q8 q20 _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 37 _ 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 4 _ 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 24 _ 89 rfl rfl)
     (@Tropic.Op.subRow q8 _ _)) _ (@Tropic.Lin.radd q8 q20 q17 _ (@Tropic.spot_intro q8 q20 38 q17 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 12 _ 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 37 _ 89 rfl rfl) (@Tropic.Op.subRow q8 _ _))) _
     (@Tropic.Lin.rzPlus q8 q20 _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 39 _ 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 9 _ 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 31 _ 89 rfl rfl) (@Tropic.Op.subRow q8 _ _)) _
     (@Tropic.Lin.radd q8 q20 q18 _ (@Tropic.spot_intro q8 q20 40 q18 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 7 _ 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 39 _ 89 rfl rfl) (@Tropic.Op.subRow q8 _ _)))
   have q46 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q42 _ q43) _ (Tropic.Lin.rzPlus _ _ _ q44 _ q45)
   have q47 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q40 _ q46)
   have q48 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q9)
   have q49 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q8 q20 2 q9 89 rfl rfl) q48
   have q50 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 89 2)) q49 3
   have q53 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 q14 _ (Tropic.spot_intro q8 q20 20 q14 89 rfl rfl) q9 _ (Tropic.spot_intro q8 q20 2 q9 89 rfl rfl) q13 _
     (Tropic.spot_intro q8 q20 19 q13 89 rfl rfl) (@Tropic.Op.subRow q8 q13 q9)))
   have q54 := Tropic.Lin.ofGood _ _ false q13 false _ _ (Tropic.spot_intro q8 q20 2 q9 89 rfl rfl) rfl
   have q72 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q8 q20 27 _ 89 rfl rfl) (@Tropic.Op.maxX q8 _ q9)
   have q83 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 q16 _ (Tropic.spot_intro q8 q20 36 q16 89 rfl rfl) q15 _ (@Tropic.spot_intro q8 q20 22 q15 89 rfl rfl) q9 _
     (Tropic.spot_intro q8 q20 2 q9 89 rfl rfl) (@Tropic.Op.subRow q8 q9 q15)))
   have q84 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q8 q20 2 q9 89 rfl rfl) q23
   have q85 := @rebate_nonneg G κC C κH H t W X X X₀ X' a₀ a (Hom.id X) ⊤ U
   have q86 := @Iff.mp _ (Tropic.Good q8 true false q15) (@RTrop.le G 0 (rebate a₀ a (Hom.id X) ⊤ U)) q85
   have q87 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q8 q20 22 q15 89 rfl rfl) q86
   have q88 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 2))) q84 (Tropic.Pack.spot (Nat.pow 89 22)) q87
   have q90 := fun (q82 : ¬Tropic.Good q8 true true q16) => Tropic.Lin.finish q8 q20 true q16 true (Tropic.Pack.spot (Nat.pow 89 36)) (Tropic.spot_intro q8 q20 36 q16 89 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 36)) (Tropic.Pack.spot (Nat.pow 89 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 2))) (Tropic.Pack.spot
     (Nat.pow 89 22)))) (Tropic.Lin.plus _ _ _ _ _ q83 _ q88) 0 (@Tropic.checked q8 q20 _ 89 rfl rfl) q82
   have q92 := fun (q81 : Tropic.Promo q8 true q14 q16) => Tropic.Step.promo_sign _ _ _ _ q81 (Classical.byContradiction q90)
   have q93 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q20 36 q16 89 rfl rfl) q92
   have q94 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q8 q20 34 _ 89 rfl rfl) (@Tropic.Op.maxX q8 _ q9)
   have q95 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 89 34)) q94 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 36))) q93
   have q98 := @Iff.mp (Scale.R.val (mark a₀ U - q2) ≤ Scale.R.val (clip a₀ ⊤ k)) (Tropic.Good q8 true true q17) (@Tropic.Op.leSub q8 _ _) (@Iff.mp _ _ (@RTrop.le G _ _) (@le_clip G κC C κH H t W X X₀ a₀ qi1 _ U k))
   have q99 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q8 q20 38 q17 89 rfl rfl) q98
   have q100 := @Iff.mp (Scale.R.val (mark a V - q3) ≤ Scale.R.val (clip a ⊥ k)) (Tropic.Good q8 true true q18) (@Tropic.Op.leSub q8 _ _) (@Iff.mp _ _ (@RTrop.le G _ _) (@le_clip G κC C κH H t W X X' a qi1 _ V k))
   have q101 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q8 q20 40 q18 89 rfl rfl) q100
   have q102 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 38))) q99 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 40))) q101
   have q113 := fun (q1 : ¬AlmostLE (Scale.v t.h) q4 q6) => have q58 := (fun (q57 : ¬Tropic.Cmp q8 (Scale.v t.h) q19 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q57) :); have q59 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58)
     (@Tropic.Step.cmp_z q8 _ q19 _ (@Iff.mp _ _ (@Iff.refl _) lo)) :); have q61 := (fun (q52 : ¬Tropic.Cmp q8 (Tropic.Step.two q8) q13 q14) => have q55 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q8 q20 20 q14 89 rfl rfl) q52 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 89 2)) q54 (Tropic.Pack.spot (Nat.pow 89 20)) q55 :); (Tropic.Lin.finish q8 q20 false q13 false (Tropic.Pack.spot
     (Nat.pow 89 19)) (Tropic.spot_intro q8 q20 19 q13 89 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 20)) (Tropic.Pack.spot (Nat.pow 89 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 89 19))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 2)) (Tropic.Pack.spot (Nat.pow 89 20)))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q56) 0 (@Tropic.checked q8 q20 _ 89 rfl rfl) q59 :) :); have q63 := (fun
     (q51 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q13 q12)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q61) q59 (Tropic.Op.maxComp q8 q12 q9 q51) :); have q64 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q63) :); have q65 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q8 q20 18 _ 89 rfl rfl) q64 :); have q67 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 41 q19 89 rfl rfl) _ _
     (Tropic.spot_intro q8 q20 19 q13 89 rfl rfl) (Classical.byContradiction q58) (@Tropic.Step.cmp_z q8 _ q19 _ (@Iff.mp _ _ (@Iff.refl _) lo)) (Tropic.Mag.rootMark q8 (Scale.v t.h)) :); have q70 := (fun (q66 : Tropic.Promo q8 true q14
     (max (q5 + Scale.R.val (mark a U) + q15 - (Scale.R.val (mark a₀ U) + Scale.R.val (mark a ⊤))) 0)) => have q68 := (Tropic.Mag.plus _ _ _ _ q67 _ (@Tropic.Mag.plus q8 q20 _ _ (@Tropic.Mag.weak q8 q20 _ _ q13 _
     (Tropic.spot_intro q8 q20 19 q13 89 rfl rfl) q14 _ (Tropic.spot_intro q8 q20 20 q14 89 rfl rfl) (Classical.byContradiction q61) q59 (@Tropic.Mag.twoMark q8 _)) _ (@Tropic.Mag.weak q8 q20 _ _ q14 _
     (Tropic.spot_intro q8 q20 20 q14 89 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 28 _ 89 rfl rfl) (@Tropic.Step.promo_cmp q8 q14 _ _ q66) (@Tropic.Step.cmp_link q8 _ q13 q14 (Classical.byContradiction q61) q59)
     (@Tropic.Mag.twoMark q8 _))) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 q20 28 _ 89 rfl rfl) _ _ (Tropic.spot_intro q8 q20 41 q19 89 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) up) (@Tropic.Step.cmp_link q8 _ q14 _
     (@Tropic.Step.promo_cmp q8 q14 _ _ q66) (@Tropic.Step.cmp_link q8 _ q13 q14 (Classical.byContradiction q61) q59)) _ q68 (@Tropic.checked q8 q20 _ 89 rfl rfl) :); (Tropic.Mag.finish _ _ q69 :) :);
     have q71 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q8 q20 28 _ 89 rfl rfl) q70 :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 28))) q71 (Tropic.Pack.spot
     (Nat.pow 89 27)) q72 :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 18))) q65 _ q73 :); have q75 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q47 _ q50) _ q74 :); have q79 := (fun
     (q76 : @Tropic.Promo q8 true q14 (@max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
     (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (mark a₀ V)) (@Scale.R.val G 0)) q10) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0)
     (Scale.R.val (mark a V)))) 0)) => have q77 := (Tropic.Mag.plus _ _ _ _ q67 _ (@Tropic.Mag.plus q8 q20 _ _ (@Tropic.Mag.weak q8 q20 _ _ q13 _ (Tropic.spot_intro q8 q20 19 q13 89 rfl rfl) q14 _
     (Tropic.spot_intro q8 q20 20 q14 89 rfl rfl) (Classical.byContradiction q61) q59 (@Tropic.Mag.twoMark q8 _)) _ (@Tropic.Mag.weak q8 q20 _ _ q14 _ (Tropic.spot_intro q8 q20 20 q14 89 rfl rfl) _ _
     (@Tropic.spot_intro q8 q20 35 _ 89 rfl rfl) (@Tropic.Step.promo_cmp q8 q14 _ _ q76) (@Tropic.Step.cmp_link q8 _ q13 q14 (Classical.byContradiction q61) q59) (@Tropic.Mag.twoMark q8 _))) :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q8 q20 35 _ 89 rfl rfl) _ _ (Tropic.spot_intro q8 q20 41 q19 89 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) lo) (@Tropic.Step.cmp_link q8 _ q14 _ (@Tropic.Step.promo_cmp q8 q14 _ _ q76) (@Tropic.Step.cmp_link q8 _ q13 q14
     (Classical.byContradiction q61) q59)) _ q77 (@Tropic.checked q8 q20 _ 89 rfl rfl) :); (Tropic.Mag.finish _ _ q78 :) :); have q80 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q8 q20 35 _ 89 rfl rfl) q79 :);
     have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 35))) q80 _ q95 :); have q108 := (fun (q105 : Tropic.Good q8 true true q14) => have q106 := (Tropic.Step.sign_zero _ q14
     (Tropic.Op.maxY q8 q12 q9) q105 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q61) q59 q106 :) :); have q110 := (fun (q29 : ¬Tropic.Promo q8 true q14 q11) => have q97 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q8 q20 0 q11 89 rfl rfl) q29 :); have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 0))) q97 _ q102 :); have q104 := (Tropic.Lin.plus _ _ _ _ _ q75 _
     (Tropic.Lin.plus _ _ _ _ _ q96 _ q103) :); (Tropic.Lin.finish q8 q20 true q14 true (Tropic.Pack.spot (Nat.pow 89 20)) (Tropic.spot_intro q8 q20 20 q14 89 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 3)) (Tropic.Pack.spot (Nat.pow 89 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 5)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 6)) (Tropic.Pack.spot (Nat.pow 89 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 3))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 8)) (Tropic.Pack.spot (Nat.pow 89 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 11))
     (Tropic.Pack.spot (Nat.pow 89 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 13)) (Tropic.Pack.spot (Nat.pow 89 11)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 14)) (Tropic.Pack.spot (Nat.pow 89 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 16)))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 17)) (Tropic.Pack.spot (Nat.pow 89 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 13))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 18)) (Tropic.Pack.spot (Nat.pow 89 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 19)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 89 20)) (Tropic.Pack.spot (Nat.pow 89 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 19))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 15)) (Tropic.Pack.spot
     (Nat.pow 89 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 21)) (Tropic.Pack.spot (Nat.pow 89 22))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 89 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 24)) (Tropic.Pack.spot (Nat.pow 89 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 25)))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 26)) (Tropic.Pack.spot (Nat.pow 89 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 23)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 27)) (Tropic.Pack.spot (Nat.pow 89 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 28))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 89 10)) (Tropic.Pack.spot (Nat.pow 89 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 29))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 29)) (Tropic.Pack.spot
     (Nat.pow 89 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 30))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 2)) (Tropic.Pack.spot (Nat.pow 89 31))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 89 32)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 33)) (Tropic.Pack.spot (Nat.pow 89 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 30))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 34)) (Tropic.Pack.spot (Nat.pow 89 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 35))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 89 36)) (Tropic.Pack.spot (Nat.pow 89 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 0)) (Tropic.Pack.spot (Nat.pow 89 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 37)) (Tropic.Pack.spot (Nat.pow 89 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 89 24)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 38)) (Tropic.Pack.spot (Nat.pow 89 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 37))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 89 39)) (Tropic.Pack.spot (Nat.pow 89 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 31)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 40)) (Tropic.Pack.spot (Nat.pow 89 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 39))))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 89 2)) 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 18))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 89 28))) (Tropic.Pack.spot (Nat.pow 89 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 35))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 34)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 89 36))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 38))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 89 40))))))) q104 0 (@Tropic.checked q8 q20 _ 89 rfl rfl) q108 :) :); have q111 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q110) :);
     (Tropic.Lin.finish q8 q20 true q11 true (Tropic.Pack.spot (Nat.pow 89 0)) (@Tropic.spot_intro _ _ 0 _ 89 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 0))
        (Tropic.Pack.spot (Nat.pow 89 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 2))) (Tropic.Pack.spot (Nat.pow 89 1))))
        (Tropic.Lin.plus _ _ _ _ _ q22 _ q28) 0 (@Tropic.checked q8 q20 _ 89 rfl rfl) q111 :)
   exact Classical.byContradiction q113)

theorem Arrow.shrink (h : a₀.Arrow a (Hom.id X) i) (hi : Legal i)
    (m : a.mark ⊤ ≤ₐ[t.r.v] a₀.mark ⊤ + a.fee i ⊤) :
    a.Shrink a₀ i :=
  .of_le le_rfl hi (fun hp => h.spec (t.only hp)) (by (set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qi1 qi2
                                                       have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                       let q4 := Tropic.Step.one q3
                                                       have q5 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v t.r) (Scale.v t.h) q4) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Roof.gaps_h G t)))
                                                       have q6 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v t.h) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3
                                                         (Scale.v t.h)) fun h => Scale.R.val (Bundle.pole a₀ a (Hom.id X)) - 0) }) 2 (Tropic.Step.cost q3 (Scale.v t.h)) 7 rfl rfl
                                                       have q7 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (Scale.v t.r) (Scale.v t.h))
                                                       have q8 := Tropic.Mag.marked _ _ _ _ _ q6 (Tropic.Mag.rightMark _ _ _ _ q7)
                                                       have q9 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v t.h) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3
                                                         (Scale.v t.h)) fun h => Scale.R.val (Bundle.pole a₀ a (Hom.id X)) - 0) }) 1 (Scale.v t.h) 7 rfl rfl
                                                       have q10 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (Scale.v t.r) (Scale.v t.h))
                                                       have q11 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q3) _ _ q9 _ _ q6 (Tropic.Step.cost_lb q3 (Scale.v t.h)) (Tropic.Step.cmp_z _ _ _ _ q5) q10
                                                       have q12 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 0 q4 7 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q8 _ q11)
                                                       have q13 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v t.h) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3
                                                         (Scale.v t.h)) fun h => Scale.R.val (Bundle.pole a₀ a (Hom.id X)) - 0) }) 0 q4 7 rfl rfl
                                                       have q14 := @pole_nonneg _ _ _ _ _ _ _ X X X₀ X' a₀ a qi1 qi2 (Hom.id X) (Roof.fast t)
                                                       have q15 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v t.h) q4 (max (0 - Scale.R.val (Bundle.pole a₀ a (Hom.id X))) 0)) (@Iff.refl _) q14
                                                       have q16 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v t.h) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v t.h))
                                                         fun h => Scale.R.val (Bundle.pole a₀ a (Hom.id X)) - 0) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                                       have q17 := Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q9 q5 (Tropic.Step.cmp_z _ _ _ _ q15) _ q12 q16
                                                       have q23 := fun (q1 : ¬AlmostEq (Scale.v t.r) (Scale.R.val (Bundle.pole a₀ a (Hom.id X))) 0) => have q19 := (fun (q18 : ¬Tropic.Cmp q3 (Scale.v t.r) q4 (Scale.R.val (Bundle.pole a₀ a
                                                         (Hom.id X)) - 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q18) :); have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) (Tropic.Step.cmp_z _ _ _ _ q15) :);
                                                         have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) _ _ q13 (@Iff.mp _ _ (@Iff.refl _) (@pole G κC C κH H t W X X X₀ X' a₀ a qi1 qi2 _ i h _)) q20 _
                                                         (@Tropic.Mag.weak q3 _ _ _ q4 _ q13 _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) (Classical.byContradiction q19) (Tropic.Step.cmp_z _ _ _ _ q15) (@Tropic.Mag.leftMark q3 _ _ _ q7))
                                                         (@Tropic.checked q3 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q17 q21) :)
                                                       exact Classical.byContradiction q23))
    (by (set_option backward.isDefEq.respectTransparency false in
         rename_i qi1 qi2
         let q2 := Scale.v t.r
         let q3 := Scale.R.val (vol a₀) + Scale.R.val (fee a i ⊤)
         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
         let q6 := Scale.R.val (vol a) - q3
         let q7 := max q6 0
         let q8 := Tropic.Step.zero q5
         let q9 := Tropic.Op.sub q5 q7 q8
         let q10 := Tropic.Step.one q5
         let q11 := max (Scale.R.val (mark a ⊤) - (Scale.R.val (mark a₀ ⊤) + Scale.R.val (fee a i ⊤))) 0
         let q12 : (Tropic.Basis q5) := { base := 41, env := Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q8) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h => max (Scale.R.val
                                            (vol a) - Scale.R.val (vol a₀) - (Scale.R.val (mark a ⊤) - Scale.R.val (mark a₀ ⊤))) 0) fun h => q10))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Scale.v t.h) (Tropic.fork q5 6 (fun h =>
                                            Tropic.Step.cost q5 (Scale.v t.h)) fun h => Scale.R.val (vol a₀))) (Tropic.fork q5 8 (fun h => Scale.R.val (fee a i ⊤)) (Tropic.fork q5 9 (fun h => q3) fun h => q6)))) (Tropic.fork q5 16
           (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Scale.R.val (vol a)) (Tropic.fork q5 12 (fun h => Tropic.Op.sub q5 q7 q6) fun h => Scale.R.val (vol a) - Scale.R.val (vol a₀))) (Tropic.fork q5 14 (fun h => Scale.R.val
           (mark a ⊤) - Scale.R.val (mark a₀ ⊤)) (Tropic.fork q5 15 (fun h => Scale.R.val (mark a₀ ⊤)) fun h => Scale.R.val (mark a ⊤)))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => Scale.R.val (vol a) - Scale.R.val
           (vol a₀) - (Scale.R.val (mark a ⊤) - Scale.R.val (mark a₀ ⊤))) (Tropic.fork q5 18 (fun h => Tropic.Op.sub q5 (max (Scale.R.val (vol a) - Scale.R.val (vol a₀) - (Scale.R.val (mark a ⊤) - Scale.R.val (mark a₀ ⊤))) 0) (Scale.R.val
           (vol a) - Scale.R.val (vol a₀) - (Scale.R.val (mark a ⊤) - Scale.R.val (mark a₀ ⊤)))) fun h => Scale.R.val (mark a₀ ⊤) + Scale.R.val (fee a i ⊤))) (Tropic.fork q5 20 (fun h => Scale.R.val (mark a ⊤) - (Scale.R.val
           (mark a₀ ⊤) + Scale.R.val (fee a i ⊤))) (Tropic.fork q5 21 (fun h => Tropic.Op.sub q5 q11 (Scale.R.val (mark a ⊤) - (Scale.R.val (mark a₀ ⊤) + Scale.R.val (fee a i ⊤)))) fun h => q11)))) }
         have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 0 q9 41 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q8 41 rfl rfl) _ _ (Tropic.spot_intro q5 q12 2 q7 41 rfl rfl) (Tropic.Op.subRow q5 q7 q8)
         have q14 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzNeg _ _ _ q13)
         have q15 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q5 q12 1 q8 41 rfl rfl) rfl
         let q17 := Tropic.Step.two q5
         have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 7 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 8 _ 41 rfl rfl) q3 _
           (@Tropic.spot_intro q5 q12 9 q3 41 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 q6 _ (@Tropic.spot_intro q5 q12 10 q6 41 rfl rfl) q3 _ (@Tropic.spot_intro q5 q12 9 q3 41 rfl rfl) _ _
           (@Tropic.spot_intro q5 q12 11 _ 41 rfl rfl) (@Tropic.Op.subRow q5 _ q3)))
         have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 12 _ 41 rfl rfl) q6 _ (@Tropic.spot_intro q5 q12 10 q6 41 rfl rfl) q7 _ (Tropic.spot_intro q5 q12 2 q7 41 rfl rfl)
           (@Tropic.Op.subRow q5 q7 q6)) _ (@Tropic.Lin.rzPlus q5 q12 _ (Tropic.Lin.rzNeg _ _ _ q13) _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 13 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 7 _ 41 rfl rfl) _ _
           (@Tropic.spot_intro q5 q12 11 _ 41 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
         have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 17 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 14 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 13 _ 41 rfl rfl)
           (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 18 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 17 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 3 _ 41 rfl rfl)
           (@Tropic.Op.subRow q5 _ _)))
         have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 14 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 15 _ 41 rfl rfl) _ _
           (@Tropic.spot_intro q5 q12 16 _ 41 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ q21
         have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 20 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 19 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 16 _ 41 rfl rfl)
           (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 21 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 20 _ 41 rfl rfl) q11 _ (Tropic.spot_intro q5 q12 22 q11 41 rfl rfl)
           (@Tropic.Op.subRow q5 q11 _)))
         have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 15 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 8 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 19 _ 41 rfl rfl) rfl) _ q23
         have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20) _ (Tropic.Lin.rzPlus _ _ _ q22 _ q24)
         have q26 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q8)
         have q27 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q12 1 q8 41 rfl rfl) q26
         have q31 := @Iff.mp _ (¬Tropic.Cmp q5 q2 q10 q11) (@Iff.refl _) m
         have q40 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v t.h) q2)
         have q42 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v t.h) q2)
         have q47 := Tropic.spot_intro q5 q12 5 (Scale.v t.h) 41 rfl rfl
         have q48 := @Iff.mp _ (¬Tropic.Cmp q5 q2 (Scale.v t.h) q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Roof.gaps_h G t)))
         have q49 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q12 _ _ (@Tropic.Mag.ofOne q5 q12 _ (Tropic.spot_intro q5 q12 4 q10 41 rfl rfl))) _ (@Tropic.Mag.plus q5 q12 _ _ (@Tropic.Mag.marked q5 q12 _ _ _
           (@Tropic.spot_intro q5 q12 6 _ 41 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ q2 q40)) _ (@Tropic.Mag.weak q5 q12 _ q17 _ _ q47 _ _ (@Tropic.spot_intro q5 q12 6 _ 41 rfl rfl) (@Tropic.Step.cost_lb q5 _)
           (@Tropic.Step.cmp_z q5 q2 _ q10 q48) q42))
         have q50 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 4 q10 41 rfl rfl) _ _ q47 q48 (Tropic.Step.cmp_z _ _ _ _ q31) _ q49 (@Tropic.checked q5 q12 _ 41 rfl rfl)
         have q54 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q5 q12 18 _ 41 rfl rfl) (@Tropic.Op.maxX q5 _ q8)
         have q57 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q5 q12 21 _ 41 rfl rfl) (@Tropic.Op.maxX q5 _ q8)
         have q74 := fun (q1 : ¬AlmostLE q2 (Scale.R.val (vol a)) q3) => have q30 := (fun (q29 : ¬Tropic.Cmp q5 q2 q10 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30)
           (Tropic.Step.cmp_z _ _ _ _ q31) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 4 q10 41 rfl rfl) _ _ (Tropic.spot_intro q5 q12 2 q7 41 rfl rfl) (Classical.byContradiction q30)
           (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Mag.rightMark _ _ _ _ q40) :); have q67 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 4 q10 41 rfl rfl) _ _ (Tropic.spot_intro q5 q12 2 q7 41 rfl rfl)
           (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Mag.rootMark q5 q2) :); have q70 := (fun (q16 : Tropic.Cmp q5 q17 q7 q9) => have q34 := (fun (q28 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q7 q6)) =>
           Tropic.Step.cmp_link _ _ _ _ q16 q32 (Tropic.Op.maxComp q5 q6 q8 q28) :); have q35 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q34) :); have q36 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
           (@Tropic.spot_intro q5 q12 12 _ 41 rfl rfl) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 1)) q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 12))) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _
           (Tropic.Lin.ofZero _ _ true q9 _ q25) _ q37 :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 2 q7 41 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 q9 41 rfl rfl) q16 q32 q42 :); have q52 := (fun
           (q39 : Tropic.Promo q5 true q9 (max (Scale.R.val (vol a) - Scale.R.val (vol a₀) - (Scale.R.val (mark a ⊤) - Scale.R.val (mark a₀ ⊤))) 0)) => have q44 := (Tropic.Mag.weak _ _ _ q17 _ _
           (Tropic.spot_intro q5 q12 0 q9 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 3 _ 41 rfl rfl) (@Tropic.Step.promo_cmp q5 q9 _ _ q39) (Tropic.Step.cmp_link _ _ _ _ q16 q32) q42 :); have q45 := (Tropic.Mag.plus _ _ _ _ q41 _
           (Tropic.Mag.plus _ _ _ _ q43 _ q44) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q12 3 _ 41 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q10 41 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
           (@volume_gap G κC C κH H t W X X' a X₀ a₀ i qi1 qi2 h _)) (@Tropic.Step.cmp_link q5 q17 q9 _ (@Tropic.Step.promo_cmp q5 q9 _ _ q39) (@Tropic.Step.cmp_link q5 q17 q7 q9 q16 q32)) _ q45 (@Tropic.checked q5 q12 _ 41 rfl rfl) :);
           (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q46 q50) :) :); have q53 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q12 3 _ 41 rfl rfl) q52 :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 41 3))) q53 (Tropic.Pack.spot (Nat.pow 41 18)) q54 :); have q62 := (fun (q60 : Tropic.Good q5 true true q9) => have q61 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q5 q6 q8) q60 :);
           (Tropic.Step.cmp_link _ _ _ _ q16 q32 q61 :) :); have q64 := (fun (q18 : ¬Tropic.Promo q5 true q9 q11) => have q56 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q12 22 q11 41 rfl rfl) q18 :);
           have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 22))) q56 (Tropic.Pack.spot (Nat.pow 41 21)) q57 :); have q59 := (Tropic.Lin.plus _ _ _ _ _ q38 _ (Tropic.Lin.plus _ _ _ _ _ q55 _ q58) :);
           (Tropic.Lin.finish q5 q12 true q9 true (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.spot_intro q5 q12 0 q9 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.spot (Nat.pow 41 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
           (Tropic.Pack.spot (Nat.pow 41 10)) (Tropic.Pack.spot (Nat.pow 41 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 12))
           (Tropic.Pack.spot (Nat.pow 41 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.spot
           (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 13)) (Tropic.Pack.spot (Nat.pow 41 7))) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 41 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.Pack.spot (Nat.pow 41 15))) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 41 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 17)) (Tropic.Pack.spot (Nat.pow 41 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 13)))) (Tropic.Pack.swap
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 18)) (Tropic.Pack.spot (Nat.pow 41 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
           (Tropic.Pack.spot (Nat.pow 41 15)) (Tropic.Pack.spot (Nat.pow 41 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 19)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 20))
           (Tropic.Pack.spot (Nat.pow 41 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 21)) (Tropic.Pack.spot (Nat.pow 41 20)))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 22))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 41 3))) (Tropic.Pack.spot (Nat.pow 41 18))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 22))) (Tropic.Pack.spot (Nat.pow 41 21))))) q59 0
           (@Tropic.checked q5 q12 _ 41 rfl rfl) q62 :) :); have q65 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q64) :); have q66 := (Tropic.Step.cmp_link _ q17 _ _ q65 (Tropic.Step.cmp_link _ _ _ _ q16 q32) :);
           have q68 := (Tropic.Mag.plus _ _ _ _ q67 _ (@Tropic.Mag.plus q5 q12 q2 _ (@Tropic.Mag.weak q5 q12 q2 q17 q7 _ (Tropic.spot_intro q5 q12 2 q7 41 rfl rfl) q9 _ (Tropic.spot_intro q5 q12 0 q9 41 rfl rfl) q16 q32
           (@Tropic.Mag.twoMark q5 q2)) _ (@Tropic.Mag.weak q5 q12 q2 q17 q9 _ (Tropic.spot_intro q5 q12 0 q9 41 rfl rfl) q11 _ (Tropic.spot_intro q5 q12 22 q11 41 rfl rfl) q65 (Tropic.Step.cmp_link _ _ _ _ q16 q32)
           (@Tropic.Mag.twoMark q5 q2))) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 22 q11 41 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q10 41 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) m) q66 _ q68
           (@Tropic.checked q5 q12 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q69 :) :); have q71 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q12 0 q9 41 rfl rfl) q70 :); have q72 := (Tropic.Lin.plus _ _ _ _
           (Tropic.Pack.spot (Nat.pow 41 1)) q15 (Tropic.Pack.spot (Nat.pow 41 0)) q71 :); (Tropic.Lin.finish q5 q12 false q7 false (Tropic.Pack.spot (Nat.pow 41 2)) (@Tropic.spot_intro _ _ 2 _ 41 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.spot (Nat.pow 41 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.Pack.spot (Nat.pow 41 0))))
                                                                                              (Tropic.Lin.plus _ _ _ _ _ q14 _ q72) 0 (@Tropic.checked q5 q12 _ 41 rfl rfl) q32 :)
         exact Classical.byContradiction q74))

end

end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
