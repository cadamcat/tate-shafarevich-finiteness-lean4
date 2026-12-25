-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Result
public import OAI.NumberTheory.EllipticRank.Low.Advance

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square

private theorem pl (z : Params) : z.G.Light z.primes := inferInstance
instance Scope.light {z : Params} (r : Scope z) : r.L.Light z.primes := pl r.drop

namespace Ask
variable {z : Plates false} {r : Scope z.toParams} (a : Ask z r)

theorem den_le : z.den ≤ a.top :=
  (z.den_le 0).trans (a.bounded.v_le 0)

abbrev reel : Reel :=
  ⟨z.G,r.L,r.le,z.sigX,z.C,⟨z.w,a.top,z.den,a.den_le⟩⟩

def swift (n : ℕ) {w} (U : z.C.Zone w) :=
  Quick (r := a.reel) a.compiler.cold.toCompiler (a.compiler.cold.stamp (r := a.reel) n) U

structure Funded (n : ℕ) : Prop where
  den : a.swift n z.den
  top : a.swift n a.top
  v (x) : a.swift n (z.v x)
  menu (i) : a.swift n (a.menu i)
  vx (x y A) : a.swift n (z.vx x y A).graph.zone
  ev (s x) : a.swift n (z.ev s x).graph.zone
  br (s A) : a.swift n (z.br s A).graph.zone
  res (s t) : a.swift n (z.res s t).graph.zone
  rad (s t) : a.swift n (z.rad s t).graph.zone
  mm (s x y A) : a.swift n (z.MM s x y A)

theorem cash : ∃ n, a.Funded n := by
  suffices ∀ᶠ n in Filter.atTop, a.Funded n from this.exists
  let c : Cold a.reel.C := a.compiler.cold
  filter_upwards [c.single z.den, c.single a.top, c.future (hf := by exact fun I => Sheets.legal_v z.toSheets I) z.v,
    c.future a.menu a.legal_menu,
    c.future3 (hf := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => plot_fun fun J_2 r x_2 a => Plot.app (Plot.app (Obj.Sub.legal_zone J_2) (Plot.app (Plot.app (Obj.legal_prod J_2) (Plot.app
                          (Sheets.legal_V z.toSheets J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))))) (Plot.app (Sheets.legal_V z.toSheets J_2) (Plot.app
                          (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))))) (Plot.app (Plot.app (Plot.app (Hom.legal_graph J_2) (Plot.app (Sheets.legal_V z.toSheets J_2) (Plot.app
      (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))))) (Plot.app (Sheets.legal_V z.toSheets J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
      (legal_ieval_const r J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (Plates.legal_vx z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))))
      (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))) ‹Plot x_2›))) (a := Knobs.prod z.w z.w) (fun x y A => (z.vx x y A).graph.zone),
    c.future2 (hf := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Obj.Sub.legal_zone J_1) (Plot.app (Plot.app (Obj.legal_prod J_1) (Plot.app (Sheets.legal_V z.toSheets J_1) ‹Plot x_1›))
                          (Plot.app (Sheets.legal_X z.toSheets J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) (Plot.app (Plot.app (Plot.app (Hom.legal_graph J_1) (Plot.app
      (Sheets.legal_V z.toSheets J_1) ‹Plot x_1›)) (Plot.app (Sheets.legal_X z.toSheets J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (Plates.legal_ev z J_1) (Plot.app
      (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))) (a := Knobs.prod z.w z.w) (fun s x => (z.ev s x).graph.zone),
    c.future2 (hf := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Obj.Sub.legal_zone J_1) (Plot.app (Plot.app (Obj.legal_prod J_1) (Plot.app (Sheets.legal_X z.toSheets J_1) (Plot.app
                          (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Sheets.legal_X z.toSheets J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                          (plot_id J_1)))))) (Plot.app (Plot.app (Plot.app (Hom.legal_graph J_1) (Plot.app (Sheets.legal_X z.toSheets J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app
      (Sheets.legal_X z.toSheets J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (Plates.legal_br z J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
      (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))) (a := Knobs.prod z.w z.w) (fun s A => (z.br s A).graph.zone),
    c.future2 (hf := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Obj.Sub.legal_zone J_1) (Plot.app (Plot.app (Obj.legal_prod J_1) (Plot.app (Sheets.legal_X z.toSheets J_1) (Plot.app
                          (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Sheets.legal_X z.toSheets J_1) ‹Plot x_1›))) (Plot.app (Plot.app (Plot.app (Hom.legal_graph J_1) (Plot.app
      (Sheets.legal_X z.toSheets J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Sheets.legal_X z.toSheets J_1) ‹Plot x_1›)) (Plot.app (Plot.app (Plates.legal_res z J_1) (Plot.app
      (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))) (a := Knobs.prod z.w z.w) (fun s t => (z.res s t).graph.zone),
    c.future2 (hf := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Obj.Sub.legal_zone J_1) (Plot.app (Plot.app (Obj.legal_prod J_1) (Plot.app (Sheets.legal_X z.toSheets J_1) (Plot.app
                          (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Sheets.legal_X z.toSheets J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                          (plot_id J_1)))))) (Plot.app (Plot.app (Plot.app (Hom.legal_graph J_1) (Plot.app (Sheets.legal_X z.toSheets J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app
      (Sheets.legal_X z.toSheets J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (Plates.legal_rad z J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
      (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))) (a := Knobs.prod z.w z.w) (fun s t => (z.rad s t).graph.zone),
    c.future4 (hf := by exact fun I => Plates.legal_MM z I) z.MM] with n
  exact Funded.mk

def grant : ℕ := a.cash.choose
theorem funds : a.Funded a.grant := a.cash.choose_spec

theorem width : r.L.Mod (a.reel.tape.dim / z.unit).val := by
  have eq : a.reel.tape.dim / z.unit = z.G.res a.W := by
    rw [show a.reel.tape.dim = _ from a.bounded.dimension, mul_div_cancel_left₀ _ a.pos.ne']
  rw [eq]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toSettings
   let q3 := q2.G
   let q4 : (Hy ℝ) := hnatCast a.W
   let q5 := Scale.R.val (Scale.res q3 q4)
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Scale.v q3
   let q10 := Tropic.Step.one q8
   have q11 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
   let q12 := q2.bar
   have q13 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.u) q12 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q14 := Tropic.Step.cmp_link q8 (Scale.v q2.r) q12 q10 (And.left q11) (Tropic.Step.cmp_z _ _ _ _ q13)
   let q15 := q4 - Scale.R.val (Scale.res (reel a).G q4)
   have q16 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q15) fun h => q10) (Tropic.fork q8 2 (fun h => q5) fun h => q4) }) 1 q10 7 rfl rfl
   have q17 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q15) fun h => q10) (Tropic.fork q8 2 (fun h => q5) fun h => q4) }) 3 q4 7 rfl rfl
   have q19 := Tropic.checked q8 ({ base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q15) fun h => q10) (Tropic.fork q8 2 (fun h => q5) fun h => q4) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
   have q21 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q15) fun h => q10) (Tropic.fork q8 2 (fun h => q5) fun h => q4) }) 2 q5 7 rfl rfl
   have q22 := @Scale.R.mod ((reel a).G) (Scale.res (reel a).G q4)
   have q23 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 q9 (Scale.v r.L))
   have q25 := Tropic.checked q8 ({ base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q15) fun h => q10) (Tropic.fork q8 2 (fun h => q5) fun h => q4) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) 7 rfl rfl
   let q32 := Tropic.Step.two q8
   have q33 := Tropic.Lin.ofZero _ _ false q5 _ (@Tropic.Lin.rzNeg q8 _ _ (@Tropic.Lin.radd q8 _ q15 _ (@Tropic.spot_intro q8 _ 0 q15 7 rfl rfl) q5 _ q21 q4 _ q17 (@Tropic.Op.subRow q8 q4 q5)))
   have q37 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q15) fun h => q10) (Tropic.fork q8 2 (fun h => q5) fun h => q4) }) 0 q15 7 rfl rfl
   have q43 := fun (q1 : ¬Scale.Mod r.L q5) => have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ q16 q22 (Tropic.Step.cmp_z q8 (Scale.v r.L) q5 q10 q1) (Tropic.Mag.leftMark _ _ _ _ q23) :);
     have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q21 q1 q14 _ q24 q25 :); have q28 := (fun (q6 : ¬Tropic.Cmp q8 q9 q4 q10) => have q18 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q16 (@mod z r a) (Tropic.Step.cmp_z _ _ _ _ q6)
     (@Tropic.Mag.rightMark q8 _ q9 _ (@Tropic.Mag.rootMark q8 _)) :); have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q17 q6 q14 _ q18 q19 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q20 q26) :) :);
     have q29 := (Tropic.Op.impApp _ _ (@Scale.res_approx ((reel a).G) q4) (Classical.byContradiction q28) :); have q30 := (@Iff.mp _ (¬Tropic.Cmp q8 q9 q10 q15) (@Iff.refl _) q29 :); have q36 := (fun (q34 : Tropic.Cmp q8 q32 q5 q4) =>
     have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q21 q1 q14 _ (@Tropic.Mag.plus q8 _ _ _ (@Tropic.Mag.weak q8 _ _ _ q4 _ q17 q10 _ q16 (@mod z r a) (@Tropic.Step.cmp_link q8 q32 q5 q4 q34 (Tropic.Step.cmp_z q8
     (Scale.v r.L) q5 q10 q1)) (@Tropic.Mag.rootMark q8 _)) _ (@Tropic.Mag.weak q8 _ _ q32 q5 _ q21 q4 _ q17 q34 (Tropic.Step.cmp_z q8 (Scale.v r.L) q5 q10 q1) (@Tropic.Mag.twoMark q8 _))) (@Tropic.checked q8 _ _ 7 rfl rfl) :);
     (Tropic.Mag.finish _ _ q35 :) :); have q40 := (fun (q31 : ¬Tropic.Cmp q8 q32 q5 q15) => have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q17 q36)
     (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q37 q31) :); (Tropic.Lin.finish _ _ _ _ true _ q21 _ (Tropic.Lin.plus _ _ _ _ _ q33 _ q38) 0 (@Tropic.checked q8 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q8
     (Scale.v r.L) q5 q10 q1) :) :); have q41 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) (Tropic.Step.cmp_z q8 (Scale.v r.L) q5 q10 q1) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) q30 q41 _ (@Tropic.Mag.plus q8 _ q9 _ (@Tropic.Mag.strong q8 _ q9 _ q10 _ q16 q5 _ q21 q1 q14) _ (@Tropic.Mag.weak q8 _ q9 q32 q5 _ q21 q15 _ q37
     (Classical.byContradiction q40) (Tropic.Step.cmp_z q8 (Scale.v r.L) q5 q10 q1) (@Tropic.Mag.twoMark q8 q9))) (@Tropic.checked q8 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q42 :)
   exact Classical.byContradiction q43)

set_option maxHeartbeats 4000000 in
theorem duration : ∃ n : ℕˢ, 0 < n ∧ 1 ≺ₐ[r.L.v] (n : ℝˢ) ∧ z.G.Mod n ∧
    (n : ℝˢ) ≼ a.compiler.cold.A := by
  refine ⟨hnceil (min z.G.v a.compiler.cold.A),?_⟩
  generalize hx : min z.G.v a.compiler.cold.A = x
  have x0 : 0 ≤ x := by (set_option backward.isDefEq.respectTransparency false in
                         have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                         let q4 := z.toSettings
                         have q5 := Chassis.C._proof_2 z.toChassis
                         have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         have q7 := Settings.g_small q4
                         let q8 := a.compiler.cold.A
                         let q9 := Scale.v q4.G
                         let q10 := Tropic.Step.one q3
                         let q11 := Tropic.Op.sub q3 2 q9
                         let q12 : (Tropic.Basis q3) := { base := 19, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q8 (min q9 q8)) fun h => min q9 q8) (Tropic.fork q3 2 (fun h => q8)
                                                            (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (min q9 q8) x) fun h => x))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 q9 (min q9 q8)) fun h => q9)
                           (Tropic.fork q3 7 (fun h => 2) (Tropic.fork q3 8 (fun h => q10) fun h => q11))) }
                         have q13 := Tropic.spot_intro q3 q12 0 (Tropic.Op.sub q3 q8 (min q9 q8)) 19 rfl rfl
                         have q14 := Tropic.spot_intro q3 q12 1 (min q9 q8) 19 rfl rfl
                         have q15 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ (Tropic.spot_intro q3 q12 2 q8 19 rfl rfl) (Tropic.Op.subRow q3 q8 (min q9 q8))
                         have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 q12 3 _ 19 rfl rfl) _ _ (Tropic.spot_intro q3 q12 4 x 19 rfl rfl) _ _ q14 (@Tropic.Op.subRow q3 _ x)
                         have q17 := Tropic.Lin.ofZero _ _ true x _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
                         have q20 := fun (q18 : ¬Tropic.Good q3 true false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q3 true true q8) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q8) (@Cold.pos _ _ _ _) (Tropic.Step.sign_cover _ _ q18)
                         have q21 := Tropic.Lin.ofGood _ _ _ x _ _ _ (Tropic.spot_intro q3 q12 2 q8 19 rfl rfl) (Classical.byContradiction q20)
                         have q22 := Tropic.Lin.plus _ _ _ _ _ q17 (Tropic.Pack.spot (Nat.pow 19 2)) q21
                         let q24 := Tropic.Step.two q3
                         have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q3 q12 _ (@Tropic.Lin.radd q3 q12 _ _ (@Tropic.spot_intro q3 q12 5 _ 19 rfl rfl) _ _ q14 q9 _ (@Tropic.spot_intro q3 q12 6 q9 19 rfl rfl)
                           (@Tropic.Op.subRow q3 q9 _)) _ q16) _ (@Tropic.Lin.rzPlus q3 q12 _ (@Tropic.Lin.rscale q3 q12 _ _ (@Tropic.spot_intro q3 q12 7 _ 19 rfl rfl) q10 _ (@Tropic.spot_intro q3 q12 8 q10 19 rfl rfl) 1 2
                           (@Tropic.Op.castRow q3 2)) _ (@Tropic.Lin.radd q3 q12 q11 _ (Tropic.spot_intro q3 q12 9 q11 19 rfl rfl) q9 _ (@Tropic.spot_intro q3 q12 6 q9 19 rfl rfl) _ _ (@Tropic.spot_intro q3 q12 7 _ 19 rfl rfl)
                           (@Tropic.Op.subRow q3 _ q9)))
                         have q28 := fun (q26 : ¬Tropic.Good q3 true false q10) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q26)
                         have q29 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q3 q12 8 q10 19 rfl rfl) (Classical.byContradiction q28)
                         have q30 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 8)) q29 2
                         have q31 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q25) _ q30
                         have q33 := Tropic.spot_intro q3 q12 3 (Tropic.Op.sub q3 (min q9 q8) x) 19 rfl rfl
                         have q34 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ x) hx)
                         have q40 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzPlus q3 q12 _ (@Tropic.Lin.rscale q3 q12 _ _ (@Tropic.spot_intro q3 q12 7 _ 19 rfl rfl) q10 _ (Tropic.spot_intro q3 q12 8 q10 19 rfl rfl) 1 2
                           (@Tropic.Op.castRow q3 2)) _ (@Tropic.Lin.radd q3 q12 q11 _ (Tropic.spot_intro q3 q12 9 q11 19 rfl rfl) q9 _ (Tropic.spot_intro q3 q12 6 q9 19 rfl rfl) _ _ (@Tropic.spot_intro q3 q12 7 _ 19 rfl rfl)
                           (@Tropic.Op.subRow q3 _ q9)))
                         have q41 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q12 8 q10 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_G q4)))
                         have q42 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 8)) q41 2
                         have q45 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q4)))
                         have q46 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v q4.h) q9 q10) (@Iff.refl _) (And.right (And.right q45))
                         have q48 := fun (q39 : ¬Tropic.Cmp q3 q24 q9 q11) => have q43 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q3 q12 9 q11 19 rfl rfl) q39 :); have q44 := (Tropic.Lin.plus _ _ _ _ _ q42
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q43 :); (Tropic.Lin.finish q3 q12 false q9 false (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.spot_intro q3 q12 6 q9 19 rfl rfl) (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                           (Nat.pow 19 8)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 8)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 19 9))))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q44) 0 (@Tropic.checked q3 q12 _ 19 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q46) :)
                         have q51 := fun (q38 : Tropic.Good q3 true false q11) => have q49 := (Tropic.Step.sign_zero _ _ q38 (@Iff.mp _ _ (@Tropic.Op.leSub q3 _ q9) (@Scale.two_le _)) :);
                           (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) (Tropic.Step.cmp_z _ _ _ _ q46) q49 :)
                         have q54 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) (Tropic.Step.cmp_z _ _ _ _ q46)
                         have q58 := Tropic.checked q3 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1)))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))
                           (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.swap (Tropic.Pack.times
                           (Tropic.Pack.spot (Nat.pow 19 4)) 1))) 19 rfl rfl
                         have q60 := fun (q1 : ¬0 ≤ x) => have q32 := (Tropic.Lin.ofGood _ _ true q11 true _ _ (Tropic.spot_intro q3 q12 4 x 19 rfl rfl) (Tropic.Step.sign_cover q3 x q1) :); have q53 := (fun (q23 : ¬Tropic.Cmp q3 q24 q11
                           (Tropic.Op.sub q3 q9 (min q9 q8))) => have q35 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q3 q12 5 _ 19 rfl rfl) q23 :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 19 5))) q35 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q33 q34) :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 19 4))) q32 _ q36 :); (Tropic.Lin.finish q3 q12 true q11 false (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q3 q12 9 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                           (Nat.pow 19 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 8)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 6)))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 8)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.plus
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q37) 0 (@Tropic.checked q3 q12 _ 19 rfl rfl) q51 :) :);
                           have q55 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q53) q54 :); have q56 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q3 q9 q8 q55) :); have q57 := (Tropic.Lin.plus _ _ _ _
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Lin.ofGood _ _ _ x _ _ _ q13 q56) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (@Tropic.Lin.ofGood q3 q12 _ x _ _ _ q33 q34) :);
                           (Tropic.Lin.finish q3 q12 true x false (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q3 q12 4 x 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot
                              (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q57) 0 q58 q1 :)
                         exact Classical.byContradiction q60)
  have b : x ≤ (hnceil x : ℝˢ) ∧ (hnceil x : ℝˢ) ≤ x + 1 := by
    (suffices q0 : ∀ (x : ℝ), 0 ≤ x → x ≤ Nat.cast ⌈x⌉₊ ∧ Nat.cast ⌈x⌉₊ ≤ x + 1 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q25 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q23 := (fun
          (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :); have q22 := (fun
          (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
          have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (hnceil._proof_1 x) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hnceil x) _ (fun i => ⌈q2 (q7.run i)⌉₊) (@Transfer.Prog.models_empty q7.stage) q10 :);
          have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hnceil x)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hnceil x)) _ (fun i => Nat.cast ⌈q2
          (q7.run i)⌉₊) q9 q12 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hnceil x)) _ (fun i => Nat.cast ⌈q2 (q7.run i)⌉₊)
          (@Transfer.Prog.models_empty q7.stage) q12 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q9 (@Transfer.tr_std q7.stage ℝ 1) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℝ Real.instAdd x 1) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (x + 1) _ (fun i => q2 (q7.run i) + 1) q15 q17 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q18 :); have q21 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q14 q19) (fun (q20 : ShelfModel.Sample) => q0 _ (q8 q20)) :); (Transfer.doneBase q7.stage _ q21 :) :);
          (Transfer.dischargeProof _ _ _ x0 _ q6 q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q23 :)
        exact Transfer.doneClose _ _ q25); clear x hx x0; intro x x0); exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one x0).le⟩
  have y : 1 ≺ₐ[r.L.v] z.G.v := by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := fun (q1 : ¬Much (Scale.v r.L) 1 (Scale.v z.G)) => q1 (@strict z r a)
                                    exact Classical.byContradiction q2)
  have z : 1 ≺ₐ[r.L.v] x := by (set_option backward.isDefEq.respectTransparency false in
                                let q2 := z.toSettings
                                have q3 := And.right (And.right (And.right (Settings.gaps q2)))
                                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                let q6 := q2.bar
                                let q7 := Tropic.Step.one q5
                                have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q6 q7) (@Iff.refl _) (@And.left _ _ (And.right (Settings.gaps q2)))
                                have q9 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q6 q7 (And.left q3) (Tropic.Step.cmp_z _ _ _ _ q8)
                                let q13 := Tropic.Step.two q5
                                let q14 := Scale.v q2.G
                                have q15 := Chassis.C._proof_2 z.toChassis
                                have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                have q17 := Settings.g_small q2
                                let q18 := a.compiler.cold.A
                                let q19 := min q14 q18
                                let q20 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q14) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5 q14 q19))
                                                                   (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q19) fun h => Tropic.Op.sub q5 q19 x) (Tropic.fork q5 6 (fun h => Tropic.Op.sub q5 q18 q19) fun h => q18)) }
                                have q21 := Tropic.spot_intro q5 q20 3 (Tropic.Op.sub q5 q14 q19) 11 rfl rfl
                                have q22 := Tropic.Lin.radd _ _ _ _ q21 _ _ (Tropic.spot_intro q5 q20 4 q19 11 rfl rfl) _ _ (Tropic.spot_intro q5 q20 1 q14 11 rfl rfl) (Tropic.Op.subRow q5 q14 q19)
                                have q23 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q20 _ _ (@Tropic.spot_intro q5 q20 5 _ 11 rfl rfl) x _ (@Tropic.spot_intro q5 q20 2 x 11 rfl rfl) q19 _ (Tropic.spot_intro q5 q20 4 q19 11 rfl rfl)
                                  (@Tropic.Op.subRow q5 q19 x))
                                have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) _ q23
                                have q29 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzPlus q5 q20 _ (@Tropic.Lin.radd q5 q20 _ _ (@Tropic.spot_intro q5 q20 6 _ 11 rfl rfl) q19 _ (Tropic.spot_intro q5 q20 4 q19 11 rfl rfl) q18 _
                                  (Tropic.spot_intro q5 q20 7 q18 11 rfl rfl) (@Tropic.Op.subRow q5 q18 q19)) _ (@Tropic.Lin.radd q5 q20 _ _ (@Tropic.spot_intro q5 q20 5 _ 11 rfl rfl) x _ (Tropic.spot_intro q5 q20 2 x 11 rfl rfl) q19 _
                                  (Tropic.spot_intro q5 q20 4 q19 11 rfl rfl) (@Tropic.Op.subRow q5 q19 x)))
                                have q33 := fun (q31 : Tropic.Good q5 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q5 true true q18) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q18) (@Cold.pos _ _ _ _)
                                  (Tropic.Step.of_zero q5 q18 true q31)
                                have q40 := Tropic.spot_intro q5 q20 5 (Tropic.Op.sub q5 q19 x) 11 rfl rfl
                                have q41 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q19 x) hx)
                                have q49 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q19 x)) (Tropic.Op.eqSub q5 q19 x) hx
                                have q51 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.h) q14 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q3))
                                have q57 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v r.L) q14 q7) (@Iff.refl _) y
                                have q58 := Tropic.checked q5 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                                have q60 := fun (q1 : ¬Much (Scale.v r.L) 1 x) => have q11 := (fun (q10 : ¬Tropic.Cmp q5 (Scale.v r.L) x q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q10) :); have q37 := (fun (q30 : Tropic.Cmp q5 q13 q18 x) =>
                                  have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q20 2 x 11 rfl rfl) _ _ (Tropic.spot_intro q5 q20 0 q7 11 rfl rfl) (Classical.byContradiction q11) (Tropic.Step.cmp_link _ _ _ _ q30 q33)
                                  (Tropic.Mag.rootMark q5 (Scale.v r.L)) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q20 7 q18 11 rfl rfl) _ _ (Tropic.spot_intro q5 q20 2 x 11 rfl rfl) q30 q33 (Tropic.Mag.twoMark q5
                                  (Scale.v r.L)) :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q20 0 q7 11 rfl rfl) _ _ (Tropic.spot_intro q5 q20 7 q18 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@room z r a)) q9 _
                                  (Tropic.Mag.plus _ _ _ _ q34 _ q35) (@Tropic.checked q5 q20 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q36 :) :); have q38 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                  (Tropic.spot_intro q5 q20 2 x 11 rfl rfl) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ _ q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q38 :); have q45 := (fun (q28 : ¬Tropic.Cmp q5 q13 q18
                                  (Tropic.Op.sub q5 q18 q19)) => have q42 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q5 q20 6 _ 11 rfl rfl) q28 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 11 6))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q40 q41) :); (Tropic.Lin.finish q5 q20 true q18 true (Tropic.Pack.spot (Nat.pow 11 7))
                                  (Tropic.spot_intro q5 q20 7 q18 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 4)))
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 11 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
                                  (Tropic.Lin.plus _ _ _ _ _ q39 _ q43) 0 (@Tropic.checked q5 q20 _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q18) (@Cold.pos _ _ _ _)) :) :); have q47 := (fun
                                  (q27 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q14 q19)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q33 (Tropic.Op.minComp q5 q14 q18 q27) :);
                                  have q48 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q21 (Classical.byContradiction q47) :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 3)) q48 (Tropic.Pack.spot (Nat.pow 11 5))
                                  (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q40 q49) :); have q53 := (fun (q12 : ¬Tropic.Cmp q5 q13 q14 x) => have q25 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q20 2 x 11 rfl rfl) q12 :);
                                  have q26 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q14 _ q24) (Tropic.Pack.spot (Nat.pow 11 2)) q25 :); (Tropic.Lin.finish q5 q20 false q14 false (Tropic.Pack.spot (Nat.pow 11 1))
                                  (@Tropic.spot_intro q5 _ 1 q14 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                  (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2)))
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5))))
                                  (Tropic.Lin.plus _ _ _ _ _ q26 _ q50) 0 (@Tropic.checked q5 q20 _ 11 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q51) :) :); have q54 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q53)
                                  (Tropic.Step.cmp_z _ _ _ _ q51) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q20 2 x 11 rfl rfl) _ _ (Tropic.spot_intro q5 q20 0 q7 11 rfl rfl) (Classical.byContradiction q11) q54
                                  (Tropic.Mag.rootMark q5 (Scale.v r.L)) :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q20 1 q14 11 rfl rfl) _ _ (Tropic.spot_intro q5 q20 2 x 11 rfl rfl) (Classical.byContradiction q53)
                                  (Tropic.Step.cmp_z _ _ _ _ q51) (Tropic.Mag.twoMark q5 (Scale.v r.L)) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q20 0 q7 11 rfl rfl) _ _
                                  (Tropic.spot_intro q5 q20 1 q14 11 rfl rfl) q57 q9 _ (Tropic.Mag.plus _ _ _ _ q55 _ q56) q58 :); (Tropic.Mag.finish _ _ q59 :)
                                exact Classical.byContradiction q60)
  have w : 0 < (hnceil x : ℝˢ) := by (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1
                                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                      have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 x (hnatCast (hnceil x))) (Tropic.fork q4 1 (fun h => hnatCast (hnceil x)) fun h => x) }) 1 (hnatCast
                                        (hnceil x)) 7 rfl rfl
                                      have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 x (hnatCast (hnceil x))) (Tropic.fork q4 1 (fun h => hnatCast (hnceil x)) fun h => x) }) 0
                                        (Tropic.Op.sub q4 x (hnatCast (hnceil x))) 7 rfl rfl
                                      have q9 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 x (hnatCast (hnceil x)))) (Tropic.Op.leSub q4 x (hnatCast (hnceil x))) (@And.left _ _ b)
                                      have q11 := Tropic.Lin.ofZero _ _ true x _ (@Tropic.Lin.radd q4 _ _ _ q8 _ _ q6 x _ (@Tropic.spot_intro q4 _ 2 x 7 rfl rfl) (@Tropic.Op.subRow q4 x _))
                                      have q13 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v r.L) x (Tropic.Step.one q4)) (Iff.refl (¬Grow (Scale.v r.L) x 1)) z
                                      have q15 := fun (q12 : Tropic.Good q4 true true x) => Tropic.Step.cmp_z _ _ _ _ q13 (Tropic.Step.sign_zero q4 x x0 q12)
                                      have q16 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 x (hnatCast (hnceil x))) (Tropic.fork q4 1 (fun h => hnatCast (hnceil x)) fun h => x) }) 2 x 7 rfl rfl
                                      have q17 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 x (hnatCast (hnceil x))) (Tropic.fork q4 1 (fun h => hnatCast (hnceil x)) fun h => x) }) (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 7 2))) 1))) 7 rfl rfl
                                      have q19 := fun (q1 : @Not (@LT.lt (Hy ℝ) _ 0 (hnatCast (hnceil x)))) => have q5 := (fun (q2 : ¬Tropic.Good q4 true true (hnatCast (hnceil x))) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ _) q2) :);
                                        have q7 := (Tropic.Lin.ofGood _ _ _ x _ _ _ q6 (Classical.byContradiction q5) :); have q10 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q7 (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofGood _ _ _ x _ _ _ q8 q9) :);
                                        (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 x (hnatCast (hnceil x))) (Tropic.fork q4 1 (fun h => hnatCast (hnceil x)) fun h => x) }) true x true
                                           (Tropic.Pack.spot (Nat.pow 7 2)) q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Lin.plus _ _ _ _ _ q11 _ q10) 0 q17 q15 :)
                                      exact Classical.byContradiction q19)
  have w' : 0 < hnceil x := by (suffices q0 : ∀ (x11 : ℝ), (@LT.lt ℝ _ 0 (Nat.cast ⌈x11⌉₊)) → @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) ⌈x11⌉₊ from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q23 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q21 := (fun
                                     (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                     have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (hnceil._proof_1 x) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hnceil x) _ (fun i => ⌈q2 i⌉₊)
                                     (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hnceil x)) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                     (fixed ℝ) _ (hnatCast (hnceil x)) _ (fun i => Nat.cast ⌈q2 i⌉₊) q4 q8 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q9 :); have q20 := (fun (q11 : Reidx q1)
                                     (q12 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast ⌈q2 (q11.run i)⌉₊)) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q11.stage)
                                     (@Transfer.tr_std q11.stage ℕ 0) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :);
                                     have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (hnceil._proof_1 x) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hnceil x) _ (fun i => ⌈q2 (q11.run i)⌉₊) q13 q15 :);
                                     have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q16 :); have q19 := (Transfer.finish _ _ q17 (fun (q18 : ShelfModel.Sample) => q0 _ (q12 q18)) :);
                                     (Transfer.doneBase q11.stage _ q19 :) :); (Transfer.dischargeProof _ _ _ w _ q10 q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q21 :)
                                   exact Transfer.doneClose _ _ q23); clear x hx x0 b z w; intro x w); exact_mod_cast w
  refine ⟨w',?_,?_,?_⟩ <;> (first
                            | (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1
                               let q2 : (Hy ℝ) := hnatCast (hnceil x)
                               let q3 := qi1.toSettings
                               have q4 := And.right (And.right (And.right (Settings.gaps q3)))
                               have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                               let q7 := q3.bar
                               let q8 := Tropic.Step.one q6
                               have q9 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q3.u) q7 q8) (@Iff.refl _) (@And.left _ _ (And.right (Settings.gaps q3)))
                               have q10 := Tropic.Step.cmp_link q6 (Scale.v q3.r) q7 q8 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q9)
                               have q15 := fun (q13 : Tropic.Good q6 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q2) w (Tropic.Step.of_zero q6 q2 true q13)
                               have q16 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => x) (Tropic.fork q6 2 (fun h => q2) fun h => Tropic.Op.sub q6 x q2) }) 2 q2 7 rfl rfl
                               have q17 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => x) (Tropic.fork q6 2 (fun h => q2) fun h => Tropic.Op.sub q6 x q2) }) 0 q8 7 rfl rfl
                               have q20 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => x) (Tropic.fork q6 2 (fun h => q2) fun h => Tropic.Op.sub q6 x q2) }) 3
                                 (Tropic.Op.sub q6 x q2) 7 rfl rfl
                               have q21 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 x q2)) (Tropic.Op.leSub q6 x q2) (@And.left _ _ b)
                               have q25 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v r.L) x q8) (Iff.refl (¬Grow (Scale.v r.L) x 1)) z
                               have q27 := fun (q24 : Tropic.Good q6 true true x) => Tropic.Step.cmp_z _ _ _ _ q25 (Tropic.Step.sign_zero q6 x x0 q24)
                               have q29 := fun (q19 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) x q2) => have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q16 q19)
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ x _ _ _ q20 q21) :); have q23 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ x _ (@Tropic.Lin.radd q6 _ _ _
                                 (@Tropic.spot_intro q6 _ 3 _ 7 rfl rfl) q2 _ q16 x _ (@Tropic.spot_intro q6 _ 1 x 7 rfl rfl) (@Tropic.Op.subRow q6 x q2))) _ q22 :);
                                 (Tropic.Lin.finish q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => x) (Tropic.fork q6 2 (fun h => q2) fun h => Tropic.Op.sub q6 x q2) }) true x true (Tropic.Pack.spot
                                    (Nat.pow 7 1)) (@Tropic.spot_intro q6 _ 1 x 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q23 0
                                    (@Tropic.checked q6 _ _ 7 rfl rfl) q27 :)
                               have q30 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 x 7 rfl rfl) _ _ q16 (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.twoMark q6 (Scale.v r.L))
                               have q31 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => x) (Tropic.fork q6 2 (fun h => q2) fun h => Tropic.Op.sub q6 x q2) }) 1 x 7 rfl rfl
                               have q32 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => x) (Tropic.fork q6 2 (fun h => q2) fun h => Tropic.Op.sub q6 x q2) }) (Tropic.Pack.plus
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                               have q34 := fun (q1 : ¬Much (Scale.v r.L) 1 q2) => have q12 := (fun (q11 : ¬Tropic.Cmp q6 (Scale.v r.L) q2 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q11) :); have q18 := (Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ q17
                                 (Classical.byContradiction q12) q15 (Tropic.Mag.rootMark q6 (Scale.v r.L)) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ q31 q25 q10 _ (Tropic.Mag.plus _ _ _ _ q18 _ q30) q32 :);
                                 (Tropic.Mag.finish _ _ q33 :)
                               exact Classical.byContradiction q34)
                            | (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1
                               let q2 := qi1.toSettings
                               let q3 := q2.G
                               let q4 : (Hy ℝ) := hnatCast (hnceil x)
                               have q5 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                               have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                               let q8 := q2.bar
                               let q9 := Tropic.Step.one q7
                               have q10 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q8 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                               have q11 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q8 q9 (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q10)
                               have q12 := Chassis.C._proof_2 qi1.toChassis
                               have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               have q14 := Settings.g_small q2
                               let q15 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q4) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 (Scale.v q3))
                                                                  (Tropic.fork q7 3 (fun h => Scale.v q3) fun h => x))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => x + 1) fun h => Tropic.Op.sub q7 q4 (x + 1)) (Tropic.fork q7 7 (fun h =>
                                 Tropic.Op.sub q7 (Scale.v q3) (min (Scale.v q3) a.compiler.cold.A)) (Tropic.fork q7 8 (fun h => min (Scale.v q3) a.compiler.cold.A) fun h => Tropic.Op.sub q7 (min (Scale.v q3) a.compiler.cold.A) x))) }
                               have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q15 0 q9 11 rfl rfl)
                               have q17 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q15 2 _ 11 rfl rfl) (@Tropic.Mag.rootMark q7 _)
                               have q18 := Tropic.Mag.ofUnit q7 q15 (Scale.v q3) (Tropic.Pack.spot (Nat.pow 11 0)) q16
                               have q19 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.h) (Scale.v q3) q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q5))
                               let q20 := Tropic.Step.two q7
                               have q21 := Tropic.spot_intro q7 q15 3 (Scale.v q3) 11 rfl rfl
                               have q22 := Tropic.spot_intro q7 q15 2 (Tropic.Step.cost q7 (Scale.v q3)) 11 rfl rfl
                               have q23 := Tropic.Mag.weak _ _ _ q20 _ _ q21 _ _ q22 (Tropic.Step.cost_lb q7 (Scale.v q3)) (Tropic.Step.cmp_z _ _ _ _ q19) (Tropic.Mag.twoMark q7 (Scale.v q3))
                               have q25 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzPlus q7 q15 _ (@Tropic.Lin.radd q7 q15 x _ (Tropic.spot_intro q7 q15 4 x 11 rfl rfl) q9 _ (Tropic.spot_intro q7 q15 0 q9 11 rfl rfl) _ _
                                 (@Tropic.spot_intro q7 q15 5 _ 11 rfl rfl) rfl) _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 6 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 5 _ 11 rfl rfl) q4 _
                                 (Tropic.spot_intro q7 q15 1 q4 11 rfl rfl) (@Tropic.Op.subRow q7 q4 _)))
                               have q29 := fun (q27 : Tropic.Good q7 false false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q7 true true q4) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q4) w (Tropic.Step.of_zero q7 q4 true q27)
                               have q36 := Tropic.spot_intro q7 q15 6 (Tropic.Op.sub q7 q4 (x + 1)) 11 rfl rfl
                               have q37 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q4 (x + 1))) (Tropic.Op.leSub q7 q4 (x + 1)) (@And.right _ _ b)
                               have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 7 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 8 _ 11 rfl rfl) _ _ q21
                                 (@Tropic.Op.subRow q7 _ _))) _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 9 _ 11 rfl rfl) x _ (Tropic.spot_intro q7 q15 4 x 11 rfl rfl) _ _
                                 (@Tropic.spot_intro q7 q15 8 _ 11 rfl rfl) (@Tropic.Op.subRow q7 _ x)))
                               have q45 := Tropic.spot_intro q7 q15 9 (Tropic.Op.sub q7 (min (Scale.v q3) a.compiler.cold.A) x) 11 rfl rfl
                               have q46 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ x) hx)
                               have q47 := Tropic.Lin.ofGood _ _ true x false _ _ (@Tropic.spot_intro q7 q15 7 _ 11 rfl rfl) (@Tropic.Op.minX q7 _ _)
                               have q48 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 7)) q47 (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Lin.ofGood _ _ _ x _ _ _ q45 q46)
                               have q50 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v r.L) x q9) (Iff.refl (¬Grow (Scale.v r.L) x 1)) z
                               have q52 := fun (q49 : Tropic.Good q7 true true x) => Tropic.Step.cmp_z _ _ _ _ q50 (Tropic.Step.sign_zero q7 x x0 q49)
                               have q54 := fun (q42 : ¬Tropic.Promo q7 true x (Scale.v q3)) => have q44 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true x _ q43) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
                                 (@Tropic.Lin.ofNotPromo q7 q15 x _ _ _ q21 q42) :); (Tropic.Lin.finish q7 q15 true x true (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q7 q15 4 x 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 8)))
                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9))
                                                                                        (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))
                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 9)))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q48) 0
                                                                                        (@Tropic.checked q7 q15 _ 11 rfl rfl) q52 :)
                               have q55 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q54)
                               have q56 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q7 q15 4 x 11 rfl rfl) _ _ q21 q55 (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.twoMark q7 (Scale.v q3))
                               have q59 := Tropic.checked q7 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))))) 11 rfl rfl
                               have q61 := fun (q1 : ¬Scale.Mod q3 q4) => have q32 := (fun (q26 : Tropic.Cmp q7 q20 q4 q9) => have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 1 q4 11 rfl rfl) _ _
                                 (Tropic.spot_intro q7 q15 0 q9 11 rfl rfl) q26 q29 (Tropic.Mag.twoMark q7 (Scale.v q3)) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q15 0 q9 11 rfl rfl) _ _
                                 (Tropic.spot_intro q7 q15 1 q4 11 rfl rfl) q1 q11 _ q30 (@Tropic.checked q7 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q31 :) :); have q33 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                 (Tropic.spot_intro q7 q15 0 q9 11 rfl rfl) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q33 :); have q40 := (fun (q24 : ¬Tropic.Cmp q7 q20 q4 x) =>
                                 have q35 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q15 4 x 11 rfl rfl) q24 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q35
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q36 q37) :); (Tropic.Lin.finish q7 q15 true q4 true (Tropic.Pack.spot (Nat.pow 11 1))
                                 (Tropic.spot_intro q7 q15 1 q4 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 0)))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))))
                                 (Tropic.Lin.plus _ _ _ _ _ q34 _ q38) 0 (@Tropic.checked q7 q15 _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q4) w) :) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _
                                 (Tropic.spot_intro q7 q15 1 q4 11 rfl rfl) _ _ (Tropic.spot_intro q7 q15 4 x 11 rfl rfl) (Classical.byContradiction q40) q29 (Tropic.Mag.twoMark q7 (Scale.v q3)) :);
                                 have q57 := (Tropic.Mag.plus _ _ _ _ q23 _ (Tropic.Mag.plus _ _ _ _ q41 _ q56) :); have q58 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q18 _ q17) _ q57 :);
                                 have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q15 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q7 q15 1 q4 11 rfl rfl) q1 q11 _ q58 q59 :); (Tropic.Mag.finish _ _ q60 :)
                               exact Classical.byContradiction q61)
                            | (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1
                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               let q3 : (Hy ℝ) := hnatCast (hnceil x)
                               let q4 := qi1.toSettings
                               have q5 := Chassis.C._proof_2 qi1.toChassis
                               have q6 := Settings.g_small q4
                               let q7 := a.compiler.cold.A
                               have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                               let q11 := Tropic.Step.zero q10
                               have q13 := fun (q8 : Tropic.Good q10 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q10 true true q7) (Tropic.Op.ltNot q10 q11 q7) (@Cold.pos _ _ _ _) (Tropic.Step.of_zero q10 q7 true q8)
                               let q15 := Tropic.Step.two q10
                               let q16 := Tropic.Step.one q10
                               let q17 : (Tropic.Basis q10) := { base := 11, env := Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q7) fun h => q3) (Tropic.fork q10 2 (fun h => x) fun h => q16)) (Tropic.fork q10 5
                                 (Tropic.fork q10 4 (fun h => x + 1) fun h => Tropic.Op.sub q10 q3 (x + 1)) (Tropic.fork q10 6 (fun h => Tropic.Op.sub q10 q7 (min (Scale.v q4.G) q7)) (Tropic.fork q10 7 (fun h => min (Scale.v q4.G) q7)
                                 fun h => Tropic.Op.sub q10 (min (Scale.v q4.G) q7) x))) }
                               have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q17 2 x 11 rfl rfl) _ _ (Tropic.spot_intro q10 q17 3 q16 11 rfl rfl) _ _ (Tropic.spot_intro q10 q17 4 (x + 1) 11 rfl rfl) (@Eq.refl (Hy ℝ) (x + 1))
                               have q19 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q10 q17 5 _ 11 rfl rfl) _ _ (Tropic.spot_intro q10 q17 4 (x + 1) 11 rfl rfl) _ _ (Tropic.spot_intro q10 q17 1 q3 11 rfl rfl) (Tropic.Op.subRow q10 q3
                                 (x + 1))
                               have q20 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
                               have q22 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q4)))
                               let q23 := q4.bar
                               have q24 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q4.u) q23 q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q4)))
                               have q25 := Tropic.Step.cmp_link q10 (Scale.v q4.r) q23 q16 (And.left q22) (Tropic.Step.cmp_z _ _ _ _ q24)
                               have q26 := Tropic.Mag.strong _ _ q15 _ _ _ (Tropic.spot_intro q10 q17 3 q16 11 rfl rfl) _ _ (Tropic.spot_intro q10 q17 0 q7 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@room qi1 r a)) q25
                               have q29 := fun (q27 : Tropic.Good q10 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q10 true true q3) (Tropic.Op.ltNot q10 q11 q3) w (Tropic.Step.of_zero q10 q3 true q27)
                               have q36 := Tropic.spot_intro q10 q17 5 (Tropic.Op.sub q10 q3 (x + 1)) 11 rfl rfl
                               have q37 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q3 (x + 1))) (Tropic.Op.leSub q10 q3 (x + 1)) (@And.right _ _ b)
                               have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q17 _ (@Tropic.Lin.radd q10 q17 _ _ (@Tropic.spot_intro q10 q17 6 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q10 q17 7 _ 11 rfl rfl) q7 _
                                 (Tropic.spot_intro q10 q17 0 q7 11 rfl rfl) (@Tropic.Op.subRow q10 q7 _))) _ (@Tropic.Lin.rzNeg q10 q17 _ (@Tropic.Lin.radd q10 q17 _ _ (@Tropic.spot_intro q10 q17 8 _ 11 rfl rfl) x _
                                 (Tropic.spot_intro q10 q17 2 x 11 rfl rfl) _ _ (@Tropic.spot_intro q10 q17 7 _ 11 rfl rfl) (@Tropic.Op.subRow q10 _ x)))
                               have q46 := Tropic.spot_intro q10 q17 8 (Tropic.Op.sub q10 (min (Scale.v q4.G) q7) x) 11 rfl rfl
                               have q47 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q10 _ x) hx)
                               have q48 := Tropic.Lin.ofGood _ _ true x false _ _ (@Tropic.spot_intro q10 q17 6 _ 11 rfl rfl) (@Tropic.Op.minY q10 _ q7)
                               have q49 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 6)) q48 (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Lin.ofGood _ _ _ x _ _ _ q46 q47)
                               have q51 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v r.L) x q16) (Iff.refl (¬Grow (Scale.v r.L) x 1)) z
                               have q53 := fun (q50 : Tropic.Good q10 true true x) => Tropic.Step.cmp_z _ _ _ _ q51 (Tropic.Step.sign_zero q10 x x0 q50)
                               have q55 := fun (q42 : ¬Tropic.Cmp q10 q15 x q7) => have q44 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q17 0 q7 11 rfl rfl) q42 :); have q45 := (Tropic.Lin.plus _ _ _ _ _
                                 (Tropic.Lin.ofZero _ _ true x _ q43) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q44 :);
                                 (Tropic.Lin.finish q10 q17 true x true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q10 q17 2 x 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 8)))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q49) 0 (@Tropic.checked q10 q17 _ 11 rfl rfl) q53 :)
                               have q56 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q17 2 x 11 rfl rfl) _ _ (Tropic.spot_intro q10 q17 0 q7 11 rfl rfl) (Classical.byContradiction q55) (Tropic.Step.cmp_z _ _ _ _ q51)
                                 (Tropic.Mag.rootMark q10 q15)
                               have q57 := Tropic.checked q10 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
                               have q59 := fun (q1 : ¬Grow 2 q3 q7) => have q32 := (fun (q21 : Tropic.Cmp q10 q15 q3 q16) => have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q17 1 q3 11 rfl rfl) _ _
                                 (Tropic.spot_intro q10 q17 3 q16 11 rfl rfl) q21 q29 (Tropic.Mag.rootMark q10 q15) :); have q31 := (Tropic.Mag.forceOut _ _ _ q15 _ _ (Tropic.spot_intro q10 q17 0 q7 11 rfl rfl) _ _
                                 (Tropic.spot_intro q10 q17 1 q3 11 rfl rfl) q1 q13 _ (Tropic.Mag.plus _ _ _ _ q26 _ q30) (@Tropic.checked q10 q17 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q31 :) :);
                                 have q33 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q17 3 q16 11 rfl rfl) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 11 3))) q33 :); have q40 := (fun (q14 : ¬Tropic.Cmp q10 q15 q3 x) => have q35 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q17 2 x 11 rfl rfl) q14 :);
                                 have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q35 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q36 q37) :);
                                 (Tropic.Lin.finish q10 q17 true q3 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q10 _ 1 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
                                 (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q38) 0 (@Tropic.checked q10 q17 _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q10 q11 q3) w) :) :);
                                 have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q17 1 q3 11 rfl rfl) _ _ (Tropic.spot_intro q10 q17 2 x 11 rfl rfl) (Classical.byContradiction q40) q29 (Tropic.Mag.rootMark q10 q15) :);
                                 have q58 := (Tropic.Mag.forceOut _ _ _ q15 _ _ (Tropic.spot_intro q10 q17 0 q7 11 rfl rfl) _ _ (Tropic.spot_intro q10 q17 1 q3 11 rfl rfl) q1 q13 _ (Tropic.Mag.plus _ _ _ _ q41 _ q56) q57 :);
                                 (Tropic.Mag.finish _ _ q58 :)
                               exact Classical.byContradiction q59))

abbrev shoot : Shoot (r := a.reel) a.compiler.cold where
  low := a.low
  thin := a.thin
  n := a.duration.choose
  npos := a.duration.choose_spec.1
  long := a.duration.choose_spec.2.1
  mod := a.duration.choose_spec.2.2.1
  short := a.duration.choose_spec.2.2.2
  start := a.compiler.cold.stamp (r := a.reel) a.grant
  nonneg := mul_nonneg a.compiler.cold.pos.le (Nat.cast_nonneg _)
  start_ok := by unfold Cold.stamp; rw [← std_natCast]; (set_option backward.isDefEq.respectTransparency false in
                                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                         have q3 := Chassis.C._proof_2 z.toChassis
                                                         have q4 := Settings.g_small z.toSettings
                                                         let q5 := a.compiler.cold.A
                                                         let q6 := q5 * std (Nat.cast (grant a))
                                                         have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                         let q11 := Tropic.Step.two q9
                                                         have q13 := Tropic.spot_intro q9 ({ base := 9, env := Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q5) fun h => q6) (Tropic.fork q9 2 (fun h => Tropic.Step.one q9) fun h => std
                                                           (Nat.cast (grant a))) }) 2 (Tropic.Step.one q9) 9 rfl rfl
                                                         have q14 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q13)
                                                         have q21 := Tropic.spot_intro q9 ({ base := 9, env := Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q5) fun h => q6) (Tropic.fork q9 2 (fun h => Tropic.Step.one q9) fun h => std
                                                           (Nat.cast (grant a))) }) 0 q5 9 rfl rfl
                                                         have q22 := Tropic.spot_intro q9 ({ base := 9, env := Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q5) fun h => q6) (Tropic.fork q9 2 (fun h => Tropic.Step.one q9) fun h => std
                                                           (Nat.cast (grant a))) }) 1 q6 9 rfl rfl
                                                         have q23 := Tropic.checked q9 ({ base := 9, env := Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q5) fun h => q6) (Tropic.fork q9 2 (fun h => Tropic.Step.one q9) fun h => std (Nat.cast
                                                           (grant a))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))))) 9 rfl rfl
                                                         have q25 := fun (q1 : ¬Grow 2 q6 q5) => have q12 := (fun (q7 : Tropic.Good q9 false false q5) => have q10 := (Tropic.Step.prod_left q9 q5 (std (Nat.cast (grant a))) q6 rfl q7 :);
                                                           (Tropic.Step.cmp_z q9 q11 q6 q5 q1 q10 :) :); have q17 := (fun (q15 : Tropic.Good q9 false false (std (Nat.cast (grant a)))) => have q16 := (Tropic.Step.prod_right q9 q5 (std
                                                           (Nat.cast (grant a))) q6 rfl q15 :); (Tropic.Step.cmp_z q9 q11 q6 q5 q1 q16 :) :); have q18 := (Tropic.Mag.weak _ _ _ q11 _ _ (@Tropic.spot_intro q9 _ 3 _ 9 rfl rfl) _ _ q13
                                                           (@And.left _ _ (@trop_std _)) q17 (Tropic.Mag.rootMark q9 q11) :); have q19 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q11 _ (@Tropic.Mag.ofMul q9 _ q5 _
                                                           (@Tropic.spot_intro q9 _ 0 q5 9 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 3 _ 9 rfl rfl) q6 _ (@Tropic.spot_intro q9 _ 1 q6 9 rfl rfl) rfl
                                                           (@Tropic.Step.cmp_z q9 q11 q6 q5 q1))) _ q18 :); have q20 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q11 _ q14) _ q19 :);
                                                           have q24 := (Tropic.Mag.forceOut _ _ _ q11 _ _ q21 _ _ q22 q1 q12 _ q20 q23 :); (Tropic.Mag.finish _ _ q24 :)
                                                         exact Classical.byContradiction q25)
  num := a.funds.top
  den := a.funds.den
  unit := z.unit
  pos := a.pos
  width := a.width

theorem fix_B : a.shoot.tune.Fix z.B r.drop.B := a.shoot.tune.fix_res (by (set_option backward.isDefEq.respectTransparency false in
                                                                           let q2 := z.toSettings
                                                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                           let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                           let q5 := Tropic.Step.two q4
                                                                           have q6 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Scale.v q2.G) (Tropic.Step.one q4)) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                                                                           have q7 := Tropic.Step.cmp_link q4 (Scale.v q2.sharp) (Scale.v q2.G) (Tropic.Step.one q4) (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                                           have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v q2.h)
                                                                                                                fun h => Tropic.Step.cost q4 (Scale.v q2.h))) (Tropic.fork q4 3 (fun h => Scale.v (reel a).L) (Tropic.fork q4 4 (fun h =>
                                                                             Tropic.Step.cost q4 (Scale.v (reel a).L)) fun h => q2.bar)) }) 2 (Tropic.Step.cost q4 (Scale.v q2.h)) 7 rfl rfl
                                                                           have q9 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v q2.r) (Scale.v q2.h)) (Scale.v (reel a).L))
                                                                           have q10 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q9)
                                                                           have q11 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.r) (Scale.v q2.h) (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                                                           have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v q2.h)
                                                                                                                 fun h => Tropic.Step.cost q4 (Scale.v q2.h))) (Tropic.fork q4 3 (fun h => Scale.v (reel a).L) (Tropic.fork q4 4 (fun h =>
                                                                             Tropic.Step.cost q4 (Scale.v (reel a).L)) fun h => q2.bar)) }) 1 (Scale.v q2.h) 7 rfl rfl
                                                                           have q13 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v q2.r) (Scale.v q2.h)) (Scale.v (reel a).L))
                                                                           have q14 := Tropic.Mag.weak _ _ _ q5 _ _ q12 _ _ q8 (Tropic.Step.cost_lb q4 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q11) q13
                                                                           have q15 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q8 q10) _ q14
                                                                           have q16 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl))) _ q15
                                                                           have q17 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                             (@And.right _ _ (@Settings.on_h q2))) q7 _ q16 (@Tropic.checked q4 _ _ 7 rfl rfl)
                                                                           have q18 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v q2.h)
                                                                                                                 fun h => Tropic.Step.cost q4 (Scale.v q2.h))) (Tropic.fork q4 3 (fun h => Scale.v (reel a).L) (Tropic.fork q4 4 (fun h =>
                                                                             Tropic.Step.cost q4 (Scale.v (reel a).L)) fun h => q2.bar)) }) 3 (Scale.v (reel a).L) 7 rfl rfl
                                                                           have q19 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v q2.h)
                                                                                                                 fun h => Tropic.Step.cost q4 (Scale.v q2.h))) (Tropic.fork q4 3 (fun h => Scale.v (reel a).L) (Tropic.fork q4 4 (fun h =>
                                                                             Tropic.Step.cost q4 (Scale.v (reel a).L)) fun h => q2.bar)) }) 4 (Tropic.Step.cost q4 (Scale.v (reel a).L)) 7 rfl rfl
                                                                           have q20 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.h) (Scale.v (reel a).L) (Tropic.Step.one q4)) (@Iff.refl _) (@Scope.bigger z.toParams r)
                                                                           have q21 := Tropic.Mag.weak _ _ _ q5 _ _ q18 _ _ q19 (Tropic.Step.cost_lb q4 (Scale.v (reel a).L)) (Tropic.Step.cmp_z _ _ _ _ q20) q13
                                                                           have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ q9)) _ q21
                                                                           have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl))) _ q22
                                                                           have q24 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v q2.h)
                                                                                                                 fun h => Tropic.Step.cost q4 (Scale.v q2.h))) (Tropic.fork q4 3 (fun h => Scale.v (reel a).L) (Tropic.fork q4 4 (fun h =>
                                                                             Tropic.Step.cost q4 (Scale.v (reel a).L)) fun h => q2.bar)) }) 0 (Tropic.Step.one q4) 7 rfl rfl
                                                                           have q25 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v q2.h)
                                                                                                              fun h => Tropic.Step.cost q4 (Scale.v q2.h))) (Tropic.fork q4 3 (fun h => Scale.v (reel a).L) (Tropic.fork q4 4 (fun h =>
                                                                             Tropic.Step.cost q4 (Scale.v (reel a).L)) fun h => q2.bar)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap
                                                                             (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4)))
                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))))) 7 rfl rfl
                                                                           have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q18 q20 q7 _ q23 q25
                                                                           have q27 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.u) q2.bar (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                                                           have q28 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 5 _ 7 rfl rfl) _ _ q24 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q27)
                                                                             (@Tropic.Mag.leftMark q4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q9))
                                                                           have q31 := fun (q1 : ¬Scale.Mod (reel a).L q2.bar) => have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ (@Tropic.spot_intro q4 _ 5 _ 7 rfl rfl) q1 q7 _ q28
                                                                             (@Tropic.checked q4 _ _ 7 rfl rfl) :); have q30 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q17 q26) q29 :); (Tropic.Mag.finish _ _ q30 :)
                                                                           exact Classical.byContradiction q31))

include a in theorem moderate : r.L.Mod z.Q.δ.val := by
  have h : z.Q.δ.val ≺ₐ[z.h.v] 1 := a.discount
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toSettings
   have q3 := Settings.g_small q2
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q5 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   have q8 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q2.bar (Tropic.Step.one q7)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
   have q9 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q2.bar (Tropic.Step.one q7) (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q8)
   have q10 := Tropic.spot_intro q7 ({ base := 5, env := Tropic.fork q7 0 (fun h => Tropic.Step.one q7) fun h => Scale.R.val (Chassis.Q z.toChassis).δ }) 0 (Tropic.Step.one q7) 5 rfl rfl
   have q11 := Tropic.spot_intro q7 ({ base := 5, env := Tropic.fork q7 0 (fun h => Tropic.Step.one q7) fun h => Scale.R.val (Chassis.Q z.toChassis).δ }) 1 (Scale.R.val (Chassis.Q z.toChassis).δ) 5 rfl rfl
   have q13 := Tropic.checked q7 ({ base := 5, env := Tropic.fork q7 0 (fun h => Tropic.Step.one q7) fun h => Scale.R.val (Chassis.Q z.toChassis).δ }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
   have q15 := fun (q1 : ¬Scale.Mod r.L (Scale.R.val (Chassis.Q z.toChassis).δ)) => have q12 := (Tropic.Mag.strong _ _ (Scale.v r.L) _ _ _ q11 _ _ q10 (@Iff.mp _ _ (@Iff.refl _) h) (@Tropic.Step.cmp_z q7 _ _ _ q1) :);
     have q14 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q11 q1 q9 _ q12 q13 :); (Tropic.Mag.finish _ _ q14 :)
   exact Classical.byContradiction q15)

abbrev b : Booth where
  G := z.G
  L := r.L
  le := r.le
  K := z.sigX
  P := hPrimes
  labels := z.primes
  light := inferInstanceAs (r.drop.G.Light r.drop.primes)
  D := 2 * z.B
  d := 2 * r.drop.B
  approx := a.shoot.tune.fix2.mul a.fix_B
  Q := z.Q
  pair := a.compiler
  tape := a.reel.tape
  floor := letI := a.pages; z.ht_den
  discount := a.moderate
  shoot := a.shoot

theorem discount_low : a.b.gauge.δ.val ≺ₐ[z.h.v] 1 := by
  have h : z.Q.δ.val ≺ₐ[z.h.v] 1 := a.discount
  change (max (r.L.res z.Q.δ.val) (r.L.res r.L.v)⁻¹).val ≺ₐ[z.h.v] 1
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toSettings
   let q3 := Scale.v q2.h
   have q4 := Settings.g_small q2
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q6 := Scale.R.val (Chassis.Q z.toChassis).δ
   let q7 := Scale.res r.L q6
   let q8 := Scale.v r.L
   let q9 := Scale.res r.L q8
   have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
   let q13 := Tropic.Step.one q12
   have q14 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q15 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q2.u) q2.bar q13) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
   have q16 := Tropic.Step.cmp_link q12 (Scale.v q2.r) q2.bar q13 (And.left q14) (Tropic.Step.cmp_z _ _ _ _ q15)
   have q17 := @Iff.mp _ (¬Tropic.Cmp q12 q3 q8 q13) (@Iff.refl _) (@Scope.bigger z.toParams r)
   let q18 := Tropic.Step.two q12
   let q19 := Scale.R.val q9
   let q20 := q8 - q19
   let q21 := Tropic.Op.sub q12 2 q8
   let q22 := q19⁻¹
   let q23 := Scale.R.val q7
   let q24 := max q23 (Scale.R.val q9⁻¹)
   let q25 := Tropic.Op.sub q12 q24 q22
   let q26 : (Tropic.Basis q12) := { base := 15, env := Tropic.fork q12 6 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q20) (Tropic.fork q12 1 (fun h => q13) fun h => q8)) (Tropic.fork q12 4 (Tropic.fork q12 3 (fun h => q21) fun h =>
                                       Tropic.Step.cost q12 q8) (Tropic.fork q12 5 (fun h => 2) fun h => q19))) (Tropic.fork q12 9 (Tropic.fork q12 7 (fun h => q22) (Tropic.fork q12 8 (fun h => q24) fun h => q25)) (Tropic.fork q12 11
     (Tropic.fork q12 10 (fun h => Tropic.Op.sub q12 q24 q23) fun h => q23) (Tropic.fork q12 12 (fun h => q6) fun h => q6 - q23))) }
   have q27 := Tropic.spot_intro q12 q26 4 (Tropic.Step.cost q12 q8) 15 rfl rfl
   have q28 := Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q12 q26 2 q8 15 rfl rfl) _ _ q27 (Tropic.Step.cost_lb q12 q8) (Tropic.Step.cmp_z _ _ _ _ q17) (Tropic.Mag.twoMark q12 q8)
   have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q12 _ q8 q8 _ (@Tropic.spot_intro q12 _ 4 _ 15 rfl rfl) (@Tropic.Mag.rootMark q12 q8)) _ q28
   have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 _ q8 _ (@Tropic.Mag.ofOne q12 _ _ (@Tropic.spot_intro q12 _ 1 q13 15 rfl rfl))) _ q29
   have q32 := fun (q10 : ¬Tropic.Cmp q12 q8 q8 q13) => have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 _ 1 q13 15 rfl rfl) _ _ (@Tropic.spot_intro q12 _ 2 q8 15 rfl rfl) q10 q16 _ q30
     (@Tropic.checked q12 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q31 :)
   have q33 := Tropic.Op.impApp _ _ (@Scale.res_approx r.L q8) (Classical.byContradiction q32)
   have q34 := @Iff.mp _ (¬Tropic.Cmp q12 q8 q13 q20) (@Iff.refl _) q33
   have q36 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q26 5 2 15 rfl rfl) _ _ (Tropic.spot_intro q12 q26 1 q13 15 rfl rfl) _ _ (Tropic.Op.castRow q12 2)
   have q37 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.rzPlus q12 q26 _ (@Tropic.Lin.radd q12 q26 q20 _ (@Tropic.spot_intro q12 q26 0 q20 15 rfl rfl) q19 _ (@Tropic.spot_intro q12 q26 6 q19 15 rfl rfl) q8 _
     (Tropic.spot_intro q12 q26 2 q8 15 rfl rfl) (@Tropic.Op.subRow q12 q8 q19)) _ (@Tropic.Lin.radd q12 q26 q21 _ (Tropic.spot_intro q12 q26 3 q21 15 rfl rfl) q8 _ (Tropic.spot_intro q12 q26 2 q8 15 rfl rfl) _ _
     (Tropic.spot_intro q12 q26 5 2 15 rfl rfl) (@Tropic.Op.subRow q12 _ q8)))
   have q40 := fun (q38 : ¬Tropic.Good q12 true false q13) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q38)
   have q41 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q12 q26 1 q13 15 rfl rfl) (Classical.byContradiction q40)
   have q42 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q41 2
   have q43 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q37) _ q42
   have q46 := Tropic.Lin.ofZero _ _ true q23 _ (@Tropic.Lin.rzNeg q12 q26 _ (@Tropic.Lin.radd q12 q26 _ _ (@Tropic.spot_intro q12 q26 13 _ 15 rfl rfl) q23 _ (Tropic.spot_intro q12 q26 11 q23 15 rfl rfl) q6 _
     (@Tropic.spot_intro q12 q26 12 q6 15 rfl rfl) (@Tropic.Op.subRow q12 q6 q23)))
   have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q26 _ _ (@Tropic.spot_intro q12 q26 10 _ 15 rfl rfl) q23 _ (Tropic.spot_intro q12 q26 11 q23 15 rfl rfl) q24 _ (@Tropic.spot_intro q12 q26 8 q24 15 rfl rfl)
     (@Tropic.Op.subRow q12 q24 q23)) _ (@Tropic.Lin.rzNeg q12 q26 _ (@Tropic.Lin.radd q12 q26 q25 _ (Tropic.spot_intro q12 q26 9 q25 15 rfl rfl) q22 _ (@Tropic.spot_intro q12 q26 7 q22 15 rfl rfl) q24 _
     (@Tropic.spot_intro q12 q26 8 q24 15 rfl rfl) (@Tropic.Op.subRow q12 q24 q22)))
   have q59 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q26 1 q13 15 rfl rfl)
   have q60 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q3 _ q59) 2
   have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q26 _ q36) _ (@Tropic.Lin.rzNeg q12 q26 _ (@Tropic.Lin.radd q12 q26 q21 _ (Tropic.spot_intro q12 q26 3 q21 15 rfl rfl) q8 _ (Tropic.spot_intro q12 q26 2 q8 15 rfl rfl) _ _
     (Tropic.spot_intro q12 q26 5 2 15 rfl rfl) (@Tropic.Op.subRow q12 _ q8)))
   have q65 := fun (q63 : Tropic.Cmp q12 q18 q8 q13) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q12 q26 q3 q3 q13 _ (Tropic.spot_intro q12 q26 1 q13 15 rfl rfl) q8 _ (Tropic.spot_intro q12 q26 2 q8 15 rfl rfl) q17 q16 _
     (@Tropic.Mag.weak q12 q26 q3 q18 q8 _ (Tropic.spot_intro q12 q26 2 q8 15 rfl rfl) q13 _ (Tropic.spot_intro q12 q26 1 q13 15 rfl rfl) q63 (Tropic.Step.cmp_z _ _ _ _ q17) (@Tropic.Mag.twoMark q12 q3))
     (@Tropic.checked q12 q26 _ 15 rfl rfl))
   have q66 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q26 1 q13 15 rfl rfl) q65
   have q67 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q66 2
   have q72 := fun (q61 : ¬Tropic.Cmp q12 q18 q8 q21) => have q68 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q26 3 q21 15 rfl rfl) q61 :); have q69 := (Tropic.Lin.plus _ _ _ _ _ q67 (Tropic.Pack.spot
     (Nat.pow 15 3)) q68 :); have q70 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q62) _ q69 :);
     (Tropic.Lin.finish q12 q26 false q8 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q12 q26 2 q8 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 15 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2) (Tropic.Pack.spot (Nat.pow 15 3)))) q70 0 (@Tropic.checked q12 q26 _ 15 rfl rfl)
        (Tropic.Step.cmp_z _ _ _ _ q17) :)
   have q73 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) (Tropic.Step.cmp_z _ _ _ _ q17)
   have q81 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q26 2 q8 15 rfl rfl) _ _ (Tropic.spot_intro q12 q26 3 q21 15 rfl rfl) (Classical.byContradiction q72) (Tropic.Step.cmp_z _ _ _ _ q17) (Tropic.Mag.twoMark q12 q3)
   have q118 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q12 q26 _ q8 _ q27 (@Tropic.Mag.leftMark q12 _ q8 q3 (@Tropic.Mag.rootMark q12 _))) _ (@Tropic.Mag.weak q12 q26 _ q18 q8 _ (Tropic.spot_intro q12 q26 2 q8 15 rfl rfl) _ _ q27
     (Tropic.Step.cost_lb q12 q8) (Tropic.Step.cmp_z _ _ _ _ q17) (@Tropic.Mag.twoMark q12 _))
   have q119 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q26 _ _ q59) _ q118
   have q120 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q26 1 q13 15 rfl rfl) _ _ (Tropic.spot_intro q12 q26 2 q8 15 rfl rfl) q17 q16 _ q119 (@Tropic.checked q12 q26 _ 15 rfl rfl)
   have q129 := fun (q126 : Tropic.Good q12 true false q21) => have q127 := (Tropic.Step.sign_zero _ _ q126 (@Iff.mp _ _ (@Tropic.Op.leSub q12 _ q8) (@Scale.two_le _)) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) (Tropic.Step.cmp_z _ _ _ _ q17) q127 :)
   have q133 := Tropic.Mag.strong _ _ q8 _ _ _ (Tropic.spot_intro q12 q26 1 q13 15 rfl rfl) _ _ (Tropic.spot_intro q12 q26 2 q8 15 rfl rfl) q17 q16
   have q135 := Tropic.checked q12 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) 15 rfl rfl
   have q137 := fun (q1 : ¬Much q3 (Scale.R.val (max q7 q9⁻¹)) 1) => have q78 := (fun (q77 : ¬Tropic.Cmp q12 q3 q13 q24) => q1 (@Iff.mpr _ _ (@Iff.refl _) q77) :); have q79 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q26 1 q13 15 rfl rfl) _ _ (Tropic.spot_intro q12 q26 8 q24 15 rfl rfl) (Classical.byContradiction q78) q16 (Tropic.Mag.rootMark q12 q3) :); have q89 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q78) q16 :); have q122 := (fun (q44 : Tropic.Promo q12 true q21 q19) => have q54 := (fun (q52 : ¬Tropic.Good q12 true false q22) => Tropic.Step.promo_sign _ _ _ _ q44 (@Iff.mp _ _
     (@Tropic.Step.inv_good q12 q19 q22 rfl _ _) (@Tropic.Step.sign_cover q12 q22 q52)) :); have q55 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q12 q26 7 q22 15 rfl rfl) (Classical.byContradiction q54) :);
     have q74 := (Tropic.Step.cmp_link _ q18 _ _ (Tropic.Step.promo_cmp _ _ _ _ q44) q73 :); have q75 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q12 q26 6 q19 15 rfl rfl) _ _ (Tropic.spot_intro q12 q26 7 q22 15 rfl rfl) rfl q74 :);
     have q76 := (Tropic.Mag.ofUnit _ _ q3 _ (Tropic.Mag.negUnit _ _ _ q75) :); have q80 := (Tropic.Mag.plus _ _ _ _ q60 _ (Tropic.Mag.plus _ _ _ _ q76 _ q79) :); have q84 := (fun (q58 : Tropic.Cmp q12 q18 q24 q22) =>
     have q82 := (Tropic.Mag.plus _ _ _ _ q81 _ (@Tropic.Mag.plus q12 q26 q3 _ (@Tropic.Mag.weak q12 q26 q3 q18 q21 _ (Tropic.spot_intro q12 q26 3 q21 15 rfl rfl) q19 _ (Tropic.spot_intro q12 q26 6 q19 15 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q44) q73 (Tropic.Mag.twoMark q12 q3)) _ (@Tropic.Mag.weak q12 q26 q3 q18 q24 _ (Tropic.spot_intro q12 q26 8 q24 15 rfl rfl) q22 _ (Tropic.spot_intro q12 q26 7 q22 15 rfl rfl) q58
     (@Tropic.Step.cmp_link q12 q3 q13 q24 (Classical.byContradiction q78) q16) (Tropic.Mag.twoMark q12 q3))) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q26 1 q13 15 rfl rfl) _ _
     (Tropic.spot_intro q12 q26 2 q8 15 rfl rfl) q17 q16 _ (Tropic.Mag.plus _ _ _ _ q80 _ q82) (@Tropic.checked q12 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q83 :) :); have q85 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q12 q26 7 q22 15 rfl rfl) q84 :); have q91 := (fun (q57 : ¬Tropic.Cmp q12 q18 q24 q25) => have q86 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q26 9 q25 15 rfl rfl) q57 :);
     have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q85 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) q86 :); have q88 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q26 _ q24 _
     (@Tropic.Lin.radd q12 q26 q25 _ (Tropic.spot_intro q12 q26 9 q25 15 rfl rfl) q22 _ (Tropic.spot_intro q12 q26 7 q22 15 rfl rfl) q24 _ (Tropic.spot_intro q12 q26 8 q24 15 rfl rfl) (@Tropic.Op.subRow q12 q24 q22))) _ q87 :);
     (Tropic.Lin.finish q12 q26 false q24 true (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.spot_intro q12 q26 8 q24 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot
     (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))) q88 0
     (@Tropic.checked q12 q26 _ 15 rfl rfl) q89 :) :); have q93 := (fun (q56 : ¬Tropic.Good q12 false false (Tropic.Op.sub q12 q24 q23)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q91) q89
     (Tropic.Op.maxComp q12 q23 q22 q56) :); have q94 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q93) :); have q95 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _ (@Tropic.spot_intro q12 q26 10 _ 15 rfl rfl) q94 :);
     have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 7)) q55 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) q95 :); have q100 := (fun (q97 : Tropic.Good q12 true true q25) =>
     have q98 := (Tropic.Step.sign_zero _ q25 (Tropic.Op.maxY q12 q23 q22) q97 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q91) q89 q98 :) :); have q102 := (fun (q48 : ¬Tropic.Promo q12 true q25 q23) =>
     have q50 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q26 11 q23 15 rfl rfl) q48 :); have q51 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q25 _ q49) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 11))) q50 :); (Tropic.Lin.finish q12 q26 true q25 true (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.spot_intro q12 q26 9 q25 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot
     (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))))
     (Tropic.Lin.plus _ _ _ _ _ q51 _ q96) 0 (@Tropic.checked q12 q26 _ 15 rfl rfl) q100 :) :); have q103 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q102) :); have q104 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q91) q89 :); have q107 := (fun (q47 : Tropic.Promo q12 true q23 q6) => have q105 := (Tropic.Step.cmp_link _ q18 _ _ (Tropic.Step.promo_cmp _ _ _ _ q47) (Tropic.Step.cmp_link _ q18 _ _ q103 q104) :);
     have q106 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q26 12 q6 15 rfl rfl) _ _ (Tropic.spot_intro q12 q26 1 q13 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q105 _ (@Tropic.Mag.plus q12 q26 q3 _
     (@Tropic.Mag.plus q12 q26 q3 _ q79 _ (@Tropic.Mag.weak q12 q26 q3 q18 q24 _ (Tropic.spot_intro q12 q26 8 q24 15 rfl rfl) q25 _ (Tropic.spot_intro q12 q26 9 q25 15 rfl rfl) (Classical.byContradiction q91) q89
     (Tropic.Mag.twoMark q12 q3))) _ (@Tropic.Mag.plus q12 q26 q3 _ (@Tropic.Mag.weak q12 q26 q3 q18 q25 _ (Tropic.spot_intro q12 q26 9 q25 15 rfl rfl) q23 _ (Tropic.spot_intro q12 q26 11 q23 15 rfl rfl) q103 q104
     (Tropic.Mag.twoMark q12 q3)) _ (@Tropic.Mag.weak q12 q26 q3 q18 q23 _ (Tropic.spot_intro q12 q26 11 q23 15 rfl rfl) q6 _ (Tropic.spot_intro q12 q26 12 q6 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q47)
     (Tropic.Step.cmp_link _ q18 _ _ q103 q104) (Tropic.Mag.twoMark q12 q3)))) (@Tropic.checked q12 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q106 :) :); have q108 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q12 q26 12 q6 15 rfl rfl) q107 :); have q110 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q102) :); have q112 := (fun (q45 : ¬Tropic.Promo q12 false q23 (q6 - q23)) =>
     have q109 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) q108 (Tropic.Pack.spot (Nat.pow 15 13)) (@Tropic.Lin.ofNotPromo q12 q26 q23 _ _ _ (@Tropic.spot_intro q12 q26 13 _ 15 rfl rfl) q45) :);
     (Tropic.Lin.finish q12 q26 true q23 true (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.spot_intro q12 q26 11 q23 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13))
     (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.spot (Nat.pow 15 13))))
     (Tropic.Lin.plus _ _ _ _ _ q46 _ q109) 0 (@Tropic.checked q12 q26 _ 15 rfl rfl) q110 :) :); have q113 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q112) :); have q114 := (Tropic.Step.cmp_link _ q18 _ _ q113
     (Tropic.Step.cmp_link _ q18 _ _ q103 q104) :); have q115 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q12 q26 _ q3 q13 _ (Tropic.spot_intro q12 q26 1 q13 15 rfl rfl) q24 _ (Tropic.spot_intro q12 q26 8 q24 15 rfl rfl)
     (Classical.byContradiction q78) q16 (@Tropic.Mag.rightMark q12 _ q8 q3 (@Tropic.Mag.rootMark q12 _))) _ (@Tropic.Mag.weak q12 q26 _ q18 q24 _ (Tropic.spot_intro q12 q26 8 q24 15 rfl rfl) q25 _
     (Tropic.spot_intro q12 q26 9 q25 15 rfl rfl) (Classical.byContradiction q91) q89 (@Tropic.Mag.twoMark q12 _)) :); have q116 := (Tropic.Mag.plus _ _ _ _ q115 _ (@Tropic.Mag.plus q12 q26 _ _ (@Tropic.Mag.weak q12 q26 _ q18 q25 _
     (Tropic.spot_intro q12 q26 9 q25 15 rfl rfl) q23 _ (Tropic.spot_intro q12 q26 11 q23 15 rfl rfl) q103 q104 (@Tropic.Mag.twoMark q12 _)) _ (@Tropic.Mag.weak q12 q26 _ q18 q23 _ (Tropic.spot_intro q12 q26 11 q23 15 rfl rfl) _ _
     (@Tropic.spot_intro q12 q26 13 _ 15 rfl rfl) q113 (Tropic.Step.cmp_link _ q18 _ _ q103 q104) (@Tropic.Mag.twoMark q12 _))) :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 q26 13 _ 15 rfl rfl) _ _
     (Tropic.spot_intro q12 q26 1 q13 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx _ q6) (@moderate z r a))) q114 _ q116 (@Tropic.checked q12 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q117 q120) :) :); have q123 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q26 6 q19 15 rfl rfl) q122 :); have q131 := (fun (q35 : ¬Tropic.Promo q12 true q21 q20) =>
     have q124 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q26 0 q20 15 rfl rfl) q35 :); have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q123 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 0))) q124 :); (Tropic.Lin.finish q12 q26 true q21 false (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q12 q26 3 q21 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
     (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 5)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))))
     (Tropic.Lin.plus _ _ _ _ _ q43 _ q125) 0 (@Tropic.checked q12 q26 _ 15 rfl rfl) q129 :) :); have q132 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q131) :); have q134 := (Tropic.Mag.plus _ _ _ _ q133 _
     (@Tropic.Mag.plus q12 q26 q8 _ (@Tropic.Mag.weak q12 q26 q8 q18 q8 _ (Tropic.spot_intro q12 q26 2 q8 15 rfl rfl) q21 _ (Tropic.spot_intro q12 q26 3 q21 15 rfl rfl) (Classical.byContradiction q72) (Tropic.Step.cmp_z _ _ _ _ q17)
     (Tropic.Mag.twoMark q12 q8)) _ (@Tropic.Mag.weak q12 q26 q8 q18 q21 _ (Tropic.spot_intro q12 q26 3 q21 15 rfl rfl) q20 _ (Tropic.spot_intro q12 q26 0 q20 15 rfl rfl) q132 q73 (Tropic.Mag.twoMark q12 q8))) :);
     have q136 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q26 0 q20 15 rfl rfl) _ _ (Tropic.spot_intro q12 q26 1 q13 15 rfl rfl) q34 (Tropic.Step.cmp_link _ q18 _ _ q132 q73) _ q134 q135 :); (Tropic.Mag.finish _ _ q136 :)
   exact Classical.byContradiction q137)

end Ask
