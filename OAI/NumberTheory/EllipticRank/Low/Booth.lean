-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Minted
public import OAI.NumberTheory.EllipticRank.Low.Spins
public import OAI.NumberTheory.EllipticRank.QBar.Flat
public import OAI.NumberTheory.RankCircuits.HX.BarProduct
public import OAI.NumberTheory.RankCircuits.HX.BarExact

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable

structure Booth where
  G : Scale
  L : Scale
  le : L ≤ G
  K : Sig G
  P : NSA.Obj.{0}
  labels : HFinset P
  [high : G.Light labels]
  [light : L.Light labels]
  D : G.R
  d : L.R
  approx : D.val =ₐ[L.v] d.val
  Q : QGauge G P labels D K
  pair : Pairing Q.C Q.H Q.red Q.ht
  tape : Q.C.Obj
  floor : Q.ht tape.den = 0
  discount : L.Mod Q.δ.val
  shoot : Shoot (r := ⟨G,L,le,K,Q.C,tape⟩) pair.cold

namespace Booth

attribute [instance] high light

variable (b : Booth)

abbrev reel : Reel := ⟨b.G,b.L,b.le,b.K,b.Q.C,b.tape⟩
abbrev s : Shoot (r := b.reel) b.pair.cold := b.shoot
abbrev W := b.reel.sig.Wire
abbrev J := b.s.J
abbrev t := b.s.meter
abbrev cold := b.s.hall
abbrev C := b.s.ice

theorem money : b.t.Fix b.D b.d := b.approx

/-- Active labels. -/
abbrev I := ISub (HFinset.pred b.labels)
scoped instance (priority := low) big {T : NSA.Obj} [h : b.L.Small T] : b.G.Small T :=
  h.mono b.le

instance : b.L.Small b.I := Scale.light_small _ _

instance : b.G.Small b.J := b.s.small

section
private theorem oldTC {r : Reel} {q : Cold r.C} (s : Shoot q) :
    Sized s.hall s.meter ∧ s.spool.Ready s.meter ∧ s.ice.FullStock :=
  ⟨inferInstance,inferInstance,inferInstance⟩
end

instance : Sized b.cold b.t := (oldTC b.s).1
instance : b.s.spool.Ready b.t := (oldTC b.s).2.1
instance : b.C.FullStock := (oldTC b.s).2.2

abbrev Kicks := b.I ×ᵢ b.J

def label (k : b.Kicks) : b.P := ival (ifst k)

theorem legal_label : Legal b.label := by unfold label; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2)
                                            (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred b.P)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty b.P) (HFinset.pred b.labels)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ =>
  ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty (ISub (HFinset.pred b.labels))) (Booth.J b)) J) ‹Plot x›)))

theorem active (k) : b.label k ∈ b.labels := HFinset.mem_pred.mp (ival_mem _)

abbrev oven (p : b.P) (X : b.Q.C.Obj) : b.Q.H.Obj :=
  ⟨X.wire,b.Q.red p X.num,b.Q.red p X.den,b.Q.red_mono p X.le⟩

theorem legal_oven : Legal b.oven := by unfold oven; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → NSA.Obj.El b.P) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (↑J_1 ⟶ᵢ ↑J))
                                          (x_1 : NSA.Obj.El ↑J_1 → HX.Obj b.Q.C) (a : Plot x_1) => Plot.app (Plot.app (Plot.app (Plot.app (Obj.legal_mk J_1) (Plot.app (legal_wire J_1) ‹Plot x_1›)) (Plot.app (Plot.app (Plot.app
                                          (b.Q.legal_red J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (legal_wire J_1) ‹Plot x_1›)) (Plot.app (legal_num J_1) ‹Plot x_1›)))
                                          (Plot.app (Plot.app (Plot.app (b.Q.legal_red J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (legal_wire J_1) ‹Plot x_1›)) (Plot.app
                                          (legal_den J_1) ‹Plot x_1›))) (plot_proof fun (i : NSA.Obj.El ↑J_1) => (fun (b : Booth) (p : NSA.Obj.El b.P) (X : HX.Obj b.Q.C) => QBar.red_mono b.Q.toQBar p X.le) b (x (ieval r i)) (x_1 i))

/-- Wall of reduced intervals. -/
abbrev redWall (w : Wall b.reel b.Q.C b.J) : Wall b.reel b.Q.H b.Kicks where
  get a k := b.Q.red (b.label k) (w.get a (isnd k))
  legal_get := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (b.Q.legal_red J_1) (Plot.app (legal_label b J_1) ‹Plot x_1›)) (Plot.app (legal_core J_1) (Plot.app
                    (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (w.legal_get J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
    (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Booth.I b)) (Booth.J b)) J_1) ‹Plot x_1›)))
  image f k := b.Q.red_carries _ _ _ _ (w.image f (isnd k))
  prod a z k := by rw [w.prod]; exact b.Q.red_prod ..
  pi k hA := by rw [w.pi _ hA]; exact b.Q.red_pi (hW := by exact fun I => plot_fun fun J r x a => Plot.app (legal_core J) (Plot.app (hA J) ‹Plot x›))
                  (hU := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (w.legal_get J) (Plot.app (hA J) ‹Plot x›)) (legal_auto (isnd k) J)) ..

abbrev hot : Hall b.reel where
  B := b.Q.H
  J := b.Kicks
  n := b.redWall b.cold.n
  d := b.redWall b.cold.d
  le a k := (b.oven (b.label k) (bay a)).le

theorem oven_free {p} (hp : p ∈ b.labels) (X : b.Q.C.Obj) :
    (b.oven p X).Free b.D X.dim :=
  let o := b.oven p X
  let V : o.num.obj.Sub := ⟨_, bot_le,o.le⟩
  have d : V.obj.Free b.D X.den.dim := b.Q.free_red hp _
  (Sub.free_obj.mp d).quo (b.Q.free_red hp _)

def mass (a : b.W) := b.G.res (hcard b.I) * (b.cold.box a).dim

theorem free (a : b.W) : (b.hot.box a).Free b.D (b.mass a) := by
  have plan (k : b.hot.J) : (b.hot.room a k).Free b.D (bay a).dim :=
    b.oven_free (b.active k) (bay a)
  have u := Obj.free_pi (ha := by exact fun I => Plot.app (Hall.legal_room (hot b) I) (legal_auto a I)) (hr := by exact fun I => plot_fun fun J r x a_1 => legal_auto (dim (bay a)) J) b.Q.depth_nonneg plan
  have e : Scale.sum (fun _ : b.hot.J => (bay a).dim) = b.mass a := by
    rw [Scale.sum_prod]
    unfold mass; rw [Hall.box,Obj.dim_pi (hA := by exact fun I => Plot.app (Hall.legal_room (cold b) I) (legal_auto a I)) (b.cold.room a)]
    exact Scale.sum_const _
    exact fun I => plot_fun fun J r x a_1 => legal_auto (dim (bay a)) J
  rwa [e] at u

theorem fits_mass (a : b.W) : b.t.Fits (b.mass a) :=
  ((b.t.fix_res (b.L.small_mod b.I)).times ((Sized.fits a).span)).fits

instance : Sized b.hot b.t where
  fits a := by
    rw [(b.free a).dim]
    exact (b.money.times (b.fits_mass a).span).fits

instance : Steady b.hot b.t where
  free a := ⟨_, _, b.free a, b.fits_mass a,
    mul_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                    let q2 := (reel b).G
                    let q3 : (Hy ℝ) := hnatCast (hcard (I b))
                    let q4 := Scale.res b.G q3
                    have q5 := Tropic.Op.impApp _ _ (@Scale.res_approx q2 q3) (@Scale.small_mod _ _ (@big _ _ (instSmallLI b)))
                    have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                    let q8 := Scale.v q2
                    let q9 := Tropic.Step.one q7
                    let q10 := q3 - Scale.R.val (Scale.res q2 q3)
                    have q11 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q10) (@Iff.refl _) q5
                    let q13 := Scale.R.val q4
                    let q14 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q2 0) q13
                    let q15 : (Tropic.Basis q7) := { base := 9, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q10) (Tropic.fork q7 1 (fun h => q9) fun h => q14)) (Tropic.fork q7 3 (fun h => q13) (Tropic.fork q7 4 (fun h => q3)
                      fun h => Tropic.Step.zero q7)) }
                    have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q15 0 q10 9 rfl rfl) _ _ (Tropic.spot_intro q7 q15 3 q13 9 rfl rfl) _ _ (Tropic.spot_intro q7 q15 4 q3 9 rfl rfl) (Tropic.Op.subRow q7 q3 q13)
                    have q17 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q7 q15 4 q3 9 rfl rfl) (trop_hnatCast (hcard (I b)))
                    let q29 := Tropic.Step.two q7
                    have q41 := Tropic.Lin.ofZero _ _ false q14 _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 q14 _ (Tropic.spot_intro q7 q15 2 q14 9 rfl rfl) q13 _ (Tropic.spot_intro q7 q15 3 q13 9 rfl rfl) _ _
                      (@Tropic.spot_intro q7 q15 5 _ 9 rfl rfl) (@Tropic.Op.subRow q7 _ q13)))
                    have q42 := Tropic.spot_intro q7 q15 5 (Tropic.Step.zero q7) 9 rfl rfl
                    have q50 := Tropic.checked q7 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                    have q52 := fun (q1 : ¬0 ≤ q4) => have q22 := (fun (q21 : Tropic.Good q7 true false q13) => q1 (@Iff.mpr _ _ (@RTrop.le q2 _ q4) q21) :); have q24 := (fun (q12 : ¬Tropic.Promo q7 true q13 q10) =>
                      have q18 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q15 0 q10 9 rfl rfl) q12 :); have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 4)) q17 (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 9 0))) q18 :); have q20 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q16) _ q19 :); (Tropic.Lin.finish q7 q15 true q13 false (Tropic.Pack.spot (Nat.pow 9 3))
                      (@Tropic.spot_intro q7 _ 3 q13 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) q20 0 (@Tropic.checked q7 q15 _ 9 rfl rfl) q22 :) :); have q25 := (Tropic.Step.promo_cmp _ _ _ _
                      (Classical.byContradiction q24) :); have q28 := (fun (q26 : Tropic.Good q7 false false q13) => have q27 := (@Iff.mpr _ (Tropic.Good q7 true false q13) (@RTrop.le q2 0 q4) (Tropic.Step.of_zero q7 q13 false q26) :);
                      (q1 q27 :) :); have q34 := (fun (q31 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val q2 0) q13) => have q32 := (Tropic.Step.of_zero q7 q13 false (@Iff.mp _ _ (@Tropic.Op.eqZero q7 q13) q31) :); have q33 := (@Iff.mpr _
                      (Tropic.Good q7 true false q13) (@RTrop.le q2 0 q4) q32 :); (q1 q33 :) :); have q35 := (Tropic.Op.impApp _ _ (@Scale.R.gap q2 0 q4) (Iff.mpr (@Iff.refl _) q34) :); have q37 := (fun (q30 : ¬Tropic.Cmp q7 q8 q9 q14) =>
                      @Iff.mp _ (¬¬Grow q8 1 q14) (@Iff.refl _) q35 (@Iff.mpr _ _ (@Iff.refl _) q30) :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 1 q9 9 rfl rfl) _ _ (Tropic.spot_intro q7 q15 2 q14 9 rfl rfl)
                      (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q11) (Tropic.Mag.rootMark q7 q8) :); have q39 := (Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q7 q15 3 q13 9 rfl rfl) _ _
                      (Tropic.spot_intro q7 q15 0 q10 9 rfl rfl) q25 q28 (Tropic.Mag.twoMark q7 q8) :); have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q11) :); have q47 := (fun
                      (q40 : ¬Tropic.Cmp q7 q29 q14 q13) => have q43 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q15 3 q13 9 rfl rfl) q40 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ false q14 true _ _ q42 rfl) (Tropic.Pack.spot (Nat.pow 9 3)) q43 :); (Tropic.Lin.finish q7 q15 false q14 true (Tropic.Pack.spot (Nat.pow 9 2))
                      (Tropic.spot_intro q7 q15 2 q14 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 9 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q44) 0 (@Tropic.checked q7 q15 _ 9 rfl rfl) q45 :) :);
                      have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 2 q14 9 rfl rfl) _ _ (Tropic.spot_intro q7 q15 3 q13 9 rfl rfl) (Classical.byContradiction q47) q45 (Tropic.Mag.twoMark q7 q8) :);
                      have q49 := (Tropic.Mag.plus _ _ _ _ q38 _ (Tropic.Mag.plus _ _ _ _ q39 _ q48) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q15 0 q10 9 rfl rfl) _ _
                      (Tropic.spot_intro q7 q15 1 q9 9 rfl rfl) q11 (Tropic.Step.cmp_link _ q29 _ _ q25 q28) _ q49 q50 :); (Tropic.Mag.finish _ _ q51 :)
                    exact Classical.byContradiction q52)) (b.cold.box a).dim_nonneg⟩

abbrev q : Hot b.hot.B := b.pair.hot

abbrev H := Hot.fire (h := b.hot) b.q b.t

instance : b.H.Wealth := Spool.wealth _ _ b.s.low

end Booth
