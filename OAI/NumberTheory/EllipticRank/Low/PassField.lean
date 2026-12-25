-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Cross
public import OAI.NumberTheory.EllipticRank.Low.Preflight

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX OAI.NumberTheory.RankCircuits.Square
set_option synthInstance.maxSize 4096

namespace Render

variable {z : Plates false} {ρ : Scope z.toParams} {o : KitParts ρ.drop}
variable (F : Render z ρ o)
include F

set_option maxHeartbeats 300000
variable [Pages z]

theorem getSectionPage (crew : Crew o.out) : SectionPage o.out where
  unit_nonneg := by rw [F.one]; exact zero_le_one
  dim_V_mass := by
    intro x h1
    (suffices q0 : Scale.Mod ρ.L x from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @SectionPage.dim_V_mass _ _ (@Pages.toSectionPage _ _ qi1) _ h1
        have q2 := @Portal.dim z.G ρ.L (Chassis.sigX z.toChassis) (Chassis.sigX (KitParts.out o).toChassis) (Chassis.C z.toChassis) (Chassis.C (KitParts.out o).toChassis) (Sheets.V z.toSheets x) (Sheets.V (KitParts.out o).toSheets x) F.tune
          (F.V x)
        have q3 := Rules.span_eq q2 (unit_mul _ (@Tune.fix_res z.G _ F.tune _ q0))
        exact Sends.atHigh _ q1 q3))
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
     let q4 := Tropic.Step.one q3
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q6 := Iff.refl (¬Grow 2 (Scale.v (KitParts.out o).G) 1)
     have q7 := And.left (Settings.on_G ((KitParts.out o).toSettings))
     have q8 := @Iff.mp _ (¬Tropic.Cmp q3 (Tropic.Step.two q3) (Scale.v ρ.L) q4) q6 q7
     let q9 := z.toSettings
     have q10 := And.right (Settings.on_sharp ((KitParts.out o).toSettings))
     have q11 := Tropic.Step.cmp_link q3 (Scale.v q9.sharp) (Scale.v ρ.L) q4 q10 (Tropic.Step.cmp_z _ _ _ _ q8)
     have q12 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v (KitParts.out o).u) (KitParts.out o).bar q4) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q9))
     have q13 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Scale.v (Params.d (KitParts.out o).toParams)) (Scale.v q9.r)) (Scale.v q9.h)) (Scale.v ρ.L))
     have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13)
     have q15 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => (KitParts.out o).bar) fun h => Scale.v q9.h)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h =>
       Tropic.Step.cost q3 (Scale.v q9.h)) fun h => Scale.v ρ.L) (Tropic.fork q3 5 (fun h => Tropic.Step.cost q3 (Scale.v ρ.L)) fun h => x)) }) 1 ((KitParts.out o).bar) 7 rfl rfl
     have q16 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => (KitParts.out o).bar) fun h => Scale.v q9.h)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h =>
       Tropic.Step.cost q3 (Scale.v q9.h)) fun h => Scale.v ρ.L) (Tropic.fork q3 5 (fun h => Tropic.Step.cost q3 (Scale.v ρ.L)) fun h => x)) }) 0 q4 7 rfl rfl
     have q17 := And.right (Settings.on_r ((KitParts.out o).toSettings))
     have q18 := Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ q16 q17 (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.rightMark _ _ _ _ q14)
     have q19 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v (Params.d (KitParts.out o).toParams)) (KitParts.out o).bar q4) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))
     have q20 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => (KitParts.out o).bar) fun h => Scale.v q9.h)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h =>
       Tropic.Step.cost q3 (Scale.v q9.h)) fun h => Scale.v ρ.L) (Tropic.fork q3 5 (fun h => Tropic.Step.cost q3 (Scale.v ρ.L)) fun h => x)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
     have q21 := Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q15 q19 q11 _ q18 q20
     have q22 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v q9.r) (Scale.v q9.h) q4) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
     have q23 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => (KitParts.out o).bar) fun h => Scale.v q9.h)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h =>
       Tropic.Step.cost q3 (Scale.v q9.h)) fun h => Scale.v ρ.L) (Tropic.fork q3 5 (fun h => Tropic.Step.cost q3 (Scale.v ρ.L)) fun h => x)) }) 2 (Scale.v q9.h) 7 rfl rfl
     have q24 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => (KitParts.out o).bar) fun h => Scale.v q9.h)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h =>
       Tropic.Step.cost q3 (Scale.v q9.h)) fun h => Scale.v ρ.L) (Tropic.fork q3 5 (fun h => Tropic.Step.cost q3 (Scale.v ρ.L)) fun h => x)) }) 3 (Tropic.Step.cost q3 (Scale.v q9.h)) 7 rfl rfl
     have q25 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Scale.v (Params.d (KitParts.out o).toParams)) (Scale.v q9.r)) (Scale.v q9.h)) (Scale.v ρ.L))
     have q26 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q3) _ _ q23 _ _ q24 (Tropic.Step.cost_lb q3 (Scale.v q9.h)) (Tropic.Step.cmp_z _ _ _ _ q22) q25
     have q27 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13))) _ q26
     have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ q16)) _ q27
     have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (@Tropic.spot_intro q3 _ 2 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))) q11 _ q28 (@Tropic.checked q3 _ _ 7 rfl rfl)
     have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ q16)) _ (@Tropic.Mag.plus q3 _ _ _ (@Tropic.Mag.marked q3 _ _ _ _ (@Tropic.spot_intro q3 _ 5 _ 7 rfl rfl)
       (@Tropic.Mag.rightMark q3 _ _ _ q13)) _ (@Tropic.Mag.weak q3 _ _ _ _ _ (@Tropic.spot_intro q3 _ 4 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 5 _ 7 rfl rfl) (@Tropic.Step.cost_lb q3 _) (Tropic.Step.cmp_z _ _ _ _ q8) q25))
     have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (@Tropic.spot_intro q3 _ 4 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ (Settings.on_G ((KitParts.out o).toSettings))))) q11 _ q30
       (@Tropic.checked q3 _ _ 7 rfl rfl)
     have q32 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q21 q29) q31
     have q34 := fun (q1 : ¬Scale.Mod ρ.L x) => have q33 := (Tropic.Mag.joinOut _ _ _ _ q32 (@Tropic.Mag.forceOut q3 _ _ _ q4 _ q16 x _ (@Tropic.spot_intro q3 _ 6 x 7 rfl rfl) q1 q11 _ (@Tropic.Mag.weak q3 _ _ _ x _
       (@Tropic.spot_intro q3 _ 6 x 7 rfl rfl) q4 _ q16 (@And.right _ _ h1) (@Tropic.Step.cmp_z q3 _ x q4 q1) (@Tropic.Mag.leftMark q3 _ _ _ q14)) (@Tropic.checked q3 _ _ 7 rfl rfl)) :); (Tropic.Mag.finish _ _ q33 :)
     exact Classical.byContradiction q34)
  dim_V_bound_mass := by
    intro x
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @SectionPage.dim_V_bound_mass _ _ (@Pages.toSectionPage _ _ qi1) x
     have q2 := @Portal.dim z.G ρ.L (Chassis.sigX z.toChassis) (Chassis.sigX (KitParts.out o).toChassis) (Chassis.C z.toChassis) (Chassis.C (KitParts.out o).toChassis) (Sheets.V z.toSheets x) (Sheets.V (KitParts.out o).toSheets x) F.tune
       (F.V x)
     exact Sends.atHigh _ q1 (Rules.span_le q2 (unit_mul _ (@fix_B z ρ o F))))
  ht_v := crew.ht_v
  ht_den := by have := o.out.g_small; exact o.out.Q.ht_isWeight.bot
  vx_desc := crew.vx_desc
  vy₂_desc := crew.vy₂_desc
  slice_vy := by
    intro p x y A h k
    change Mounts (o.out.vy₂ p x y A) (o.out.vy p x y A) (o.out.slice x p) (o.out.slice y p)
    have m : Mounts (z.vy₂ p x y A) (z.vy p x y A) (z.slice x p) (z.slice y p) :=
      z.slice_vy h (F.pass k)
    (set_option backward.isDefEq.respectTransparency false in
     exact Sends.atHigh _ m (@Rules.mounts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@film z ρ o F x p) (@film z ρ o F y p) (@vy₂ z ρ o F p x y A) (@vy z ρ o F p x y A) (@slice z ρ o F x p) (@slice z ρ o F y p)))
  vx_radix := by
    intro x y w m h1 h2 h3 h4 h5 h6
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @SectionPage.vx_radix _ _ (@Pages.toSectionPage _ _ qi1) _ _ _ _ h1 h2 h3 h4 h5 h6
     have q2 := @Portal.Maps.copair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Plates.vx (KitParts.out o) y w (Params.natMat (KitParts.out o).toParams m)) (@vx z ρ o F x w 1) (@vx z ρ o F y w (Params.natMat z.toParams m))
     exact Sends.atHigh _ q1 (Rules.bij q2))

theorem getColdPage : ColdPage o.out where
  ev_self := by
    intro s h1
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @ColdPage.ev_self _ _ (@Pages.toColdPage _ _ qi1) _ h1
     exact Sends.atHigh _ q1 (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@ev z ρ o F s _) (@Portal.id _ _ _ _ _ _ _ _ _ _)))
  ev_pi_dim_mass := by
    intro x I _ s hx ls hs apart
    have : z.G.Small I := F.tune.obs.small I
    exact (Portal.pi_rank (hY := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Sheets.legal_V z.toSheets J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push
      ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t)
      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) (Plot.app (ls J) ‹Plot x›)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2)
      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
      (legal_auto Transfer.Prog.empty J) (Plot.app (ls J) ‹Plot x›)))))))) (hy := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Sheets.legal_V (KitParts.out o).toSheets J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ)
      (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp)
      (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) (Plot.app (ls J) ‹Plot x›)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2)
      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
      (legal_auto Transfer.Prog.empty J) (Plot.app (ls J) ‹Plot x›)))))))) (hF := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plates.legal_ev z J) (Plot.app (ls J) ‹Plot x_1›)) (legal_auto x J))
      (hf := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plates.legal_ev (KitParts.out o) J) (Plot.app (ls J) ‹Plot x_1›)) (legal_auto x J)) (fun i => F.ev (s i) x)).eq
      (F.unit_mul ((F.tune.fix_res (a := x) (by (set_option backward.isDefEq.respectTransparency false in
                                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                 let q4 := Tropic.Step.one q3
                                                 have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                 have q6 := Iff.refl (¬Grow 2 (Scale.v (KitParts.out o).G) 1)
                                                 have q7 := And.left (Settings.on_G ((KitParts.out o).toSettings))
                                                 have q8 := @Iff.mp _ (¬Tropic.Cmp q3 (Tropic.Step.two q3) (Scale.v ρ.L) q4) q6 q7
                                                 let q9 := z.toSettings
                                                 have q10 := And.right (Settings.on_sharp ((KitParts.out o).toSettings))
                                                 have q11 := Tropic.Step.cmp_link q3 (Scale.v q9.sharp) (Scale.v ρ.L) q4 q10 (Tropic.Step.cmp_z _ _ _ _ q8)
                                                 have q12 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v (KitParts.out o).u) (KitParts.out o).bar q4) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q9))
                                                 have q13 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Scale.v (Params.d (KitParts.out o).toParams)) (Scale.v q9.r)) (Scale.v q9.h)) (Scale.v ρ.L))
                                                 have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13)
                                                 have q15 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => (KitParts.out o).bar) fun h => Scale.v q9.h))
                                                                                       (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Step.cost q3 (Scale.v q9.h)) fun h => Scale.v ρ.L) (Tropic.fork q3 5 (fun h => Tropic.Step.cost q3
                                                   (Scale.v ρ.L)) fun h => x)) }) 1 ((KitParts.out o).bar) 7 rfl rfl
                                                 have q16 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => (KitParts.out o).bar) fun h => Scale.v q9.h))
                                                                                       (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Step.cost q3 (Scale.v q9.h)) fun h => Scale.v ρ.L) (Tropic.fork q3 5 (fun h => Tropic.Step.cost q3
                                                   (Scale.v ρ.L)) fun h => x)) }) 0 q4 7 rfl rfl
                                                 have q17 := And.right (Settings.on_r ((KitParts.out o).toSettings))
                                                 have q18 := Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ q16 q17 (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.rightMark _ _ _ _ q14)
                                                 have q19 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v (Params.d (KitParts.out o).toParams)) (KitParts.out o).bar q4) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))
                                                 have q20 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => (KitParts.out o).bar) fun h => Scale.v q9.h)) (Tropic.fork q3 4
                                                   (Tropic.fork q3 3 (fun h => Tropic.Step.cost q3 (Scale.v q9.h)) fun h => Scale.v ρ.L) (Tropic.fork q3 5 (fun h => Tropic.Step.cost q3 (Scale.v ρ.L)) fun h => x)) }) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                                 have q21 := Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q15 q19 q11 _ q18 q20
                                                 have q22 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v q9.r) (Scale.v q9.h) q4) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
                                                 have q23 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => (KitParts.out o).bar) fun h => Scale.v q9.h))
                                                                                       (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Step.cost q3 (Scale.v q9.h)) fun h => Scale.v ρ.L) (Tropic.fork q3 5 (fun h => Tropic.Step.cost q3
                                                   (Scale.v ρ.L)) fun h => x)) }) 2 (Scale.v q9.h) 7 rfl rfl
                                                 have q24 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => (KitParts.out o).bar) fun h => Scale.v q9.h))
                                                                                       (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Step.cost q3 (Scale.v q9.h)) fun h => Scale.v ρ.L) (Tropic.fork q3 5 (fun h => Tropic.Step.cost q3
                                                   (Scale.v ρ.L)) fun h => x)) }) 3 (Tropic.Step.cost q3 (Scale.v q9.h)) 7 rfl rfl
                                                 have q25 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Scale.v (Params.d (KitParts.out o).toParams)) (Scale.v q9.r)) (Scale.v q9.h)) (Scale.v ρ.L))
                                                 have q26 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q3) _ _ q23 _ _ q24 (Tropic.Step.cost_lb q3 (Scale.v q9.h)) (Tropic.Step.cmp_z _ _ _ _ q22) q25
                                                 have q27 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13))) _ q26
                                                 have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ q16)) _ q27
                                                 have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (@Tropic.spot_intro q3 _ 2 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))) q11 _ q28
                                                   (@Tropic.checked q3 _ _ 7 rfl rfl)
                                                 have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ q16)) _ (@Tropic.Mag.plus q3 _ _ _ (@Tropic.Mag.marked q3 _ _ _ _
                                                   (@Tropic.spot_intro q3 _ 5 _ 7 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ _ q13)) _ (@Tropic.Mag.weak q3 _ _ _ _ _ (@Tropic.spot_intro q3 _ 4 _ 7 rfl rfl) _ _
                                                   (@Tropic.spot_intro q3 _ 5 _ 7 rfl rfl) (@Tropic.Step.cost_lb q3 _) (Tropic.Step.cmp_z _ _ _ _ q8) q25))
                                                 have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (@Tropic.spot_intro q3 _ 4 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ (Settings.on_G
                                                   ((KitParts.out o).toSettings))))) q11 _ q30 (@Tropic.checked q3 _ _ 7 rfl rfl)
                                                 have q32 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q21 q29) q31
                                                 have q34 := fun (q1 : ¬Scale.Mod ρ.L x) => have q33 := (Tropic.Mag.joinOut _ _ _ _ q32 (@Tropic.Mag.forceOut q3 _ _ _ q4 _ q16 x _ (@Tropic.spot_intro q3 _ 6 x 7 rfl rfl) q1 q11 _
                                                   (@Tropic.Mag.weak q3 _ _ _ x _ (@Tropic.spot_intro q3 _ 6 x 7 rfl rfl) q4 _ q16 (@And.right _ _ hx) (@Tropic.Step.cmp_z q3 _ x q4 q1) (@Tropic.Mag.leftMark q3 _ _ _ q14))
                                                   (@Tropic.checked q3 _ _ 7 rfl rfl)) :); (Tropic.Mag.finish _ _ q33 :)
                                                 exact Classical.byContradiction q34))).min
        (F.tune.fix_sum_res (g := fun i => (s i).mu) (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ)
          (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
          (legal_auto Transfer.Prog.empty J) (Plot.app (ls J) ‹Plot x›)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band)
          (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) (Plot.app
          (ls J) ‹Plot x›)))))))
          (fun i => by (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                        let q4 := Tropic.Step.two q3
                        let q5 := Tropic.Step.one q3
                        have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        let q7 := (KitParts.out o).toParams
                        have q8 := @Iff.mp _ (¬Tropic.Cmp q3 q4 (Scale.v ρ.L) q5) (Iff.refl (¬Grow 2 (Scale.v q7.G) 1)) (And.left (Settings.on_G q7.toSettings))
                        let q9 := z.toSettings
                        have q10 := Tropic.Step.cmp_link q3 (Scale.v q9.sharp) (Scale.v ρ.L) q5 (And.right (Settings.on_sharp q7.toSettings)) (Tropic.Step.cmp_z _ _ _ _ q8)
                        let q12 := Slot.t (s i)
                        let q13 := Tropic.Step.zero q3
                        have q15 := fun (q11 : Tropic.Good q3 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q3 true true q12) (Tropic.Op.ltNot q3 q13 q12) (Slot.t_pos (s i)) (Tropic.Step.of_zero q3 q12 true q11)
                        let q17 := HB.ell (Slot.I (s i))
                        have q19 := fun (q16 : Tropic.Good q3 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q3 true true q17) (Tropic.Op.ltNot q3 q13 q17) (HB.ell_pos (Slot.I (s i))) (Tropic.Step.of_zero q3 q17 true q16)
                        have q20 := Tropic.Step.prod_nz q3 q12 q17 (q12 * Slot.ell (s i)) rfl q15 q19
                        let q21 := Params.slotCap q7
                        let q22 := Params.floorWide q7
                        let q23 := Scale.v (Params.d q7)
                        let q24 := Scale.v q9.h
                        let q25 : (Tropic.Basis q3) := { base := 13, env := Tropic.fork q3 7 (Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q12 * Slot.ell (s i)) (Tropic.fork q3 2 (fun h => q12) fun h => q17))
                                                           (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => Tropic.Step.cost q3 q21) fun h => q21) (Tropic.fork q3 6 (fun h => q22) fun h => Tropic.Step.cost q3 q22))) (Tropic.fork q3 11
                          (Tropic.fork q3 9 (Tropic.fork q3 8 (fun h => q23) fun h => Tropic.Step.cost q3 q23) (Tropic.fork q3 10 (fun h => q7.bar) fun h => q24)) (Tropic.fork q3 13 (Tropic.fork q3 12 (fun h => Tropic.Step.cost q3 q24)
                          fun h => Scale.v ρ.L) (Tropic.fork q3 14 (fun h => Tropic.Step.cost q3 (Scale.v ρ.L)) (Tropic.fork q3 15 (fun h => Tropic.Op.sub q3 q12 q21) fun h => Tropic.Op.sub q3 q5 q17)))) }
                        have q26 := Tropic.spot_intro q3 q25 1 (q12 * Slot.ell (s i)) 13 rfl rfl
                        have q27 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (q12 * Slot.ell (s i))
                        have q28 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q3 q25 2 q12 13 rfl rfl) _ _ (Tropic.spot_intro q3 q25 3 q17 13 rfl rfl) _ _ q26 q27 q20
                        have q29 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Scale.v ρ.L) q21) q22) q23) (Scale.v q9.r)) q24) _ q28
                        have q30 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Scale.v ρ.L) q21) q22) q23) (Scale.v q9.r)) q24)
                        have q31 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q30)
                        have q32 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q31)
                        have q33 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q3 q25 4 _ 13 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q32)
                        let q34 := Scale.v q7.u
                        have q35 := @Iff.mp _ (¬Tropic.Cmp q3 q34 q21 q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q7)))
                        have q36 := Tropic.spot_intro q3 q25 4 (Tropic.Step.cost q3 q21) 13 rfl rfl
                        have q37 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Scale.v ρ.L) q21) q22) q23) (Scale.v q9.r)) q24)
                        have q38 := Tropic.Mag.weak _ _ _ q4 _ _ (Tropic.spot_intro q3 q25 5 q21 13 rfl rfl) _ _ q36 (Tropic.Step.cost_lb q3 q21) (Tropic.Step.cmp_z _ _ _ _ q35) q37
                        have q41 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 q12 q21)) (Tropic.Op.leSub q3 q12 q21) (And.right (And.right (hs i)))
                        have q42 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q3 q25 15 _ 13 rfl rfl) q41
                        have q46 := fun (q39 : ¬Tropic.Promo q3 true q12 q21) => have q40 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q25 5 q21 13 rfl rfl) q39 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 13 5))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))) q42 :); have q44 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q25 _ q12 _ (@Tropic.Lin.radd q3 q25 _ _
                          (@Tropic.spot_intro q3 q25 15 _ 13 rfl rfl) q21 _ (Tropic.spot_intro q3 q25 5 q21 13 rfl rfl) q12 _ (Tropic.spot_intro q3 q25 2 q12 13 rfl rfl) (@Tropic.Op.subRow q3 q12 q21))) _ q43 :);
                          (Tropic.Lin.finish q3 q25 true q12 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q3 q25 2 q12 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 15))
                             (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 13 15))))) q44 0 (@Tropic.checked q3 q25 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q3 q13 q12) (Slot.t_pos (s i))) :)
                        have q47 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q46)
                        have q48 := Tropic.Mag.weak _ _ _ q4 _ _ (Tropic.spot_intro q3 q25 2 q12 13 rfl rfl) _ _ (Tropic.spot_intro q3 q25 5 q21 13 rfl rfl) q47 q15 q37
                        have q50 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q3 q25 _ (@Tropic.Lin.radd q3 q25 _ _ (@Tropic.spot_intro q3 q25 16 _ 13 rfl rfl) q17 _ (Tropic.spot_intro q3 q25 3 q17 13 rfl rfl) q5 _
                          (Tropic.spot_intro q3 q25 0 q5 13 rfl rfl) (@Tropic.Op.subRow q3 q5 q17)))
                        have q54 := fun (q52 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 q5 q17)) => @Iff.mp (q17 < 1) _ (Tropic.Op.ltNot q3 q17 q5) (Slot.ell_lt (s i)) (@Iff.mpr _ _ (@Tropic.Op.leSub q3 q5 q17)
                          (@Tropic.Step.sign_cover q3 _ q52))
                        have q55 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q3 q25 16 _ 13 rfl rfl) (Classical.byContradiction q54)
                        have q58 := fun (q49 : ¬Tropic.Cmp q3 q4 q17 q5) => have q51 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q3 q25 0 q5 13 rfl rfl) q49 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 13 0))) q51 (Tropic.Pack.spot (Nat.pow 13 16)) q55 :);
                          (Tropic.Lin.finish q3 q25 true q17 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q3 q25 3 q17 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 13 16)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot
                             (Nat.pow 13 16)))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q56) 0 (@Tropic.checked q3 q25 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q3 q13 q17) (HB.ell_pos (Slot.I (s i)))) :)
                        have q59 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q25 3 q17 13 rfl rfl) _ _ (Tropic.spot_intro q3 q25 0 q5 13 rfl rfl) (Classical.byContradiction q58) q19 q37
                        have q60 := Tropic.Mag.plus _ _ _ _ q38 _ (Tropic.Mag.plus _ _ _ _ q48 _ q59)
                        have q61 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q29 _ q33) _ q60
                        have q62 := Tropic.checked q3 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                        have q64 := @Iff.mp _ (¬Tropic.Cmp q3 q21 q22 q5) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q7)))
                        have q65 := @Iff.mp _ (¬Tropic.Cmp q3 q34 q22 q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q7)))
                        have q66 := Tropic.Mag.weak _ _ _ q4 _ _ (Tropic.spot_intro q3 q25 6 q22 13 rfl rfl) _ _ (@Tropic.spot_intro q3 q25 7 _ 13 rfl rfl) (Tropic.Step.cost_lb q3 q22) (Tropic.Step.cmp_z _ _ _ _ q65) q37
                        have q67 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 q25 _ q22 _ (@Tropic.spot_intro q3 q25 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ q22 (Tropic.Mag.leftMark _ _ _ _ q31))) _ q66
                        have q68 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q25 _ _ (@Tropic.Mag.ofOne q3 q25 _ (Tropic.spot_intro q3 q25 0 q5 13 rfl rfl))) _ q67
                        have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q25 0 q5 13 rfl rfl) _ _ (Tropic.spot_intro q3 q25 6 q22 13 rfl rfl) q64 q10 _ q68 (@Tropic.checked q3 q25 _ 13 rfl rfl)
                        have q70 := @Iff.mp _ (¬Tropic.Cmp q3 q22 q23 q5) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q7)))
                        have q71 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q25 _ _ (@Tropic.Mag.ofOne q3 q25 _ (Tropic.spot_intro q3 q25 0 q5 13 rfl rfl))) _ (@Tropic.Mag.plus q3 q25 _ _ (@Tropic.Mag.marked q3 q25 _ q23 _
                          (@Tropic.spot_intro q3 q25 9 _ 13 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ q23 q31)) _ (@Tropic.Mag.weak q3 q25 _ q4 q23 _ (Tropic.spot_intro q3 q25 8 q23 13 rfl rfl) _ _ (@Tropic.spot_intro q3 q25 9 _ 13 rfl rfl)
                          (@Tropic.Step.cost_lb q3 q23) (@Tropic.Step.cmp_z q3 q22 q23 q5 q70) q37))
                        have q72 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q25 0 q5 13 rfl rfl) _ _ (Tropic.spot_intro q3 q25 8 q23 13 rfl rfl) q70 q10 _ q71 (@Tropic.checked q3 q25 _ 13 rfl rfl)
                        have q74 := @Iff.mp _ (¬Tropic.Cmp q3 q34 q7.bar q5) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q9))
                        have q75 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 q25 10 _ 13 rfl rfl) _ _ (Tropic.spot_intro q3 q25 0 q5 13 rfl rfl) (@And.right _ _ (@Settings.on_r _)) (Tropic.Step.cmp_z _ _ _ _ q74)
                          (@Tropic.Mag.rightMark q3 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q30))
                        have q76 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q25 0 q5 13 rfl rfl) _ _ (@Tropic.spot_intro q3 q25 10 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q7))) q10 _ q75
                          (@Tropic.checked q3 q25 _ 13 rfl rfl)
                        have q77 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v q9.r) q24 q5) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
                        have q78 := Tropic.Mag.weak _ _ _ q4 _ _ (Tropic.spot_intro q3 q25 11 q24 13 rfl rfl) _ _ (@Tropic.spot_intro q3 q25 12 _ 13 rfl rfl) (Tropic.Step.cost_lb q3 q24) (Tropic.Step.cmp_z _ _ _ _ q77) q37
                        have q79 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 q25 _ q24 _ (@Tropic.spot_intro q3 q25 12 _ 13 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ q24 q30)) _ q78
                        have q80 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q25 _ _ (@Tropic.Mag.ofOne q3 q25 _ (Tropic.spot_intro q3 q25 0 q5 13 rfl rfl))) _ q79
                        have q81 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q25 0 q5 13 rfl rfl) _ _ (Tropic.spot_intro q3 q25 11 q24 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))) q10 _ q80
                          (@Tropic.checked q3 q25 _ 13 rfl rfl)
                        have q83 := Tropic.spot_intro q3 q25 13 (Scale.v ρ.L) 13 rfl rfl
                        have q84 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q25 _ _ (@Tropic.Mag.ofOne q3 q25 _ (Tropic.spot_intro q3 q25 0 q5 13 rfl rfl))) _ (@Tropic.Mag.plus q3 q25 _ _ (@Tropic.Mag.marked q3 q25 _ _ _
                          (@Tropic.spot_intro q3 q25 14 _ 13 rfl rfl) (@Tropic.Mag.leftMark q3 _ _ q21 q32)) _ (@Tropic.Mag.weak q3 q25 _ q4 _ _ q83 _ _ (@Tropic.spot_intro q3 q25 14 _ 13 rfl rfl) (@Tropic.Step.cost_lb q3 _)
                          (Tropic.Step.cmp_z _ _ _ _ q8) q37))
                        have q85 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q25 0 q5 13 rfl rfl) _ _ q83 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ (Settings.on_G q7.toSettings)))) q10 _ q84
                          (@Tropic.checked q3 q25 _ 13 rfl rfl)
                        have q87 := fun (q1 : ¬Scale.Mod ρ.L (Slot.mu (s i))) => have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q25 0 q5 13 rfl rfl) _ _ q26 q1 q10 _ q61 q62 :); have q73 := (Tropic.Mag.joinOut _ _ _ _
                          (Tropic.Mag.joinOut _ _ _ _ q63 q69) q72 :); have q82 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q73 q76) q81 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q82 q85) :)
                        exact Classical.byContradiction q87)))))
      (z.ev_pi_dim_mass hx ls hs apart)
  br_one := by
    intro s h1
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @ColdPage.br_one _ _ (@Pages.toColdPage _ _ qi1) _ h1
     exact Sends.atHigh _ q1 (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@br z ρ o F s _) (@Portal.id _ _ _ _ _ _ _ _ _ _)))
  br_add := by
    intro s A B h1 h2 h3
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @ColdPage.br_add _ _ (@Pages.toColdPage _ _ qi1) _ _ _ h1 h2 h3
     exact Sends.atHigh _ q1 (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@br z ρ o F s _) (@Portal.Maps.add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@br z ρ o F s A) (@br z ρ o F s B))))
  br_mul := by
    intro s A B h1 h2 h3
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @ColdPage.br_mul _ _ (@Pages.toColdPage _ _ qi1) _ _ _ h1 h2 h3
     exact Sends.atHigh _ q1 (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@br z ρ o F s _) (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@br z ρ o F s A) (@br z ρ o F s B))))
  br_full := by
    intro s A h1 h2 h3
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @ColdPage.br_full _ _ (@Pages.toColdPage _ _ qi1) _ _ h1 h2 h3
     exact Sends.atHigh _ q1 (@Rules.bij _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@br z ρ o F s A)))
  ev_vx := by
    intro s x y A h1 h2
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @ColdPage.ev_vx _ _ (@Pages.toColdPage _ _ qi1) _ _ _ _ h1 (pass F h2)
     have q2 := Portal.Maps.comp (@ev z ρ o F s y) (@vx z ρ o F x y A)
     have q3 := @Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Plates.ver (KitParts.out o) s A) (@br z ρ o F s (Params.vert z.toParams A)) (@ev z ρ o F s x)
     exact Sends.atHigh _ q1 (Rules.map_eq q2 q3))
  res_ev := by
    intro s t x h1 h2 h3
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @ColdPage.res_ev _ _ (@Pages.toColdPage _ _ qi1) _ _ _ h1 h2 h3
     exact Sends.atHigh _ q1 (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@res z ρ o F s t) (@ev z ρ o F s x)) (@ev z ρ o F t x)))
  res_br := by
    intro s t A h1 h2 h3
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @ColdPage.res_br _ _ (@Pages.toColdPage _ _ qi1) _ _ _ h1 h2 h3
     exact Sends.atHigh _ q1 (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@res z ρ o F s t) (@br z ρ o F s A)) (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
       (@br z ρ o F t A) (@res z ρ o F s t))))
  rad_on := by
    intro s h1
    (focus (suffices q00 : (∀ (b : NSA.Obj.El (fixed ℝ)), @Portal.Maps z.G ρ.L (Chassis.sigX z.toChassis) (Chassis.sigX (KitParts.out o).toChassis) (Chassis.C z.toChassis) (Chassis.C (KitParts.out o).toChassis) (Sheets.X z.toSheets s)
              (Sheets.X z.toSheets s) (Sheets.X (KitParts.out o).toSheets s) (Sheets.X (KitParts.out o).toSheets s) F.tune (F.V (Slot.mu s)) (F.V (Slot.mu s)) (Plates.rad z s b) (Plates.rad (KitParts.out o) s b)) ∧ (@Legal (@RadialView ρ.L
              (Chassis.sigX (KitParts.out o).toChassis) (Chassis.C (KitParts.out o).toChassis) (Sheets.X (KitParts.out o).toSheets s)) (@Space.hom (internalSpace Dyn) ((Chassis.C (KitParts.out o).toChassis).zoneSpace)) _ (Plates.rad
              (KitParts.out o) s)) from (by
        obtain ⟨q0, q01⟩ := q00
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @ColdPage.rad_on _ _ (@Pages.toColdPage _ _ qi1) _ h1
        exact Sends.atHigh _ q1 (@sends_on _ _ _ _ _ _ _ _ _ _ _ _ _ _ q0 q01)); refine ⟨?_, ?_⟩))
    · intro; (set_option backward.isDefEq.respectTransparency false in
              rename_i qi1
              exact @rad z ρ o F s qi1)
    · exact fun I => Plot.app (Plates.legal_rad (KitParts.out o) I) (legal_auto s I)
  rad_rank_mass := by
    intro s l r h1 h2
    (suffices q0 : Scale.Mod ρ.L (Slot.muOn s l r) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @ColdPage.rad_rank_mass _ _ (@Pages.toColdPage _ _ qi1) _ _ _ h1 h2
        have q2 := @Portal.Maps.range _ _ _ _ _ _ _ _ _ _ _ _ _ (RadialView.slice (Plates.rad z s) l r) (RadialView.slice (Plates.rad (KitParts.out o) s) l r) (@Portal.Maps.sub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@rad z ρ o F s r)
          (@rad z ρ o F s l))
        have q3 := @Rules.span_eq _ _ _ (Hom.rank (RadialView.slice (Plates.rad z s) l r)) _ (Hom.rank (RadialView.slice (Plates.rad (KitParts.out o) s) l r)) _ (Portal.Matches.dim q2) (@unit_mul z ρ o F _ _ (@Tune.fix_res _ _ _ _ q0))
        exact Sends.atHigh _ q1 q3))
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Slot.muOn s l r
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.two q4
     let q6 := Tropic.Step.one q4
     have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q8 := (KitParts.out o).toParams
     have q9 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Scale.v ρ.L) q6) (Iff.refl (¬Grow 2 (Scale.v q8.G) 1)) (And.left (Settings.on_G q8.toSettings))
     let q10 := z.toSettings
     have q11 := And.right (@And.right _ _ (Settings.on_G q8.toSettings))
     have q12 := Tropic.Step.cmp_link q4 (Scale.v q10.sharp) (Scale.v ρ.L) q6 q11 (Tropic.Step.cmp_z _ _ _ _ q9)
     let q14 := Tropic.Step.zero q4
     have q16 := fun (q13 : Tropic.Good q4 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q4 true true (Slot.t s)) (Tropic.Op.ltNot q4 q14 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q4 (Slot.t s) true q13)
     let q18 := HB.ell (Slot.I s)
     have q20 := fun (q17 : Tropic.Good q4 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q4 true true q18) (Tropic.Op.ltNot q4 q14 q18) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q4 q18 true q17)
     let q21 := Slot.t s * Slot.ell s
     have q22 := Tropic.Step.prod_nz q4 (Slot.t s) q18 q21 rfl q16 q20
     let q23 := Params.slotCap q8
     let q24 := Tropic.Op.sub q4 |q2| q21
     let q25 := Params.floorWide q8
     let q26 := Scale.v (Params.d q8)
     let q27 := Scale.v q10.h
     let q28 := Tropic.Op.sub q4 |q2| (Tropic.Op.neg q4 q2)
     let q29 := Scale.v q10.r
     let q30 : (Tropic.Basis q4) := { base := 23, env := Tropic.fork q4 15 (Tropic.fork q4 7 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Slot.t s) fun h => q18))
                                        (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q21) fun h => Tropic.Step.cost q4 q23) (Tropic.fork q4 6 (fun h => q23) fun h => Scale.v (Scale.of 2 Scale.instBot._proof_1)))) (Tropic.fork q4 11
                                        (Tropic.fork q4 9 (Tropic.fork q4 8 (fun h => q24) fun h => q25) (Tropic.fork q4 10 (fun h => Tropic.Step.cost q4 q25) fun h => q26)) (Tropic.fork q4 13 (Tropic.fork q4 12 (fun h =>
                                        Tropic.Step.cost q4 q26) fun h => q10.bar) (Tropic.fork q4 14 (fun h => q27) fun h => Tropic.Step.cost q4 q27)))) (Tropic.fork q4 23 (Tropic.fork q4 19 (Tropic.fork q4 17 (Tropic.fork q4 16 (fun h =>
       Scale.v ρ.L) fun h => Tropic.Step.cost q4 (Scale.v ρ.L)) (Tropic.fork q4 18 (fun h => 2) fun h => Tropic.Op.sub q4 q6 q18)) (Tropic.fork q4 21 (Tropic.fork q4 20 (fun h => Tropic.Op.sub q4 (Scale.v ⊥) 2) fun h => Scale.v ⊥)
       (Tropic.fork q4 22 (fun h => Tropic.Op.sub q4 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) fun h => Tropic.Op.neg q4 q2))) (Tropic.fork q4 27 (Tropic.fork q4 25 (Tropic.fork q4 24 (fun h => q14) fun h => q28)
       (Tropic.fork q4 26 (fun h => |q2|) fun h => Tropic.Op.sub q4 |q2| q2)) (Tropic.fork q4 29 (Tropic.fork q4 28 (fun h => Tropic.Op.sub q4 (Slot.t s) q23) fun h => Tropic.Step.cost q4 q29) (Tropic.fork q4 30 (fun h => q29) fun h =>
       Tropic.Op.sub q4 2 q29)))) }
     have q31 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q30 2 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 3 q18 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 4 q21 23 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q21) q22
     have q32 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v ρ.L) q23) q25) q26) q29) q27) _ q31
     have q33 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v ρ.L) q23) q25) q26) q29) q27)
     have q34 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q33)
     have q35 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q34)
     have q36 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q30 5 _ 23 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q35)
     let q37 := Scale.v q8.u
     have q38 := @Iff.mp _ (¬Tropic.Cmp q4 q37 q23 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q8)))
     have q39 := Tropic.spot_intro q4 q30 5 (Tropic.Step.cost q4 q23) 23 rfl rfl
     have q40 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v ρ.L) q23) q25) q26) q29) q27)
     have q41 := Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q30 6 q23 23 rfl rfl) _ _ q39 (Tropic.Step.cost_lb q4 q23) (Tropic.Step.cmp_z _ _ _ _ q38) q40
     have q42 := Tropic.spot_intro q4 q30 7 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 23 rfl rfl
     have q44 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q30 18 2 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 0 q6 23 rfl rfl) _ _ (Tropic.Op.castRow q4 2)
     have q45 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 q30 _ (@Tropic.Lin.radd q4 q30 _ _ (@Tropic.spot_intro q4 q30 19 _ 23 rfl rfl) q18 _ (Tropic.spot_intro q4 q30 3 q18 23 rfl rfl) q6 _ (Tropic.spot_intro q4 q30 0 q6 23 rfl rfl)
       (@Tropic.Op.subRow q4 q6 q18))) 2
     have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q30 _ (@Tropic.Lin.radd q4 q30 _ _ (@Tropic.spot_intro q4 q30 20 _ 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 18 2 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q30 21 _ 23 rfl rfl)
       (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.radd q4 q30 _ _ (@Tropic.spot_intro q4 q30 22 _ 23 rfl rfl) _ _ q42 _ _ (@Tropic.spot_intro q4 q30 21 _ 23 rfl rfl) (@Tropic.Op.subRow q4 _ _))
     have q47 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q44 _ q45) _ q46
     have q50 := fun (q48 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q6 q18)) => @Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q4 q18 q6) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q6 q18) (@Tropic.Step.sign_cover q4 _ q48))
     have q51 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q4 q30 19 _ 23 rfl rfl) (Classical.byContradiction q50)
     have q52 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 19)) q51 2
     have q53 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q47) _ q52
     have q54 := Tropic.spot_intro q4 q30 20 (Tropic.Op.sub q4 (Scale.v ⊥) 2) 23 rfl rfl
     have q55 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ _) Scale.v_bot)
     have q56 := Tropic.spot_intro q4 q30 22 (Tropic.Op.sub q4 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 23 rfl rfl
     have q57 := Tropic.Op.eqSub q4 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
     have q58 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) q57 rfl
     have q59 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ q56 (Tropic.Step.of_zero _ _ true q58)
     have q63 := fun (q43 : ¬Tropic.Promo q4 true q18 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q42 q43)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 22))) q59 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 20)) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q54 q55) _ q60 :);
       (Tropic.Lin.finish q4 q30 true q18 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q4 q30 3 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 23 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19))
          (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 20)) (Tropic.Pack.spot
          (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 22)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 23 21)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 19)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 20)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 23 22)))))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q61) 1 (@Tropic.checked q4 q30 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 q14 q18) (HB.ell_pos (Slot.I s))) :)
     have q64 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q63)
     have q65 := Tropic.Mag.weak _ _ _ q5 _ _ q42 _ _ (Tropic.spot_intro q4 q30 0 q6 23 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q5 _ _ q64 q20) q40
     have q66 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q32 _ q36) _ (Tropic.Mag.plus _ _ _ _ q41 _ q65)
     have q68 := Tropic.spot_intro q4 q30 23 (Tropic.Op.neg q4 q2) 23 rfl rfl
     have q69 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q30 25 q28 23 rfl rfl) _ _ q68 _ _ (Tropic.spot_intro q4 q30 26 (|q2|) 23 rfl rfl) (Tropic.Op.subRow q4 (|q2|) (Tropic.Op.neg q4 q2))
     have q70 := Tropic.Lin.rzPlus _ _ _ q69 _ (@Tropic.Lin.rzNeg q4 q30 _ (@Tropic.Lin.radd q4 q30 q24 _ (Tropic.spot_intro q4 q30 8 q24 23 rfl rfl) q21 _ (Tropic.spot_intro q4 q30 4 q21 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 26
       (|q2|) 23 rfl rfl) (@Tropic.Op.subRow q4 _ q21)))
     have q71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q30 _ (@Tropic.Lin.radd q4 q30 _ _ (@Tropic.spot_intro q4 q30 23 _ 23 rfl rfl) q2 _ (Tropic.spot_intro q4 q30 1 q2 23 rfl rfl) q14 _
       (@Tropic.spot_intro q4 q30 24 q14 23 rfl rfl) (@Tropic.Op.negRow q4 q2))) _ q70
     have q72 := Tropic.Lin.ofGood _ _ false q2 true _ _ (Tropic.spot_intro q4 q30 24 q14 23 rfl rfl) rfl
     have q73 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q71) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24))) q72
     have q75 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v ρ.L) q29) q27) q23) q25) q26)
     have q76 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q75)
     have q77 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q76)
     have q78 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q30 29 _ 23 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q77)
     have q80 := Tropic.Lin.rzPlus _ _ _ q44 _ (@Tropic.Lin.rzPlus q4 q30 _ q45 _ (@Tropic.Lin.radd q4 q30 _ _ (@Tropic.spot_intro q4 q30 31 _ 23 rfl rfl) q29 _ (Tropic.spot_intro q4 q30 30 q29 23 rfl rfl) _ _
       (Tropic.spot_intro q4 q30 18 2 23 rfl rfl) (@Tropic.Op.subRow q4 _ q29)))
     have q83 := Tropic.spot_intro q4 q30 31 (Tropic.Op.sub q4 2 q29) 23 rfl rfl
     have q84 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 q29)) (Tropic.Op.leSub q4 2 q29) (@Scale.two_le _)
     have q85 := Tropic.Lin.plus _ _ _ _ _ q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 31))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q83 q84)
     have q87 := fun (q79 : ¬Tropic.Promo q4 true q18 q29) => have q81 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q30 30 q29 23 rfl rfl) q79 :); have q82 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q80)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 30))) q81 :); (Tropic.Lin.finish q4 q30 true q18 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q4 q30 3 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 2))) (Tropic.Pack.plus
                                                                        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 23 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 31)) (Tropic.Pack.spot (Nat.pow 23 30))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 23 18)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 30)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 19)) 2)
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 31))))) (Tropic.Lin.plus _ _ _ _ _ q82 _ q85) 1 (@Tropic.checked q4 q30 _ 23 rfl rfl) (@Iff.mp _ _
       (Tropic.Op.ltNot q4 q14 q18) (HB.ell_pos (Slot.I s))) :)
     have q88 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q87)
     have q89 := Tropic.spot_intro q4 q30 29 (Tropic.Step.cost q4 q29) 23 rfl rfl
     have q90 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v ρ.L) q29) q27) q23) q25) q26)
     have q91 := Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q30 30 q29 23 rfl rfl) _ _ q89 (Tropic.Step.cost_lb q4 q29) (Tropic.Step.cmp_link _ q5 _ _ q88 q20) q90
     have q92 := Tropic.Mag.plus _ _ _ _ q91 _ (@Tropic.Mag.marked q4 q30 _ q23 _ q39 (@Tropic.Mag.rightMark q4 _ _ q23 q76))
     have q93 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q30 _ _ (@Tropic.Mag.ofUnit q4 q30 _ _ (@Tropic.Mag.ofOne q4 q30 _ (Tropic.spot_intro q4 q30 0 q6 23 rfl rfl))) _ (@Tropic.Mag.ofUnit q4 q30 _ _ q31)) _
       (Tropic.Mag.plus _ _ _ _ q78 _ q92)
     have q95 := Tropic.Lin.radd _ _ _ _ q68 _ _ (Tropic.spot_intro q4 q30 1 q2 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 24 q14 23 rfl rfl) (Tropic.Op.negRow q4 q2)
     have q96 := Tropic.Lin.rzPlus _ _ _ q95 _ (@Tropic.Lin.rzNeg q4 q30 _ (@Tropic.Lin.radd q4 q30 _ _ (@Tropic.spot_intro q4 q30 27 _ 23 rfl rfl) q2 _ (Tropic.spot_intro q4 q30 1 q2 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 26
       (|q2|) 23 rfl rfl) (@Tropic.Op.subRow q4 _ q2)))
     have q97 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q30 _ q69) _ (@Tropic.Lin.rzTimes q4 q30 _ (@Tropic.Lin.radd q4 q30 q24 _ (Tropic.spot_intro q4 q30 8 q24 23 rfl rfl) q21 _ (Tropic.spot_intro q4 q30 4 q21 23 rfl rfl) _ _
       (Tropic.spot_intro q4 q30 26 (|q2|) 23 rfl rfl) (@Tropic.Op.subRow q4 _ q21)) 2)
     have q98 := Tropic.Lin.ofZero _ _ true q28 _ (Tropic.Lin.rzPlus _ _ _ q96 _ q97)
     have q99 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q14)
     have q100 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q4 q30 24 q14 23 rfl rfl) q99
     have q101 := Tropic.Lin.plus _ _ _ _ _ q98 (Tropic.Pack.spot (Nat.pow 23 24)) q100
     have q104 := @Iff.mp (|q2| ≤ Slot.mu s) (Tropic.Good q4 true true q24) (Tropic.Op.leSub q4 (|q2|) q21) (Slot.abs_muOn s l r)
     have q105 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q4 q30 8 q24 23 rfl rfl) q104
     have q106 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q105 2
     have q107 := Tropic.Lin.ofGood _ _ true q28 false _ _ (@Tropic.spot_intro q4 q30 27 _ 23 rfl rfl) (Tropic.Op.maxX q4 q2 (Tropic.Op.neg q4 q2))
     have q119 := Tropic.spot_intro q4 q30 28 (Tropic.Op.sub q4 (Slot.t s) q23) 23 rfl rfl
     have q120 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Slot.t s) q23)) (Tropic.Op.leSub q4 (Slot.t s) q23) (@And.right _ _ (@And.right _ _ h1))
     have q121 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q119 q120
     have q125 := fun (q117 : ¬Tropic.Promo q4 true (Slot.t s) q23) => have q118 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q30 6 q23 23 rfl rfl) q117 :); have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 6))) q118 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 28))) q121 :); have q123 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q30 _ _ _ (@Tropic.Lin.radd q4 q30 _ _
       (@Tropic.spot_intro q4 q30 28 _ 23 rfl rfl) q23 _ (Tropic.spot_intro q4 q30 6 q23 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 2 (Slot.t s) 23 rfl rfl) (@Tropic.Op.subRow q4 _ q23))) _ q122 :);
       (Tropic.Lin.finish q4 q30 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q4 q30 2 (Slot.t s) 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 28))
          (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 28))))) q123 0
          (@Tropic.checked q4 q30 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 q14 (Slot.t s)) (Slot.t_pos s)) :)
     have q126 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q125)
     have q127 := Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q30 2 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 6 q23 23 rfl rfl) q126 q16 q90
     have q131 := @Iff.mp _ (¬Tropic.Cmp q4 q29 q27 q6) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
     have q132 := Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q30 14 q27 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q30 15 _ 23 rfl rfl) (Tropic.Step.cost_lb q4 q27) (Tropic.Step.cmp_z _ _ _ _ q131) q90
     have q133 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 q30 _ q27 _ (@Tropic.spot_intro q4 q30 15 _ 23 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ q27 (Tropic.Mag.leftMark _ _ _ _ q76))) _ q132
     have q134 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q30 _ _ (@Tropic.Mag.ofOne q4 q30 _ (Tropic.spot_intro q4 q30 0 q6 23 rfl rfl))) _ q133
     have q135 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 0 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 14 q27 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))) q12 _ q134
       (@Tropic.checked q4 q30 _ 23 rfl rfl)
     have q136 := Tropic.spot_intro q4 q30 16 (Scale.v ρ.L) 23 rfl rfl
     have q137 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q30 _ _ (@Tropic.Mag.ofOne q4 q30 _ (Tropic.spot_intro q4 q30 0 q6 23 rfl rfl))) _ (@Tropic.Mag.plus q4 q30 _ _ (@Tropic.Mag.marked q4 q30 _ _ _
       (@Tropic.spot_intro q4 q30 17 _ 23 rfl rfl) (@Tropic.Mag.leftMark q4 _ _ q29 q77)) _ (@Tropic.Mag.weak q4 q30 _ q5 _ _ q136 _ _ (@Tropic.spot_intro q4 q30 17 _ 23 rfl rfl) (@Tropic.Step.cost_lb q4 _)
       (Tropic.Step.cmp_z _ _ _ _ q9) q90))
     have q138 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 0 q6 23 rfl rfl) _ _ q136 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ (Settings.on_G q8.toSettings)))) q12 _ q137
       (@Tropic.checked q4 q30 _ 23 rfl rfl)
     have q140 := @Iff.mp _ (¬Tropic.Cmp q4 q23 q25 q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q8)))
     have q141 := @Iff.mp _ (¬Tropic.Cmp q4 q37 q25 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q8)))
     have q142 := Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q30 9 q25 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q30 10 _ 23 rfl rfl) (Tropic.Step.cost_lb q4 q25) (Tropic.Step.cmp_z _ _ _ _ q141) q90
     have q143 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 q30 _ q25 _ (@Tropic.spot_intro q4 q30 10 _ 23 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ q25 (Tropic.Mag.leftMark _ _ _ _ q75))) _ q142
     have q144 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q30 _ _ (@Tropic.Mag.ofOne q4 q30 _ (Tropic.spot_intro q4 q30 0 q6 23 rfl rfl))) _ q143
     have q145 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 0 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 9 q25 23 rfl rfl) q140 q12 _ q144 (@Tropic.checked q4 q30 _ 23 rfl rfl)
     have q146 := @Iff.mp _ (¬Tropic.Cmp q4 q25 q26 q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q8)))
     have q147 := @Iff.mp _ (¬Tropic.Cmp q4 q37 q26 q6) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q8))
     have q148 := Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q30 11 q26 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q30 12 _ 23 rfl rfl) (Tropic.Step.cost_lb q4 q26) (Tropic.Step.cmp_z _ _ _ _ q147) q90
     have q149 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 q30 _ q26 _ (@Tropic.spot_intro q4 q30 12 _ 23 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ q26 q75)) _ q148
     have q150 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q30 _ _ (@Tropic.Mag.ofOne q4 q30 _ (Tropic.spot_intro q4 q30 0 q6 23 rfl rfl))) _ q149
     have q151 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 0 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 11 q26 23 rfl rfl) q146 q12 _ q150 (@Tropic.checked q4 q30 _ 23 rfl rfl)
     have q153 := @Iff.mp _ (¬Tropic.Cmp q4 q37 q10.bar q6) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q10))
     have q154 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 q30 13 _ 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 0 q6 23 rfl rfl) (@And.right _ _ (@Settings.on_r _)) (Tropic.Step.cmp_z _ _ _ _ q153) (Tropic.Mag.rightMark _ _ _ _ q77)
     have q155 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 0 q6 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q30 13 _ 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q8))) q12 _ q154
       (@Tropic.checked q4 q30 _ 23 rfl rfl)
     have q162 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q30 _ _ (@Tropic.Mag.ofOne q4 q30 _ (Tropic.spot_intro q4 q30 0 q6 23 rfl rfl))) _ (@Tropic.Mag.plus q4 q30 _ _ (@Tropic.Mag.marked q4 q30 _ q25 _
       (@Tropic.spot_intro q4 q30 10 _ 23 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ q25 (Tropic.Mag.leftMark _ _ _ _ q34))) _ (@Tropic.Mag.weak q4 q30 _ q5 q25 _ (Tropic.spot_intro q4 q30 9 q25 23 rfl rfl) _ _
       (@Tropic.spot_intro q4 q30 10 _ 23 rfl rfl) (Tropic.Step.cost_lb q4 q25) (Tropic.Step.cmp_z _ _ _ _ q141) q40))
     have q163 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 0 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 9 q25 23 rfl rfl) q140 q12 _ q162 (@Tropic.checked q4 q30 _ 23 rfl rfl)
     have q164 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q30 _ _ (@Tropic.Mag.ofOne q4 q30 _ (Tropic.spot_intro q4 q30 0 q6 23 rfl rfl))) _ (@Tropic.Mag.plus q4 q30 _ _ (@Tropic.Mag.marked q4 q30 _ q26 _
       (@Tropic.spot_intro q4 q30 12 _ 23 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ q26 q34)) _ (@Tropic.Mag.weak q4 q30 _ q5 q26 _ (Tropic.spot_intro q4 q30 11 q26 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q30 12 _ 23 rfl rfl)
       (Tropic.Step.cost_lb q4 q26) (Tropic.Step.cmp_z _ _ _ _ q147) q40))
     have q165 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 0 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 11 q26 23 rfl rfl) q146 q12 _ q164 (@Tropic.checked q4 q30 _ 23 rfl rfl)
     have q167 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 0 q6 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q30 13 _ 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q8))) q12 _
       (@Tropic.Mag.weak q4 q30 _ q29 _ _ (@Tropic.spot_intro q4 q30 13 _ 23 rfl rfl) q6 _ (Tropic.spot_intro q4 q30 0 q6 23 rfl rfl) (@And.right _ _ (@Settings.on_r _)) (Tropic.Step.cmp_z _ _ _ _ q153) (@Tropic.Mag.rightMark q4 _ _ q29
       (Tropic.Mag.leftMark _ _ _ _ q33))) (@Tropic.checked q4 q30 _ 23 rfl rfl)
     have q168 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q30 _ _ (@Tropic.Mag.ofOne q4 q30 _ (Tropic.spot_intro q4 q30 0 q6 23 rfl rfl))) _ (@Tropic.Mag.plus q4 q30 _ _ (@Tropic.Mag.marked q4 q30 _ q27 _
       (@Tropic.spot_intro q4 q30 15 _ 23 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ q27 q33)) _ (@Tropic.Mag.weak q4 q30 _ q5 q27 _ (Tropic.spot_intro q4 q30 14 q27 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q30 15 _ 23 rfl rfl)
       (Tropic.Step.cost_lb q4 q27) (Tropic.Step.cmp_z _ _ _ _ q131) q40))
     have q169 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 0 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 14 q27 23 rfl rfl) q131 q12 _ q168 (@Tropic.checked q4 q30 _ 23 rfl rfl)
     have q171 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q30 _ _ (@Tropic.Mag.ofOne q4 q30 _ (Tropic.spot_intro q4 q30 0 q6 23 rfl rfl))) _ (@Tropic.Mag.plus q4 q30 _ _ (@Tropic.Mag.marked q4 q30 _ _ _
       (@Tropic.spot_intro q4 q30 17 _ 23 rfl rfl) (@Tropic.Mag.leftMark q4 _ _ q23 q35)) _ (@Tropic.Mag.weak q4 q30 _ q5 _ _ q136 _ _ (@Tropic.spot_intro q4 q30 17 _ 23 rfl rfl) (@Tropic.Step.cost_lb q4 _)
       (Tropic.Step.cmp_z _ _ _ _ q9) q40))
     have q172 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 0 q6 23 rfl rfl) _ _ q136 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ (Settings.on_G q8.toSettings)))) q12 _ q171
       (@Tropic.checked q4 q30 _ 23 rfl rfl)
     have q184 := Tropic.Lin.ofGood _ _ true q24 false _ _ (Tropic.spot_intro q4 q30 25 q28 23 rfl rfl) (Tropic.Op.maxY q4 q2 (Tropic.Op.neg q4 q2))
     have q188 := Tropic.Lin.ofGood _ _ true q24 false _ _ (@Tropic.spot_intro q4 q30 27 _ 23 rfl rfl) (Tropic.Op.maxX q4 q2 (Tropic.Op.neg q4 q2))
     have q190 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q4 q30 24 q14 23 rfl rfl) q99
     have q191 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q30 _ q24 _ (Tropic.Lin.rzPlus _ _ _ q96 _ q97)) (Tropic.Pack.spot (Nat.pow 23 24)) q190
     have q201 := Tropic.checked q4 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))))) 23 rfl rfl
     have q206 := fun (q1 : ¬Scale.Mod ρ.L q2) => have q157 := (fun (q74 : Tropic.Cmp q4 q5 q2 q28) => have q112 := (fun (q109 : Tropic.Good q4 true true q28) => have q110 := (Tropic.Step.sign_zero _ q28 (Tropic.Op.maxY q4 q2
       (Tropic.Op.neg q4 q2)) q109 :); (Tropic.Step.cmp_link _ _ _ _ q74 (Tropic.Step.cmp_z q4 (Scale.v ρ.L) q2 q6 q1) q110 :) :); have q114 := (fun (q94 : ¬Tropic.Cmp q4 q5 q28 q21) => have q102 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q4 q30 4 q21 23 rfl rfl) q94 :); have q103 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q102 2 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 23 27)) q107 _ (Tropic.Lin.plus _ _ _ _ _ q103 _ q106) :); (Tropic.Lin.finish q4 q30 true q28 true (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.spot_intro q4 q30 25 q28 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 23)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24)))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 27)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.Pack.spot (Nat.pow 23 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot
       (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26)))) 2))) (Tropic.Pack.spot (Nat.pow 23 24))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 27)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 4))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q101 _ q108) 0 (@Tropic.checked q4 q30 _ 23 rfl rfl) q112 :) :);
       have q115 := (Tropic.Step.cmp_link _ _ _ _ q74 (Tropic.Step.cmp_z q4 (Scale.v ρ.L) q2 q6 q1) :); have q116 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q30 25 q28 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 4 q21 23 rfl rfl)
       (Classical.byContradiction q114) q115 q90 :); have q128 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q30 _ q5 q2 _ (Tropic.spot_intro q4 q30 1 q2 23 rfl rfl) q28 _ (Tropic.spot_intro q4 q30 25 q28 23 rfl rfl) q74
       (@Tropic.Step.cmp_z q4 _ q2 q6 q1) q90) _ (Tropic.Mag.plus _ _ _ _ q116 _ q127) :); have q129 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q30 _ _ (@Tropic.Mag.weak q4 q30 _ q5 q23 _
       (Tropic.spot_intro q4 q30 6 q23 23 rfl rfl) _ _ q39 (Tropic.Step.cost_lb q4 q23) (Tropic.Step.cmp_z _ _ _ _ q38) q90) _ (@Tropic.Mag.weak q4 q30 _ q5 q18 _ (Tropic.spot_intro q4 q30 3 q18 23 rfl rfl) q29 _
       (Tropic.spot_intro q4 q30 30 q29 23 rfl rfl) q88 q20 q90)) _ q128 :); have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 0 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 1 q2 23 rfl rfl) q1 q12 _
       (Tropic.Mag.plus _ _ _ _ q93 _ q129) (@Tropic.checked q4 q30 _ 23 rfl rfl) :); have q139 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q130 q135) q138 :); have q152 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q139 q145) q151 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q152 q155) :) :); have q158 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q30 25 q28 23 rfl rfl) q157 :);
       have q174 := (fun (q159 : Tropic.Cmp q4 q5 q2 q21) => have q160 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q30 _ _ q32 _ (@Tropic.Mag.plus q4 q30 _ _ q36 _ q41)) _ (@Tropic.Mag.plus q4 q30 _ _ (@Tropic.Mag.plus q4 q30 _ _ q65 _
       (@Tropic.Mag.weak q4 q30 _ q5 q18 _ (Tropic.spot_intro q4 q30 3 q18 23 rfl rfl) _ _ q42 q64 q20 q40)) _ (@Tropic.Mag.plus q4 q30 _ _ (@Tropic.Mag.weak q4 q30 _ q5 q2 _ (Tropic.spot_intro q4 q30 1 q2 23 rfl rfl) q21 _
       (Tropic.spot_intro q4 q30 4 q21 23 rfl rfl) q159 (Tropic.Step.cmp_z q4 (Scale.v ρ.L) q2 q6 q1) q40) _ (@Tropic.Mag.weak q4 q30 _ q5 _ _ (Tropic.spot_intro q4 q30 2 (Slot.t s) 23 rfl rfl) q23 _
       (Tropic.spot_intro q4 q30 6 q23 23 rfl rfl) q126 q16 q40))) :); have q161 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 0 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 1 q2 23 rfl rfl) q1 q12 _ q160
       (@Tropic.checked q4 q30 _ 23 rfl rfl) :); have q166 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q161 q163) q165 :); have q170 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q166 q167) q169 :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q170 q172) :) :); have q175 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q30 4 q21 23 rfl rfl) q174 :); have q180 := (fun (q67 : ¬Tropic.Cmp q4 q5 q2 q24) =>
       have q176 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q30 8 q24 23 rfl rfl) q67 :); have q177 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 4)) q175 (Tropic.Pack.spot (Nat.pow 23 8)) q176 :);
       have q178 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25))) q158 _ q177 :); (Tropic.Lin.finish q4 q30 false q2 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q4 q30 1 q2 23 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 23)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.Pack.spot (Nat.pow 23 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24)))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 25))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Lin.plus _ _ _ _ _ q73 _ q178) 0 (@Tropic.checked q4 q30 _ 23 rfl rfl) (Tropic.Step.cmp_z q4
       (Scale.v ρ.L) q2 q6 q1) :) :); have q181 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q30 1 q2 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 8 q24 23 rfl rfl) (Classical.byContradiction q180) (Tropic.Step.cmp_z q4
       (Scale.v ρ.L) q2 q6 q1) q40 :); have q182 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q30 _ q5 q18 _ (Tropic.spot_intro q4 q30 3 q18 23 rfl rfl) _ _ q42 q64 q20 q40) _ q181 :); have q194 := (fun
       (q192 : Tropic.Good q4 true false q24) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q180) (Tropic.Step.cmp_z q4 (Scale.v ρ.L) q2 q6 q1) (Tropic.Step.sign_zero _ _ q192 q104) :); have q196 := (fun
       (q183 : ¬Tropic.Cmp q4 q5 q24 q21) => have q185 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q30 4 q21 23 rfl rfl) q183 :); have q186 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 4))) q185 2 :); have q187 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 25)) q184 _ q186 :); have q189 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 27)) q188 _ q187 :);
       (Tropic.Lin.finish q4 q30 true q24 false (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q4 q30 8 q24 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 23 23)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 27)) (Tropic.Pack.spot
       (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.Pack.spot (Nat.pow 23 23)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 26)))) 2))) (Tropic.Pack.spot (Nat.pow 23 24))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 27)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 4))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q191 _ q189) 1 (@Tropic.checked q4 q30 _ 23 rfl rfl) q194 :) :); have q197 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q180) (Tropic.Step.cmp_z q4
       (Scale.v ρ.L) q2 q6 q1) :); have q198 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q30 8 q24 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 4 q21 23 rfl rfl) (Classical.byContradiction q196) q197 q40 :);
       have q199 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q30 _ q5 _ _ (Tropic.spot_intro q4 q30 2 (Slot.t s) 23 rfl rfl) q23 _ (Tropic.spot_intro q4 q30 6 q23 23 rfl rfl) q126 q16 q40) _ q198 :);
       have q200 := (Tropic.Mag.plus _ _ _ _ q66 _ (Tropic.Mag.plus _ _ _ _ q182 _ q199) :); have q202 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 0 q6 23 rfl rfl) _ _
       (Tropic.spot_intro q4 q30 1 q2 23 rfl rfl) q1 q12 _ q200 q201 :); have q203 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q202 q163) q165 :); have q204 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q203 q167) q169 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q204 q172) :)
     exact Classical.byContradiction q206)
  res_rad := by
    intro s t h1 h2 a
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @ColdPage.res_rad _ _ (@Pages.toColdPage _ _ qi1) _ _ h1 h2 a
     exact Sends.atHigh _ q1 (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@res z ρ o F s t) (@rad z ρ o F s a)) (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
       (@rad z ρ o F t a) (@res z ρ o F s t))))
  rad_br := by
    intro s A h1 h2 a
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @ColdPage.rad_br _ _ (@Pages.toColdPage _ _ qi1) _ _ h1 h2 a
     exact Sends.atHigh _ q1 (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@rad z ρ o F s a) (@br z ρ o F s A)) (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
       (@br z ρ o F s A) (@rad z ρ o F s a))))
