-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Sessions
public import OAI.NumberTheory.EllipticRank.Flux.Target

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

namespace Mix
variable {t : Template m.C}

/-- Stack approachability rounds in `Big`, controlling penalty, security cost
  and individual pay. -/
theorem mix (g : ∀ d : Menu p, d.Delivery t) :
    ∃ y : p.Slip t Big, Legal y ∧ y.pen ≤ y.width / 100 ∧ y.warn ≤ tier z 16 ∧
      tier z 10 * (1 / tier z 8) ≤ y.width ∧ ∀ j, y.pay j ≤ tier z 10 / tier z 9 := by
  obtain ⟨d,h⟩ := strategy p
  obtain ⟨x,l,f⟩ := sessions g d
  obtain ⟨c,k⟩ := rounds h l f
  obtain ⟨y,ly,pn,w,e,a⟩ := Slip.reel round_room (fun i => x (c i)) (by exact fun I => plot_fun fun J r x_1 a => Plot.app (l J) (Plot.app (legal_ieval_const c J) ‹Plot x_1›))
  have q : z.G.res (hcard Round) = tier z 10 := by rw [Round,hcard_hFin]; rfl
  refine ⟨y,ly,pn.trans ?_,w.trans ?_,?_,fun j => (a j).le.trans (k j)⟩
  · rw [e,div_eq_inv_mul, ← Scale.sum_mul]
    · refine Scale.sum_mono (by exact fun I => plot_fun fun J r x_1 a => Plot.app (Slip.legal_pen J) (Plot.app (l J) (Plot.app (legal_ieval_const c J) ‹Plot x_1›)))
        (by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Scale.legal_mul J) (legal_auto 100⁻¹ J)) (Plot.app (Slip.legal_width J) (Plot.app (l J) (Plot.app (legal_ieval_const c J) ‹Plot x_1›)))) (fun i => ?_)
      rw [← div_eq_inv_mul]
      exact (f (c i)).pen
    · exact fun I => plot_fun fun J r x_1 a => Plot.app (Slip.legal_width J) (Plot.app (l J) (Plot.app (legal_ieval_const c J) ‹Plot x_1›))
  · calc
      _ ≤ Scale.sum (fun _ : Round => 2 * tier z 15) :=
        Scale.sum_mono (by exact fun I => plot_fun fun J r x_1 a => Plot.app (Slip.legal_warn J) (Plot.app (l J) (Plot.app (legal_ieval_const c J) ‹Plot x_1›))) (by exact fun I => plot_fun fun J r x a => legal_auto (2 * tier z 15) J)
          (fun i => (f (c i)).warn)
      _ ≤ _ := by rw [Scale.sum_const,q]; (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qqi1
                                           have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           let qq3 := tier z 10 * (2 * tier z 15)
                                           have qq4 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 16) 50 rfl)
                                           have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let qq6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
                                           let qq7 := Ej 16
                                           let qq8 := Tropic.Step.one qq6
                                           have qq9 := @Iff.mp _ (¬Tropic.Cmp qq6 qq7 (Ej 50) qq8) (@Iff.refl _) qq4
                                           let qq10 := Scale.v z.G
                                           have qq11 := Tropic.Step.cmp_link qq6 qq10 (Ej 50) qq8 (@high_size _ qqi1) (Tropic.Step.cmp_z _ _ _ _ qq9)
                                           let qq12 := Ej 10
                                           let qq13 := Ej 15
                                           let qq14 := Tropic.Mag.join qq6 (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 (Ej 0) qq12) qq13) qq7) qq10
                                           have qq15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark qq6 qq14)
                                           have qq16 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq15)
                                           let qq17 := Scale.R.val (Scale.res z.G qq12)
                                           let qq18 := qq12 - qq17
                                           let qq19 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) (Scale.R.val (tier z 15))
                                           let qq20 := Scale.R.val (tier z 10) * Scale.R.val (2 * tier z 15)
                                           let qq21 := Scale.R.val (Scale.res z.G qq13)
                                           let qq22 := Scale.R.val (Scale.res z.G qq7)
                                           let qq23 := qq7 - qq22
                                           let qq24 := Tropic.Op.sub qq6 qq20 qq22
                                           let qq25 := qq13 - qq21
                                           have qq26 := Tropic.spot_intro qq6 ({ base := 21, env := Tropic.fork qq6 7 (Tropic.fork qq6 3 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq8) fun h => qq12) (Tropic.fork qq6 2 (fun h =>
                                                                                   Tropic.Step.cost qq6 qq12) fun h => qq13)) (Tropic.fork qq6 5 (Tropic.fork qq6 4 (fun h => Tropic.Step.cost qq6 qq13) fun h => qq7) (Tropic.fork qq6 6
                                                                                   (fun h => Tropic.Step.cost qq6 qq7) fun h => Ej 50))) (Tropic.fork qq6 11 (Tropic.fork qq6 9 (Tropic.fork qq6 8 (fun h => qq18) fun h => qq17)
                                             (Tropic.fork qq6 10 (fun h => qq19) fun h => qq20)) (Tropic.fork qq6 13 (Tropic.fork qq6 12 (fun h => qq21) fun h => qq23) (Tropic.fork qq6 14 (fun h => qq22) (Tropic.fork qq6 15 (fun h => qq24)
                                             fun h => qq25)))) }) 2 (Tropic.Step.cost qq6 qq12) 21 rfl rfl
                                           have qq27 := Tropic.Mag.marked _ _ _ _ _ qq26 (Tropic.Mag.rightMark _ _ _ _ qq16)
                                           have qq28 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 10 rfl)
                                           have qq29 := @Iff.mp _ (¬Tropic.Cmp qq6 (Ej 0) qq12 qq8) (@Iff.refl _) qq28
                                           let qq30 := Tropic.Step.two qq6
                                           have qq31 := Tropic.Mag.weak _ _ _ qq30 _ _ (@Tropic.spot_intro qq6 _ 1 qq12 21 rfl rfl) _ _ qq26 (Tropic.Step.cost_lb qq6 qq12) (Tropic.Step.cmp_z _ _ _ _ qq29) (Tropic.Mag.twoMark qq6 qq14)
                                           have qq32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 _ _ _ (@Tropic.Mag.ofOne qq6 _ _ (@Tropic.spot_intro qq6 _ 0 qq8 21 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ qq27 _ qq31)
                                           have qq33 := Tropic.spot_intro qq6 ({ base := 21, env := Tropic.fork qq6 7 (Tropic.fork qq6 3 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq8) fun h => qq12) (Tropic.fork qq6 2 (fun h =>
                                                                                   Tropic.Step.cost qq6 qq12) fun h => qq13)) (Tropic.fork qq6 5 (Tropic.fork qq6 4 (fun h => Tropic.Step.cost qq6 qq13) fun h => qq7) (Tropic.fork qq6 6
                                                                                   (fun h => Tropic.Step.cost qq6 qq7) fun h => Ej 50))) (Tropic.fork qq6 11 (Tropic.fork qq6 9 (Tropic.fork qq6 8 (fun h => qq18) fun h => qq17)
                                             (Tropic.fork qq6 10 (fun h => qq19) fun h => qq20)) (Tropic.fork qq6 13 (Tropic.fork qq6 12 (fun h => qq21) fun h => qq23) (Tropic.fork qq6 14 (fun h => qq22) (Tropic.fork qq6 15 (fun h => qq24)
                                             fun h => qq25)))) }) 0 qq8 21 rfl rfl
                                           have qq34 := Tropic.spot_intro qq6 ({ base := 21, env := Tropic.fork qq6 7 (Tropic.fork qq6 3 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq8) fun h => qq12) (Tropic.fork qq6 2 (fun h =>
                                                                                   Tropic.Step.cost qq6 qq12) fun h => qq13)) (Tropic.fork qq6 5 (Tropic.fork qq6 4 (fun h => Tropic.Step.cost qq6 qq13) fun h => qq7) (Tropic.fork qq6 6
                                                                                   (fun h => Tropic.Step.cost qq6 qq7) fun h => Ej 50))) (Tropic.fork qq6 11 (Tropic.fork qq6 9 (Tropic.fork qq6 8 (fun h => qq18) fun h => qq17)
                                             (Tropic.fork qq6 10 (fun h => qq19) fun h => qq20)) (Tropic.fork qq6 13 (Tropic.fork qq6 12 (fun h => qq21) fun h => qq23) (Tropic.fork qq6 14 (fun h => qq22) (Tropic.fork qq6 15 (fun h => qq24)
                                             fun h => qq25)))) }) 1 qq12 21 rfl rfl
                                           have qq35 := Tropic.checked qq6 ({ base := 21, env := Tropic.fork qq6 7 (Tropic.fork qq6 3 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq8) fun h => qq12) (Tropic.fork qq6 2 (fun h =>
                                                                                Tropic.Step.cost qq6 qq12) fun h => qq13)) (Tropic.fork qq6 5 (Tropic.fork qq6 4 (fun h => Tropic.Step.cost qq6 qq13) fun h => qq7) (Tropic.fork qq6 6 (fun h =>
                                                                                Tropic.Step.cost qq6 qq7) fun h => Ej 50))) (Tropic.fork qq6 11 (Tropic.fork qq6 9 (Tropic.fork qq6 8 (fun h => qq18) fun h => qq17) (Tropic.fork qq6 10
                                             (fun h => qq19) fun h => qq20)) (Tropic.fork qq6 13 (Tropic.fork qq6 12 (fun h => qq21) fun h => qq23) (Tropic.fork qq6 14 (fun h => qq22) (Tropic.fork qq6 15 (fun h => qq24) fun h => qq25)))) })
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.plus
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))))) 21 rfl rfl
                                           have qq36 := Tropic.Mag.forceOut _ _ _ _ _ _ qq33 _ _ qq34 qq29 qq11 _ qq32 qq35
                                           have qq37 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 10) 15 rfl)
                                           have qq38 := @Iff.mp _ (¬Tropic.Cmp qq6 qq12 qq13 qq8) (@Iff.refl _) qq37
                                           have qq39 := Tropic.spot_intro qq6 ({ base := 21, env := Tropic.fork qq6 7 (Tropic.fork qq6 3 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq8) fun h => qq12) (Tropic.fork qq6 2 (fun h =>
                                                                                   Tropic.Step.cost qq6 qq12) fun h => qq13)) (Tropic.fork qq6 5 (Tropic.fork qq6 4 (fun h => Tropic.Step.cost qq6 qq13) fun h => qq7) (Tropic.fork qq6 6
                                                                                   (fun h => Tropic.Step.cost qq6 qq7) fun h => Ej 50))) (Tropic.fork qq6 11 (Tropic.fork qq6 9 (Tropic.fork qq6 8 (fun h => qq18) fun h => qq17)
                                             (Tropic.fork qq6 10 (fun h => qq19) fun h => qq20)) (Tropic.fork qq6 13 (Tropic.fork qq6 12 (fun h => qq21) fun h => qq23) (Tropic.fork qq6 14 (fun h => qq22) (Tropic.fork qq6 15 (fun h => qq24)
                                             fun h => qq25)))) }) 3 qq13 21 rfl rfl
                                           have qq40 := Tropic.spot_intro qq6 ({ base := 21, env := Tropic.fork qq6 7 (Tropic.fork qq6 3 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq8) fun h => qq12) (Tropic.fork qq6 2 (fun h =>
                                                                                   Tropic.Step.cost qq6 qq12) fun h => qq13)) (Tropic.fork qq6 5 (Tropic.fork qq6 4 (fun h => Tropic.Step.cost qq6 qq13) fun h => qq7) (Tropic.fork qq6 6
                                                                                   (fun h => Tropic.Step.cost qq6 qq7) fun h => Ej 50))) (Tropic.fork qq6 11 (Tropic.fork qq6 9 (Tropic.fork qq6 8 (fun h => qq18) fun h => qq17)
                                             (Tropic.fork qq6 10 (fun h => qq19) fun h => qq20)) (Tropic.fork qq6 13 (Tropic.fork qq6 12 (fun h => qq21) fun h => qq23) (Tropic.fork qq6 14 (fun h => qq22) (Tropic.fork qq6 15 (fun h => qq24)
                                             fun h => qq25)))) }) 4 (Tropic.Step.cost qq6 qq13) 21 rfl rfl
                                           have qq41 := Tropic.Mag.weak _ _ _ qq30 _ _ qq39 _ _ qq40 (Tropic.Step.cost_lb qq6 qq13) (Tropic.Step.cmp_z _ _ _ _ qq38) (Tropic.Mag.twoMark qq6 qq14)
                                           have qq42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq6 _ qq14 qq13 _ (@Tropic.spot_intro qq6 _ 4 _ 21 rfl rfl) (@Tropic.Mag.rightMark qq6 qq14 _ qq13
                                             (Tropic.Mag.leftMark _ _ _ _ qq15))) _ qq41
                                           have qq43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 _ qq14 _ (@Tropic.Mag.ofOne qq6 _ _ qq33)) _ qq42
                                           have qq44 := Tropic.checked qq6 ({ base := 21, env := Tropic.fork qq6 7 (Tropic.fork qq6 3 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq8) fun h => qq12) (Tropic.fork qq6 2 (fun h =>
                                                                                Tropic.Step.cost qq6 qq12) fun h => qq13)) (Tropic.fork qq6 5 (Tropic.fork qq6 4 (fun h => Tropic.Step.cost qq6 qq13) fun h => qq7) (Tropic.fork qq6 6 (fun h =>
                                                                                Tropic.Step.cost qq6 qq7) fun h => Ej 50))) (Tropic.fork qq6 11 (Tropic.fork qq6 9 (Tropic.fork qq6 8 (fun h => qq18) fun h => qq17) (Tropic.fork qq6 10
                                             (fun h => qq19) fun h => qq20)) (Tropic.fork qq6 13 (Tropic.fork qq6 12 (fun h => qq21) fun h => qq23) (Tropic.fork qq6 14 (fun h => qq22) (Tropic.fork qq6 15 (fun h => qq24) fun h => qq25)))) })
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.plus
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))) 21 rfl rfl
                                           have qq45 := Tropic.Mag.forceOut _ _ _ _ _ _ qq33 _ _ qq39 qq38 qq11 _ qq43 qq44
                                           have qq46 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 15) 16 rfl)
                                           have qq47 := @Iff.mp _ (¬Tropic.Cmp qq6 qq13 qq7 qq8) (@Iff.refl _) qq46
                                           have qq48 := Tropic.spot_intro qq6 ({ base := 21, env := Tropic.fork qq6 7 (Tropic.fork qq6 3 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq8) fun h => qq12) (Tropic.fork qq6 2 (fun h =>
                                                                                   Tropic.Step.cost qq6 qq12) fun h => qq13)) (Tropic.fork qq6 5 (Tropic.fork qq6 4 (fun h => Tropic.Step.cost qq6 qq13) fun h => qq7) (Tropic.fork qq6 6
                                                                                   (fun h => Tropic.Step.cost qq6 qq7) fun h => Ej 50))) (Tropic.fork qq6 11 (Tropic.fork qq6 9 (Tropic.fork qq6 8 (fun h => qq18) fun h => qq17)
                                             (Tropic.fork qq6 10 (fun h => qq19) fun h => qq20)) (Tropic.fork qq6 13 (Tropic.fork qq6 12 (fun h => qq21) fun h => qq23) (Tropic.fork qq6 14 (fun h => qq22) (Tropic.fork qq6 15 (fun h => qq24)
                                             fun h => qq25)))) }) 5 qq7 21 rfl rfl
                                           have qq49 := Tropic.spot_intro qq6 ({ base := 21, env := Tropic.fork qq6 7 (Tropic.fork qq6 3 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq8) fun h => qq12) (Tropic.fork qq6 2 (fun h =>
                                                                                   Tropic.Step.cost qq6 qq12) fun h => qq13)) (Tropic.fork qq6 5 (Tropic.fork qq6 4 (fun h => Tropic.Step.cost qq6 qq13) fun h => qq7) (Tropic.fork qq6 6
                                                                                   (fun h => Tropic.Step.cost qq6 qq7) fun h => Ej 50))) (Tropic.fork qq6 11 (Tropic.fork qq6 9 (Tropic.fork qq6 8 (fun h => qq18) fun h => qq17)
                                             (Tropic.fork qq6 10 (fun h => qq19) fun h => qq20)) (Tropic.fork qq6 13 (Tropic.fork qq6 12 (fun h => qq21) fun h => qq23) (Tropic.fork qq6 14 (fun h => qq22) (Tropic.fork qq6 15 (fun h => qq24)
                                             fun h => qq25)))) }) 6 (Tropic.Step.cost qq6 qq7) 21 rfl rfl
                                           have qq50 := Tropic.Mag.weak _ _ _ qq30 _ _ qq48 _ _ qq49 (Tropic.Step.cost_lb qq6 qq7) (Tropic.Step.cmp_z _ _ _ _ qq47) (Tropic.Mag.twoMark qq6 qq14)
                                           have qq51 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq6 _ qq14 qq7 _ (@Tropic.spot_intro qq6 _ 6 _ 21 rfl rfl) (@Tropic.Mag.rightMark qq6 qq14 _ qq7 qq15)) _ qq50
                                           have qq52 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 _ qq14 _ (@Tropic.Mag.ofOne qq6 _ _ qq33)) _ qq51
                                           have qq53 := Tropic.checked qq6 ({ base := 21, env := Tropic.fork qq6 7 (Tropic.fork qq6 3 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq8) fun h => qq12) (Tropic.fork qq6 2 (fun h =>
                                                                                Tropic.Step.cost qq6 qq12) fun h => qq13)) (Tropic.fork qq6 5 (Tropic.fork qq6 4 (fun h => Tropic.Step.cost qq6 qq13) fun h => qq7) (Tropic.fork qq6 6 (fun h =>
                                                                                Tropic.Step.cost qq6 qq7) fun h => Ej 50))) (Tropic.fork qq6 11 (Tropic.fork qq6 9 (Tropic.fork qq6 8 (fun h => qq18) fun h => qq17) (Tropic.fork qq6 10
                                             (fun h => qq19) fun h => qq20)) (Tropic.fork qq6 13 (Tropic.fork qq6 12 (fun h => qq21) fun h => qq23) (Tropic.fork qq6 14 (fun h => qq22) (Tropic.fork qq6 15 (fun h => qq24) fun h => qq25)))) })
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.plus
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))))) 21 rfl rfl
                                           have qq54 := Tropic.Mag.forceOut _ _ _ _ _ _ qq33 _ _ qq48 qq47 qq11 _ qq52 qq53
                                           have qq55 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq36 qq45) qq54
                                           have qq56 := Tropic.Mag.joinOut _ _ _ _ qq55 (@Tropic.Mag.forceOut qq6 _ qq14 qq7 qq8 _ qq33 _ _ (@Tropic.spot_intro qq6 _ 7 _ 21 rfl rfl) qq9 qq11 _ (@Tropic.Mag.weak qq6 _ qq14 qq10 _ _
                                             (@Tropic.spot_intro qq6 _ 7 _ 21 rfl rfl) qq8 _ qq33 (@high_size _ qqi1) (Tropic.Step.cmp_z _ _ _ _ qq9) (@Tropic.Mag.rightMark qq6 qq14 _ qq10 (Tropic.Mag.rootMark qq6 qq14)))
                                             (@Tropic.checked qq6 _ _ 21 rfl rfl))
                                           have qq59 := fun (qq57 : ¬Tropic.Cmp qq6 qq10 qq12 qq8) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut qq6 qq14 _ qq10 qq56
                                             (@Tropic.Mag.forceOut qq6 _ qq14 qq10 qq8 _ qq33 qq12 _ qq34 qq57 qq11 _ qq32 qq35))
                                           have qq60 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G qq12) (Classical.byContradiction qq59)
                                           have qq61 := @Iff.mp _ (¬Tropic.Cmp qq6 qq10 qq8 qq18) (@Iff.refl _) qq60
                                           let qq64 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) qq17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq6))
                                           let qq65 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) qq21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq6))
                                           let qq66 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) qq17 (nat_lit 1) qq65)
                                           have qq67 := Tropic.Op.scaleMul qq6 2 qq21 qq19 1 2 rfl (Tropic.Op.castRow qq6 2)
                                           have qq68 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq6) qq65
                                           have qq69 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq6) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq68 rfl
                                           have qq70 := Tropic.X.NF.scale qq6 qq21 qq19 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) qq65) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨2, 0, 0⟩) qq65) 0 2 1 0 rfl qq67
                                             (Tropic.X.NF.atom qq6 qq21) qq69
                                           have qq71 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq6) qq17 _ _ _ 1 qq68
                                           have qq72 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq6) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) qq71 rfl
                                           have qq73 := Tropic.X.NF.mul qq6 qq17 qq19 qq20 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) qq64) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨2, 0, 0⟩) qq65) qq66 (@Eq.refl
                                             (Hy ℝ) qq20) (Tropic.X.NF.atom qq6 qq17) qq70 qq72
                                           have qq75 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) qq17 (nat_lit 1) qq65) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                           have qq79 := fun (qq77 : ¬Tropic.Cmp qq6 qq10 qq7 qq8) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut qq6 qq14 _ qq10 qq56
                                             (@Tropic.Mag.forceOut qq6 _ qq14 qq10 qq8 _ qq33 qq7 _ qq48 qq77 qq11 _ qq52 qq53))
                                           have qq80 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G qq7) (Classical.byContradiction qq79)
                                           have qq81 := @Iff.mp _ (¬Tropic.Cmp qq6 qq10 qq8 qq23) (@Iff.refl _) qq80
                                           let qq83 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) qq22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq6))
                                           let qq84 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) qq7 (nat_lit 1)
                                             (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨0, 1, 0⟩) qq83)
                                           have qq85 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq6) qq83 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have qq86 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) qq7 (nat_lit 1)
                                             (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq6))))
                                           have qq87 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq6) _ _ _ _ _ qq85 qq86
                                           have qq88 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq6 qq7 qq22) (Tropic.X.NF.atom qq6 qq7) (Tropic.X.NF.atom qq6 qq22) qq87
                                           have qq90 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) qq7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq6))) (⟨1, 0, 0⟩)
                                             (⟨0, 1, 0⟩) rfl
                                           have qq91 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq6))
                                           have qq92 := @Cash.Proof.both _ (Tropic.X.NF.setup qq6) _ _ _ _ _ _ _ qq90 qq85 qq91
                                           let qq93 := Q 510000000
                                           have qq96 := fun (qq94 : ¬Tropic.Good qq6 true false qq93) => @Iff.mp (0 < qq93) (¬Tropic.Good qq6 true true qq93) (Tropic.Op.ltNot qq6 (Tropic.Step.zero qq6) qq93) (@And.left _ _ (@Q_large _))
                                             (Tropic.Step.sign_cover _ _ qq94)
                                           have qq97 := Tropic.X.D.good qq6 true qq22 false qq93 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) qq93 (nat_lit 1) (@Cash.Proof.eps
                                             (Hy ℝ) (Tropic.X.NF.setup qq6)))) (Tropic.X.NF.atom qq6 qq93) (Classical.byContradiction qq96)
                                           have qq98 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) qq7 (nat_lit 1)
                                             (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) qq93 (nat_lit 1) (@Cash.Proof.eps
                                             (Hy ℝ) (Tropic.X.NF.setup qq6))))
                                           have qq99 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                             (Tropic.X.NF.setup qq6) qq93 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                             (Tropic.X.NF.setup qq6) qq7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq6))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) qq83)
                                           have qq100 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq6) _ _ _ _ _ qq98 qq99
                                           have qq102 := @Iff.mp _ (Tropic.Good qq6 false false (Tropic.Op.sub qq6 (Ej 0) qq93)) (Tropic.Op.eqSub qq6 (Ej 0) qq93) (And.left (And.right (Ej_trigger 0)))
                                           have qq103 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) qq93 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq6))) (⟨0, 1, 0⟩)
                                             (⟨1, 0, 0⟩) rfl
                                           have qq104 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) (Ej 0) (nat_lit 1)
                                             (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq6))))
                                           have qq105 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq6) _ _ _ _ _ qq103 qq104
                                           have qq106 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq6 (Ej 0) qq93) (Tropic.X.NF.atom qq6 (Ej 0)) (Tropic.X.NF.atom qq6 qq93) qq105
                                           have qq107 := Tropic.X.D.good _ _ qq22 _ _ _ qq106 (Tropic.Step.of_zero _ _ false qq102)
                                           have qq108 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) qq7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq6))) (⟨0, 1, 0⟩)
                                             (⟨1, 0, 0⟩) rfl
                                           have qq109 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq6) _ _ _ _ _ qq108 qq104
                                           have qq110 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq6 (Ej 0) qq7) (Tropic.X.NF.atom qq6 (Ej 0)) (Tropic.X.NF.atom qq6 qq7) qq109
                                           have qq111 := @Iff.mp _ (Tropic.Good qq6 true true (Tropic.Op.sub qq6 (Ej 0) qq7)) (Tropic.Op.leSub qq6 (Ej 0) qq7) (@And.left _ _ (@Ej_trigger _))
                                           have qq112 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq6))) (⟨1, 0, 0⟩)
                                             (⟨0, 1, 0⟩) rfl
                                           have qq113 := @Cash.Proof.both _ (Tropic.X.NF.setup qq6) _ _ _ _ _ _ _ qq112 qq108 qq91
                                           have qq114 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq22 _ _ _ qq110 qq111) qq113
                                           have qq115 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) qq93 (nat_lit 1)
                                             (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) qq7 (nat_lit 1) (@Cash.Proof.eps
                                             (Hy ℝ) (Tropic.X.NF.setup qq6))))
                                           have qq116 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                             (Tropic.X.NF.setup qq6) qq93 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                             (Tropic.X.NF.setup qq6) qq7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq6)))))
                                           have qq117 := @Cash.Proof.both _ (Tropic.X.NF.setup qq6) _ _ _ _ _ _ _ qq112 qq115 qq116
                                           have qq118 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) qq93 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq6))) (⟨1, 0, 0⟩)
                                             (⟨0, 1, 0⟩) rfl
                                           have qq119 := @Cash.Proof.both _ (Tropic.X.NF.setup qq6) _ _ _ _ _ _ _ qq118 qq108 qq91
                                           have qq120 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) qq83)
                                           have qq121 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq6) _ _ _ _ _ qq119 qq120
                                           have qq129 := Tropic.spot_intro qq6 ({ base := 21, env := Tropic.fork qq6 7 (Tropic.fork qq6 3 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq8) fun h => qq12) (Tropic.fork qq6 2 (fun h =>
                                                                                    Tropic.Step.cost qq6 qq12) fun h => qq13)) (Tropic.fork qq6 5 (Tropic.fork qq6 4 (fun h => Tropic.Step.cost qq6 qq13) fun h => qq7) (Tropic.fork qq6 6
                                                                                    (fun h => Tropic.Step.cost qq6 qq7) fun h => Ej 50))) (Tropic.fork qq6 11 (Tropic.fork qq6 9 (Tropic.fork qq6 8 (fun h => qq18) fun h => qq17)
                                             (Tropic.fork qq6 10 (fun h => qq19) fun h => qq20)) (Tropic.fork qq6 13 (Tropic.fork qq6 12 (fun h => qq21) fun h => qq23) (Tropic.fork qq6 14 (fun h => qq22) (Tropic.fork qq6 15 (fun h => qq24)
                                             fun h => qq25)))) }) 14 qq22 21 rfl rfl
                                           have qq130 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark qq6 qq14)
                                           have qq135 := fun (qq76 : ¬Tropic.Good qq6 true false qq22) => have qq124 := (fun (qq82 : ¬Tropic.Promo qq6 true qq22 qq23) => have qq89 := (Tropic.X.D.lack qq6 qq22 true qq23 qq84 qq88 qq82 :);
                                             have qq101 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq89 qq92) qq97 qq100 :); have qq122 := (Tropic.X.D.plus _ _ _ _ _ _ qq101
                                             (Tropic.X.D.plus _ _ _ _ _ _ qq107 qq114 qq117) qq121 :); have qq123 := (Tropic.X.D.donePos _ _ _ _ qq122 (Tropic.X.NF.atom qq6 qq22) :); (qq76 qq123 :) :);
                                             have qq125 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq124) :); have qq127 := (fun (qq126 : Tropic.Good qq6 false false qq22) => qq76
                                             (Tropic.Step.of_zero qq6 qq22 false qq126) :); have qq128 := (Tropic.X.G.lower _ _ _ (XRTrop.val z.G (Scale.res z.G qq7)) rfl qq127 :); have qq131 := (Tropic.Mag.weak qq6
                                             ({ base := 21, env := Tropic.fork qq6 7 (Tropic.fork qq6 3 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq8) fun h => qq12) (Tropic.fork qq6 2 (fun h => Tropic.Step.cost qq6 qq12) fun h =>
                                                  qq13)) (Tropic.fork qq6 5 (Tropic.fork qq6 4 (fun h => Tropic.Step.cost qq6 qq13) fun h => qq7) (Tropic.fork qq6 6 (fun h => Tropic.Step.cost qq6 qq7) fun h => Ej 50))) (Tropic.fork qq6 11
                                             (Tropic.fork qq6 9 (Tropic.fork qq6 8 (fun h => qq18) fun h => qq17) (Tropic.fork qq6 10 (fun h => qq19) fun h => qq20)) (Tropic.fork qq6 13 (Tropic.fork qq6 12 (fun h => qq21) fun h => qq23)
                                             (Tropic.fork qq6 14 (fun h => qq22) (Tropic.fork qq6 15 (fun h => qq24) fun h => qq25)))) }) qq14 qq10 qq8 (Tropic.Pack.spot (Nat.pow 21 0)) qq33 qq22 (Tropic.Pack.spot
                                             (Nat.pow 21 14)) qq129 qq128 qq11 qq130 :); have qq132 := (Tropic.Mag.weak _ _ _ qq30 _ _ qq129 _ _ (@Tropic.spot_intro qq6 _ 13 qq23 21 rfl rfl) qq125 qq127 (Tropic.Mag.twoMark qq6 qq14) :);
                                             have qq133 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq6 _ 13 qq23 21 rfl rfl) _ _ qq33 qq81 (Tropic.Step.cmp_link _ qq30 _ _ qq125 qq127) _ (Tropic.Mag.plus _ _ _ _ qq131 _ qq132)
                                             (@Tropic.checked qq6 _ _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq56 qq133) :)
                                           have qq136 := Tropic.X.D.good _ _ qq24 _ _ (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) qq83) (Tropic.X.NF.atom qq6 qq22) (Classical.byContradiction qq135)
                                           have qq137 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨0, 2, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) qq17 (nat_lit 1) qq65))
                                             (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) qq83)
                                           have qq139 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq6) qq66
                                           have qq140 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq6) _ _ _ _ _ qq85 qq139
                                           have qq141 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq6 qq20 qq22) qq73 (Tropic.X.NF.atom qq6 qq22) qq140
                                           have qq142 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq6) qq83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have qq143 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) qq17 (nat_lit 1) qq65) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have qq144 := @Cash.Proof.both _ (Tropic.X.NF.setup qq6) _ _ _ _ _ _ _ qq143 qq142 qq91
                                           have qq153 := Tropic.Mag.rootMark qq6 (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 (Ej 0) qq12) qq13)
                                           have qq154 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq153)
                                           have qq155 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq26 qq154) _ (@Tropic.Mag.weak qq6 _ _ qq30 qq12 _ qq34 _ _ qq26 (Tropic.Step.cost_lb qq6 qq12) (Tropic.Step.cmp_z _ _ _ _ qq29)
                                             (@Tropic.Mag.twoMark qq6 _))
                                           have qq156 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 _ _ _ (@Tropic.Mag.ofOne qq6 _ _ qq33)) _ qq155
                                           have qq157 := Tropic.Mag.forceOut _ _ _ _ _ _ qq33 _ _ qq34 qq29 qq11 _ qq156 qq35
                                           have qq158 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 _ _ _ (@Tropic.Mag.ofOne qq6 _ _ qq33)) _ (@Tropic.Mag.plus qq6 _ _ _ (@Tropic.Mag.marked qq6 _ _ qq13 _ qq40
                                             (@Tropic.Mag.rightMark qq6 _ _ qq13 qq153)) _ (@Tropic.Mag.weak qq6 _ _ qq30 qq13 _ qq39 _ _ qq40 (Tropic.Step.cost_lb qq6 qq13) (Tropic.Step.cmp_z _ _ _ _ qq38) (@Tropic.Mag.twoMark qq6 _)))
                                           have qq159 := Tropic.Mag.forceOut _ _ _ _ _ _ qq33 _ _ qq39 qq38 qq11 _ qq158 qq44
                                           have qq160 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 (Ej 0) qq12) qq13) _ (@Tropic.Mag.ofOne qq6 _ _ qq33)
                                           have qq162 := Tropic.spot_intro qq6 ({ base := 21, env := Tropic.fork qq6 7 (Tropic.fork qq6 3 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq8) fun h => qq12) (Tropic.fork qq6 2 (fun h =>
                                                                                    Tropic.Step.cost qq6 qq12) fun h => qq13)) (Tropic.fork qq6 5 (Tropic.fork qq6 4 (fun h => Tropic.Step.cost qq6 qq13) fun h => qq7) (Tropic.fork qq6 6
                                                                                    (fun h => Tropic.Step.cost qq6 qq7) fun h => Ej 50))) (Tropic.fork qq6 11 (Tropic.fork qq6 9 (Tropic.fork qq6 8 (fun h => qq18) fun h => qq17)
                                             (Tropic.fork qq6 10 (fun h => qq19) fun h => qq20)) (Tropic.fork qq6 13 (Tropic.fork qq6 12 (fun h => qq21) fun h => qq23) (Tropic.fork qq6 14 (fun h => qq22) (Tropic.fork qq6 15 (fun h => qq24)
                                             fun h => qq25)))) }) 9 qq17 21 rfl rfl
                                           have qq163 := Tropic.spot_intro qq6 ({ base := 21, env := Tropic.fork qq6 7 (Tropic.fork qq6 3 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq8) fun h => qq12) (Tropic.fork qq6 2 (fun h =>
                                                                                    Tropic.Step.cost qq6 qq12) fun h => qq13)) (Tropic.fork qq6 5 (Tropic.fork qq6 4 (fun h => Tropic.Step.cost qq6 qq13) fun h => qq7) (Tropic.fork qq6 6
                                                                                    (fun h => Tropic.Step.cost qq6 qq7) fun h => Ej 50))) (Tropic.fork qq6 11 (Tropic.fork qq6 9 (Tropic.fork qq6 8 (fun h => qq18) fun h => qq17)
                                             (Tropic.fork qq6 10 (fun h => qq19) fun h => qq20)) (Tropic.fork qq6 13 (Tropic.fork qq6 12 (fun h => qq21) fun h => qq23) (Tropic.fork qq6 14 (fun h => qq22) (Tropic.fork qq6 15 (fun h => qq24)
                                             fun h => qq25)))) }) 10 qq19 21 rfl rfl
                                           have qq164 := Tropic.spot_intro qq6 ({ base := 21, env := Tropic.fork qq6 7 (Tropic.fork qq6 3 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq8) fun h => qq12) (Tropic.fork qq6 2 (fun h =>
                                                                                    Tropic.Step.cost qq6 qq12) fun h => qq13)) (Tropic.fork qq6 5 (Tropic.fork qq6 4 (fun h => Tropic.Step.cost qq6 qq13) fun h => qq7) (Tropic.fork qq6 6
                                                                                    (fun h => Tropic.Step.cost qq6 qq7) fun h => Ej 50))) (Tropic.fork qq6 11 (Tropic.fork qq6 9 (Tropic.fork qq6 8 (fun h => qq18) fun h => qq17)
                                             (Tropic.fork qq6 10 (fun h => qq19) fun h => qq20)) (Tropic.fork qq6 13 (Tropic.fork qq6 12 (fun h => qq21) fun h => qq23) (Tropic.fork qq6 14 (fun h => qq22) (Tropic.fork qq6 15 (fun h => qq24)
                                             fun h => qq25)))) }) 11 qq20 21 rfl rfl
                                           have qq167 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq26 qq154) _ (@Tropic.Mag.plus qq6 _ _ _ (@Tropic.Mag.weak qq6 _ _ qq30 qq12 _ qq34 _ _ qq26 (Tropic.Step.cost_lb qq6 qq12)
                                             (Tropic.Step.cmp_z _ _ _ _ qq29) (@Tropic.Mag.twoMark qq6 _)) _ (@Tropic.Mag.marked qq6 _ _ qq13 _ qq40 (@Tropic.Mag.rightMark qq6 _ _ qq13 qq153)))
                                           have qq179 := Tropic.spot_intro qq6 ({ base := 21, env := Tropic.fork qq6 7 (Tropic.fork qq6 3 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq8) fun h => qq12) (Tropic.fork qq6 2 (fun h =>
                                                                                    Tropic.Step.cost qq6 qq12) fun h => qq13)) (Tropic.fork qq6 5 (Tropic.fork qq6 4 (fun h => Tropic.Step.cost qq6 qq13) fun h => qq7) (Tropic.fork qq6 6
                                                                                    (fun h => Tropic.Step.cost qq6 qq7) fun h => Ej 50))) (Tropic.fork qq6 11 (Tropic.fork qq6 9 (Tropic.fork qq6 8 (fun h => qq18) fun h => qq17)
                                             (Tropic.fork qq6 10 (fun h => qq19) fun h => qq20)) (Tropic.fork qq6 13 (Tropic.fork qq6 12 (fun h => qq21) fun h => qq23) (Tropic.fork qq6 14 (fun h => qq22) (Tropic.fork qq6 15 (fun h => qq24)
                                             fun h => qq25)))) }) 12 qq21 21 rfl rfl
                                           have qq180 := Tropic.Mag.twoMark qq6 (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 (Ej 0) qq12) qq13)
                                           have qq190 := fun (qq186 : Tropic.Cmp qq6 qq30 qq7 qq23) => have qq187 := (Tropic.Step.cmp_link _ _ _ _ qq186 (Tropic.Step.cmp_z _ _ _ _ qq47) :); have qq188 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                             (@Tropic.spot_intro qq6 _ 13 qq23 21 rfl rfl) _ _ qq33 qq81 qq187 _ (@Tropic.Mag.plus qq6 _ qq14 _ (@Tropic.Mag.strong qq6 _ qq14 qq13 qq8 _ qq33 qq7 _ qq48 qq47 qq11) _
                                             (@Tropic.Mag.weak qq6 _ qq14 qq30 qq7 _ qq48 qq23 _ (@Tropic.spot_intro qq6 _ 13 qq23 21 rfl rfl) qq186 (Tropic.Step.cmp_z _ _ _ _ qq47) (Tropic.Mag.twoMark qq6 qq14)))
                                             (@Tropic.checked qq6 _ _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq56 qq188) :)
                                           have qq191 := @Cash.Proof.both _ (Tropic.X.NF.setup qq6) _ _ _ _ _ _ _ qq75 qq85 qq91
                                           have qq193 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨0, 2, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) qq17 (nat_lit 1) qq65))
                                           have qq194 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq6) _ _ _ _ _ qq142 qq193
                                           have qq195 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) qq7 (nat_lit 1)
                                             (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨0, 2, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) qq17 (nat_lit 1) qq65))
                                           have qq196 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq6) _ _ _ _ _ qq194 qq195
                                           have qq198 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq6) _ _ _ _ _ qq75 qq86
                                           have qq210 := fun (qq208 : ¬Tropic.Cmp qq6 qq10 qq13 qq8) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut qq6 qq14 _ qq10 qq56
                                             (@Tropic.Mag.forceOut qq6 _ qq14 qq10 qq8 _ qq33 qq13 _ qq39 qq208 qq11 _ qq43 qq44))
                                           have qq211 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G qq13) (Classical.byContradiction qq210)
                                           have qq212 := @Iff.mp _ (¬Tropic.Cmp qq6 qq10 qq8 qq25) (@Iff.refl _) qq211
                                           have qq214 := Tropic.X.G.upper _ _ _ (XRTrop.val z.G (Scale.res z.G qq12)) rfl
                                           have qq226 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq6) qq65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have qq227 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) qq13 (nat_lit 1)
                                             (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq6))))
                                           have qq228 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq6) _ _ _ _ _ qq226 qq227
                                           have qq229 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq6 qq13 qq21) (Tropic.X.NF.atom qq6 qq13) (Tropic.X.NF.atom qq6 qq21) qq228
                                           have qq231 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) qq13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq6))) (⟨1, 0, 0⟩)
                                             (⟨0, 1, 0⟩) rfl
                                           have qq232 := @Cash.Proof.both _ (Tropic.X.NF.setup qq6) _ _ _ _ _ _ _ qq226 qq231 qq91
                                           have qq234 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) qq65)
                                           have qq235 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq6) _ _ _ _ _ qq231 qq234
                                           let qq246 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) qq12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq6)))
                                           have qq248 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) qq12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq6))) (⟨1, 0, 0⟩)
                                             (⟨0, 1, 0⟩) rfl
                                           have qq249 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq6) qq64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have qq250 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq6) qq246
                                           have qq251 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq6) _ _ _ _ _ qq249 qq250
                                           have qq252 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq6 qq12 qq17) (Tropic.X.NF.atom qq6 qq12) (Tropic.X.NF.atom qq6 qq17) qq251
                                           have qq254 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) qq12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq6))) (⟨0, 1, 0⟩)
                                             (⟨1, 0, 0⟩) rfl
                                           have qq255 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨0, 1, 0⟩) qq64)
                                           have qq256 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq6) _ _ _ _ _ qq254 qq255
                                           have qq267 := fun (qq1 : ¬qq3 ≤ tier z 16) => have qq147 := (fun (qq63 : ¬Tropic.Cmp qq6 qq30 qq24 qq20) => have qq74 := (Tropic.X.D.small qq6 true qq24 true qq20 qq66 qq73 qq63 :);
                                             have qq138 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq74 qq75) qq136 qq137 :); have qq145 := (@Iff.mpr (Scale.R.val qq3 ≤ Scale.R.val (tier z 16))
                                             (Tropic.Good qq6 true true qq24) (Tropic.Op.leSub qq6 qq20 qq22) (Tropic.X.D.doneNeg _ _ _ _ _ qq138 qq141 qq144) :); (qq1 (Iff.mpr (@RTrop.le z.G qq3 (tier z 16)) qq145) :) :);
                                             have qq151 := (fun (qq148 : Tropic.Good qq6 false false qq24) => have qq149 := (@Iff.mpr (Scale.R.val qq3 ≤ Scale.R.val (tier z 16)) (Tropic.Good qq6 true true qq24)
                                             (Tropic.Op.leSub qq6 qq20 qq22) (Tropic.Step.of_zero _ _ true qq148) :); (qq1 (Iff.mpr (@RTrop.le z.G qq3 (tier z 16)) qq149) :) :); have qq161 := (Tropic.Step.cmp_link _ _ _ _
                                             (Classical.byContradiction qq147) qq151 :); have qq165 := (Tropic.Mag.ofMul _ _ _ _ qq162 _ _ qq163 _ _ qq164 (@Eq.refl (Hy ℝ) qq20) qq161 :); have qq166 := (Tropic.Mag.ofUnit _ _
                                             (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 (Ej 0) qq12) qq13) _ qq165 :); have qq168 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq160 _ qq166) _ qq167 :); have qq174 := (fun
                                             (qq169 : ¬Tropic.Cmp qq6 qq30 qq19 qq21) => have qq170 := (Tropic.X.D.small qq6 false qq19 false qq21 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) qq65)
                                             (Tropic.X.NF.atom qq6 qq21) qq169 :); have qq171 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ qq170 qq69) qq70 :); have qq172 := (Tropic.Step.prod_right qq6 qq17 qq19 qq20
                                             (@Eq.refl (Hy ℝ) qq20) qq171 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq147) qq151 qq172 :) :); have qq178 := (fun (qq175 : Tropic.Good qq6 false false qq19) =>
                                             have qq176 := (Tropic.Step.prod_right qq6 qq17 qq19 qq20 rfl qq175 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq147) qq151 qq176 :) :);
                                             have qq181 := (Tropic.Mag.weak _ _ _ _ _ _ qq163 _ _ qq179 (Classical.byContradiction qq174) qq178 qq180 :); have qq182 := (Tropic.Mag.plus _ _ _ _
                                             (@Tropic.Mag.weak qq6 _ _ qq30 qq13 _ qq39 _ _ qq40 (Tropic.Step.cost_lb qq6 qq13) (Tropic.Step.cmp_z _ _ _ _ qq38) (@Tropic.Mag.twoMark qq6 _)) _ qq181 :); have qq204 := (fun
                                             (qq183 : ¬Tropic.Cmp qq6 qq30 qq7 qq20) => have qq185 := (Tropic.X.D.small qq6 false qq7 false qq20 qq66 qq73 qq183 :); have qq200 := (fun (qq184 : ¬Tropic.Cmp qq6 qq30 qq7 qq24) =>
                                             have qq192 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ qq141 qq184) qq191 :); have qq197 := (Tropic.X.D.plus _ _ _ _ _ _ qq192
                                             (Tropic.X.D.small _ false _ false _ _ qq88 qq190) qq196 :); have qq199 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ qq185 qq197 qq198) (Tropic.X.NF.atom qq6 qq7) :);
                                             (Tropic.Step.cmp_z _ _ _ _ qq47 qq199 :) :); have qq201 := (Tropic.Mag.weak _ _ _ _ _ _ qq48 _ _ (@Tropic.spot_intro qq6 _ 15 qq24 21 rfl rfl) (Classical.byContradiction qq200)
                                             (Tropic.Step.cmp_z _ _ _ _ qq47) (Tropic.Mag.rootMark qq6 qq30) :); have qq202 := (Tropic.Mag.plus _ _ _ _ qq201 _ (@Tropic.Mag.weak qq6 _ qq30 qq30 qq24 _
                                             (@Tropic.spot_intro qq6 _ 15 qq24 21 rfl rfl) qq20 _ qq164 (Classical.byContradiction qq147) qq151 (Tropic.Mag.rootMark qq6 qq30)) :);
                                             have qq203 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq164 _ _ qq48 qq183 qq161 _ qq202 (@Tropic.checked qq6 _ _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ qq203 :) :);
                                             have qq205 := (Tropic.Mag.weak _ _ _ _ _ _ qq48 _ _ qq164 (Classical.byContradiction qq204) (Tropic.Step.cmp_z _ _ _ _ qq47) qq180 :); have qq213 := (Tropic.Step.cmp_link _ _ _ _
                                             (Classical.byContradiction qq174) qq178 :); have qq218 := (fun (qq215 : Tropic.Good qq6 false false qq17) => have qq216 := (Tropic.Step.prod_left qq6 qq17 qq19 qq20 rfl qq215 :);
                                             (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq147) qq151 qq216 :) :); have qq219 := (Tropic.Mag.weak qq6
                                             ({ base := 21, env := Tropic.fork qq6 7 (Tropic.fork qq6 3 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq8) fun h => qq12) (Tropic.fork qq6 2 (fun h => Tropic.Step.cost qq6 qq12) fun h =>
                                                  qq13)) (Tropic.fork qq6 5 (Tropic.fork qq6 4 (fun h => Tropic.Step.cost qq6 qq13) fun h => qq7) (Tropic.fork qq6 6 (fun h => Tropic.Step.cost qq6 qq7) fun h => Ej 50))) (Tropic.fork qq6 11
                                             (Tropic.fork qq6 9 (Tropic.fork qq6 8 (fun h => qq18) fun h => qq17) (Tropic.fork qq6 10 (fun h => qq19) fun h => qq20)) (Tropic.fork qq6 13 (Tropic.fork qq6 12 (fun h => qq21) fun h => qq23)
                                             (Tropic.fork qq6 14 (fun h => qq22) (Tropic.fork qq6 15 (fun h => qq24) fun h => qq25)))) }) qq14 qq10 qq17 (Tropic.Pack.spot (Nat.pow 21 9)) qq162 qq8 (Tropic.Pack.spot
                                             (Nat.pow 21 0)) qq33 qq214 qq218 qq130 :); have qq220 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 _ qq14 _ qq165) _ qq219 :); have qq221 := (Tropic.Mag.plus _ _ _ _
                                             (@Tropic.Mag.ofUnit qq6 _ qq14 _ (@Tropic.Mag.negUnit qq6 _ _ (@Tropic.Mag.ofOne qq6 _ _ qq33))) _ qq220 :); have qq225 := (fun (qq207 : Tropic.Cmp qq6 qq30 qq21 qq25) =>
                                             have qq222 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq6 _ qq14 _ (@Tropic.Mag.strong qq6 _ qq14 qq13 qq8 _ qq33 qq7 _ qq48 qq47 qq11) _
                                             (@Tropic.Mag.weak qq6 _ qq14 qq30 qq19 _ qq163 qq21 _ qq179 (Classical.byContradiction qq174) qq178 (Tropic.Mag.twoMark qq6 qq14))) _ (@Tropic.Mag.plus qq6 _ qq14 _
                                             (@Tropic.Mag.weak qq6 _ qq14 qq30 qq7 _ qq48 qq20 _ qq164 (Classical.byContradiction qq204) (Tropic.Step.cmp_z _ _ _ _ qq47) (Tropic.Mag.twoMark qq6 qq14)) _
                                             (@Tropic.Mag.weak qq6 _ qq14 qq30 qq21 _ qq179 qq25 _ (@Tropic.spot_intro qq6 _ 16 qq25 21 rfl rfl) qq207 qq213 (Tropic.Mag.twoMark qq6 qq14))) :); have qq223 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                             (@Tropic.spot_intro qq6 _ 16 qq25 21 rfl rfl) _ _ qq33 qq212 (Tropic.Step.cmp_link _ _ _ _ qq207 qq213) _ (Tropic.Mag.plus _ _ _ _ qq221 _ qq222) (@Tropic.checked qq6 _ _ 21 rfl rfl) :);
                                             (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq56 qq223) :) :); have qq230 := (Tropic.X.D.small qq6 false qq21 true qq25 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq6) (@Cash.Proof.leaf
                                             (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨0, 1, 0⟩) qq65) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) qq13 (nat_lit 1) (@Cash.Proof.eps
                                             (Hy ℝ) (Tropic.X.NF.setup qq6))))) qq229 qq225 :); have qq239 := (fun (qq206 : ¬Tropic.Cmp qq6 qq30 qq21 qq13) => have qq233 := (Tropic.X.D.small qq6 false qq21 false qq13 (@Cash.Proof.leaf
                                             (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq6) qq13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq6))))
                                             (Tropic.X.NF.atom qq6 qq13) qq206 :); have qq236 := (Tropic.X.D.plus _ _ _ _ _ _ qq233 (Tropic.X.D.negate _ _ _ _ _ qq230 qq232) qq235 :); have qq237 := (Tropic.X.D.donePos _ _ _ _ qq236
                                             (Tropic.X.NF.atom qq6 qq21) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq174) qq178 qq237 :) :); have qq240 := (Tropic.Mag.weak _ _ _ _ _ _ qq179 _ _ qq39
                                             (Classical.byContradiction qq239) qq213 qq180 :); have qq245 := (fun (qq152 : Tropic.Cmp qq6 qq30 qq17 qq12) => have qq241 := (Tropic.Mag.plus _ _ _ _ qq240 _
                                             (@Tropic.Mag.weak qq6 _ _ qq30 qq17 _ qq162 qq12 _ qq34 qq152 qq218 qq180) :); have qq242 := (Tropic.Mag.plus _ _ _ _ qq182 _ (Tropic.Mag.plus _ _ _ _ qq205 _ qq241) :);
                                             have qq243 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq33 _ _ qq48 qq47 qq11 _ (Tropic.Mag.plus _ _ _ _ qq168 _ qq242) (@Tropic.checked qq6 _ _ 21 rfl rfl) :); have qq244 := (Tropic.Mag.joinOut _ _ _ _
                                             (Tropic.Mag.joinOut _ _ _ _ qq157 qq159) qq243 :); (Tropic.Mag.finish _ _ qq244 :) :); have qq247 := (Tropic.X.D.small qq6 false qq17 true qq12 qq246 (Tropic.X.NF.atom qq6 qq12) qq245 :);
                                             have qq261 := (fun (qq62 : ¬Tropic.Cmp qq6 qq30 qq17 qq18) => have qq253 := (Tropic.X.D.small qq6 false qq17 false qq18 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq6) qq246 (@Cash.Proof.leaf
                                             (Hy ℝ) (Tropic.X.NF.setup qq6) (⟨0, 1, 0⟩) qq64)) qq252 qq62 :); have qq257 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq247 qq248) qq253 qq256 :);
                                             have qq258 := (Tropic.X.D.doneNeg _ _ _ _ _ qq257 (Tropic.X.NF.atom qq6 qq17) qq249 :); have qq259 := (Tropic.Step.prod_left qq6 qq17 qq19 qq20 rfl qq258 :); (Tropic.Step.cmp_link _ _ _ _
                                             (Classical.byContradiction qq147) qq151 qq259 :) :); have qq262 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq261) qq218 :); have qq263 := (Tropic.Mag.plus _ _ _ _
                                             (@Tropic.Mag.plus qq6 _ qq14 _ (@Tropic.Mag.ofUnit qq6 _ qq14 _ qq165) _ (@Tropic.Mag.marked qq6 _ qq14 qq13 _ qq40 (@Tropic.Mag.rightMark qq6 qq14 _ qq13 (Tropic.Mag.leftMark _ _ _ _ qq15)))) _
                                             (@Tropic.Mag.plus qq6 _ qq14 _ qq41 _ (@Tropic.Mag.strong qq6 _ qq14 qq13 qq8 _ qq33 qq7 _ qq48 qq47 qq11)) :); have qq264 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq6 _ qq14 _
                                             (@Tropic.Mag.weak qq6 _ qq14 qq30 qq19 _ qq163 qq21 _ qq179 (Classical.byContradiction qq174) qq178 (Tropic.Mag.twoMark qq6 qq14)) _ (@Tropic.Mag.weak qq6 _ qq14 qq30 qq7 _ qq48 qq20 _ qq164
                                             (Classical.byContradiction qq204) (Tropic.Step.cmp_z _ _ _ _ qq47) (Tropic.Mag.twoMark qq6 qq14))) _ (@Tropic.Mag.plus qq6 _ qq14 _ (@Tropic.Mag.weak qq6 _ qq14 qq30 qq21 _ qq179 qq13 _ qq39
                                             (Classical.byContradiction qq239) qq213 (Tropic.Mag.twoMark qq6 qq14)) _ (@Tropic.Mag.weak qq6 _ qq14 qq30 qq17 _ qq162 qq18 _ (@Tropic.spot_intro qq6 _ 8 qq18 21 rfl rfl)
                                             (Classical.byContradiction qq261) qq218 (Tropic.Mag.twoMark qq6 qq14))) :); have qq265 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq6 _ 8 qq18 21 rfl rfl) _ _ qq33 qq61 qq262 _
                                             (Tropic.Mag.plus _ _ _ _ qq263 _ qq264) (@Tropic.checked qq6 _ _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq56 qq265) :)
                                           exact Classical.byContradiction qq267)
  · rw [e, ← q, ← Scale.sum_const]
    exact Scale.sum_mono (by exact fun I => plot_fun fun J r x a => legal_auto (1 / tier z 8) J) (by exact fun I => plot_fun fun J r x_1 a => Plot.app (Slip.legal_width J) (Plot.app (l J) (Plot.app (legal_ieval_const c J) ‹Plot x_1›)))
      (fun i => (f (c i)).width)

-- As Seat.Safe.sync, with larger tolerance.
set_option maxHeartbeats 4000000 in
theorem clear {U : (p.deck I).X.Sub} (h : (p.deck I).security U ≤ tier z 16) :
    p.Sync U := by
  let a := p.deck I
  change (tier z 21 * charge m U +
    (2 * m.lip * tier z 20) * a.leaks U) / tier z 19 ≤ _ at h
  have hl := a.leaks_nonneg U
  constructor
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     have q2 := Input.instLightGMarks z
     let q3 := Scale.R.val (charge m U)
     have q4 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 16 rfl)
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Ej 16
     let q8 := Tropic.Step.one q6
     have q9 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 14) q7 q8) (@Iff.refl _) q4
     have q10 := Tropic.Step.cmp_link q6 (Scale.v (EjS 16)) q7 q8 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
     let q11 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Ej 0) (Ej 14)) q7
     let q12 := Ej 19
     let q13 := Ej 20
     let q14 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q11 (Ej 17)) q12) q13
     let q15 := Ej 21
     let q16 := Scale.v z.G
     let q17 := Tropic.Mag.join q6 (Tropic.Mag.join q6 q14 q15) q16
     have q18 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q17)
     have q19 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q18)
     have q20 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19)
     have q21 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q20)
     let q22 := Scale.R.val (Scale.res z.G q12)
     let q23 := q12 - q22
     let q24 := Q 510000000
     let q25 := Scale.R.val (Scale.res z.G q13)
     let q26 := q13 - q25
     let q27 := Scale.R.val (Scale.res z.G q15)
     let q28 := q15 - q27
     let q29 := Tropic.Step.cost q6 (Scale.v synchScale)
     let q30 := Scale.R.val (tier z 21) * Scale.R.val (charge m U)
     let q31 := Tropic.Op.inv q6 q22
     have q32 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q33 := 2 * m.lip * tier z 20
     let q34 := q33 * Seat.leaks a U
     let q35 := Scale.R.val (tier z 21 * charge m U) + Scale.R.val q34
     let q36 := Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val (tier z 19)
     let q37 := Scale.R.val (Scale.res z.G q7)
     let q38 := q7 - q37
     have q39 := Tropic.spot_intro q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                           (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                           (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                           Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) 2 (Tropic.Step.cost q6 (Ej 14)) 31 rfl rfl
     have q40 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
     have q41 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) (Ej 14) q8) (@Iff.refl _) q40
     let q42 := Tropic.Step.two q6
     have q43 := Tropic.Mag.weak _ _ _ q42 _ _ (@Tropic.spot_intro q6 _ 1 _ 31 rfl rfl) _ _ q39 (Tropic.Step.cost_lb q6 (Ej 14)) (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Mag.twoMark q6 q17)
     have q44 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q39 q21) _ q43
     have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q8 31 rfl rfl))) _ q44
     have q46 := Tropic.spot_intro q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                           (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                           (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                           Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) 0 q8 31 rfl rfl
     have q47 := Tropic.spot_intro q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                           (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                           (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                           Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) 1 (Ej 14) 31 rfl rfl
     have q48 := Tropic.checked q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                        (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                        (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                        Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 1))))))) 31 rfl rfl
     have q49 := Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q47 q41 q10 _ q45 q48
     have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q17 _ (@Tropic.Mag.ofOne q6 _ _ q46)) _ (@Tropic.Mag.plus q6 _ q17 _ (@Tropic.Mag.marked q6 _ q17 q7 _ (@Tropic.spot_intro q6 _ 4 _ 31 rfl rfl)
       (@Tropic.Mag.rightMark q6 q17 _ q7 q20)) _ (@Tropic.Mag.weak q6 _ q17 q42 q7 _ (@Tropic.spot_intro q6 _ 3 q7 31 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 _ 31 rfl rfl) (@Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q9)
       (Tropic.Mag.twoMark q6 q17)))
     have q51 := Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ (@Tropic.spot_intro q6 _ 3 q7 31 rfl rfl) q9 q10 _ q50 (@Tropic.checked q6 _ _ 31 rfl rfl)
     have q52 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 16) 17 rfl)
     have q53 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Ej 17) q8) (@Iff.refl _) q52
     have q54 := Tropic.spot_intro q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                           (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                           (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                           Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) 5 (Ej 17) 31 rfl rfl
     have q55 := Tropic.spot_intro q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                           (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                           (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                           Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) 6 (Tropic.Step.cost q6 (Ej 17)) 31 rfl rfl
     have q56 := Tropic.Mag.weak _ _ _ q42 _ _ q54 _ _ q55 (Tropic.Step.cost_lb q6 (Ej 17)) (Tropic.Step.cmp_z _ _ _ _ q53) (Tropic.Mag.twoMark q6 q17)
     have q57 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q17 _ _ (@Tropic.spot_intro q6 _ 6 _ 31 rfl rfl) (@Tropic.Mag.rightMark q6 q17 q11 _ (Tropic.Mag.leftMark _ _ _ _ q19))) _ q56
     have q58 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q17 _ (@Tropic.Mag.ofOne q6 _ _ q46)) _ q57
     have q59 := Tropic.checked q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                        (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                        (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                        Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 5))))))) 31 rfl rfl
     have q60 := Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q54 q53 q10 _ q58 q59
     have q61 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q49 q51) q60
     have q62 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 17) 19 rfl)
     have q63 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 17) q12 q8) (@Iff.refl _) q62
     have q64 := Tropic.spot_intro q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                           (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                           (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                           Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) 7 q12 31 rfl rfl
     have q65 := Tropic.spot_intro q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                           (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                           (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                           Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) 8 (Tropic.Step.cost q6 q12) 31 rfl rfl
     have q66 := Tropic.Mag.weak _ _ _ q42 _ _ q64 _ _ q65 (Tropic.Step.cost_lb q6 q12) (Tropic.Step.cmp_z _ _ _ _ q63) (Tropic.Mag.twoMark q6 q17)
     have q67 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q17 q12 _ (@Tropic.spot_intro q6 _ 8 _ 31 rfl rfl) (@Tropic.Mag.rightMark q6 q17 _ q12 q19)) _ q66
     have q68 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q17 _ (@Tropic.Mag.ofOne q6 _ _ q46)) _ q67
     have q69 := Tropic.checked q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                        (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                        (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                        Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 7))))))) 31 rfl rfl
     have q70 := Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q64 q63 q10 _ q68 q69
     have q71 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 19) 20 rfl)
     have q72 := @Iff.mp _ (¬Tropic.Cmp q6 q12 q13 q8) (@Iff.refl _) q71
     have q73 := Tropic.spot_intro q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                           (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                           (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                           Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) 9 q13 31 rfl rfl
     have q74 := Tropic.spot_intro q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                           (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                           (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                           Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) 10 (Tropic.Step.cost q6 q13) 31 rfl rfl
     have q75 := Tropic.Mag.weak _ _ _ q42 _ _ q73 _ _ q74 (Tropic.Step.cost_lb q6 q13) (Tropic.Step.cmp_z _ _ _ _ q72) (Tropic.Mag.twoMark q6 q17)
     have q76 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q17 q13 _ (@Tropic.spot_intro q6 _ 10 _ 31 rfl rfl) (@Tropic.Mag.rightMark q6 q17 _ q13 (Tropic.Mag.leftMark _ _ _ _ q18))) _ q75
     have q77 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q17 _ (@Tropic.Mag.ofOne q6 _ _ q46)) _ q76
     have q78 := Tropic.checked q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                        (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                        (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                        Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 9))))))) 31 rfl rfl
     have q79 := Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q73 q72 q10 _ q77 q78
     have q80 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q61 q70) q79
     have q81 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 20) 21 rfl)
     have q82 := @Iff.mp _ (¬Tropic.Cmp q6 q13 q15 q8) (@Iff.refl _) q81
     have q83 := Tropic.spot_intro q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                           (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                           (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                           Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) 11 q15 31 rfl rfl
     have q84 := Tropic.spot_intro q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                           (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                           (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                           Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) 12 (Tropic.Step.cost q6 q15) 31 rfl rfl
     have q85 := Tropic.Mag.weak _ _ _ q42 _ _ q83 _ _ q84 (Tropic.Step.cost_lb q6 q15) (Tropic.Step.cmp_z _ _ _ _ q82) (Tropic.Mag.twoMark q6 q17)
     have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q17 q15 _ (@Tropic.spot_intro q6 _ 12 _ 31 rfl rfl) (@Tropic.Mag.rightMark q6 q17 q14 q15 q18)) _ q85
     have q87 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q17 _ (@Tropic.Mag.ofOne q6 _ _ q46)) _ q86
     have q88 := Tropic.checked q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                        (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                        (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                        Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 11))))))) 31 rfl rfl
     have q89 := Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q83 q82 q10 _ q87 q88
     have q90 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 21) 50 rfl)
     have q91 := @Iff.mp _ (¬Tropic.Cmp q6 q15 (Ej 50) q8) (@Iff.refl _) q90
     have q92 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 13 _ 31 rfl rfl) _ _ q46 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q91) (@Tropic.Mag.rightMark q6 q17 _ q16 (Tropic.Mag.rootMark q6 q17))
     have q93 := Tropic.spot_intro q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                           (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                           (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                           Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) 13 (Ej 50) 31 rfl rfl
     have q94 := Tropic.checked q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                        (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                        (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                        Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))))) 31 rfl rfl
     have q95 := Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q93 q91 q10 _ q92 q94
     have q96 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q80 q89) q95
     have q99 := fun (q97 : ¬Tropic.Cmp q6 q16 q12 q8) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q6 q17 _ q16 q96 (@Tropic.Mag.forceOut q6 _ q17 q16 q8 _ q46 q12 _ q64 q97 q10 _ q68 q69))
     have q100 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q12) (Classical.byContradiction q99)
     have q101 := @Iff.mp _ (¬Tropic.Cmp q6 q16 q8 q23) (@Iff.refl _) q100
     have q106 := fun (q104 : ¬Tropic.Cmp q6 q16 q7 q8) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q6 q17 _ q16 q96 (@Tropic.Mag.forceOut q6 _ q17 q16 q8 _ q46 q7 _ (@Tropic.spot_intro q6 _ 3 q7 31 rfl rfl) q104 q10 _ q50
       (@Tropic.checked q6 _ _ 31 rfl rfl)))
     have q107 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q7) (Classical.byContradiction q106)
     have q108 := @Iff.mp _ (¬Tropic.Cmp q6 q16 q8 q38) (@Iff.refl _) q107
     have q114 := fun (q112 : Tropic.Good q6 false false q24) => @Iff.mp (0 < q24) (¬Tropic.Good q6 true true q24) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q24) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q24 true q112)
     have q116 := Tropic.Mag.strong _ _ q17 _ _ _ q46 _ _ (@Tropic.spot_intro q6 _ 15 q24 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q10
     have q120 := fun (q111 : Tropic.Promo q6 true q24 q38) => have q115 := (Tropic.Step.cmp_link _ q42 _ _ (Tropic.Step.promo_cmp _ _ _ _ q111) q114 :); have q117 := (Tropic.Mag.plus _ _ _ _ q116 _ (@Tropic.Mag.weak q6 _ q17 q42 q24 _
       (@Tropic.spot_intro q6 _ 15 q24 31 rfl rfl) q38 _ (@Tropic.spot_intro q6 _ 28 q38 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q111) q114 (Tropic.Mag.twoMark q6 q17)) :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q6 _ 28 q38 31 rfl rfl) _ _ q46 q108 q115 _ q117 (@Tropic.checked q6 _ _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q96 q118) :)
     let q121 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
     let q122 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q121 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q37 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q6))))
     have q123 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q121
     have q124 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q37 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q125 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q124 q123
     have q126 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q7 q37) (Tropic.X.NF.atom q6 q7) (Tropic.X.NF.atom q6 q37) q125
     have q127 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q128 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
     have q129 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q127 q124 q128
     have q130 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q6 q24 true q38 q122 q126 q120) q129
     have q132 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q37 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q133 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q134 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q124 q133
     have q136 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 (Ej 0) q24)) (Tropic.Op.eqSub q6 (Ej 0) q24) (And.left (And.right (Ej_trigger 0)))
     have q137 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q138 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q139 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q137 q138
     have q140 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (Ej 0) q24) (Tropic.X.NF.atom q6 (Ej 0)) (Tropic.X.NF.atom q6 q24) q139
     have q141 := Tropic.X.D.good _ _ q24 _ _ _ q140 (Tropic.Step.of_zero _ _ false q136)
     have q142 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q143 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q144 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q142 q143
     have q145 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (Ej 0) q7) (Tropic.X.NF.atom q6 (Ej 0)) (Tropic.X.NF.atom q6 q7) q144
     have q146 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Ej 0) q7)) (Tropic.Op.leSub q6 (Ej 0) q7) (@And.left _ _ (@Ej_trigger _))
     have q147 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q148 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q142 q147 q128
     have q149 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q24 _ _ _ q145 q146) q148
     have q150 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q151 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q147 q150
     have q152 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q121 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q153 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q151 q152
     have q154 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q142 q150
     have q158 := fun (q110 : ¬Tropic.Promo q6 true q24 q37) => have q131 := (Tropic.X.D.lack q6 q24 true q37 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q37 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (Tropic.X.NF.atom q6 q37) q110 :); have q135 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q131 q132) q130 q134 :); have q155 := (Tropic.X.D.plus _ _ _ _ _ _ q135
       (Tropic.X.D.plus _ _ _ _ _ _ q141 q149 q153) q154 :); have q156 := (Tropic.X.D.doneNeg _ _ _ _ _ q155 (Tropic.X.NF.atom q6 q24) q137 :);
       (@Iff.mp (0 < q24) (¬Tropic.Good q6 true true q24) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q24) (@And.left _ _ (@Q_large _)) q156 :)
     have q162 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 q14 _ q12 (@Tropic.Mag.leftMark q6 q14 _ q13 (@Tropic.Mag.rootMark q6 q14)))
     have q163 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q162)
     have q164 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q39 q163) _ (@Tropic.Mag.weak q6 _ q14 q42 _ _ q47 _ _ q39 (Tropic.Step.cost_lb q6 (Ej 14)) (Tropic.Step.cmp_z _ _ _ _ q41) (@Tropic.Mag.twoMark q6 q14))
     have q165 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.ofOne q6 _ _ q46)) _ q164
     have q166 := Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q47 q41 q10 _ q165 q48
     have q167 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.ofOne q6 _ _ q46)) _ (@Tropic.Mag.plus q6 _ q14 _ (@Tropic.Mag.marked q6 _ q14 q7 _ (@Tropic.spot_intro q6 _ 4 _ 31 rfl rfl)
       (@Tropic.Mag.rightMark q6 q14 _ q7 q162)) _ (@Tropic.Mag.weak q6 _ q14 q42 q7 _ (@Tropic.spot_intro q6 _ 3 q7 31 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 _ 31 rfl rfl) (@Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q9)
       (@Tropic.Mag.twoMark q6 q14)))
     have q168 := Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ (@Tropic.spot_intro q6 _ 3 q7 31 rfl rfl) q9 q10 _ q167 (@Tropic.checked q6 _ _ 31 rfl rfl)
     have q169 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q14 _ q12 (@Tropic.Mag.leftMark q6 q14 _ q13 (@Tropic.Mag.rootMark q6 q14)))
     have q170 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q55 q169) _ (@Tropic.Mag.weak q6 _ q14 q42 _ _ q54 _ _ q55 (Tropic.Step.cost_lb q6 (Ej 17)) (Tropic.Step.cmp_z _ _ _ _ q53) (@Tropic.Mag.twoMark q6 q14))
     have q171 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.ofOne q6 _ _ q46)) _ q170
     have q172 := Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q54 q53 q10 _ q171 q59
     have q173 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q166 q168) q172
     have q174 := Tropic.Mag.marked _ _ _ _ _ q65 (@Tropic.Mag.rightMark q6 q14 _ q12 (@Tropic.Mag.leftMark q6 q14 _ q13 (@Tropic.Mag.rootMark q6 q14)))
     have q175 := Tropic.Mag.plus _ _ _ _ q174 _ (@Tropic.Mag.weak q6 _ q14 q42 q12 _ q64 _ _ q65 (Tropic.Step.cost_lb q6 q12) (Tropic.Step.cmp_z _ _ _ _ q63) (@Tropic.Mag.twoMark q6 q14))
     have q176 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.ofOne q6 _ _ q46)) _ q175
     have q177 := Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q64 q63 q10 _ q176 q69
     have q178 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q14 q13 _ q74 (@Tropic.Mag.rightMark q6 q14 _ q13 (@Tropic.Mag.rootMark q6 q14))) _ (@Tropic.Mag.weak q6 _ q14 q42 q13 _ q73 _ _ q74 (Tropic.Step.cost_lb q6 q13)
       (Tropic.Step.cmp_z _ _ _ _ q72) (@Tropic.Mag.twoMark q6 q14))
     have q179 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.ofOne q6 _ _ q46)) _ q178
     have q180 := Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q73 q72 q10 _ q179 q78
     have q181 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q173 q177) q180
     have q185 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q11 _ q7 (@Tropic.Mag.rootMark q6 q11))
     have q186 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q39 q185) _ (@Tropic.Mag.weak q6 _ q11 q42 _ _ q47 _ _ q39 (Tropic.Step.cost_lb q6 (Ej 14)) (Tropic.Step.cmp_z _ _ _ _ q41) (@Tropic.Mag.twoMark q6 q11))
     have q187 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q11 _ (@Tropic.Mag.ofOne q6 _ _ q46)) _ q186
     have q188 := Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q47 q41 q10 _ q187 q48
     have q189 := Tropic.spot_intro q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                            (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                            (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                            Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) 4 (Tropic.Step.cost q6 q7) 31 rfl rfl
     have q190 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q11)
     have q191 := Tropic.Mag.weak _ _ _ q42 _ _ (@Tropic.spot_intro q6 _ 3 q7 31 rfl rfl) _ _ q189 (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q6 q11)
     have q192 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q189 q190) _ q191
     have q193 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q11 _ (@Tropic.Mag.ofOne q6 _ _ q46)) _ q192
     have q194 := Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ (@Tropic.spot_intro q6 _ 3 q7 31 rfl rfl) q9 q10 _ q193 (@Tropic.checked q6 _ _ 31 rfl rfl)
     have q197 := fun (q195 : Tropic.Good q6 false false q29) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q195)
     have q204 := fun (q184 : Tropic.Cmp q6 q42 q29 q8) => have q198 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 18 q29 31 rfl rfl) _ _ q46 q184 q197 (Tropic.Mag.twoMark q6 q11) :); have q199 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q6 _ q11 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q46))) _ q198 :); have q200 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 18 q29 31 rfl rfl) _ q199
       (@Tropic.checked q6 _ _ 31 rfl rfl) :); have q201 := (Tropic.Mag.weak _ _ _ _ _ _ q54 _ _ q46 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q53) q200 :);
       have q202 := (Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q54 q53 q10 _ q201 (@Tropic.checked q6 _ _ 31 rfl rfl) :); have q203 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q188 q194) q202 :); (Tropic.Mag.finish _ _ q203 :)
     have q205 := Tropic.spot_intro q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                            (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                            (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                            Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) 18 q29 31 rfl rfl
     have q206 := Tropic.spot_intro q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                            (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                            (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                            Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) 19 (Scale.v synchScale) 31 rfl rfl
     have q207 := Tropic.Mag.weak _ _ _ q42 _ _ q205 _ _ q206 (Tropic.Step.cost_ub _ _ q204) q197 (Tropic.Mag.twoMark q6 q14)
     have q208 := Tropic.Mag.plus _ _ _ _ q207 _ (@Tropic.Mag.weak q6 _ q14 _ _ _ q206 q8 _ q46 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link q6 q42 q29 _ (Tropic.Step.cost_ub _ _ q204) q197) q169)
     have q209 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q46))) _ q208
     have q210 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 18 q29 31 rfl rfl) _ q209 (@Tropic.checked q6 _ _ 31 rfl rfl)
     have q216 := fun (q214 : ¬Tropic.Cmp q6 q16 q15 q8) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q6 q17 _ q16 q96 (@Tropic.Mag.forceOut q6 _ q17 q16 q8 _ q46 q15 _ q83 q214 q10 _ q87 q88))
     have q217 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q15) (Classical.byContradiction q216)
     have q218 := @Iff.mp _ (¬Tropic.Cmp q6 q16 q8 q28) (@Iff.refl _) q217
     have q222 := fun (q213 : Tropic.Cmp q6 q42 q15 q28) => have q219 := (Tropic.Step.cmp_link _ _ _ _ q213 (Tropic.Step.cmp_z _ _ _ _ q82) :); have q220 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q6 _ 17 q28 31 rfl rfl) _ _ q46 q218 q219 _ (@Tropic.Mag.plus q6 _ q17 _ (@Tropic.Mag.strong q6 _ q17 q13 q8 _ q46 q15 _ q83 q82 q10) _ (@Tropic.Mag.weak q6 _ q17 q42 q15 _ q83 q28 _
       (@Tropic.spot_intro q6 _ 17 q28 31 rfl rfl) q213 (Tropic.Step.cmp_z _ _ _ _ q82) (Tropic.Mag.twoMark q6 q17))) (@Tropic.checked q6 _ _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q96 q220) :)
     let q223 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     let q224 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q223)
     have q225 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q223 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q226 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q227 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q225 q226
     have q228 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q15 q27) (Tropic.X.NF.atom q6 q15) (Tropic.X.NF.atom q6 q27) q227
     have q229 := Tropic.X.D.small q6 false q15 false q28 q224 q228 q222
     have q231 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q223 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q232 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q231 q226
     have q234 := fun (q212 : ¬Tropic.Cmp q6 q42 q15 q27) => have q230 := (Tropic.X.D.small q6 false q15 false q27 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q223) (Tropic.X.NF.atom q6 q27) q212 :);
       have q233 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q230 q229 q232) (Tropic.X.NF.atom q6 q15) :); (Tropic.Step.cmp_z _ _ _ _ q82 q233 :)
     have q235 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q234) (Tropic.Step.cmp_z _ _ _ _ q82)
     have q237 := Tropic.spot_intro q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                            (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                            (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                            Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) 21 q27 31 rfl rfl
     have q238 := Tropic.spot_intro q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                            (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                            (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                            Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) 20 q3 31 rfl rfl
     have q239 := Tropic.spot_intro q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                            (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                            (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                            Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) 22 q30 31 rfl rfl
     have q244 := Tropic.spot_intro q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                            (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                            (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                            Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) 23 q22 31 rfl rfl
     have q245 := Tropic.spot_intro q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                            (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                            (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                            Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) 24 q31 31 rfl rfl
     have q254 := fun (q250 : Tropic.Promo q6 true q24 q28) => have q251 := (Tropic.Step.cmp_link _ q42 _ _ (Tropic.Step.promo_cmp _ _ _ _ q250) q114 :); have q252 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q6 _ 17 q28 31 rfl rfl) _ _ q46 q218 q251 _ (@Tropic.Mag.plus q6 _ q17 _ q116 _ (@Tropic.Mag.weak q6 _ q17 q42 q24 _ (@Tropic.spot_intro q6 _ 15 q24 31 rfl rfl) q28 _ (@Tropic.spot_intro q6 _ 17 q28 31 rfl rfl)
       (Tropic.Step.promo_cmp _ _ _ _ q250) q114 (Tropic.Mag.twoMark q6 q17))) (@Tropic.checked q6 _ _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q96 q252) :)
     have q255 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q256 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q255 q225 q128
     have q257 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q228 q254) q256
     have q259 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q260 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q225 q259
     have q261 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q262 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q261 q143
     have q263 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (Ej 0) q15) (Tropic.X.NF.atom q6 (Ej 0)) (Tropic.X.NF.atom q6 q15) q262
     have q264 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Ej 0) q15)) (Tropic.Op.leSub q6 (Ej 0) q15) (@And.left _ _ (@Ej_trigger _))
     have q265 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q261 q147 q128
     have q266 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q24 _ _ _ q263 q264) q265
     have q267 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q268 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q151 q267
     have q269 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q261 q150
     have q273 := fun (q249 : ¬Tropic.Promo q6 true q24 q27) => have q258 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q6 q24 _ q27 _ (Tropic.X.NF.atom q6 q27) q249) q231 :); have q270 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ q258 q257 q260) (Tropic.X.D.plus _ _ _ _ _ _ q141 q266 q268) q269 :); have q271 := (Tropic.X.D.doneNeg _ _ _ _ _ q270 (Tropic.X.NF.atom q6 q24) q137 :);
       (@Iff.mp (0 < q24) (¬Tropic.Good q6 true true q24) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q24) (@And.left _ _ (@Q_large _)) q271 :)
     have q275 := fun (q248 : ¬Tropic.Good q6 true false q27) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q273) (Tropic.Step.sign_cover _ _ q248)
     have q276 := Tropic.Step.prod_sign q6 q27 q3 q30 rfl false false (Classical.byContradiction q275) (@Iff.mp _ _ (@RTrop.le _ _ _) (@charge_nonneg z m _ U))
     let q277 := Scale.R.val m.lip
     let q278 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) q277
     let q279 := Scale.R.val (2 * m.lip) * Scale.R.val (tier z 20)
     let q280 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q277 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     let q281 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     let q282 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q277 (nat_lit 1) q281)
     have q283 := Tropic.Op.scaleMul q6 2 q277 q278 1 2 rfl (Tropic.Op.castRow q6 2)
     have q284 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q280
     have q285 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q284 rfl
     have q286 := Tropic.X.NF.scale q6 q277 q278 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q280) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) q280) 0 2 1 0 rfl q283 (Tropic.X.NF.atom q6 q277) q285
     have q287 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q281
     have q288 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q277 _ _ _ 1 q287
     have q289 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q288 rfl
     have q290 := Tropic.X.NF.mul q6 q278 q25 q279 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) q280) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q281) q282 (@Eq.refl (Hy ℝ) q279) q286
       (Tropic.X.NF.atom q6 q25) q289
     let q291 := Scale.R.val (Seat.leaks a U)
     have q292 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q291 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
     have q293 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q25 _ _ _ 1 q292
     have q294 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q277 _ _ _ 1 q293
     have q295 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q294 (@Eq.refl Bool true)
     let q296 := Scale.R.val q33 * q291
     let q297 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q277 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
       (Tropic.X.NF.setup q6) q291 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
     have q298 := Tropic.X.NF.mul q6 q279 q291 q296 q282 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q291 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q6)))) q297 rfl q290 (Tropic.X.NF.atom q6 q291) q295
     have q301 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q280 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q302 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q303 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q301 q302
     have q304 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (Ej 14) q277) (Tropic.X.NF.atom q6 (Ej 14)) (Tropic.X.NF.atom q6 q277) q303
     have q305 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Ej 14) q277)) (Tropic.Op.leSub q6 (Ej 14) q277) (@And.right _ _ (@lip_size z qi1 m))
     have q306 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q307 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q301 q306 q128
     have q308 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q24 _ _ _ q304 q305) q307
     have q309 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q280 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q311 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q312 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q301 q311
     have q313 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q314 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q313 q143
     have q315 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (Ej 0) (Ej 14)) (Tropic.X.NF.atom q6 (Ej 0)) (Tropic.X.NF.atom q6 (Ej 14)) q314
     have q316 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Ej 0) (Ej 14))) (Tropic.Op.leSub q6 (Ej 0) (Ej 14)) (@And.left _ _ (@Ej_trigger _))
     have q317 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q313 q147 q128
     have q318 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q24 _ _ _ q315 q316) q317
     have q319 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q320 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q151 q319
     have q321 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q313 q150
     have q325 := fun (q300 : ¬Tropic.Promo q6 true q24 q277) => have q310 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q6 q24 _ q277 _ (Tropic.X.NF.atom q6 q277) q300) q309 :); have q322 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ q310 q308 q312) (Tropic.X.D.plus _ _ _ _ _ _ q141 q318 q320) q321 :); have q323 := (Tropic.X.D.doneNeg _ _ _ _ _ q322 (Tropic.X.NF.atom q6 q24) q137 :);
       (@Iff.mp (0 < q24) (¬Tropic.Good q6 true true q24) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q24) (@And.left _ _ (@Q_large _)) q323 :)
     have q327 := fun (q299 : ¬Tropic.Good q6 true false q277) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q325) (Tropic.Step.sign_cover _ _ q299)
     have q328 := Tropic.X.D.good q6 true q278 false q277 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q280) (Tropic.X.NF.atom q6 q277) (Classical.byContradiction q327)
     have q329 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q328 q285) q286
     have q335 := fun (q333 : ¬Tropic.Cmp q6 q16 q13 q8) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q6 q17 _ q16 q96 (@Tropic.Mag.forceOut q6 _ q17 q16 q8 _ q46 q13 _ q73 q333 q10 _ q77 q78))
     have q336 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q13) (Classical.byContradiction q335)
     have q337 := @Iff.mp _ (¬Tropic.Cmp q6 q16 q8 q26) (@Iff.refl _) q336
     have q341 := fun (q332 : Tropic.Promo q6 true q24 q26) => have q338 := (Tropic.Step.cmp_link _ q42 _ _ (Tropic.Step.promo_cmp _ _ _ _ q332) q114 :); have q339 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q6 _ 16 q26 31 rfl rfl) _ _ q46 q337 q338 _ (@Tropic.Mag.plus q6 _ q17 _ q116 _ (@Tropic.Mag.weak q6 _ q17 q42 q24 _ (@Tropic.spot_intro q6 _ 15 q24 31 rfl rfl) q26 _ (@Tropic.spot_intro q6 _ 16 q26 31 rfl rfl)
       (Tropic.Step.promo_cmp _ _ _ _ q332) q114 (Tropic.Mag.twoMark q6 q17))) (@Tropic.checked q6 _ _ 31 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q96 q339) :)
     have q342 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q281 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q343 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q344 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q342 q343
     have q345 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q13 q25) (Tropic.X.NF.atom q6 q13) (Tropic.X.NF.atom q6 q25) q344
     have q346 := Tropic.X.D.lack q6 q24 true q26 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q13 (nat_lit 1) (@Cash.Proof.eps
       (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q281)) q345 q341
     have q347 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q348 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q347 q342 q128
     have q349 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q281 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q351 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q352 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q342 q351
     have q354 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q355 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q354 q143
     have q356 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (Ej 0) q13) (Tropic.X.NF.atom q6 (Ej 0)) (Tropic.X.NF.atom q6 q13) q355
     have q357 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Ej 0) q13)) (Tropic.Op.leSub q6 (Ej 0) q13) (@And.left _ _ (@Ej_trigger _))
     have q358 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q354 q147 q128
     have q359 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q24 _ _ _ q356 q357) q358
     have q360 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q361 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q151 q360
     have q362 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q354 q150
     have q366 := fun (q331 : ¬Tropic.Promo q6 true q24 q25) => have q350 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q6 q24 _ q25 _ (Tropic.X.NF.atom q6 q25) q331) q349 :); have q353 := (Tropic.X.D.plus _ _ _ _ _ _ q350
       (Tropic.X.D.negate _ _ _ _ _ q346 q348) q352 :); have q363 := (Tropic.X.D.plus _ _ _ _ _ _ q353 (Tropic.X.D.plus _ _ _ _ _ _ q141 q359 q361) q362 :); have q364 := (Tropic.X.D.doneNeg _ _ _ _ _ q363 (Tropic.X.NF.atom q6 q24) q137 :);
       (@Iff.mp (0 < q24) (¬Tropic.Good q6 true true q24) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q24) (@And.left _ _ (@Q_large _)) q364 :)
     have q368 := fun (q330 : ¬Tropic.Good q6 true false q25) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q366) (Tropic.Step.sign_cover _ _ q330)
     have q369 := Tropic.Step.prod_sign q6 q278 q25 q279 rfl false false q329 (Classical.byContradiction q368)
     have q370 := Tropic.Step.prod_sign q6 q279 q291 q296 rfl false false q369 (@Iff.mp _ _ (@RTrop.le _ _ _) hl)
     have q371 := Tropic.X.D.good q6 true q30 false q296 q297 q298 q370
     let q372 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) q223)
     have q373 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q6) q223
     have q374 := @Cash.Proof.preR _ (Tropic.X.NF.setup q6) q3 _ _ _ 1 q373
     have q375 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q374 rfl
     have q376 := Tropic.X.NF.mul q6 q27 q3 q30 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q223) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) q372 (@Eq.refl (Hy ℝ) q30) (Tropic.X.NF.atom q6 q27) (Tropic.X.NF.atom q6 q3) q375
     have q377 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q372 q297
     let q378 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q297 q372
     have q379 := Tropic.X.NF.add q6 q30 q296 q35 q372 q297 q378 rfl q376 q298 q377
     have q380 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q277 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
       (Tropic.X.NF.setup q6) q291 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q381 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) q223) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q382 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q380 q381 q128
     have q384 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) q223))
     have q385 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q380 q384
     have q386 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) q223) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q406 := fun (q402 : Tropic.Cmp q6 q42 q7 q38) => have q403 := (Tropic.Step.cmp_link _ _ _ _ q402 (Tropic.Step.cmp_z _ _ _ _ q9) :); have q404 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q6 _ 28 q38 31 rfl rfl) _ _ q46 q108 q403 _ (@Tropic.Mag.plus q6 _ q17 _ (@Tropic.Mag.strong q6 _ q17 _ q8 _ q46 q7 _ (@Tropic.spot_intro q6 _ 3 q7 31 rfl rfl) q9 q10) _ (@Tropic.Mag.weak q6 _ q17 q42 q7 _
       (@Tropic.spot_intro q6 _ 3 q7 31 rfl rfl) q38 _ (@Tropic.spot_intro q6 _ 28 q38 31 rfl rfl) q402 (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q6 q17))) (@Tropic.checked q6 _ _ 31 rfl (@Eq.refl Bool true)) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q96 q404) :)
     have q408 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q132 q123
     have q411 := fun (q401 : ¬Tropic.Cmp q6 q42 q7 q37) => have q407 := (Tropic.X.D.small q6 false q7 false q37 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q37 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (Tropic.X.NF.atom q6 q37) q401 :); have q409 := (Tropic.X.D.plus _ _ _ _ _ _ q407 (Tropic.X.D.small _ false _ false _ _ q126 q406) q408 :);
       have q410 := (Tropic.X.D.donePos _ _ _ _ q409 (Tropic.X.NF.atom q6 q7) :); (Tropic.Step.cmp_z _ _ _ _ q9 q410 :)
     have q412 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q411) (Tropic.Step.cmp_z _ _ _ _ q9)
     have q413 := Tropic.spot_intro q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                            (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                            (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                            Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) 27 q37 31 rfl rfl
     have q414 := Tropic.spot_intro q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                            (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                            (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                            Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) 3 q7 31 rfl rfl
     have q425 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
     have q426 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q291 _ _ _ 1 q425
     have q427 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q25 _ _ _ 1 q426
     have q428 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q277 _ _ _ 1 q427
     have q429 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q428 rfl
     have q430 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q27 _ _ _ 1 q425
     have q431 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q3 _ _ _ 1 q430
     have q432 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q431 (@Eq.refl Bool true)
     have q433 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q277 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25
       (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q291 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))))) (@Cash.Proof.leaf (Hy ℝ)
       (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q27 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q31 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))))
     have q434 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q429 q432 q433
     have q435 := Tropic.X.NF.mul _ q35 _ q36 _ _ _ (Tropic.Op.divRow q6 q35 q22) q379 (Tropic.X.NF.atom q6 q31) q434
     have q436 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q27
       (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))))
     have q437 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q124 q436
     have q438 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q437 q433
     have q439 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q36 q37) q435 (Tropic.X.NF.atom q6 q37) q438
     have q440 := @Iff.mp (Scale.R.val ((tier z 21 * charge m U + q34) / tier z 19) ≤ Scale.R.val (tier z 16)) (Tropic.Good q6 true true (Tropic.Op.sub q6 q36 q37)) (Tropic.Op.leSub q6 q36 q37) (@Iff.mp _ _ (@RTrop.le _ _ _) h)
     have q441 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q277 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
       (Tropic.X.NF.setup q6) q291 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q442 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q27 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
       (Tropic.X.NF.setup q6) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q443 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q124 q442 q128
     have q444 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q441 q443 q128
     have q445 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q36 _ _ _ q439 q440) q444
     have q447 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q27
       (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))))
     have q448 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q124 q447
     have q449 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 2, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q277 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25
       (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q291 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))))) (@Cash.Proof.leaf (Hy ℝ)
       (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q27 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q31 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))))
     have q450 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q448 q449
     have q452 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q277 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
       (Tropic.X.NF.setup q6) q291 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q453 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q27 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
       (Tropic.X.NF.setup q6) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q454 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q452 q453 q128
     let q465 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
     have q467 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q468 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     let q469 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q465 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q468)
     have q470 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q468 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q471 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q465
     have q472 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q470 q471
     have q473 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q12 q22) (Tropic.X.NF.atom q6 q12) (Tropic.X.NF.atom q6 q22) q472
     have q474 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q475 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q468)
     have q476 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q474 q475
     have q481 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q17 q42 q29 _ q205 _ _ q206 (Tropic.Step.cost_ub _ _ q204) q197 (Tropic.Mag.twoMark q6 q17)) _ (@Tropic.Mag.weak q6 _ q17 _ _ _ q206 q8 _ q46 (@And.left _ _ (@EjS_cmp _))
       (@Tropic.Step.cmp_link q6 q42 q29 _ (Tropic.Step.cost_ub _ _ q204) q197) (@Tropic.Mag.rightMark q6 q17 q11 _ (Tropic.Mag.leftMark _ _ _ _ q19)))
     have q482 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q17 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q46))) _ q481
     have q483 := Tropic.Mag.forceMark _ _ _ _ _ q205 _ q482 (@Tropic.checked q6 _ _ 31 rfl (@Eq.refl Bool true))
     have q495 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q37 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q496 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q142 q495
     have q503 := Tropic.X.G.upper _ _ _ (XRTrop.val z.G (Scale.res z.G q12)) rfl
     have q504 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q17)
     have q514 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q468 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q515 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q467 q470 q128
     have q517 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q518 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q470 q517
     have q520 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q474 q143
     have q521 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (Ej 0) q12) (Tropic.X.NF.atom q6 (Ej 0)) (Tropic.X.NF.atom q6 q12) q520
     have q522 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Ej 0) q12)) (Tropic.Op.leSub q6 (Ej 0) q12) (@And.left _ _ (@Ej_trigger _))
     have q523 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q474 q147 q128
     have q524 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q24 _ _ _ q521 q522) q523
     have q525 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q465 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q526 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q151 q525
     have q527 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q474 q150
     have q535 := fun (q1 : ¬Scale.Tiny synchScale q3) => have q183 := (fun (q182 : ¬Tropic.Cmp q6 (Scale.v synchScale) q8 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q182) :); have q211 := (Tropic.Mag.weak _ _ _ _ _ _ q46 _ _
       (@Tropic.spot_intro q6 _ 20 q3 31 rfl rfl) (Classical.byContradiction q183) q10 q210 :); have q236 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q183) q10 :);
       have q240 := (Tropic.Mag.ofMul _ _ _ _ q237 _ _ q238 _ _ q239 (@Eq.refl (Hy ℝ) q30) (Tropic.Step.prod_nz q6 q27 q3 q30 rfl q235 q236) :); have q241 := (Tropic.Mag.ofUnit _ _ q14 _ (Tropic.Mag.negUnit _ _ _ q240) :);
       have q242 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 _ q14 _ (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.ofOne q6 _ _ q46)) 2) _ (Tropic.Mag.plus _ _ _ _ q211 _ q241) :); have q389 := (fun
       (q247 : ¬Tropic.Promo q6 true q30 q35) => have q383 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q6 q30 true q35 q378 q379 q247) q382 :); have q387 := (Tropic.X.D.doneNeg _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ q371 q383 q385) q376 q386 :); (Tropic.Step.prod_nz q6 q27 q3 q30 rfl q235 q236 (Tropic.Step.sign_zero _ _ q276 q387) :) :); have q390 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q389) :);
       have q391 := (Tropic.Step.cmp_link _ q42 _ _ q390 (Tropic.Step.prod_nz q6 q27 q3 q30 rfl q235 q236) :); have q400 := (Tropic.Mag.plus _ _ _ _ q174 _ (@Tropic.Mag.plus q6 _ q14 _ (@Tropic.Mag.weak q6 _ q14 q42 q12 _ q64 _ _ q65
       (Tropic.Step.cost_lb q6 q12) (Tropic.Step.cmp_z _ _ _ _ q63) (Tropic.Mag.twoMark q6 q14)) _ (@Tropic.Mag.weak q6 _ q14 q42 q30 _ q239 q35 _ (@Tropic.spot_intro q6 _ 25 q35 31 rfl rfl) q390
       (Tropic.Step.prod_nz q6 q27 q3 q30 rfl q235 q236) (Tropic.Mag.twoMark q6 q14))) :); have q420 := (fun (q418 : ¬Tropic.Good q6 true false q35) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q389)
       (Tropic.Step.sign_cover _ _ q418) :); have q484 := (Tropic.Mag.weak _ _ _ _ _ _ q46 _ _ q238 (Classical.byContradiction q183) q10 q483 :); have q485 := (Tropic.Mag.plus _ _ _ _ q484 _ (@Tropic.Mag.ofUnit q6 _ q17 _
       (Tropic.Mag.negUnit _ _ _ q240)) :); have q486 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q17 _ (@Tropic.Mag.ofOne q6 _ _ q46)) _ q485 :); have q488 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.weak q6 _ q17 q42 q7 _ q414 _ _ q189 (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q6 q17)) _ (@Tropic.Mag.plus q6 _ q17 _ (@Tropic.Mag.strong q6 _ q17 q13 q8 _ q46 q15 _ q83 q82 q10) _
       (@Tropic.Mag.weak q6 _ q17 q42 q30 _ q239 q35 _ (@Tropic.spot_intro q6 _ 25 q35 31 rfl rfl) q390 (Tropic.Step.prod_nz q6 q27 q3 q30 rfl q235 q236) (Tropic.Mag.twoMark q6 q17))) :); have q512 := (fun
       (q103 : Tropic.Promo q6 true q24 q22) => have q243 := (Tropic.Step.cmp_link _ q42 _ _ (Tropic.Step.promo_cmp _ _ _ _ q103) q114 :); have q246 := (Tropic.Mag.ofInv _ _ _ _ q244 _ _ q245 (@Eq.refl (Hy ℝ) q31) q243 :); have q394 := (fun
       (q392 : Tropic.Good q6 false false q31) => Tropic.Step.cmp_link _ q42 _ _ (Tropic.Step.promo_cmp _ _ _ _ q103) q114 (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q22 q31 (@Eq.refl (Hy ℝ) q31) _ _) q392) :);
       have q395 := (Tropic.Step.prod_nz _ q35 _ q36 (Tropic.Op.divRow q6 q35 q22) q391 q394 :); have q396 := (Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q6 _ 25 q35 31 rfl rfl) _ _ q245 _ _ (@Tropic.spot_intro q6 _ 26 q36 31 rfl rfl)
       (Tropic.Op.divRow q6 q35 q22) q395 :); have q397 := (Tropic.Mag.ofUnit _ _ q14 _ (Tropic.Mag.negUnit _ _ _ q396) :); have q398 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q246) _ q397 :);
       have q399 := (Tropic.Mag.plus _ _ _ _ q398 _ (@Tropic.Mag.plus q6 _ q14 _ (@Tropic.Mag.marked q6 _ q14 q7 _ q189 (@Tropic.Mag.rightMark q6 q14 _ q7 q162)) _ (@Tropic.Mag.weak q6 _ q14 q42 q7 _
       (@Tropic.spot_intro q6 _ 3 q7 31 rfl rfl) _ _ q189 (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q6 q14))) :); have q423 := (fun (q421 : ¬Tropic.Good q6 true false q31) =>
       Tropic.Step.promo_sign _ _ _ _ q103 (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q22 q31 (@Eq.refl (Hy ℝ) q31) _ _) (@Tropic.Step.sign_cover q6 q31 q421)) :); have q424 := (Tropic.Step.prod_sign q6 q35 q31 q36
       (Tropic.Op.divRow q6 q35 q22) false false (Classical.byContradiction q420) (Classical.byContradiction q423) :); have q457 := (fun (q417 : ¬Tropic.Cmp q6 q42 q36 q37) => have q446 := (Tropic.X.D.small q6 true q36 true q37
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q37 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (Tropic.X.NF.atom q6 q37) q417 :);
       have q451 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q446 q132) q445 q450 :); have q455 := (Tropic.Step.sign_zero _ _ q424 (Tropic.X.D.doneNeg _ _ _ _ _ q451 q435 q454) :); (Tropic.Step.prod_nz _ q35 _ q36
       (Tropic.Op.divRow q6 q35 q22) q391 q394 q455 :) :); have q458 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 26 q36 31 rfl rfl) _ _ q413 (Classical.byContradiction q457) q395 (Tropic.Mag.twoMark q6 q14) :);
       have q487 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q17 _ q246) _ (@Tropic.Mag.plus q6 _ q17 _ (@Tropic.Mag.ofUnit q6 _ q17 _ (Tropic.Mag.negUnit _ _ _ q396)) _ (@Tropic.Mag.marked q6 _ q17 q7 _ q189
       (@Tropic.Mag.rightMark q6 q17 _ q7 q20))) :); have q493 := (fun (q159 : Tropic.Promo q6 true q37 q7) => have q415 := (Tropic.Mag.weak _ _ _ q42 _ _ q413 _ _ q414 (Tropic.Step.promo_cmp _ _ _ _ q159) q412
       (Tropic.Mag.twoMark q6 q14) :); have q416 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q14 q42 q15 _ q83 q27 _ q237 (Classical.byContradiction q234) (Tropic.Step.cmp_z _ _ _ _ q82) (Tropic.Mag.twoMark q6 q14)) _ q415 :);
       have q464 := (fun (q161 : Tropic.Promo q6 true q22 q12) => have q459 := (Tropic.Mag.plus _ _ _ _ q458 _ (@Tropic.Mag.weak q6 _ q14 q42 q22 _ q244 q12 _ q64 (@Tropic.Step.promo_cmp q6 q22 q12 _ q161) q243
       (Tropic.Mag.twoMark q6 q14)) :); have q460 := (Tropic.Mag.plus _ _ _ _ q400 _ (Tropic.Mag.plus _ _ _ _ q416 _ q459) :); have q461 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q242 _ q399) _ q460 :);
       have q462 := (Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q83 q82 q10 _ q461 (@Tropic.checked q6 _ _ 31 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q181 q462) :) :);
       have q466 := (Tropic.X.D.lack q6 q22 true q12 q465 (Tropic.X.NF.atom q6 q12) q464 :); have q479 := (fun (q160 : ¬Tropic.Promo q6 false q22 q23) => have q477 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q466 q467)
       (Tropic.X.D.lack q6 q22 false q23 q469 q473 q160) q476 :); have q478 := (Tropic.X.D.doneNeg _ _ _ _ _ q477 (Tropic.X.NF.atom q6 q22) q470 :); (Tropic.Step.promo_sign _ _ _ _ q103 q478 :) :);
       have q480 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q479) :); have q489 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 _ q17 _ (@Tropic.Mag.weak q6 _ q17 q42 q15 _ q83 q27 _ q237 (Classical.byContradiction q234)
       (Tropic.Step.cmp_z _ _ _ _ q82) (Tropic.Mag.twoMark q6 q17)) _ (@Tropic.Mag.weak q6 _ q17 q42 q37 _ q413 q7 _ q414 (Tropic.Step.promo_cmp _ _ _ _ q159) q412 (Tropic.Mag.twoMark q6 q17))) _ (@Tropic.Mag.plus q6 _ q17 _
       (@Tropic.Mag.weak q6 _ q17 q42 q36 _ (@Tropic.spot_intro q6 _ 26 q36 31 rfl rfl) q37 _ q413 (Classical.byContradiction q457) q395 (Tropic.Mag.twoMark q6 q17)) _ (@Tropic.Mag.weak q6 _ q17 q42 q22 _ q244 q23 _
       (@Tropic.spot_intro q6 _ 14 q23 31 rfl rfl) q480 q243 (Tropic.Mag.twoMark q6 q17))) :); have q490 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q486 _ q487) _ (Tropic.Mag.plus _ _ _ _ q488 _ q489) :);
       have q491 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 14 q23 31 rfl rfl) _ _ q46 q101 (Tropic.Step.cmp_link _ q42 _ _ q480 q243) _ q490 (@Tropic.checked q6 _ _ 31 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q96 q491) :) :); have q494 := (Tropic.X.D.lack q6 q37 true q7 q121 (Tropic.X.NF.atom q6 q7) q493 :); have q500 := (fun (q109 : ¬Tropic.Promo q6 false q37 q38) => have q497 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.negate _ _ _ _ _ q494 q127) (Tropic.X.D.lack _ _ _ _ _ q126 q109) q496 :); have q498 := (Tropic.X.D.doneNeg _ _ _ _ _ q497 (Tropic.X.NF.atom q6 q37) q124 :); (Tropic.Step.promo_sign _ _ _ _
       (Classical.byContradiction q158) q498 :) :); have q501 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q500) :); have q502 := (Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.negUnit _ _ _ q396) :);
       have q505 := (Tropic.Mag.weak q6 ({ base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                             (Tropic.fork q6 3 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                             (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                             Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q3))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => q27) fun h => q30) (Tropic.fork q6 23 (fun h => q22)
       fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q35) fun h => q36) (Tropic.fork q6 27 (fun h => q37) fun h => q38)))) }) q17 q16 q22 (Tropic.Pack.spot (Nat.pow 31 23)) q244 q8 (Tropic.Pack.spot
       (Nat.pow 31 0)) q46 q503 q243 q504 :); have q506 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q17 _ q246) _ (Tropic.Mag.plus _ _ _ _ q502 _ q505) :); have q507 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.weak q6 _ q17 q42 q15 _ q83 q27 _ q237 (Classical.byContradiction q234) (Tropic.Step.cmp_z _ _ _ _ q82) (Tropic.Mag.twoMark q6 q17)) _ (@Tropic.Mag.plus q6 _ q17 _ (@Tropic.Mag.weak q6 _ q17 q42 q37 _ q413 q38 _
       (@Tropic.spot_intro q6 _ 28 q38 31 rfl rfl) q501 q412 (Tropic.Mag.twoMark q6 q17)) _ (@Tropic.Mag.weak q6 _ q17 q42 q36 _ (@Tropic.spot_intro q6 _ 26 q36 31 rfl rfl) q37 _ q413 (Classical.byContradiction q457) q395
       (Tropic.Mag.twoMark q6 q17))) :); have q508 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 _ q17 _ (@Tropic.Mag.strong q6 _ q17 q13 q8 _ q46 q15 _ q83 q82 q10) _ (@Tropic.Mag.weak q6 _ q17 q42 q30 _ q239 q35 _
       (@Tropic.spot_intro q6 _ 25 q35 31 rfl rfl) q390 (Tropic.Step.prod_nz q6 q27 q3 q30 rfl q235 q236) (Tropic.Mag.twoMark q6 q17))) _ q507 :); have q509 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q485 _ q506) _ q508 :);
       have q510 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 28 q38 31 rfl rfl) _ _ q46 q108 (Tropic.Step.cmp_link _ q42 _ _ q501 q412) _ q509 (@Tropic.checked q6 _ _ 31 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q96 q510) :) :); have q513 := (Tropic.X.D.lack q6 q24 true q22 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q468) (Tropic.X.NF.atom q6 q22) q512 :); have q531 := (fun
       (q102 : ¬Tropic.Promo q6 true q24 q23) => have q516 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q473 q102) q515 :); have q519 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q513 q514) q516 q518 :);
       have q528 := (Tropic.X.D.plus _ _ _ _ _ _ q519 (Tropic.X.D.plus _ _ _ _ _ _ q141 q524 q526) q527 :); have q529 := (Tropic.X.D.doneNeg _ _ _ _ _ q528 (Tropic.X.NF.atom q6 q24) q137 :); (@Iff.mp (0 < q24)
       (¬Tropic.Good q6 true true q24) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q24) (@And.left _ _ (@Q_large _)) q529 :) :); have q532 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q531) :);
       have q533 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 14 q23 31 rfl rfl) _ _ q46 q101 (Tropic.Step.cmp_link _ q42 _ _ q532 q114) _ (@Tropic.Mag.plus q6 _ q17 _ q116 _ (@Tropic.Mag.weak q6 _ q17 q42 q24 _
       (@Tropic.spot_intro q6 _ 15 q24 31 rfl rfl) q23 _ (@Tropic.spot_intro q6 _ 14 q23 31 rfl rfl) q532 q114 (Tropic.Mag.twoMark q6 q17))) (@Tropic.checked q6 _ _ 31 rfl (@Eq.refl Bool true)) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q96 q533) :)
     exact Classical.byContradiction q535)
  intro i
  change synchScale.Tiny (a.leak i U).val
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (Seat.leak a i U)
   have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 16 rfl)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Ej 16
   let q7 := Tropic.Step.one q5
   have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 14) q6 q7) (@Iff.refl _) q3
   have q9 := Tropic.Step.cmp_link q5 (Scale.v (EjS 16)) q6 q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
   let q10 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Ej 0) (Ej 14)) q6
   let q11 := Ej 19
   let q12 := Tropic.Mag.join q5 (Tropic.Mag.join q5 q10 (Ej 17)) q11
   let q13 := Ej 20
   let q14 := Ej 21
   let q15 := Scale.v z.G
   let q16 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q12 q13) q14) q15
   have q17 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q16)
   have q18 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q17)
   have q19 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q18)
   have q20 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19)
   let q21 := Scale.R.val (Scale.res z.G q14)
   let q22 := q14 - q21
   let q23 := Q 510000000
   let q24 := Tropic.Step.cost q5 q23
   let q25 := Scale.R.val (Scale.res z.G q13)
   let q26 := q13 - q25
   let q27 := Scale.R.val (Scale.res z.G q11)
   let q28 := q11 - q27
   let q29 := Tropic.Step.cost q5 (Scale.v synchScale)
   have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q31 := Input.instLightGMarks z
   let q32 := Scale.R.val m.lip
   let q33 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) q32
   let q34 := Scale.R.val (2 * m.lip) * Scale.R.val (tier z 20)
   let q35 := Scale.R.val (Seat.leaks a U)
   let q36 := 2 * m.lip * tier z 20
   let q37 := Scale.R.val q36 * q35
   let q38 := Tropic.Op.inv q5 q27
   let q39 := q36 * Seat.leaks a U
   let q40 := Scale.R.val (tier z 21 * charge m U) + Scale.R.val q39
   let q41 := Scale.R.val (tier z 21 * charge m U + q39) / Scale.R.val (tier z 19)
   let q42 := Scale.R.val (Scale.res z.G q6)
   let q43 := q6 - q42
   have q44 := Tropic.spot_intro q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                         fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                         (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                         (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23)
     fun h => q26) (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) 2 (Tropic.Step.cost q5 (Ej 14)) 41 rfl rfl
   have q45 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
   have q46 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 14) q7) (@Iff.refl _) q45
   let q47 := Tropic.Step.two q5
   have q48 := Tropic.Mag.weak _ _ _ q47 _ _ (@Tropic.spot_intro q5 _ 1 _ 41 rfl rfl) _ _ q44 (Tropic.Step.cost_lb q5 (Ej 14)) (Tropic.Step.cmp_z _ _ _ _ q46) (Tropic.Mag.twoMark q5 q16)
   have q49 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q44 q20) _ q48
   have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q7 41 rfl rfl))) _ q49
   have q51 := Tropic.spot_intro q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                         fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                         (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                         (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23)
     fun h => q26) (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) 0 q7 41 rfl rfl
   have q52 := Tropic.spot_intro q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                         fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                         (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                         (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23)
     fun h => q26) (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) 1 (Ej 14) 41 rfl rfl
   have q53 := Tropic.checked q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14)) fun h =>
                                      q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11 (Tropic.fork q5 9
                                      (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h =>
                                      Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23) fun h => q26)
     (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 41 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 1))))))) 41 rfl rfl
   have q54 := Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ q52 q46 q9 _ q50 q53
   have q55 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q16 _ (@Tropic.Mag.ofOne q5 _ _ q51)) _ (@Tropic.Mag.plus q5 _ q16 _ (@Tropic.Mag.marked q5 _ q16 q6 _ (@Tropic.spot_intro q5 _ 4 _ 41 rfl rfl)
     (@Tropic.Mag.rightMark q5 q16 _ q6 q19)) _ (@Tropic.Mag.weak q5 _ q16 q47 q6 _ (@Tropic.spot_intro q5 _ 3 q6 41 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 _ 41 rfl rfl) (@Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q8)
     (Tropic.Mag.twoMark q5 q16)))
   have q56 := Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ (@Tropic.spot_intro q5 _ 3 q6 41 rfl rfl) q8 q9 _ q55 (@Tropic.checked q5 _ _ 41 rfl rfl)
   have q57 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 16) 17 rfl)
   have q58 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Ej 17) q7) (@Iff.refl _) q57
   have q59 := Tropic.spot_intro q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                         fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                         (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                         (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23)
     fun h => q26) (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) 5 (Ej 17) 41 rfl rfl
   have q60 := Tropic.spot_intro q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                         fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                         (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                         (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23)
     fun h => q26) (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) 6 (Tropic.Step.cost q5 (Ej 17)) 41 rfl rfl
   have q61 := Tropic.Mag.weak _ _ _ q47 _ _ q59 _ _ q60 (Tropic.Step.cost_lb q5 (Ej 17)) (Tropic.Step.cmp_z _ _ _ _ q58) (Tropic.Mag.twoMark q5 q16)
   have q62 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q16 _ _ (@Tropic.spot_intro q5 _ 6 _ 41 rfl rfl) (@Tropic.Mag.rightMark q5 q16 q10 _ (Tropic.Mag.leftMark _ _ _ _ q18))) _ q61
   have q63 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q16 _ (@Tropic.Mag.ofOne q5 _ _ q51)) _ q62
   have q64 := Tropic.checked q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14)) fun h =>
                                      q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11 (Tropic.fork q5 9
                                      (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h =>
                                      Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23) fun h => q26)
     (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5))))))) 41 rfl rfl
   have q65 := Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ q59 q58 q9 _ q63 q64
   have q66 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q54 q56) q65
   have q67 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 17) 19 rfl)
   have q68 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 17) q11 q7) (@Iff.refl _) q67
   have q69 := Tropic.spot_intro q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                         fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                         (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                         (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23)
     fun h => q26) (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) 7 q11 41 rfl rfl
   have q70 := Tropic.spot_intro q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                         fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                         (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                         (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23)
     fun h => q26) (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) 8 (Tropic.Step.cost q5 q11) 41 rfl rfl
   have q71 := Tropic.Mag.weak _ _ _ q47 _ _ q69 _ _ q70 (Tropic.Step.cost_lb q5 q11) (Tropic.Step.cmp_z _ _ _ _ q68) (Tropic.Mag.twoMark q5 q16)
   have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q16 q11 _ (@Tropic.spot_intro q5 _ 8 _ 41 rfl rfl) (@Tropic.Mag.rightMark q5 q16 _ q11 q18)) _ q71
   have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q16 _ (@Tropic.Mag.ofOne q5 _ _ q51)) _ q72
   have q74 := Tropic.checked q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14)) fun h =>
                                      q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11 (Tropic.fork q5 9
                                      (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h =>
                                      Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23) fun h => q26)
     (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 41 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7))))))) 41 rfl rfl
   have q75 := Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ q69 q68 q9 _ q73 q74
   have q76 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 19) 20 rfl)
   have q77 := @Iff.mp _ (¬Tropic.Cmp q5 q11 q13 q7) (@Iff.refl _) q76
   have q78 := Tropic.spot_intro q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                         fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                         (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                         (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23)
     fun h => q26) (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) 9 q13 41 rfl rfl
   have q79 := Tropic.spot_intro q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                         fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                         (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                         (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23)
     fun h => q26) (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) 10 (Tropic.Step.cost q5 q13) 41 rfl rfl
   have q80 := Tropic.Mag.weak _ _ _ q47 _ _ q78 _ _ q79 (Tropic.Step.cost_lb q5 q13) (Tropic.Step.cmp_z _ _ _ _ q77) (Tropic.Mag.twoMark q5 q16)
   have q81 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q16 q13 _ (@Tropic.spot_intro q5 _ 10 _ 41 rfl rfl) (@Tropic.Mag.rightMark q5 q16 q12 q13 (Tropic.Mag.leftMark _ _ _ _ q17))) _ q80
   have q82 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q16 _ (@Tropic.Mag.ofOne q5 _ _ q51)) _ q81
   have q83 := Tropic.checked q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14)) fun h =>
                                      q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11 (Tropic.fork q5 9
                                      (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h =>
                                      Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23) fun h => q26)
     (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 41 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))))))) 41 rfl rfl
   have q84 := Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ q78 q77 q9 _ q82 q83
   have q85 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q75) q84
   have q86 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 20) 21 rfl)
   have q87 := @Iff.mp _ (¬Tropic.Cmp q5 q13 q14 q7) (@Iff.refl _) q86
   have q88 := Tropic.spot_intro q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                         fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                         (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                         (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23)
     fun h => q26) (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) 11 q14 41 rfl rfl
   have q89 := Tropic.spot_intro q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                         fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                         (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                         (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23)
     fun h => q26) (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) 12 (Tropic.Step.cost q5 q14) 41 rfl rfl
   have q90 := Tropic.Mag.weak _ _ _ q47 _ _ q88 _ _ q89 (Tropic.Step.cost_lb q5 q14) (Tropic.Step.cmp_z _ _ _ _ q87) (Tropic.Mag.twoMark q5 q16)
   have q91 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q16 q14 _ (@Tropic.spot_intro q5 _ 12 _ 41 rfl rfl) (@Tropic.Mag.rightMark q5 q16 _ q14 q17)) _ q90
   have q92 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q16 _ (@Tropic.Mag.ofOne q5 _ _ q51)) _ q91
   have q93 := Tropic.checked q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14)) fun h =>
                                      q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11 (Tropic.fork q5 9
                                      (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h =>
                                      Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23) fun h => q26)
     (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 41 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 11))))))) 41 rfl rfl
   have q94 := Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ q88 q87 q9 _ q92 q93
   have q95 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 21) 50 rfl)
   have q96 := @Iff.mp _ (¬Tropic.Cmp q5 q14 (Ej 50) q7) (@Iff.refl _) q95
   have q97 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 13 _ 41 rfl rfl) _ _ q51 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q96) (@Tropic.Mag.rightMark q5 q16 _ q15 (Tropic.Mag.rootMark q5 q16))
   have q98 := Tropic.spot_intro q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                         fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                         (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                         (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23)
     fun h => q26) (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) 13 (Ej 50) 41 rfl rfl
   have q99 := Tropic.checked q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14)) fun h =>
                                      q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11 (Tropic.fork q5 9
                                      (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h =>
                                      Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23) fun h => q26)
     (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 41 13))))) 41 rfl rfl
   have q100 := Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ q98 q96 q9 _ q97 q99
   have q101 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q85 q94) q100
   have q104 := fun (q102 : ¬Tropic.Cmp q5 q15 q14 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q5 q16 _ q15 q101 (@Tropic.Mag.forceOut q5 _ q16 q15 q7 _ q51 q14 _ q88 q102 q9 _ q92 q93))
   have q105 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q14) (Classical.byContradiction q104)
   have q106 := @Iff.mp _ (¬Tropic.Cmp q5 q15 q7 q22) (@Iff.refl _) q105
   let q112 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q113 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q112 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q114 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q115 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q113 q114
   have q116 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (Ej 14) q32) (Tropic.X.NF.atom q5 (Ej 14)) (Tropic.X.NF.atom q5 q32) q115
   have q117 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Ej 14) q32)) (Tropic.Op.leSub q5 (Ej 14) q32) (@And.right _ _ (@lip_size z qi1 m))
   have q118 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q119 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
   have q120 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q118 q113 q119
   have q121 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q23 _ _ _ q116 q117) q120
   have q122 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q112 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q124 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q125 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q113 q124
   have q126 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Ej 0) q23)) (Tropic.Op.eqSub q5 (Ej 0) q23) (And.left (And.right (Ej_trigger 0)))
   have q127 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q128 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q129 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q127 q128
   have q130 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (Ej 0) q23) (Tropic.X.NF.atom q5 (Ej 0)) (Tropic.X.NF.atom q5 q23) q129
   have q131 := Tropic.X.D.good _ _ q23 _ _ _ q130 (Tropic.Step.of_zero _ _ false q126)
   have q132 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q133 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q132 q128
   have q134 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (Ej 0) (Ej 14)) (Tropic.X.NF.atom q5 (Ej 0)) (Tropic.X.NF.atom q5 (Ej 14)) q133
   have q135 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Ej 0) (Ej 14))) (Tropic.Op.leSub q5 (Ej 0) (Ej 14)) (@And.left _ _ (@Ej_trigger _))
   have q136 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q137 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q132 q136 q119
   have q138 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q23 _ _ _ q134 q135) q137
   have q139 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q140 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 14) (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
   have q141 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q139 q136 q140
   have q142 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q143 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q132 q142
   have q147 := fun (q111 : ¬Tropic.Promo q5 true q23 q32) => have q123 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q5 q23 _ q32 _ (Tropic.X.NF.atom q5 q32) q111) q122 :); have q144 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q123 q121 q125) (Tropic.X.D.plus _ _ _ _ _ _ q131 q138 q141) q143 :); have q145 := (Tropic.X.D.doneNeg _ _ _ _ _ q144 (Tropic.X.NF.atom q5 q23) q127 :);
     (@Iff.mp (0 < q23) (¬Tropic.Good q5 true true q23) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q23) (@And.left _ _ (@Q_large _)) q145 :)
   have q148 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q147)
   have q151 := fun (q149 : Tropic.Good q5 false false q23) => @Iff.mp (0 < q23) (¬Tropic.Good q5 true true q23) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q23) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q23 true q149)
   let q152 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) q112
   have q153 := Tropic.Op.scaleMul q5 2 q32 q33 1 2 rfl (Tropic.Op.castRow q5 2)
   have q154 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q112
   have q155 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q154 rfl
   have q156 := Tropic.X.NF.scale q5 q32 q33 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q112) q152 0 2 1 0 rfl q153 (Tropic.X.NF.atom q5 q32) q155
   have q158 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q154 rfl
   have q160 := fun (q110 : ¬Tropic.Cmp q5 q47 q32 q33) => have q157 := (Tropic.X.D.small q5 false q32 false q33 q152 q156 q110 :); have q159 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q157 q158)
     (Tropic.X.NF.atom q5 q32) :); (Tropic.Step.cmp_link _ q47 _ _ q148 q151 q159 :)
   have q161 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q160) (Tropic.Step.cmp_link _ q47 _ _ q148 q151)
   have q166 := fun (q164 : ¬Tropic.Cmp q5 q15 q13 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q5 q16 _ q15 q101 (@Tropic.Mag.forceOut q5 _ q16 q15 q7 _ q51 q13 _ q78 q164 q9 _ q82 q83))
   have q167 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q13) (Classical.byContradiction q166)
   have q168 := @Iff.mp _ (¬Tropic.Cmp q5 q15 q7 q26) (@Iff.refl _) q167
   have q172 := fun (q163 : Tropic.Cmp q5 q47 q13 q26) => have q169 := (Tropic.Step.cmp_link _ _ _ _ q163 (Tropic.Step.cmp_z _ _ _ _ q77) :); have q170 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 17 q26 41 rfl rfl) _ _ q51 q168 q169 _ (@Tropic.Mag.plus q5 _ q16 _ (@Tropic.Mag.strong q5 _ q16 q11 q7 _ q51 q13 _ q78 q77 q9) _ (@Tropic.Mag.weak q5 _ q16 q47 q13 _ q78 q26 _
     (@Tropic.spot_intro q5 _ 17 q26 41 rfl rfl) q163 (Tropic.Step.cmp_z _ _ _ _ q77) (Tropic.Mag.twoMark q5 q16))) (@Tropic.checked q5 _ _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q101 q170) :)
   let q173 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   let q174 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q173)
   have q175 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q173 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q176 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q177 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q175 q176
   have q178 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q13 q25) (Tropic.X.NF.atom q5 q13) (Tropic.X.NF.atom q5 q25) q177
   have q179 := Tropic.X.D.small q5 false q13 false q26 q174 q178 q172
   have q181 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q173 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q182 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q181 q176
   have q184 := fun (q162 : ¬Tropic.Cmp q5 q47 q13 q25) => have q180 := (Tropic.X.D.small q5 false q13 false q25 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q173) (Tropic.X.NF.atom q5 q25) q162 :);
     have q183 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q180 q179 q182) (Tropic.X.NF.atom q5 q13) :); (Tropic.Step.cmp_z _ _ _ _ q77 q183 :)
   have q185 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q184) (Tropic.Step.cmp_z _ _ _ _ q77)
   let q188 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q2
   have q189 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val z.G 0) q2))
   have q198 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q35 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q199 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q200 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q199)
   have q201 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q198 q200
   have q202 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q2 q35) (Tropic.X.NF.atom q5 q2) (Tropic.X.NF.atom q5 q35) q201
   have q203 := Iff.mp (@RTrop.le z.G (Seat.leak a i U) (Seat.leaks a U)) (@Seat.leak_le _ qi1 m p a U i)
   have q204 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q35)) (Tropic.Op.leSub q5 q2 q35) q203
   have q205 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q199 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q206 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q205 q198 q119
   have q207 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q202 q204) q206
   have q208 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q35 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q210 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q199)
   have q211 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q198 q210
   have q213 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q199 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q217 := Tropic.X.D.good q5 true q188 false q2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q199) (Tropic.X.NF.atom q5 q2) (@Iff.mp _ _ (@RTrop.le _ _ _) (@Seat.leak_nonneg z qi1 m p a i U))
   have q218 := Tropic.X.NF.sub q5 (Tropic.Step.zero q5) q2 q188 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q199) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
     (⟨0, 1, 0⟩) q199) (Tropic.Op.subRow q5 (Tropic.Step.zero q5) q2) rfl (Tropic.X.NF.atom q5 q2) q213
   have q226 := fun (q224 : ¬Tropic.Good q5 true false q32) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q147) (Tropic.Step.sign_cover _ _ q224)
   have q227 := Tropic.X.D.good q5 true q33 false q32 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q112) (Tropic.X.NF.atom q5 q32) (Classical.byContradiction q226)
   have q228 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q227 q155) q156
   have q233 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q16 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q51))) _ (@Tropic.Mag.scaleLB q5 _ q16 q23 _ (@Tropic.spot_intro q5 _ 15 q24 41 rfl rfl))
   have q237 := fun (q235 : Tropic.Good q5 false false q24) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q235)
   have q241 := Tropic.spot_intro q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                          fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                          (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                          (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23)
     fun h => q26) (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) 15 q24 41 rfl rfl
   have q244 := Tropic.spot_intro q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                          fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                          (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                          (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23)
     fun h => q26) (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) 16 q23 41 rfl rfl
   have q245 := @Iff.mp _ (¬Tropic.Cmp q5 q47 q23 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q246 := Tropic.checked q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                       fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                       (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h =>
                                       Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23) fun h => q26)
     (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 41 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16))))))) 41 rfl rfl
   have q248 := fun (q234 : Tropic.Cmp q5 q47 q24 q7) => have q238 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 15 q24 41 rfl rfl) _ _ q51 q234 q237 (Tropic.Mag.rootMark q5 q47) :); have q239 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q5 _ q47 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q51))) _ q238 :); have q240 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 15 q24 41 rfl rfl) _ q239
     (@Tropic.checked q5 _ _ 41 rfl rfl) :); have q242 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q241 q240) _ (@Tropic.Mag.weak q5 _ q47 q47 q23 _ (@Tropic.spot_intro q5 _ 16 q23 41 rfl rfl) q24 _ q241
     (@Tropic.Step.cost_lb q5 q23) q151 (Tropic.Mag.rootMark q5 q47)) :); have q243 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q47 _ (@Tropic.Mag.ofOne q5 _ _ q51)) _ q242 :);
     have q247 := (Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ q244 q245 q9 _ q243 q246 :); (Tropic.Mag.finish _ _ q247 :)
   have q249 := Tropic.Mag.weak _ _ _ q47 _ _ q241 _ _ q244 (Tropic.Step.cost_ub _ _ q248) q237 (Tropic.Mag.twoMark q5 q16)
   have q253 := fun (q231 : Tropic.Promo q5 true q23 q26) => have q232 := (Tropic.Step.cmp_link _ q47 _ _ (Tropic.Step.promo_cmp _ _ _ _ q231) q151 :); have q250 := (Tropic.Mag.plus _ _ _ _ q249 _
     (@Tropic.Mag.weak q5 _ q16 q47 q23 _ q244 q26 _ (@Tropic.spot_intro q5 _ 17 q26 41 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q231) q151 (Tropic.Mag.twoMark q5 q16)) :); have q251 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 17 q26 41 rfl rfl) _ _ q51 q168 q232 _ (Tropic.Mag.plus _ _ _ _ q233 _ q250) (@Tropic.checked q5 _ _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q101 q251) :)
   have q254 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q255 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q254 q175 q119
   have q256 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q178 q253) q255
   have q258 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q259 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q175 q258
   have q260 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q261 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q260 q128
   have q262 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (Ej 0) q13) (Tropic.X.NF.atom q5 (Ej 0)) (Tropic.X.NF.atom q5 q13) q261
   have q263 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Ej 0) q13)) (Tropic.Op.leSub q5 (Ej 0) q13) (@And.left _ _ (@Ej_trigger _))
   have q264 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q260 q136 q119
   have q265 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q23 _ _ _ q262 q263) q264
   have q266 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q267 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
   have q268 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q266 q136 q267
   have q269 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q260 q142
   have q273 := fun (q230 : ¬Tropic.Promo q5 true q23 q25) => have q257 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q5 q23 _ q25 _ (Tropic.X.NF.atom q5 q25) q230) q181 :); have q270 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q257 q256 q259) (Tropic.X.D.plus _ _ _ _ _ _ q131 q265 q268) q269 :); have q271 := (Tropic.X.D.doneNeg _ _ _ _ _ q270 (Tropic.X.NF.atom q5 q23) q127 :);
     (@Iff.mp (0 < q23) (¬Tropic.Good q5 true true q23) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q23) (@And.left _ _ (@Q_large _)) q271 :)
   have q275 := fun (q229 : ¬Tropic.Good q5 true false q25) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q273) (Tropic.Step.sign_cover _ _ q229)
   have q276 := Tropic.Step.prod_sign q5 q33 q25 q34 rfl false false q228 (Classical.byContradiction q275)
   have q277 := Tropic.Step.prod_sign q5 q34 q35 q37 rfl false false q276 (@Iff.mp _ _ (@RTrop.le _ _ _) hl)
   let q278 := Scale.R.val (charge m U)
   let q279 := Scale.R.val (tier z 21) * q278
   let q280 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   let q281 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q280
   let q282 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q278 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q5))))
   have q283 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q278 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
   have q284 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q21 _ _ _ 1 q283
   have q285 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q284 rfl
   have q286 := Tropic.X.NF.mul q5 q21 q278 q279 q281 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q278 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) q282
     (@Eq.refl (Hy ℝ) q279) (Tropic.X.NF.atom q5 q21) (Tropic.X.NF.atom q5 q278) q285
   let q289 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q32 (nat_lit 1) q173
   let q290 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) q289
   have q291 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q173
   have q292 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q32 _ _ _ 1 q291
   have q293 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q292 rfl
   have q294 := Tropic.X.NF.mul q5 q33 q25 q34 q152 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q173) q290 (@Eq.refl (Hy ℝ) q34) q156 (Tropic.X.NF.atom q5 q25) q293
   let q295 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q35 (nat_lit 1) q289)
   have q296 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q5) q289
   have q297 := @Cash.Proof.preR _ (Tropic.X.NF.setup q5) q35 _ _ _ 1 q296
   have q298 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q297 rfl
   have q299 := Tropic.X.NF.mul q5 q34 q35 q37 q290 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q35 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) q295 (@Eq.refl
     (Hy ℝ) q37) q294 (Tropic.X.NF.atom q5 q35) q298
   have q300 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q282 q295
   let q301 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q282 q295
   have q302 := Tropic.X.NF.add q5 q279 q37 q40 q282 q295 q301 rfl q286 q299 q300
   have q312 := fun (q310 : ¬Tropic.Cmp q5 q15 q11 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q5 q16 _ q15 q101 (@Tropic.Mag.forceOut q5 _ q16 q15 q7 _ q51 q11 _ q69 q310 q9 _ q73 q74))
   have q313 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q11) (Classical.byContradiction q312)
   have q314 := @Iff.mp _ (¬Tropic.Cmp q5 q15 q7 q28) (@Iff.refl _) q313
   have q319 := fun (q309 : Tropic.Promo q5 true q23 q28) => have q315 := (Tropic.Step.cmp_link _ q47 _ _ (Tropic.Step.promo_cmp _ _ _ _ q309) q151 :); have q316 := (Tropic.Mag.plus _ _ _ _ q233 _ (@Tropic.Mag.plus q5 _ q16 _ q249 _
     (@Tropic.Mag.weak q5 _ q16 q47 q23 _ q244 q28 _ (@Tropic.spot_intro q5 _ 18 q28 41 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q309) q151 (Tropic.Mag.twoMark q5 q16))) :); have q317 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 18 q28 41 rfl rfl) _ _ q51 q314 q315 _ q316 (@Tropic.checked q5 _ _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q101 q317) :)
   let q320 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
   let q321 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q320 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q322 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q320
   have q323 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q324 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q323 q322
   have q325 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q11 q27) (Tropic.X.NF.atom q5 q11) (Tropic.X.NF.atom q5 q27) q324
   have q326 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q327 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q326 q323 q119
   have q328 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q5 q23 true q28 q321 q325 q319) q327
   have q330 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q331 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q332 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q323 q331
   have q334 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q335 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q334 q128
   have q336 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (Ej 0) q11) (Tropic.X.NF.atom q5 (Ej 0)) (Tropic.X.NF.atom q5 q11) q335
   have q337 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Ej 0) q11)) (Tropic.Op.leSub q5 (Ej 0) q11) (@And.left _ _ (@Ej_trigger _))
   have q338 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q334 q136 q119
   have q339 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q23 _ _ _ q336 q337) q338
   have q340 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) q320
   have q341 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) q320)
   have q342 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q340 q136 q341
   have q343 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q344 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q334 q343
   have q348 := fun (q308 : ¬Tropic.Promo q5 true q23 q27) => have q329 := (Tropic.X.D.lack q5 q23 true q27 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q27 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q27) q308 :); have q333 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q329 q330) q328 q332 :); have q345 := (Tropic.X.D.plus _ _ _ _ _ _ q333
     (Tropic.X.D.plus _ _ _ _ _ _ q131 q339 q342) q344 :); have q346 := (Tropic.X.D.doneNeg _ _ _ _ _ q345 (Tropic.X.NF.atom q5 q23) q127 :);
     (@Iff.mp (0 < q23) (¬Tropic.Good q5 true true q23) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q23) (@And.left _ _ (@Q_large _)) q346 :)
   have q349 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q348)
   have q351 := fun (q307 : Tropic.Good q5 false false q38) => Tropic.Step.cmp_link _ q47 _ _ q349 q151 (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q27 q38 rfl _ _) q307)
   have q354 := fun (q352 : ¬Tropic.Good q5 true false q38) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q348) (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q27 q38 rfl _ _) (@Tropic.Step.sign_cover q5 q38 q352))
   have q359 := fun (q357 : ¬Tropic.Cmp q5 q15 q6 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q5 q16 _ q15 q101 (@Tropic.Mag.forceOut q5 _ q16 q15 q7 _ q51 q6 _ (@Tropic.spot_intro q5 _ 3 q6 41 rfl rfl) q357 q9 _ q55
     (@Tropic.checked q5 _ _ 41 rfl rfl)))
   have q360 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q6) (Classical.byContradiction q359)
   have q361 := @Iff.mp _ (¬Tropic.Cmp q5 q15 q7 q43) (@Iff.refl _) q360
   have q363 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
   have q364 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q278 _ _ _ 1 q363
   have q365 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q21 _ _ _ 1 q364
   have q366 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q365 (@Eq.refl Bool true)
   have q367 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q25 _ _ _ 1 q363
   have q368 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q32 _ _ _ 1 q367
   have q369 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q35 _ _ _ 1 q368
   have q370 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q369 (@Eq.refl Bool true)
   have q371 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q278
     (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q5) q35 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q32 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q25 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q38 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))))
   have q372 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q366 q370 q371
   have q373 := Tropic.X.NF.mul _ q40 _ q41 _ _ _ (Tropic.Op.divRow q5 q40 q27) q302 (Tropic.X.NF.atom q5 q38) q372
   have q374 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q42 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q375 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q35 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q32
     (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q25 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))))
   have q376 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q374 q375
   have q377 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q376 q371
   have q378 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q41 q42) q373 (Tropic.X.NF.atom q5 q42) q377
   have q379 := @Iff.mp (Scale.R.val ((tier z 21 * charge m U + q39) / tier z 19) ≤ Scale.R.val (tier z 16)) (Tropic.Good q5 true true (Tropic.Op.sub q5 q41 q42)) (Tropic.Op.leSub q5 q41 q42) (@Iff.mp _ _ (@RTrop.le _ _ _) h)
   have q380 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q278 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q5) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q381 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q35 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q32 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q25
     (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q382 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q374 q381 q119
   have q383 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q380 q382 q119
   have q384 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q41 _ _ _ q378 q379) q383
   have q388 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 q12 _ q11 (@Tropic.Mag.rootMark q5 q12))
   have q389 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q388)
   have q390 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q44 q389) _ (@Tropic.Mag.weak q5 _ q12 q47 _ _ q52 _ _ q44 (Tropic.Step.cost_lb q5 (Ej 14)) (Tropic.Step.cmp_z _ _ _ _ q46) (@Tropic.Mag.twoMark q5 q12))
   have q391 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q12 _ (@Tropic.Mag.ofOne q5 _ _ q51)) _ q390
   have q392 := Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ q52 q46 q9 _ q391 q53
   have q393 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q12 _ (@Tropic.Mag.ofOne q5 _ _ q51)) _ (@Tropic.Mag.plus q5 _ q12 _ (@Tropic.Mag.marked q5 _ q12 q6 _ (@Tropic.spot_intro q5 _ 4 _ 41 rfl rfl)
     (@Tropic.Mag.rightMark q5 q12 _ q6 q388)) _ (@Tropic.Mag.weak q5 _ q12 q47 q6 _ (@Tropic.spot_intro q5 _ 3 q6 41 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 _ 41 rfl rfl) (@Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q8)
     (@Tropic.Mag.twoMark q5 q12)))
   have q394 := Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ (@Tropic.spot_intro q5 _ 3 q6 41 rfl rfl) q8 q9 _ q393 (@Tropic.checked q5 _ _ 41 rfl (@Eq.refl Bool true))
   have q395 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 q12 _ q11 (@Tropic.Mag.rootMark q5 q12))
   have q396 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q60 q395) _ (@Tropic.Mag.weak q5 _ q12 q47 _ _ q59 _ _ q60 (Tropic.Step.cost_lb q5 (Ej 17)) (Tropic.Step.cmp_z _ _ _ _ q58) (@Tropic.Mag.twoMark q5 q12))
   have q397 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q12 _ (@Tropic.Mag.ofOne q5 _ _ q51)) _ q396
   have q398 := Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ q59 q58 q9 _ q397 q64
   have q399 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q392 q394) q398
   have q400 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q12 q11 _ q70 (@Tropic.Mag.rightMark q5 q12 _ q11 (@Tropic.Mag.rootMark q5 q12))) _ (@Tropic.Mag.weak q5 _ q12 q47 q11 _ q69 _ _ q70 (Tropic.Step.cost_lb q5 q11)
     (Tropic.Step.cmp_z _ _ _ _ q68) (@Tropic.Mag.twoMark q5 q12))
   have q401 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q12 _ (@Tropic.Mag.ofOne q5 _ _ q51)) _ q400
   have q402 := Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ q69 q68 q9 _ q401 q74
   have q404 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 q10 _ q6 (@Tropic.Mag.rootMark q5 q10))
   have q405 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q44 q404) _ (@Tropic.Mag.weak q5 _ q10 q47 _ _ q52 _ _ q44 (Tropic.Step.cost_lb q5 (Ej 14)) (Tropic.Step.cmp_z _ _ _ _ q46) (@Tropic.Mag.twoMark q5 q10))
   have q406 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q10 _ (@Tropic.Mag.ofOne q5 _ _ q51)) _ q405
   have q407 := Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ q52 q46 q9 _ q406 q53
   have q408 := Tropic.spot_intro q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                          fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                          (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                          (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23)
     fun h => q26) (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) 4 (Tropic.Step.cost q5 q6) 41 rfl rfl
   have q409 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q10)
   have q410 := Tropic.Mag.weak _ _ _ q47 _ _ (@Tropic.spot_intro q5 _ 3 q6 41 rfl rfl) _ _ q408 (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q5 q10)
   have q411 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q408 q409) _ q410
   have q412 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q10 _ (@Tropic.Mag.ofOne q5 _ _ q51)) _ q411
   have q413 := Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ (@Tropic.spot_intro q5 _ 3 q6 41 rfl rfl) q8 q9 _ q412 (@Tropic.checked q5 _ _ 41 rfl (@Eq.refl Bool true))
   have q416 := fun (q414 : Tropic.Good q5 false false q29) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q414)
   have q423 := fun (q403 : Tropic.Cmp q5 q47 q29 q7) => have q417 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 19 q29 41 rfl rfl) _ _ q51 q403 q416 (Tropic.Mag.twoMark q5 q10) :); have q418 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q5 _ q10 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q51))) _ q417 :); have q419 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 19 q29 41 rfl rfl) _ q418 (@Tropic.checked q5 _ _ 41 rfl
     (@Eq.refl Bool true)) :); have q420 := (Tropic.Mag.weak _ _ _ _ _ _ q59 _ _ q51 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q58) q419 :); have q421 := (Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ q59 q58 q9 _ q420
     (@Tropic.checked q5 _ _ 41 rfl (@Eq.refl Bool true)) :); have q422 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q407 q413) q421 :); (Tropic.Mag.finish _ _ q422 :)
   have q424 := Tropic.spot_intro q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                          fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                          (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                          (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23)
     fun h => q26) (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) 19 q29 41 rfl rfl
   have q425 := Tropic.spot_intro q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                          fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                          (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                          (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23)
     fun h => q26) (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) 20 (Scale.v synchScale) 41 rfl rfl
   have q426 := Tropic.Mag.weak _ _ _ q47 _ _ q424 _ _ q425 (Tropic.Step.cost_ub _ _ q423) q416 (Tropic.Mag.twoMark q5 q12)
   have q427 := Tropic.Mag.plus _ _ _ _ q426 _ (@Tropic.Mag.weak q5 _ q12 _ _ _ q425 q7 _ q51 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link q5 q47 q29 _ (Tropic.Step.cost_ub _ _ q423) q416) q395)
   have q428 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q12 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q51))) _ q427
   have q429 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 19 q29 41 rfl rfl) _ q428 (@Tropic.checked q5 _ _ 41 rfl (@Eq.refl Bool true))
   have q432 := Tropic.spot_intro q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                          fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                          (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                          (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23)
     fun h => q26) (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) 22 q33 41 rfl rfl
   have q433 := Tropic.spot_intro q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                          fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                          (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                          (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23)
     fun h => q26) (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) 23 q25 41 rfl rfl
   have q434 := Tropic.spot_intro q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                          fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                          (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                          (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23)
     fun h => q26) (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) 24 q34 41 rfl rfl
   have q435 := Tropic.Mag.ofMul _ _ _ _ q432 _ _ q433 _ _ q434 (@Eq.refl (Hy ℝ) q34) (Tropic.Step.prod_nz q5 q33 q25 q34 rfl q161 q185)
   have q436 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q435)
   have q440 := Tropic.spot_intro q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                          fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                          (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                          (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23)
     fun h => q26) (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) 29 q40 41 rfl rfl
   have q441 := Tropic.spot_intro q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                          fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                          (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                          (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23)
     fun h => q26) (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) 28 q38 41 rfl rfl
   have q442 := Tropic.spot_intro q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                          fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                          (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                          (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23)
     fun h => q26) (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) 30 q41 41 rfl rfl
   have q446 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q12 q47 q6 _ (@Tropic.spot_intro q5 _ 3 q6 41 rfl rfl) _ _ q408 (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q5 q12)) _
     (@Tropic.Mag.marked q5 _ q12 q11 _ q70 (@Tropic.Mag.rightMark q5 q12 _ q11 (@Tropic.Mag.rootMark q5 q12)))
   have q447 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q12 q6 _ q408 (@Tropic.Mag.rightMark q5 q12 _ q6 q388)) _ q446
   have q458 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q459 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q334 q458
   have q466 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q16 q47 q29 _ q424 _ _ q425 (Tropic.Step.cost_ub _ _ q423) q416 (Tropic.Mag.twoMark q5 q16)) _ (@Tropic.Mag.weak q5 _ q16 _ _ _ q425 q7 _ q51 (@And.left _ _ (@EjS_cmp _))
     (@Tropic.Step.cmp_link q5 q47 q29 _ (Tropic.Step.cost_ub _ _ q423) q416) (@Tropic.Mag.rightMark q5 q16 q10 _ (Tropic.Mag.leftMark _ _ _ _ q18)))
   have q467 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q16 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q51))) _ q466
   have q468 := Tropic.Mag.forceMark _ _ _ _ _ q424 _ q467 (@Tropic.checked q5 _ _ 41 rfl (@Eq.refl Bool true))
   have q474 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q16 q6 _ q408 (@Tropic.Mag.rightMark q5 q16 _ q6 q19)) _ (@Tropic.Mag.plus q5 _ q16 _ (@Tropic.Mag.weak q5 _ q16 q47 q6 _ (@Tropic.spot_intro q5 _ 3 q6 41 rfl rfl) _ _ q408
     (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q5 q16)) _ (@Tropic.Mag.strong q5 _ q16 q11 q7 _ q51 q13 _ q78 q77 q9))
   let q483 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
   have q485 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q486 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q483
   have q487 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q374 q486
   have q488 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q6 q42) (Tropic.X.NF.atom q5 q6) (Tropic.X.NF.atom q5 q42) q487
   have q490 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q491 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q42 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q492 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q490 q491
   have q494 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q42 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q495 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 2, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q35 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q32
     (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q25 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))))
   have q496 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q494 q495
   have q497 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q278
     (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 2, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q5) q35 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q32 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q25 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q38 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))))
   have q498 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q496 q497
   have q499 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q278 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q5) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q500 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q35 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q32 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q25
     (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q501 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q499 q500 q119
   have q505 := Tropic.X.G.upper _ _ _ (XRTrop.val z.G (Scale.res z.G q11)) rfl
   have q506 := Tropic.spot_intro q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                          fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                          (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                          (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23)
     fun h => q26) (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) 27 q27 41 rfl rfl
   have q507 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q16)
   have q508 := Tropic.Mag.weak q5 ({ base := 41, env := Tropic.fork q5 15 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                        fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                        (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                        (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) fun h => q24)))) (Tropic.fork q5 23 (Tropic.fork q5 19 (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => q23)
     fun h => q26) (Tropic.fork q5 18 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => Scale.v synchScale) fun h => q2) (Tropic.fork q5 22 (fun h => q33) fun h => q25))) (Tropic.fork q5 27 (Tropic.fork q5 25
     (Tropic.fork q5 24 (fun h => q34) fun h => q35) (Tropic.fork q5 26 (fun h => q37) fun h => q27)) (Tropic.fork q5 29 (Tropic.fork q5 28 (fun h => q38) fun h => q40) (Tropic.fork q5 30 (fun h => q41) (Tropic.fork q5 31 (fun h => q32)
     fun h => q43))))) }) q16 q15 q27 (Tropic.Pack.spot (Nat.pow 41 27)) q506 q7 (Tropic.Pack.spot (Nat.pow 41 0)) q51 q505 (Tropic.Step.cmp_link _ q47 _ _ q349 q151) q507
   have q509 := Tropic.Mag.strong _ _ q16 _ _ _ q51 _ _ q78 q77 q9
   have q522 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q278 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q523 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q35 (nat_lit 1) q289) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q524 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q522 q523 q119
   have q526 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 2, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q35 (nat_lit 1) q289))
   have q527 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q522 q526
   have q528 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q35 (nat_lit 1) q289) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q535 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q280 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q536 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q280 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q537 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q538 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q536 q537
   have q539 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q14 q21) (Tropic.X.NF.atom q5 q14) (Tropic.X.NF.atom q5 q21) q538
   have q541 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q542 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q541 q536 q119
   have q543 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q544 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q536 q543
   have q546 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q547 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q548 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q546 q547
   have q549 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (Ej 0) q14) (Tropic.X.NF.atom q5 (Ej 0)) (Tropic.X.NF.atom q5 q14) q548
   have q550 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Ej 0) q14)) (Tropic.Op.leSub q5 (Ej 0) q14) (@And.left _ _ (@Ej_trigger _))
   have q551 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q136 q546 q119
   have q552 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q23 _ _ _ q549 q550) q551
   have q553 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q554 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q136 q553
   have q555 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q556 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q554 q555
   have q557 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q546 q343
   have q566 := fun (q1 : ¬Scale.Tiny synchScale q2) => have q192 := (fun (q191 : ¬Tropic.Cmp q5 (Scale.v synchScale) q7 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q191) :); have q194 := (fun (q190 : @Eq (NSA.Obj.El (fixed ℝ))
     (@Scale.R.val z.G 0) q2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q192) q9 (@Iff.mp _ _ (@Tropic.Op.eqZero q5 q2) q190) :); have q195 := (Tropic.Op.impApp _ _ (@Scale.R.gap z.G 0 (Seat.leak a i U))
     (Iff.mpr q189 q194) :); have q197 := (fun (q187 : ¬Tropic.Cmp q5 q15 q7 q188) => @Iff.mp _ (¬¬Grow q15 1 q188) (@Iff.refl _) q195 (@Iff.mpr _ _ (@Iff.refl _) q187) :); have q221 := (fun (q186 : ¬Tropic.Cmp q5 q47 q2 q35) =>
     have q209 := (Tropic.X.D.small q5 true q2 true q35 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q35 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (Tropic.X.NF.atom q5 q35) q186 :); have q212 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q209 q208) q207 q211 :); have q214 := (Tropic.X.D.doneNeg _ _ _ _ _ q212 (Tropic.X.NF.atom q5 q2) q213 :);
     have q215 := (Tropic.X.D.good q5 true q188 true q2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q199) (Tropic.X.NF.atom q5 q2) q214 :); have q216 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q215 q205)
     (@Tropic.X.NF.sub q5 _ q2 q188 _ _ _ (@Tropic.Op.subRow q5 _ q2) rfl (Tropic.X.NF.atom q5 q2) q213) :); have q219 := (Tropic.Step.sign_zero _ _ q216 (Tropic.X.D.doneNeg _ _ _ _ _ q217 q218 q205) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q197) q9 q219 :) :); have q222 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q192) q9 :); have q223 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q221) q222 :);
     have q305 := (Tropic.Step.prod_nz q5 q34 q35 q37 rfl (Tropic.Step.prod_nz q5 q33 q25 q34 rfl q161 q185) q223 :); have q430 := (Tropic.Mag.weak _ _ _ _ _ _ q51 _ _ (@Tropic.spot_intro q5 _ 21 q2 41 rfl rfl)
     (Classical.byContradiction q192) q9 q429 :); have q431 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q12 _ (@Tropic.Mag.ofUnit q5 _ q12 _ (@Tropic.Mag.ofOne q5 _ _ q51)) 2) _ q430 :); have q437 := (Tropic.Mag.ofUnit _ _ q12 _
     (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofMul q5 _ q34 _ q434 q35 _ (@Tropic.spot_intro q5 _ 25 q35 41 rfl rfl) q37 _ (@Tropic.spot_intro q5 _ 26 q37 41 (@Eq.refl (Hy ℝ) q37) rfl) (@Eq.refl (Hy ℝ) q37) q305)) :);
     have q438 := (Tropic.Mag.plus _ _ _ _ q431 _ (Tropic.Mag.plus _ _ _ _ q436 _ q437) :); have q449 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q12 q47 q24 _ q241 q23 _ q244 (Tropic.Step.cost_ub _ _ q248) q237
     (Tropic.Mag.twoMark q5 q12)) _ (@Tropic.Mag.plus q5 _ q12 _ (@Tropic.Mag.weak q5 _ q12 q47 q32 _ (@Tropic.spot_intro q5 _ 31 q32 41 rfl rfl) q33 _ q432 (Classical.byContradiction q160) (Tropic.Step.cmp_link _ q47 _ _ q148 q151)
     (Tropic.Mag.twoMark q5 q12)) _ (@Tropic.Mag.weak q5 _ q12 q47 q2 _ (@Tropic.spot_intro q5 _ 21 q2 41 rfl rfl) q35 _ (@Tropic.spot_intro q5 _ 25 q35 41 rfl rfl) (Classical.byContradiction q221) q222 (Tropic.Mag.twoMark q5 q12))) :);
     have q450 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 _ q12 _ (@Tropic.Mag.weak q5 _ q12 q47 q11 _ q69 _ _ q70 (Tropic.Step.cost_lb q5 q11) (Tropic.Step.cmp_z _ _ _ _ q68) (Tropic.Mag.twoMark q5 q12)) _
     (@Tropic.Mag.scaleLB q5 _ q12 q23 _ q241)) _ q449 :); have q469 := (Tropic.Mag.weak _ _ _ _ _ _ q51 _ _ (@Tropic.spot_intro q5 _ 21 q2 41 rfl rfl) (Classical.byContradiction q192) q9 q468 :); have q470 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q5 _ q16 _ (@Tropic.Mag.ofOne q5 _ _ q51)) _ q469 :); have q471 := (Tropic.Mag.ofUnit _ _ q16 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofMul q5 _ q34 _ q434 q35 _ (@Tropic.spot_intro q5 _ 25 q35 41 rfl rfl) q37 _
     (@Tropic.spot_intro q5 _ 26 q37 41 (@Eq.refl (Hy ℝ) q37) rfl) (@Eq.refl (Hy ℝ) q37) q305)) :); have q472 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q16 _ (Tropic.Mag.negUnit _ _ _ q435)) _ q471 :);
     have q476 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 _ q16 _ (@Tropic.Mag.scaleLB q5 _ q16 q23 _ q241) _ q249) _ (@Tropic.Mag.plus q5 _ q16 _ (@Tropic.Mag.weak q5 _ q16 q47 q32 _
     (@Tropic.spot_intro q5 _ 31 q32 41 rfl rfl) q33 _ q432 (Classical.byContradiction q160) (Tropic.Step.cmp_link _ q47 _ _ q148 q151) (Tropic.Mag.twoMark q5 q16)) _ (@Tropic.Mag.weak q5 _ q16 q47 q2 _
     (@Tropic.spot_intro q5 _ 21 q2 41 rfl rfl) q35 _ (@Tropic.spot_intro q5 _ 25 q35 41 rfl rfl) (Classical.byContradiction q221) q222 (Tropic.Mag.twoMark q5 q16))) :); have q521 := (fun (q303 : Tropic.Promo q5 true q37 q40) =>
     have q306 := (Tropic.Step.cmp_link _ q47 _ _ (Tropic.Step.promo_cmp _ _ _ _ q303) q305 :); have q439 := (Tropic.Step.prod_nz _ q40 _ q41 (Tropic.Op.divRow q5 q40 q27) q306 q351 :);
     have q443 := (Tropic.Mag.ofMul _ _ _ _ q440 _ _ q441 _ _ q442 (Tropic.Op.divRow q5 q40 q27) q439 :); have q444 := (Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q443) :); have q445 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q5 _ q12 _ (@Tropic.Mag.ofInv q5 _ q27 _ (@Tropic.spot_intro q5 _ 27 q27 41 rfl rfl) q38 _ (@Tropic.spot_intro q5 _ 28 q38 41 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q47 q23 q27 q349 q151))) _ q444 :);
     have q448 := (Tropic.Mag.plus _ _ _ _ q438 _ (Tropic.Mag.plus _ _ _ _ q445 _ q447) :); have q473 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q16 _ (@Tropic.Mag.ofInv q5 _ q27 _
     (@Tropic.spot_intro q5 _ 27 q27 41 rfl rfl) q38 _ q441 rfl (Tropic.Step.cmp_link _ q47 _ _ q349 q151))) _ (@Tropic.Mag.ofUnit q5 _ q16 _ (Tropic.Mag.negUnit _ _ _ q443)) :); have q475 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q470 _ q472) _ (Tropic.Mag.plus _ _ _ _ q473 _ q474) :); have q482 := (fun (q385 : Tropic.Promo q5 true q41 q6) => have q456 := (fun (q387 : Tropic.Promo q5 true q27 q11) =>
     have q451 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q12 q47 q13 _ q78 q25 _ q433 (Classical.byContradiction q184) (Tropic.Step.cmp_z _ _ _ _ q77) (Tropic.Mag.twoMark q5 q12)) _ (@Tropic.Mag.plus q5 _ q12 _
     (@Tropic.Mag.weak q5 _ q12 q47 q41 _ q442 q6 _ (@Tropic.spot_intro q5 _ 3 q6 41 rfl rfl) (@Tropic.Step.promo_cmp q5 q41 q6 _ q385) q439 (Tropic.Mag.twoMark q5 q12)) _ (@Tropic.Mag.weak q5 _ q12 q47 q27 _
     (@Tropic.spot_intro q5 _ 27 q27 41 rfl rfl) q11 _ q69 (@Tropic.Step.promo_cmp q5 q27 q11 _ q387) (@Tropic.Step.cmp_link q5 q47 q23 q27 q349 q151) (Tropic.Mag.twoMark q5 q12))) :); have q452 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q5 _ q12 _ (@Tropic.Mag.weak q5 _ q12 q47 q23 _ q244 q32 _ (@Tropic.spot_intro q5 _ 31 q32 41 rfl rfl) q148 q151 (Tropic.Mag.twoMark q5 q12)) _ (@Tropic.Mag.weak q5 _ q12 q47 q37 _ (@Tropic.spot_intro q5 _ 26 q37 41
     (@Eq.refl (Hy ℝ) q37) rfl) q40 _ q440 (Tropic.Step.promo_cmp _ _ _ _ q303) q305 (Tropic.Mag.twoMark q5 q12))) _ q451 :); have q453 := (Tropic.Mag.plus _ _ _ _ q448 _ (Tropic.Mag.plus _ _ _ _ q450 _ q452) :);
     have q454 := (Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ q78 q77 q9 _ q453 (@Tropic.checked q5 _ _ 41 rfl (@Eq.refl Bool true)) :); have q455 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q399 q402) q454 :);
     (Tropic.Mag.finish _ _ q455 :) :); have q457 := (Tropic.X.D.lack q5 q27 true q11 q320 (Tropic.X.NF.atom q5 q11) q456 :); have q463 := (fun (q386 : ¬Tropic.Promo q5 false q27 q28) => have q460 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q457 q326) (Tropic.X.D.lack _ _ _ _ _ q325 q386) q459 :); have q461 := (Tropic.X.D.doneNeg _ _ _ _ _ q460 (Tropic.X.NF.atom q5 q27) q323 :); (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q348) q461 :) :); have q464 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q463) :); have q465 := (Tropic.Step.cmp_link _ q47 _ _ q464 (Tropic.Step.cmp_link _ q47 _ _ q349 q151) :);
     have q477 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q16 q47 q13 _ q78 q25 _ q433 (Classical.byContradiction q184) (Tropic.Step.cmp_z _ _ _ _ q77) (Tropic.Mag.twoMark q5 q16)) _ (@Tropic.Mag.plus q5 _ q16 _
     (@Tropic.Mag.weak q5 _ q16 q47 q41 _ q442 q6 _ (@Tropic.spot_intro q5 _ 3 q6 41 rfl rfl) (@Tropic.Step.promo_cmp q5 q41 q6 _ q385) q439 (Tropic.Mag.twoMark q5 q16)) _ (@Tropic.Mag.weak q5 _ q16 q47 q27 _
     (@Tropic.spot_intro q5 _ 27 q27 41 rfl rfl) q28 _ (@Tropic.spot_intro q5 _ 18 q28 41 rfl rfl) q464 (Tropic.Step.cmp_link _ q47 _ _ q349 q151) (Tropic.Mag.twoMark q5 q16))) :); have q478 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q5 _ q16 _ (@Tropic.Mag.weak q5 _ q16 q47 q23 _ q244 q32 _ (@Tropic.spot_intro q5 _ 31 q32 41 rfl rfl) q148 q151 (Tropic.Mag.twoMark q5 q16)) _ (@Tropic.Mag.weak q5 _ q16 q47 q37 _ (@Tropic.spot_intro q5 _ 26 q37 41
     (@Eq.refl (Hy ℝ) q37) rfl) q40 _ q440 (Tropic.Step.promo_cmp _ _ _ _ q303) q305 (Tropic.Mag.twoMark q5 q16))) _ q477 :); have q479 := (Tropic.Mag.plus _ _ _ _ q475 _ (Tropic.Mag.plus _ _ _ _ q476 _ q478) :);
     have q480 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 18 q28 41 rfl rfl) _ _ q51 q314 q465 _ q479 (@Tropic.checked q5 _ _ 41 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q101 q480) :) :); have q484 := (Tropic.X.D.lack q5 q41 true q6 q483 (Tropic.X.NF.atom q5 q6) q482 :); have q510 := (Tropic.Mag.plus _ _ _ _ q473 _ (Tropic.Mag.plus _ _ _ _ q508 _ q509) :);
     have q511 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 _ q16 _ q469 _ q472) _ q510 :); have q516 := (fun (q356 : ¬Tropic.Good q5 true true q41) => have q503 := (fun (q362 : ¬Tropic.Promo q5 false q41 q43) =>
     have q489 := (Tropic.X.D.lack q5 q41 false q43 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q483 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q42 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))) q488 q362 :); have q493 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q484 q485) q489 q492 :); have q502 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q384 q493 q498) q373 q501 :); (q356 q502 :) :); have q504 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q503) :); have q512 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 _ q16 _
     (@Tropic.Mag.weak q5 _ q16 q47 q23 _ q244 q32 _ (@Tropic.spot_intro q5 _ 31 q32 41 rfl rfl) q148 q151 (Tropic.Mag.twoMark q5 q16)) _ (@Tropic.Mag.weak q5 _ q16 q47 q37 _ (@Tropic.spot_intro q5 _ 26 q37 41 (@Eq.refl
     (Hy ℝ) q37) rfl) q40 _ q440 (Tropic.Step.promo_cmp _ _ _ _ q303) q305 (Tropic.Mag.twoMark q5 q16))) _ (@Tropic.Mag.plus q5 _ q16 _ (@Tropic.Mag.weak q5 _ q16 q47 q13 _ q78 q25 _ q433 (Classical.byContradiction q184)
     (Tropic.Step.cmp_z _ _ _ _ q77) (Tropic.Mag.twoMark q5 q16)) _ (@Tropic.Mag.weak q5 _ q16 q47 q41 _ q442 q43 _ (@Tropic.spot_intro q5 _ 32 q43 41 rfl rfl) q504 q439 (Tropic.Mag.twoMark q5 q16))) :);
     have q513 := (Tropic.Mag.plus _ _ _ _ q511 _ (Tropic.Mag.plus _ _ _ _ q476 _ q512) :); have q514 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 32 q43 41 rfl rfl) _ _ q51 q361
     (Tropic.Step.cmp_link _ q47 _ _ q504 q439) _ q513 (@Tropic.checked q5 _ _ 41 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q101 q514) :) :); have q519 := (fun (q304 : Tropic.Good q5 true false q40) =>
     have q355 := (Tropic.Step.prod_sign q5 q40 q38 q41 (Tropic.Op.divRow q5 q40 q27) false false q304 (Classical.byContradiction q354) :); have q517 := (Tropic.Step.sign_zero _ _ q355 (Classical.byContradiction q516) :);
     (Tropic.Step.prod_nz _ q40 _ q41 (Tropic.Op.divRow q5 q40 q27) q306 q351 q517 :) :); (Tropic.Step.promo_sign _ _ _ _ q303 (Tropic.Step.sign_cover _ _ q519) :) :); have q525 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.lack q5 q37 true q40 q301 q302 q521) q524 :); have q531 := (fun (q109 : Tropic.Good q5 true false q21) => have q287 := (Tropic.Step.prod_sign q5 q21 q278 q279 rfl false false q109 (@Iff.mp _ _ (@RTrop.le _ _ _)
     (@charge_nonneg z m _ U)) :); have q288 := (Tropic.X.D.good q5 true q37 false q279 q282 q286 q287 :); have q529 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q288 q525 q527) q299 q528 :);
     (Tropic.Step.prod_nz q5 q34 q35 q37 rfl (Tropic.Step.prod_nz q5 q33 q25 q34 rfl q161 q185) q223 (Tropic.Step.sign_zero _ _ q277 q529) :) :); have q533 := (fun (q108 : Tropic.Promo q5 true q23 q21) => Tropic.Step.promo_sign _ _ _ _ q108
     (Tropic.Step.sign_cover _ _ q531) :); have q534 := (Tropic.X.D.lack q5 q23 true q21 q281 (Tropic.X.NF.atom q5 q21) q533 :); have q561 := (fun (q107 : ¬Tropic.Promo q5 true q23 q22) => have q540 := (Tropic.X.D.lack q5 q23 true q22
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q280)) q539 q107 :); have q545 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q534 q535) (Tropic.X.D.negate _ _ _ _ _ q540 q542) q544 :);
     have q558 := (Tropic.X.D.plus _ _ _ _ _ _ q545 (Tropic.X.D.plus _ _ _ _ _ _ q131 q552 q556) q557 :); have q559 := (Tropic.X.D.doneNeg _ _ _ _ _ q558 (Tropic.X.NF.atom q5 q23) q127 :); (@Iff.mp (0 < q23) (¬Tropic.Good q5 true true q23)
     (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q23) (@And.left _ _ (@Q_large _)) q559 :) :); have q562 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q561) :); have q563 := (Tropic.Mag.plus _ _ _ _ q233 _
     (@Tropic.Mag.plus q5 _ q16 _ q249 _ (@Tropic.Mag.weak q5 _ q16 q47 q23 _ q244 q22 _ (@Tropic.spot_intro q5 _ 14 q22 41 rfl rfl) q562 q151 (Tropic.Mag.twoMark q5 q16))) :); have q564 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 14 q22 41 rfl rfl) _ _ q51 q106 (Tropic.Step.cmp_link _ q47 _ _ q562 q151) _ q563 (@Tropic.checked q5 _ _ 41 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q101 q564) :)
   exact Classical.byContradiction q566)

set_option maxHeartbeats 4000000 in
/-- Flux answer given single-menu deliveries, via mixing. -/
theorem answer (g : ∀ d : Menu p, d.Delivery t) : p.toRequest.Answer t := by
  obtain ⟨y,l,e,w,h,k⟩ := mix g
  obtain ⟨⟨a,b⟩,r⟩ := (y.warn_le l).mp w
  have one : 1 ≤ y.width := by (set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1
                                have q2 := @big_small _ qi1
                                have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 10) 50 rfl)
                                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                let q6 := Ej 10
                                let q7 := Tropic.Step.one q5
                                have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Ej 50) q7) (@Iff.refl _) q3
                                let q9 := Scale.v z.G
                                have q10 := Tropic.Step.cmp_link q5 q9 (Ej 50) q7 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
                                let q11 := Ej 8
                                let q12 := Tropic.Mag.join q5 (Ej 0) q11
                                let q13 := Tropic.Mag.join q5 (Tropic.Mag.join q5 q12 q6) q9
                                have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q13)
                                have q15 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                                let q16 := Scale.R.val (Slip.width y)
                                let q17 := Tropic.Op.sub q5 q7 q16
                                let q18 := Tropic.Op.mul q5 q17 q6
                                let q19 := Scale.R.val (Scale.res z.G q6)
                                let q20 := q6 - q19
                                let q21 := Tropic.Op.mul q5 q16 q6
                                let q22 := Q 510000000
                                let q23 := Scale.R.val (Scale.res z.G q11)
                                let q24 := q11 - q23
                                let q25 := Tropic.Step.cost q5 q22
                                have q26 := Tropic.spot_intro q5 ({ base := 17, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 4
                                                                      (Tropic.fork q5 3 (fun h => q6) fun h => q17) (Tropic.fork q5 5 (fun h => q18) fun h => q19))) (Tropic.fork q5 10 (Tropic.fork q5 8 (Tropic.fork q5 7 (fun h =>
                                  Tropic.Step.cost q5 q6) fun h => Ej 50) (Tropic.fork q5 9 (fun h => q20) fun h => q16)) (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => q21) fun h => q22) (Tropic.fork q5 13 (fun h => q24) fun h =>
                                  q25))) }) 2 (Tropic.Step.cost q5 q11) 17 rfl rfl
                                have q27 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 8 rfl)
                                have q28 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) q11 q7) (@Iff.refl _) q27
                                let q29 := Tropic.Step.two q5
                                have q30 := Tropic.Mag.weak _ _ _ q29 _ _ (@Tropic.spot_intro q5 _ 1 q11 17 rfl rfl) _ _ q26 (Tropic.Step.cost_lb q5 q11) (Tropic.Step.cmp_z _ _ _ _ q28) (Tropic.Mag.twoMark q5 q13)
                                have q31 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q26 q15) _ q30
                                have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q7 17 rfl rfl))) _ q31
                                have q33 := Tropic.spot_intro q5 ({ base := 17, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 4
                                                                      (Tropic.fork q5 3 (fun h => q6) fun h => q17) (Tropic.fork q5 5 (fun h => q18) fun h => q19))) (Tropic.fork q5 10 (Tropic.fork q5 8 (Tropic.fork q5 7 (fun h =>
                                  Tropic.Step.cost q5 q6) fun h => Ej 50) (Tropic.fork q5 9 (fun h => q20) fun h => q16)) (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => q21) fun h => q22) (Tropic.fork q5 13 (fun h => q24) fun h =>
                                  q25))) }) 0 q7 17 rfl rfl
                                have q34 := Tropic.spot_intro q5 ({ base := 17, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 4
                                                                      (Tropic.fork q5 3 (fun h => q6) fun h => q17) (Tropic.fork q5 5 (fun h => q18) fun h => q19))) (Tropic.fork q5 10 (Tropic.fork q5 8 (Tropic.fork q5 7 (fun h =>
                                  Tropic.Step.cost q5 q6) fun h => Ej 50) (Tropic.fork q5 9 (fun h => q20) fun h => q16)) (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => q21) fun h => q22) (Tropic.fork q5 13 (fun h => q24) fun h =>
                                  q25))) }) 1 q11 17 rfl rfl
                                have q35 := Tropic.checked q5 ({ base := 17, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 4
                                                                   (Tropic.fork q5 3 (fun h => q6) fun h => q17) (Tropic.fork q5 5 (fun h => q18) fun h => q19))) (Tropic.fork q5 10 (Tropic.fork q5 8 (Tropic.fork q5 7 (fun h =>
                                  Tropic.Step.cost q5 q6) fun h => Ej 50) (Tropic.fork q5 9 (fun h => q20) fun h => q16)) (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => q21) fun h => q22) (Tropic.fork q5 13 (fun h => q24) fun h =>
                                  q25))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.plus
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))))) 17 rfl rfl
                                have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ q34 q28 q10 _ q32 q35
                                have q37 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 8) 10 rfl)
                                have q38 := @Iff.mp _ (¬Tropic.Cmp q5 q11 q6 q7) (@Iff.refl _) q37
                                have q39 := Tropic.spot_intro q5 ({ base := 17, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 4
                                                                      (Tropic.fork q5 3 (fun h => q6) fun h => q17) (Tropic.fork q5 5 (fun h => q18) fun h => q19))) (Tropic.fork q5 10 (Tropic.fork q5 8 (Tropic.fork q5 7 (fun h =>
                                  Tropic.Step.cost q5 q6) fun h => Ej 50) (Tropic.fork q5 9 (fun h => q20) fun h => q16)) (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => q21) fun h => q22) (Tropic.fork q5 13 (fun h => q24) fun h =>
                                  q25))) }) 3 q6 17 rfl rfl
                                have q40 := Tropic.spot_intro q5 ({ base := 17, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 4
                                                                      (Tropic.fork q5 3 (fun h => q6) fun h => q17) (Tropic.fork q5 5 (fun h => q18) fun h => q19))) (Tropic.fork q5 10 (Tropic.fork q5 8 (Tropic.fork q5 7 (fun h =>
                                  Tropic.Step.cost q5 q6) fun h => Ej 50) (Tropic.fork q5 9 (fun h => q20) fun h => q16)) (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => q21) fun h => q22) (Tropic.fork q5 13 (fun h => q24) fun h =>
                                  q25))) }) 7 (Tropic.Step.cost q5 q6) 17 rfl rfl
                                have q41 := Tropic.Mag.weak _ _ _ q29 _ _ q39 _ _ q40 (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.twoMark q5 q13)
                                have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q13 q6 _ (@Tropic.spot_intro q5 _ 7 _ 17 rfl rfl) (@Tropic.Mag.rightMark q5 q13 q12 q6 q14)) _ q41
                                have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q13 _ (@Tropic.Mag.ofOne q5 _ _ q33)) _ q42
                                have q44 := Tropic.checked q5 ({ base := 17, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 4
                                                                   (Tropic.fork q5 3 (fun h => q6) fun h => q17) (Tropic.fork q5 5 (fun h => q18) fun h => q19))) (Tropic.fork q5 10 (Tropic.fork q5 8 (Tropic.fork q5 7 (fun h =>
                                  Tropic.Step.cost q5 q6) fun h => Ej 50) (Tropic.fork q5 9 (fun h => q20) fun h => q16)) (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => q21) fun h => q22) (Tropic.fork q5 13 (fun h => q24) fun h =>
                                  q25))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.plus
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))))) 17 rfl rfl
                                have q45 := Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ q39 q38 q10 _ q43 q44
                                have q46 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q36 q45) (@Tropic.Mag.forceOut q5 _ q13 q6 q7 _ q33 _ _ (@Tropic.spot_intro q5 _ 8 _ 17 rfl rfl) q8 q10 _ (@Tropic.Mag.weak q5 _ q13 q9 _ _
                                  (@Tropic.spot_intro q5 _ 8 _ 17 rfl rfl) q7 _ q33 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.rightMark q5 q13 _ q9 (Tropic.Mag.rootMark q5 q13))) (@Tropic.checked q5 _ _ 17 rfl rfl))
                                have q49 := fun (q47 : ¬Tropic.Cmp q5 q9 q6 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q5 q13 _ q9 q46 (@Tropic.Mag.forceOut q5 _ q13 q9 q7 _ q33 q6 _ q39 q47 q10 _ q43 q44))
                                have q50 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q6) (Classical.byContradiction q49)
                                have q51 := @Iff.mp _ (¬Tropic.Cmp q5 q9 q7 q20) (@Iff.refl _) q50
                                let q54 := Scale.R.val (tier z 10) * Scale.R.val (1 / tier z 8)
                                have q59 := fun (q57 : Tropic.Good q5 false false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q5 true true q22) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q22) (@And.left _ _ (@Q_large _))
                                  (Tropic.Step.of_zero q5 q22 true q57)
                                have q61 := Tropic.Mag.strong _ _ q13 _ _ _ q33 _ _ (@Tropic.spot_intro q5 _ 12 q22 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q10
                                have q65 := fun (q56 : Tropic.Promo q5 true q22 q20) => have q60 := (Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.promo_cmp _ _ _ _ q56) q59 :); have q62 := (Tropic.Mag.plus _ _ _ _ q61 _
                                  (@Tropic.Mag.weak q5 _ q13 q29 q22 _ (@Tropic.spot_intro q5 _ 12 q22 17 rfl rfl) q20 _ (@Tropic.spot_intro q5 _ 9 q20 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q56) q59 (Tropic.Mag.twoMark q5 q13)) :);
                                  have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 9 q20 17 rfl rfl) _ _ q33 q51 q60 _ q62 (@Tropic.checked q5 _ _ 17 rfl rfl) :);
                                  (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q46 q63) :)
                                let q66 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                let q67 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q66
                                let q68 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                let q69 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q67 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q68)
                                have q70 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q71 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q67
                                have q72 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q70 q71
                                have q73 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q6 q19) (Tropic.X.NF.atom q5 q6) (Tropic.X.NF.atom q5 q19) q72
                                have q74 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q75 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                                have q76 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q74 q70 q75
                                have q77 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q5 q22 true q20 q69 q73 q65) q76
                                have q78 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q80 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q66)
                                have q81 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q70 q80
                                have q82 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Ej 0) q22)) (Tropic.Op.eqSub q5 (Ej 0) q22) (And.left (And.right (Ej_trigger 0)))
                                have q83 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q84 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                  (Tropic.X.NF.setup q5))))
                                have q85 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q83 q84
                                have q86 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (Ej 0) q22) (Tropic.X.NF.atom q5 (Ej 0)) (Tropic.X.NF.atom q5 q22) q85
                                have q87 := Tropic.X.D.good _ _ q22 _ _ _ q86 (Tropic.Step.of_zero _ _ false q82)
                                have q88 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q89 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q88 q84
                                have q90 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (Ej 0) q6) (Tropic.X.NF.atom q5 (Ej 0)) (Tropic.X.NF.atom q5 q6) q89
                                have q91 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Ej 0) q6)) (Tropic.Op.leSub q5 (Ej 0) q6) (@And.left _ _ (@Ej_trigger _))
                                have q92 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q93 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q92 q88 q75
                                have q94 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q22 _ _ _ q90 q91) q93
                                have q95 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                  (Tropic.X.NF.setup q5)))) q67
                                have q96 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                  (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) q67)
                                have q97 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q92 q95 q96
                                have q98 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                  (Tropic.X.NF.setup q5))))
                                have q99 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q88 q98
                                have q103 := fun (q55 : ¬Tropic.Promo q5 true q22 q19) => have q79 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q5 q22 _ q19 _ (Tropic.X.NF.atom q5 q19) q55) q78 :);
                                  have q100 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q79 q77 q81) (Tropic.X.D.plus _ _ _ _ _ _ q87 q94 q97) q99 :); have q101 := (Tropic.X.D.doneNeg _ _ _ _ _ q100
                                  (Tropic.X.NF.atom q5 q22) q83 :); (@Iff.mp (0 < q22) (¬Tropic.Good q5 true true q22) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q22) (@And.left _ _ (@Q_large _)) q101 :)
                                have q104 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q103)
                                let q106 := Tropic.Op.inv q5 q23
                                let q107 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 8))
                                have q112 := fun (q110 : ¬Tropic.Cmp q5 q9 q11 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q5 q13 _ q9 q46 (@Tropic.Mag.forceOut q5 _ q13 q9 q7 _ q33 q11 _ q34 q110 q10 _ q32 q35))
                                have q113 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q11) (Classical.byContradiction q112)
                                have q114 := @Iff.mp _ (¬Tropic.Cmp q5 q9 q7 q24) (@Iff.refl _) q113
                                have q116 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q13 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q33))) _ (@Tropic.Mag.scaleLB q5 _ q13 q22 _
                                  (@Tropic.spot_intro q5 _ 14 q25 17 rfl rfl))
                                have q120 := fun (q118 : Tropic.Good q5 false false q25) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q118)
                                have q123 := Tropic.spot_intro q5 ({ base := 17, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 4
                                                                       (Tropic.fork q5 3 (fun h => q6) fun h => q17) (Tropic.fork q5 5 (fun h => q18) fun h => q19))) (Tropic.fork q5 10 (Tropic.fork q5 8 (Tropic.fork q5 7 (fun h =>
                                  Tropic.Step.cost q5 q6) fun h => Ej 50) (Tropic.fork q5 9 (fun h => q20) fun h => q16)) (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => q21) fun h => q22) (Tropic.fork q5 13 (fun h => q24) fun h =>
                                  q25))) }) 12 q22 17 rfl rfl
                                have q124 := @Iff.mp _ (¬Tropic.Cmp q5 q29 q22 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                have q125 := Tropic.checked q5 ({ base := 17, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 4
                                                                    (Tropic.fork q5 3 (fun h => q6) fun h => q17) (Tropic.fork q5 5 (fun h => q18) fun h => q19))) (Tropic.fork q5 10 (Tropic.fork q5 8 (Tropic.fork q5 7 (fun h =>
                                  Tropic.Step.cost q5 q6) fun h => Ej 50) (Tropic.fork q5 9 (fun h => q20) fun h => q16)) (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => q21) fun h => q22) (Tropic.fork q5 13 (fun h => q24) fun h =>
                                  q25))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 14))
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 14)))))) 17 rfl rfl
                                have q127 := fun (q117 : Tropic.Cmp q5 q29 q25 q7) => have q121 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 14 q25 17 rfl rfl) _ _ q33 q117 q120 (Tropic.Mag.rootMark q5 q29) :);
                                  have q122 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q29 q29 q22 _ (@Tropic.spot_intro q5 _ 12 q22 17 rfl rfl) q25 _ (@Tropic.spot_intro q5 _ 14 q25 17 rfl rfl) (@Tropic.Step.cost_lb q5 q22) q59
                                  (@Tropic.Mag.rootMark q5 q29)) _ q121 :); have q126 := (Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ q123 q124 q10 _ q122 q125 :); (Tropic.Mag.finish _ _ q126 :)
                                have q128 := Tropic.spot_intro q5 ({ base := 17, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 4
                                                                       (Tropic.fork q5 3 (fun h => q6) fun h => q17) (Tropic.fork q5 5 (fun h => q18) fun h => q19))) (Tropic.fork q5 10 (Tropic.fork q5 8 (Tropic.fork q5 7 (fun h =>
                                  Tropic.Step.cost q5 q6) fun h => Ej 50) (Tropic.fork q5 9 (fun h => q20) fun h => q16)) (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => q21) fun h => q22) (Tropic.fork q5 13 (fun h => q24) fun h =>
                                  q25))) }) 14 q25 17 rfl rfl
                                have q129 := Tropic.Mag.weak _ _ _ q29 _ _ q128 _ _ q123 (Tropic.Step.cost_ub _ _ q127) q120 (Tropic.Mag.twoMark q5 q13)
                                have q133 := fun (q109 : Tropic.Promo q5 true q22 q24) => have q115 := (Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.promo_cmp _ _ _ _ q109) q59 :); have q130 := (Tropic.Mag.plus _ _ _ _ q129 _
                                  (@Tropic.Mag.weak q5 _ q13 q29 q22 _ q123 q24 _ (@Tropic.spot_intro q5 _ 13 q24 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q109) q59 (Tropic.Mag.twoMark q5 q13)) :);
                                  have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 13 q24 17 rfl rfl) _ _ q33 q114 q115 _ (Tropic.Mag.plus _ _ _ _ q116 _ q130) (@Tropic.checked q5 _ _ 17 rfl rfl) :);
                                  (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q46 q131) :)
                                let q134 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                  (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                have q135 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q136 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                  (Tropic.X.NF.setup q5))))
                                have q137 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q135 q136
                                have q138 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q11 q23) (Tropic.X.NF.atom q5 q11) (Tropic.X.NF.atom q5 q23) q137
                                have q139 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q140 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q139 q135 q75
                                have q141 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q5 q22 true q24 q134 q138 q133) q140
                                have q143 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q144 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                  (Tropic.X.NF.setup q5))))
                                have q145 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q135 q144
                                have q147 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q148 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q147 q84
                                have q149 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (Ej 0) q11) (Tropic.X.NF.atom q5 (Ej 0)) (Tropic.X.NF.atom q5 q11) q148
                                have q150 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Ej 0) q11)) (Tropic.Op.leSub q5 (Ej 0) q11) (@And.left _ _ (@Ej_trigger _))
                                have q151 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q92 q147 q75
                                have q152 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q22 _ _ _ q149 q150) q151
                                have q153 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                  (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                have q154 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                  (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q11
                                  (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
                                have q155 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q92 q153 q154
                                have q156 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q147 q98
                                have q160 := fun (q108 : ¬Tropic.Promo q5 true q22 q23) => have q142 := (Tropic.X.D.lack q5 q22 true q23 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                  (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q23) q108 :); have q146 := (Tropic.X.D.plus _ _ _ _ _ _
                                  (Tropic.X.D.negate _ _ _ _ _ q142 q143) q141 q145 :); have q157 := (Tropic.X.D.plus _ _ _ _ _ _ q146 (Tropic.X.D.plus _ _ _ _ _ _ q87 q152 q155) q156 :); have q158 := (Tropic.X.D.doneNeg _ _ _ _ _ q157
                                  (Tropic.X.NF.atom q5 q22) q83 :); (@Iff.mp (0 < q22) (¬Tropic.Good q5 true true q22) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q22) (@And.left _ _ (@Q_large _)) q158 :)
                                have q161 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q160)
                                let q162 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q106 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                let q163 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q162
                                have q164 := Tropic.Op.scaleMul _ _ _ q107 _ _ (Tropic.Op.divRow q5 q7 q23) (Tropic.Op.oneRow q5)
                                have q165 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q162
                                have q166 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q165 rfl
                                have q167 := Tropic.X.NF.scale q5 q106 q107 q163 q163 0 1 0 0 rfl q164 (Tropic.X.NF.atom q5 q106) q166
                                have q171 := fun (q105 : ¬Tropic.Cmp q5 q29 q106 q107) => have q168 := (Tropic.X.D.small q5 false q106 false q107 q163 q167 q105 :); have q169 := (Tropic.X.D.donePos _ _ _ _ q168
                                  (Tropic.X.NF.atom q5 q106) :); have q170 := (Iff.mp (Tropic.Step.inv_good q5 q23 q106 rfl false false) q169 :); (Tropic.Step.cmp_link _ q29 _ _ q161 q59 q170 :)
                                have q174 := fun (q172 : Tropic.Good q5 false false q106) => Tropic.Step.cmp_link _ q29 _ _ q161 q59 (@Iff.mp _ _ (Tropic.Step.inv_good q5 q23 q106 rfl false false) q172)
                                have q175 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q171) q174
                                have q178 := fun (q176 : ¬Tropic.Good q5 true false q19) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q103) (Tropic.Step.sign_cover _ _ q176)
                                have q181 := fun (q179 : ¬Tropic.Good q5 true false q106) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q160) (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q23 q106 rfl _ _)
                                  (@Tropic.Step.sign_cover q5 q106 q179))
                                have q182 := Tropic.X.D.good _ _ q107 _ _ _ (Tropic.X.NF.atom q5 q106) (Classical.byContradiction q181)
                                have q183 := Tropic.Step.prod_sign q5 q19 q107 q54 rfl false false (Classical.byContradiction q178) (Tropic.X.D.donePos _ _ _ _ q182 q167)
                                let q184 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q68
                                have q185 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q19 _ _ _ 1 q165
                                have q186 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q185 rfl
                                have q187 := Tropic.X.NF.mul q5 q19 q107 q54 q184 q163 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1) q162)) (@Eq.refl (Hy ℝ) q54)
                                  (Tropic.X.NF.atom q5 q19) q167 q186
                                have q188 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q189 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1) q162))
                                have q190 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q188 q189
                                have q191 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q54 q16) q187 (Tropic.X.NF.atom q5 q16) q190
                                have q192 := Tropic.Op.leSub q5 q54 q16
                                have q193 := Iff.mp (@RTrop.le _ _ _) h
                                have q194 := (Iff.mp q192 (by exact_mod_cast q193) : (Tropic.Good q5 true true (Tropic.Op.sub q5 q54 q16)))
                                have q195 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1) q162) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q196 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q188 q195 q75
                                have q197 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q54 _ _ _ q191 q194) q196
                                have q198 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q200 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1) q162))
                                have q201 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q188 q200
                                have q202 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1) q162) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q205 := fun (q53 : ¬Tropic.Promo q5 true q54 q16) => have q199 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q5 q54 _ q16 _ (Tropic.X.NF.atom q5 q16) q53) q198 :);
                                  have q203 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q199 q197 q201) q187 q202 :);
                                  (Tropic.Step.prod_nz q5 q19 q107 q54 rfl (Tropic.Step.cmp_link _ q29 _ _ q104 q59) q175 (Tropic.Step.sign_zero _ _ q183 q203) :)
                                have q206 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q205)
                                have q207 := Tropic.Step.prod_nz q5 q19 q107 q54 rfl (Tropic.Step.cmp_link _ q29 _ _ q104 q59) q175
                                have q210 := fun (q208 : ¬Tropic.Good q5 true false q16) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q205) (Tropic.Step.sign_cover _ _ q208)
                                let q213 := Tropic.Op.mul q5 q16 q22
                                have q216 := fun (q214 : ¬Tropic.Good q5 true false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q5 true true q22) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q22) (@And.left _ _ (@Q_large _))
                                  (Tropic.Step.sign_cover _ _ q214)
                                have q217 := Tropic.Step.prod_sign _ _ _ q213 rfl _ _ (Classical.byContradiction q210) (Classical.byContradiction q216)
                                have q218 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                have q219 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q218 rfl
                                have q220 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q16 _ _ _ 1 q218
                                have q221 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q220 rfl
                                have q222 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                  (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22
                                  (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
                                have q223 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q219 q221 q222
                                have q224 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                have q225 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q188 q224
                                have q226 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q7 q16) (Tropic.X.NF.one q5) (Tropic.X.NF.atom q5 q16) q225
                                have q227 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (Hy ℝ) (Tropic.Op.mul q5 q17 q22)) q226 (Tropic.X.NF.atom q5 q22) q223
                                have q232 := Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q5 _ q213 _ _ _ q90 q91) q93
                                have q233 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) q67 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps
                                  (Hy ℝ) (Tropic.X.NF.setup q5))))
                                have q234 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                  (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) q67) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16
                                  (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
                                have q235 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q233 q234
                                have q236 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                  (Tropic.X.NF.setup q5)))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                  (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) q67) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16
                                  (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))))
                                have q237 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q235 q236
                                have q240 := Tropic.X.D.good _ _ q213 _ _ _ q86 (Tropic.Step.of_zero _ _ false q82)
                                have q241 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q66) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                  (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                have q242 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                  (Tropic.X.NF.setup q5)))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 1)
                                  (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q66))
                                have q243 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q241 q242
                                have q245 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q83 q88 q75
                                have q246 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
                                  (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
                                have q247 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q245 q246
                                have q248 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q92 q247 q246
                                have q249 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q220 rfl
                                have q250 := Tropic.X.NF.mul q5 q16 q22 q213 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                  (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                  (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps
                                  (Hy ℝ) (Tropic.X.NF.setup q5))))) (@Eq.refl (Hy ℝ) q213) (Tropic.X.NF.atom q5 q16) (Tropic.X.NF.atom q5 q22) q249
                                have q251 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps
                                  (Hy ℝ) (Tropic.X.NF.setup q5)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q259 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q12 q11 _ q26 (@Tropic.Mag.rightMark q5 q12 _ q11 (@Tropic.Mag.rootMark q5 q12))) _ (@Tropic.Mag.weak q5 _ q12 q29 q11 _ q34 _ _ q26
                                  (Tropic.Step.cost_lb q5 q11) (Tropic.Step.cmp_z _ _ _ _ q28) (@Tropic.Mag.twoMark q5 q12))
                                have q260 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q12 _ (@Tropic.Mag.ofOne q5 _ _ q33)) _ q259
                                have q261 := Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ q34 q28 q10 _ q260 q35
                                have q262 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q12 _ (@Tropic.Mag.ofUnit q5 _ q12 _ (@Tropic.Mag.ofOne q5 _ _ q33)) 2) _ q259
                                have q263 := Tropic.Mag.ofUnit _ _ q12 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofMul q5 _ q16 _ (@Tropic.spot_intro q5 _ 10 q16 17 rfl rfl) q6 _ q39 q21 _ (@Tropic.spot_intro q5 _ 11 q21 17 rfl rfl) rfl
                                  (@Tropic.Step.prod_nz q5 q16 q6 q21 rfl (Tropic.Step.cmp_link _ q29 _ _ q206 q207) (Tropic.Step.cmp_z _ _ _ _ q38))))
                                have q265 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                have q266 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q265 rfl
                                have q267 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                have q268 := Tropic.X.NF.scale q5 q7 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩)
                                  (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) 0 2 1 0 rfl (Tropic.Op.castRow q5 2) (Tropic.X.NF.one q5) q266
                                have q271 := fun (q269 : ¬Tropic.Good q5 true false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.sign_cover _ _ q269)
                                have q272 := Tropic.X.D.good _ _ q7 _ _ _ q268 (Classical.byContradiction q271)
                                have q273 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q265 rfl
                                have q274 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q272 q273) (Tropic.X.NF.one q5)
                                have q291 := fun (q286 : Tropic.Promo q5 false q19 q24) => have q287 := (Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.promo_cmp _ _ _ _ q286) (Tropic.Step.cmp_link _ q29 _ _ q104 q59) :);
                                  have q288 := (Tropic.Mag.plus _ _ _ _ q129 _ (@Tropic.Mag.plus q5 _ q13 _ (@Tropic.Mag.weak q5 _ q13 q29 q22 _ q123 q19 _ (@Tropic.spot_intro q5 _ 6 q19 17 rfl rfl) q104 q59 (Tropic.Mag.twoMark q5 q13)) _
                                  (@Tropic.Mag.weak q5 _ q13 q29 q19 _ (@Tropic.spot_intro q5 _ 6 q19 17 rfl rfl) q24 _ (@Tropic.spot_intro q5 _ 13 q24 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q286)
                                  (Tropic.Step.cmp_link _ q29 _ _ q104 q59) (Tropic.Mag.twoMark q5 q13))) :); have q289 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 13 q24 17 rfl rfl) _ _ q33 q114 q287 _
                                  (Tropic.Mag.plus _ _ _ _ q116 _ q288) (@Tropic.checked q5 _ _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q46 q289) :)
                                have q293 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                  (Tropic.X.NF.setup q5))))
                                have q294 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q147 q293
                                have q296 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                have q297 := @Cash.Proof.preR _ (Tropic.X.NF.setup q5) q16 _ _ _ 1 q296
                                have q298 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q297 (@Eq.refl Bool true)
                                have q299 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q23 _ _ _ 1 q165
                                have q300 := @Cash.Proof.preR _ (Tropic.X.NF.setup q5) q19 _ _ _ 1 q299
                                have q301 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q300 (@Eq.refl Bool true)
                                have q302 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
                                  (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19
                                  (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) q162)))
                                have q303 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q298 q301 q302
                                let q304 := Tropic.Op.mul q5 q23 (Tropic.Op.sub q5 q54 q16)
                                have q305 := Tropic.X.NF.mul _ q23 _ q304 _ _ _ rfl (Tropic.X.NF.atom q5 q23) q191 q303
                                have q306 := Tropic.X.D.good _ _ q19 true _ _ q305 (@Tropic.Step.prod_sign q5 q23 _ q304 rfl _ _ (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q23 q106 rfl _ _) (Classical.byContradiction q181)) q194)
                                have q307 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) q162)) (⟨1, 0, 0⟩)
                                  (⟨0, 1, 0⟩) rfl
                                have q308 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps
                                  (Hy ℝ) (Tropic.X.NF.setup q5)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q309 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q307 q308 q75
                                have q310 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                have q311 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q310 (@Eq.refl Bool true)
                                have q312 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q16 _ _ _ 1 q310
                                have q313 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q312 (@Eq.refl Bool true)
                                have q314 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                  (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23
                                  (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
                                have q315 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q311 q313 q314
                                have q316 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q226 (Tropic.X.NF.atom q5 q23) q315
                                have q318 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q68
                                have q319 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q318 rfl
                                have q320 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) q162)
                                have q321 := @Cash.Proof.preR _ (Tropic.X.NF.setup q5) q19 _ _ _ 1 q320
                                have q322 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q321 (@Eq.refl Bool true)
                                have q323 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q68) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                  (Tropic.X.NF.setup q5) q19 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) q162)))
                                have q324 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q319 q322 q323
                                have q325 := @Eq.refl (Hy ℝ) (Tropic.Op.mul q5 (Tropic.Op.sub q5 (Tropic.Op.mul q5 q23 q106) q7) q184)
                                have q326 := Tropic.Op.subRow q5 (Tropic.Op.mul q5 q23 q106) q7
                                have q327 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q299 rfl
                                have q328 := Tropic.X.NF.mul _ q23 _ (Tropic.Op.mul q5 q23 q106) _ _ _ (@Eq.refl (Hy ℝ) (Tropic.Op.mul q5 q23 q106)) (Tropic.X.NF.atom q5 q23) (Tropic.X.NF.atom q5 q106) q327
                                have q329 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q330 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) q162))
                                have q331 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q329 q330
                                have q332 := Tropic.X.NF.sub _ _ _ _ _ _ _ q326 q328 (Tropic.X.NF.one q5) q331
                                have q333 := Tropic.X.NF.mul _ _ _ _ _ _ _ q325 q332 (@Eq.refl (Hy ℝ) q184) q324
                                have q334 := Tropic.X.clearEq q5 q23 q106 q184 rfl (Tropic.Step.cmp_link _ q29 _ _ q161 q59)
                                have q335 := Tropic.Step.of_zero _ (Tropic.Op.mul q5 (Tropic.Op.sub q5 (Tropic.Op.mul q5 q23 q106) q7) q184) false q334
                                have q336 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                  (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q68)
                                have q337 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
                                  (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q68)
                                  (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
                                have q338 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q336 q337
                                have q339 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
                                  (Tropic.X.NF.setup q5) q23 (nat_lit 1) q162))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16
                                  (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ)
                                  (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q68) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                  (Tropic.X.NF.setup q5))))))
                                have q340 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q338 q339
                                have q342 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) q162)) (⟨0, 1, 0⟩)
                                  (⟨1, 0, 0⟩) rfl
                                have q343 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps
                                  (Hy ℝ) (Tropic.X.NF.setup q5)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q344 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q68) (@Cash.Proof.leaf (Hy ℝ)
                                  (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
                                have q345 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q343 q344
                                have q346 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q342 q345 q344
                                have q348 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q68)
                                have q349 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q135 q348
                                have q361 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q66
                                have q362 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q16 _ _ _ 1 q361
                                have q363 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q362 rfl
                                have q364 := Tropic.X.NF.mul q5 q16 q6 q21 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                  (Tropic.X.NF.setup q5)))) q67 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) q66)) (@Eq.refl (Hy ℝ) q21) (Tropic.X.NF.atom q5 q16)
                                  (Tropic.X.NF.atom q5 q6) q363
                                have q366 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) q184 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) q66))
                                have q367 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q66) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ)
                                  (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) q66)) q184)
                                have q368 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q366 q367
                                have q370 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) q66))
                                have q371 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q70 q370
                                have q372 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q66) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                  (Tropic.X.NF.setup q5) q16 (nat_lit 1) q66))
                                have q373 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q371 q372
                                have q375 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q361 rfl
                                have q376 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q362 rfl
                                have q377 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q67 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) q66))
                                have q378 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q375 q376 q377
                                have q379 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (Hy ℝ) q18) q226 (Tropic.X.NF.atom q5 q6) q378
                                have q380 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) q66) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q381 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q88 q380 q75
                                have q393 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q394 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q393 q188 q75
                                have q397 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                have q398 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q188 q397
                                have q410 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) q184 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) q66))
                                have q411 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                  (Tropic.X.NF.setup q5) q16 (nat_lit 1) q66)) q184)
                                have q412 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q88 q410 q411
                                have q414 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) q66))
                                have q415 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q70 q414
                                have q417 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) q66) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q422 := Tropic.Step.prod_nz q5 q16 q6 q21 rfl (Tropic.Step.cmp_link _ q29 _ _ q206 q207) (Tropic.Step.cmp_z _ _ _ _ q38)
                                have q423 := Tropic.Mag.ofUnit _ _ q13 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofMul q5 _ q16 _ (@Tropic.spot_intro q5 _ 10 q16 17 rfl rfl) q6 _ q39 q21 _ (@Tropic.spot_intro q5 _ 11 q21 17 (@Eq.refl
                                  (Hy ℝ) q21) rfl) (@Eq.refl (Hy ℝ) q21) q422))
                                have q428 := fun (q1 : ¬1 ≤ Slip.width y) => have q230 := (fun (q228 : ¬Tropic.Good q5 true false q17) => have q229 := (Iff.mpr (@RTrop.le z.G 1 (Slip.width y)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q7 q16)
                                  (@Tropic.Step.sign_cover q5 q17 q228)) :); (q1 q229 :) :); have q231 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q230) (Classical.byContradiction q216) :);
                                  have q238 := (Tropic.X.D.plus _ _ _ _ _ _ q232 (Tropic.X.D.good _ _ q213 false _ _ q227 q231) q237 :); have q254 := (fun (q212 : ¬Tropic.Promo q5 true q213 q6) =>
                                  have q239 := (Tropic.X.D.lack q5 q213 true q6 q67 (Tropic.X.NF.atom q5 q6) q212 :); have q244 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q239 q74) q240 q243 :);
                                  have q252 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q244 q238 q248) q250 q251 :); (Tropic.Step.prod_nz q5 q16 q22 q213 (@Eq.refl (Hy ℝ) q213)
                                  (Tropic.Step.cmp_link _ q29 _ _ q206 q207) q59 (Tropic.Step.sign_zero _ _ q217 q252) :) :); have q256 := (fun (q211 : ¬Tropic.Good q5 true false q6) => Tropic.Step.promo_sign _ _ _ _
                                  (Classical.byContradiction q254) (Tropic.Step.sign_cover _ _ q211) :); have q257 := (Tropic.Step.prod_sign _ _ _ q21 rfl _ _ (Classical.byContradiction q210) (Classical.byContradiction q256) :);
                                  have q280 := (fun (q277 : Tropic.Good q5 false false q17) => have q278 := (@Iff.mpr (@LE.le (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) q16) (Tropic.Good q5 true true q17) (Tropic.Op.leSub q5 q7 q16)
                                  (Tropic.Step.of_zero _ _ true q277) :); (q1 (Iff.mpr (@RTrop.le z.G 1 (Slip.width y)) q278) :) :); have q281 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q230)
                                  (Classical.byContradiction q256) :); have q283 := (Tropic.Mag.ofUnit _ _ q12 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofMul q5 _ q17 _ (@Tropic.spot_intro q5 _ 4 q17 17 rfl rfl) q6 _ q39 q18 _
                                  (@Tropic.spot_intro q5 _ 5 q18 17 rfl rfl) rfl (@Tropic.Step.prod_nz q5 q17 q6 q18 rfl q280 (Tropic.Step.cmp_z _ _ _ _ q38)))) :); have q317 := (Tropic.X.D.good _ _ q19 false _ _ q316
                                  (@Tropic.Step.prod_sign q5 q17 q23 _ rfl _ _ (Classical.byContradiction q230) (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q23 q106 rfl _ _) (Classical.byContradiction q181))) :);
                                  have q341 := (Tropic.X.D.plus _ _ _ _ _ _ q317 (Tropic.X.D.good _ _ q19 _ _ _ q333 q335) q340 :); have q347 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q306 q309) q341 q346 :);
                                  have q352 := (fun (q285 : ¬Tropic.Promo q5 true q19 q11) => have q292 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q5 q19 _ q11 _ (Tropic.X.NF.atom q5 q11) q285) q139 :);
                                  have q295 := (Tropic.X.D.plus _ _ _ _ _ _ q292 (Tropic.X.D.lack _ _ _ _ _ q138 q291) q294 :); have q350 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q295 q347 q349)
                                  (Tropic.X.NF.atom q5 q19) q70 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q103) q350 :) :); have q353 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q352) :);
                                  have q354 := (Tropic.Mag.weak _ _ _ q29 _ _ (@Tropic.spot_intro q5 _ 6 q19 17 rfl rfl) _ _ q34 q353 (Tropic.Step.cmp_link _ q29 _ _ q104 q59) (Tropic.Mag.twoMark q5 q12) :);
                                  have q386 := (Tropic.Step.prod_nz _ _ _ _ rfl q280 (Tropic.Step.cmp_z _ _ _ _ q38) :); have q387 := (Tropic.Mag.ofUnit _ _ q13 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofMul q5 _ q17 _
                                  (@Tropic.spot_intro q5 _ 4 q17 17 rfl rfl) q6 _ q39 q18 _ (@Tropic.spot_intro q5 _ 5 q18 17 (@Eq.refl (Hy ℝ) q18) rfl) (@Eq.refl (Hy ℝ) q18) q386)) :); have q392 := (fun (q275 : Tropic.Cmp q5 q29 q7 q17) =>
                                  have q284 := (Tropic.Mag.plus _ _ _ _ q283 _ (@Tropic.Mag.weak q5 _ q12 q29 q7 _ q33 q17 _ (@Tropic.spot_intro q5 _ 4 q17 17 rfl rfl) q275 q10 (@Tropic.Mag.twoMark q5 q12)) :); have q359 := (fun
                                  (q282 : Tropic.Cmp q5 q29 q18 q19) => have q355 := (Tropic.Mag.plus _ _ _ _ q354 _ (@Tropic.Mag.weak q5 _ q12 q29 q18 _ (@Tropic.spot_intro q5 _ 5 q18 17 rfl rfl) q19 _
                                  (@Tropic.spot_intro q5 _ 6 q19 17 rfl rfl) q282 (@Tropic.Step.prod_nz q5 q17 q6 q18 rfl q280 (Tropic.Step.cmp_z _ _ _ _ q38)) (Tropic.Mag.twoMark q5 q12)) :); have q356 := (Tropic.Mag.plus _ _ _ _ q262 _
                                  (Tropic.Mag.plus _ _ _ _ q284 _ q355) :); have q357 := (Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ q39 q38 q10 _ q356 (@Tropic.checked q5 _ _ 17 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
                                  (Tropic.Mag.joinOut _ _ _ _ q261 q357) :) :); have q360 := (Tropic.X.D.small q5 true q18 true q19 q184 (Tropic.X.NF.atom q5 q19) q359 :); have q384 := (fun (q276 : ¬Tropic.Promo q5 true q18 q20) =>
                                  have q365 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q73 q276) q76 :); have q369 := (Tropic.X.D.plus _ _ _ _ _ _ q365 (Tropic.X.D.good _ _ q18 false _ _ q364 q257) q368 :);
                                  have q374 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q360 q78) q369 q373 :); have q382 := (Tropic.Step.sign_zero _ _ q281 (Tropic.X.D.doneNeg _ _ _ _ _ q374 q379 q381) :);
                                  (Tropic.Step.prod_nz _ _ _ _ rfl q280 (Tropic.Step.cmp_z _ _ _ _ q38) q382 :) :); have q385 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q384) :);
                                  have q388 := (Tropic.Mag.plus _ _ _ _ q387 _ (@Tropic.Mag.plus q5 _ q13 _ (@Tropic.Mag.weak q5 _ q13 q29 q7 _ q33 q17 _ (@Tropic.spot_intro q5 _ 4 q17 17 rfl rfl) q275 q10 (Tropic.Mag.twoMark q5 q13)) _
                                  (@Tropic.Mag.weak q5 _ q13 q29 q18 _ (@Tropic.spot_intro q5 _ 5 q18 17 (@Eq.refl (Hy ℝ) q18) rfl) q20 _ (@Tropic.spot_intro q5 _ 9 q20 17 rfl rfl) q385 q386 (Tropic.Mag.twoMark q5 q13))) :);
                                  have q389 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 _ q13 _ (@Tropic.Mag.ofUnit q5 _ q13 _ (@Tropic.Mag.ofOne q5 _ _ q33)) _ (@Tropic.Mag.strong q5 _ q13 q11 q7 _ q33 q6 _ q39 q38 q10)) _ q388 :);
                                  have q390 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 9 q20 17 rfl rfl) _ _ q33 q51 (Tropic.Step.cmp_link _ q29 _ _ q385 q386) _ q389 (@Tropic.checked q5 _ _ 17 rfl
                                  (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q46 q390) :) :); have q395 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q226 q392) q394 :);
                                  have q402 := (fun (q264 : ¬Tropic.Cmp q5 q29 q7 q16) => have q396 := (Tropic.X.D.small q5 true q7 true q16 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                  (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q16) q264 :); have q399 := (Tropic.X.D.plus _ _ _ _ _ _
                                  (Tropic.X.D.negate _ _ _ _ _ q396 q198) q395 q398 :); have q400 := (Tropic.X.D.doneNeg _ _ _ _ _ q399 (Tropic.X.NF.one q5) q329 :); (Tropic.Step.cmp_link q5 q9 (Ej 50) q7 (@high_size _ qi1)
                                  (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Step.sign_zero _ _ q274 q400) :) :); have q403 := (Tropic.Mag.weak _ _ _ _ _ _ q33 _ _ (@Tropic.spot_intro q5 _ 10 q16 17 rfl rfl) (Classical.byContradiction q402) q10
                                  (Tropic.Mag.twoMark q5 q12) :); have q407 := (fun (q258 : Tropic.Cmp q5 q29 q21 q19) => have q404 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q263 _ q403) _ (@Tropic.Mag.plus q5 _ q12 _ q354 _
                                  (@Tropic.Mag.weak q5 _ q12 q29 q21 _ (@Tropic.spot_intro q5 _ 11 q21 17 (@Eq.refl (Hy ℝ) q21) rfl) q19 _ (@Tropic.spot_intro q5 _ 6 q19 17 rfl rfl) q258 (@Tropic.Step.prod_nz q5 q16 q6 q21 (@Eq.refl
                                  (Hy ℝ) q21) (Tropic.Step.cmp_link _ q29 _ _ q206 q207) (Tropic.Step.cmp_z _ _ _ _ q38)) (Tropic.Mag.twoMark q5 q12))) :); have q405 := (Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ q39 q38 q10 _
                                  (Tropic.Mag.plus _ _ _ _ q262 _ q404) (@Tropic.checked q5 _ _ 17 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q261 q405) :) :);
                                  have q408 := (Tropic.X.D.small q5 true q21 true q19 q184 (Tropic.X.NF.atom q5 q19) q407 :); have q420 := (fun (q52 : ¬Tropic.Promo q5 true q21 q20) => have q409 := (Tropic.X.D.negate _ _ _ _ _
                                  (Tropic.X.D.lack _ _ _ _ _ q73 q52) q76 :); have q413 := (Tropic.X.D.plus _ _ _ _ _ _ q409 (Tropic.X.D.good _ _ q21 false _ _ q379 q281) q412 :); have q416 := (Tropic.X.D.plus _ _ _ _ _ _
                                  (Tropic.X.D.negate _ _ _ _ _ q408 q78) q413 q415 :); have q418 := (Tropic.Step.sign_zero _ _ q257 (Tropic.X.D.doneNeg _ _ _ _ _ q416 q364 q417) :); (Tropic.Step.prod_nz q5 q16 q6 q21 (@Eq.refl (Hy ℝ) q21)
                                  (Tropic.Step.cmp_link _ q29 _ _ q206 q207) (Tropic.Step.cmp_z _ _ _ _ q38) q418 :) :); have q421 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q420) :);
                                  have q424 := (Tropic.Mag.plus _ _ _ _ q423 _ (@Tropic.Mag.plus q5 _ q13 _ (@Tropic.Mag.weak q5 _ q13 q29 q7 _ q33 q16 _ (@Tropic.spot_intro q5 _ 10 q16 17 rfl rfl) (Classical.byContradiction q402) q10
                                  (Tropic.Mag.twoMark q5 q13)) _ (@Tropic.Mag.weak q5 _ q13 q29 q21 _ (@Tropic.spot_intro q5 _ 11 q21 17 (@Eq.refl (Hy ℝ) q21) rfl) q20 _ (@Tropic.spot_intro q5 _ 9 q20 17 rfl rfl) q421 q422
                                  (Tropic.Mag.twoMark q5 q13))) :); have q425 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 _ q13 _ (@Tropic.Mag.ofUnit q5 _ q13 _ (@Tropic.Mag.ofOne q5 _ _ q33)) _
                                  (@Tropic.Mag.strong q5 _ q13 q11 q7 _ q33 q6 _ q39 q38 q10)) _ q424 :); have q426 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 9 q20 17 rfl rfl) _ _ q33 q51
                                  (Tropic.Step.cmp_link _ q29 _ _ q421 q422) _ q425 (@Tropic.checked q5 _ _ 17 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q46 q426) :)
                                exact Classical.byContradiction q428)
  refine ⟨_,y.2,clear a, clear b,fun j => ?_,one,by exact fun I => plot_sigma_snd (l I),fun i => clear (r i),e⟩
  change (p.deck Big).price j y.1.hi - (p.deck Big).price j y.1.lo ≤
    10 * p.target j * y.width
  specialize k j
  rw [Slip.pay] at k
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @big_small _ qi1
   have q3 := Input.instLightGMarks z
   let q4 := Seat.price (deck p Big) j y.fst.hi
   let q5 := Seat.price (deck p Big) j y.fst.lo
   let q6 := q4 - q5
   have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   let q8 := p.target j
   have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
   let q12 := Scale.R.val (Slip.width y)
   let q13 := Scale.R.val (10 * q8) * q12
   let q14 := Scale.R.val q6 - Scale.R.val (6 * q8 * Slip.width y)
   let q16 := Tropic.Step.two q11
   let q17 := Scale.R.val q8
   let q18 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 10) q17
   let q19 := Tropic.Step.zero q11
   let q20 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   let q21 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨10, 0, 0⟩) q20
   have q22 := Tropic.Op.scaleMul q11 10 q17 q18 1 10 rfl (Tropic.Op.castRow q11 10)
   have q23 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) q20
   have q24 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q23 rfl
   have q25 := Tropic.X.NF.scale q11 q17 q18 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q20) q21 0 10 9 0 rfl q22 (Tropic.X.NF.atom q11 q17) q24
   have q27 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
   have q30 := fun (q15 : ¬Tropic.Cmp q11 q16 q17 q18) => have q26 := (Tropic.X.D.small q11 false q17 false q18 q21 q25 q15 :); have q28 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q26 q27)
     (Tropic.X.NF.atom q11 q17) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q17) (¬Tropic.Good q11 true true q17) (Tropic.Op.ltNot q11 q19 q17) (@Iff.mp _ _ (@RTrop.lt _ _ q8) (@And.left _ _
                                       (@target_size z qi1 m p j))) (Tropic.Step.of_zero q11 q17 true q28) :)
   have q33 := fun (q31 : Tropic.Good q11 false false q17) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q17) (¬Tropic.Good q11 true true q17) (Tropic.Op.ltNot q11 q19 q17) (@Iff.mp _ _ (@RTrop.lt _ _ q8) (@And.left _ _
     (@target_size z qi1 m p j))) (Tropic.Step.of_zero q11 q17 true q31)
   have q34 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q33
   let q36 := Scale.R.val (tier z 10) * Scale.R.val (1 / tier z 8)
   let q38 := Q 510000000
   let q39 := Ej 10
   let q40 := Scale.R.val (Scale.res z.G q39)
   let q42 := q39 - q40
   have q43 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   let q44 := Ej 0
   let q45 := Tropic.Step.one q11
   have q46 := @Iff.mp _ (¬Tropic.Cmp q11 q44 (Ej 5) q45) (@Iff.refl _) q43
   have q47 := Tropic.Step.cmp_link q11 (Scale.v compileScale) (Ej 5) q45 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q46)
   let q48 := Ej 8
   let q49 := Tropic.Mag.join q11 (Tropic.Mag.join q11 q44 (Ej 5)) q48
   let q50 := Ej 9
   let q51 := Scale.v z.G
   let q52 := Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q49 q50) q39) q51
   have q53 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q11 q52)
   have q54 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q53)
   have q55 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q54)
   let q56 := Scale.R.val (Scale.res z.G q48)
   let q57 := q48 - q56
   let q58 := Tropic.Step.cost q11 (Scale.v compileScale)
   let q59 := Tropic.Op.inv q11 q56
   let q60 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 8))
   let q61 := Scale.R.val (Scale.res z.G q50)
   let q62 := Tropic.Op.inv q11 q61
   let q63 := Scale.R.val (tier z 10) / Scale.R.val (tier z 9)
   let q64 := q50 - q61
   have q65 := Tropic.spot_intro q11 ({ base := 37, env := Tropic.fork q11 13 (Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q45) (Tropic.fork q11 1 (fun h => Ej 5) fun h => Tropic.Step.cost q11 (Ej 5)))
                                          (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q48) fun h => Tropic.Step.cost q11 q48) (Tropic.fork q11 5 (fun h => q50) fun h => Tropic.Step.cost q11 q50))) (Tropic.fork q11 9 (Tropic.fork q11 7
                                          (fun h => q39) (Tropic.fork q11 8 (fun h => Tropic.Step.cost q11 q39) fun h => Ej 50)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q42) fun h => q38) (Tropic.fork q11 12 (fun h => q57)
                                          fun h => q58)))) (Tropic.fork q11 20 (Tropic.fork q11 16 (Tropic.fork q11 14 (fun h => Scale.v compileScale) (Tropic.fork q11 15 (fun h => q18) fun h => q12)) (Tropic.fork q11 18 (Tropic.fork q11 17
     (fun h => q13) fun h => q56) (Tropic.fork q11 19 (fun h => q59) fun h => q40))) (Tropic.fork q11 24 (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q60) fun h => q36) (Tropic.fork q11 23 (fun h => q61) fun h => q62))
     (Tropic.fork q11 26 (Tropic.fork q11 25 (fun h => q63) fun h => q17) (Tropic.fork q11 27 (fun h => q14) fun h => q64)))) }) 2 (Tropic.Step.cost q11 (Ej 5)) 37 rfl rfl
   have q66 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q65 q55) _ (@Tropic.Mag.weak q11 _ q52 q16 _ _ (@Tropic.spot_intro q11 _ 1 _ 37 rfl rfl) _ _ q65 (@Tropic.Step.cost_lb q11 _) (Tropic.Step.cmp_z _ _ _ _ q46)
     (@Tropic.Mag.twoMark q11 q52))
   have q67 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ _ _ (@Tropic.Mag.ofOne q11 _ _ (@Tropic.spot_intro q11 _ 0 q45 37 rfl rfl))) _ q66
   have q68 := Tropic.spot_intro q11 ({ base := 37, env := Tropic.fork q11 13 (Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q45) (Tropic.fork q11 1 (fun h => Ej 5) fun h => Tropic.Step.cost q11 (Ej 5)))
                                          (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q48) fun h => Tropic.Step.cost q11 q48) (Tropic.fork q11 5 (fun h => q50) fun h => Tropic.Step.cost q11 q50))) (Tropic.fork q11 9 (Tropic.fork q11 7
                                          (fun h => q39) (Tropic.fork q11 8 (fun h => Tropic.Step.cost q11 q39) fun h => Ej 50)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q42) fun h => q38) (Tropic.fork q11 12 (fun h => q57)
                                          fun h => q58)))) (Tropic.fork q11 20 (Tropic.fork q11 16 (Tropic.fork q11 14 (fun h => Scale.v compileScale) (Tropic.fork q11 15 (fun h => q18) fun h => q12)) (Tropic.fork q11 18 (Tropic.fork q11 17
     (fun h => q13) fun h => q56) (Tropic.fork q11 19 (fun h => q59) fun h => q40))) (Tropic.fork q11 24 (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q60) fun h => q36) (Tropic.fork q11 23 (fun h => q61) fun h => q62))
     (Tropic.fork q11 26 (Tropic.fork q11 25 (fun h => q63) fun h => q17) (Tropic.fork q11 27 (fun h => q14) fun h => q64)))) }) 0 q45 37 rfl rfl
   have q69 := Tropic.spot_intro q11 ({ base := 37, env := Tropic.fork q11 13 (Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q45) (Tropic.fork q11 1 (fun h => Ej 5) fun h => Tropic.Step.cost q11 (Ej 5)))
                                          (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q48) fun h => Tropic.Step.cost q11 q48) (Tropic.fork q11 5 (fun h => q50) fun h => Tropic.Step.cost q11 q50))) (Tropic.fork q11 9 (Tropic.fork q11 7
                                          (fun h => q39) (Tropic.fork q11 8 (fun h => Tropic.Step.cost q11 q39) fun h => Ej 50)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q42) fun h => q38) (Tropic.fork q11 12 (fun h => q57)
                                          fun h => q58)))) (Tropic.fork q11 20 (Tropic.fork q11 16 (Tropic.fork q11 14 (fun h => Scale.v compileScale) (Tropic.fork q11 15 (fun h => q18) fun h => q12)) (Tropic.fork q11 18 (Tropic.fork q11 17
     (fun h => q13) fun h => q56) (Tropic.fork q11 19 (fun h => q59) fun h => q40))) (Tropic.fork q11 24 (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q60) fun h => q36) (Tropic.fork q11 23 (fun h => q61) fun h => q62))
     (Tropic.fork q11 26 (Tropic.fork q11 25 (fun h => q63) fun h => q17) (Tropic.fork q11 27 (fun h => q14) fun h => q64)))) }) 1 (Ej 5) 37 rfl rfl
   have q70 := Tropic.checked q11 ({ base := 37, env := Tropic.fork q11 13 (Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q45) (Tropic.fork q11 1 (fun h => Ej 5) fun h => Tropic.Step.cost q11 (Ej 5))) (Tropic.fork q11 4
                                       (Tropic.fork q11 3 (fun h => q48) fun h => Tropic.Step.cost q11 q48) (Tropic.fork q11 5 (fun h => q50) fun h => Tropic.Step.cost q11 q50))) (Tropic.fork q11 9 (Tropic.fork q11 7 (fun h => q39)
                                       (Tropic.fork q11 8 (fun h => Tropic.Step.cost q11 q39) fun h => Ej 50)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q42) fun h => q38) (Tropic.fork q11 12 (fun h => q57) fun h => q58))))
                                       (Tropic.fork q11 20 (Tropic.fork q11 16 (Tropic.fork q11 14 (fun h => Scale.v compileScale) (Tropic.fork q11 15 (fun h => q18) fun h => q12)) (Tropic.fork q11 18 (Tropic.fork q11 17 (fun h => q13)
     fun h => q56) (Tropic.fork q11 19 (fun h => q59) fun h => q40))) (Tropic.fork q11 24 (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q60) fun h => q36) (Tropic.fork q11 23 (fun h => q61) fun h => q62)) (Tropic.fork q11 26
     (Tropic.fork q11 25 (fun h => q63) fun h => q17) (Tropic.fork q11 27 (fun h => q14) fun h => q64)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 1))))))) 37 rfl rfl
   have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ q68 _ _ q69 q46 q47 _ q67 q70
   have q72 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 8 rfl)
   have q73 := @Iff.mp _ (¬Tropic.Cmp q11 (Ej 5) q48 q45) (@Iff.refl _) q72
   have q74 := Tropic.spot_intro q11 ({ base := 37, env := Tropic.fork q11 13 (Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q45) (Tropic.fork q11 1 (fun h => Ej 5) fun h => Tropic.Step.cost q11 (Ej 5)))
                                          (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q48) fun h => Tropic.Step.cost q11 q48) (Tropic.fork q11 5 (fun h => q50) fun h => Tropic.Step.cost q11 q50))) (Tropic.fork q11 9 (Tropic.fork q11 7
                                          (fun h => q39) (Tropic.fork q11 8 (fun h => Tropic.Step.cost q11 q39) fun h => Ej 50)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q42) fun h => q38) (Tropic.fork q11 12 (fun h => q57)
                                          fun h => q58)))) (Tropic.fork q11 20 (Tropic.fork q11 16 (Tropic.fork q11 14 (fun h => Scale.v compileScale) (Tropic.fork q11 15 (fun h => q18) fun h => q12)) (Tropic.fork q11 18 (Tropic.fork q11 17
     (fun h => q13) fun h => q56) (Tropic.fork q11 19 (fun h => q59) fun h => q40))) (Tropic.fork q11 24 (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q60) fun h => q36) (Tropic.fork q11 23 (fun h => q61) fun h => q62))
     (Tropic.fork q11 26 (Tropic.fork q11 25 (fun h => q63) fun h => q17) (Tropic.fork q11 27 (fun h => q14) fun h => q64)))) }) 3 q48 37 rfl rfl
   have q75 := Tropic.spot_intro q11 ({ base := 37, env := Tropic.fork q11 13 (Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q45) (Tropic.fork q11 1 (fun h => Ej 5) fun h => Tropic.Step.cost q11 (Ej 5)))
                                          (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q48) fun h => Tropic.Step.cost q11 q48) (Tropic.fork q11 5 (fun h => q50) fun h => Tropic.Step.cost q11 q50))) (Tropic.fork q11 9 (Tropic.fork q11 7
                                          (fun h => q39) (Tropic.fork q11 8 (fun h => Tropic.Step.cost q11 q39) fun h => Ej 50)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q42) fun h => q38) (Tropic.fork q11 12 (fun h => q57)
                                          fun h => q58)))) (Tropic.fork q11 20 (Tropic.fork q11 16 (Tropic.fork q11 14 (fun h => Scale.v compileScale) (Tropic.fork q11 15 (fun h => q18) fun h => q12)) (Tropic.fork q11 18 (Tropic.fork q11 17
     (fun h => q13) fun h => q56) (Tropic.fork q11 19 (fun h => q59) fun h => q40))) (Tropic.fork q11 24 (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q60) fun h => q36) (Tropic.fork q11 23 (fun h => q61) fun h => q62))
     (Tropic.fork q11 26 (Tropic.fork q11 25 (fun h => q63) fun h => q17) (Tropic.fork q11 27 (fun h => q14) fun h => q64)))) }) 4 (Tropic.Step.cost q11 q48) 37 rfl rfl
   have q76 := Tropic.Mag.weak _ _ _ q16 _ _ q74 _ _ q75 (Tropic.Step.cost_lb q11 q48) (Tropic.Step.cmp_z _ _ _ _ q73) (Tropic.Mag.twoMark q11 q52)
   have q77 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q11 _ q52 q48 _ (@Tropic.spot_intro q11 _ 4 _ 37 rfl rfl) (@Tropic.Mag.rightMark q11 q52 _ q48 q54)) _ q76
   have q78 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ q52 _ (@Tropic.Mag.ofOne q11 _ _ q68)) _ q77
   have q79 := Tropic.checked q11 ({ base := 37, env := Tropic.fork q11 13 (Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q45) (Tropic.fork q11 1 (fun h => Ej 5) fun h => Tropic.Step.cost q11 (Ej 5))) (Tropic.fork q11 4
                                       (Tropic.fork q11 3 (fun h => q48) fun h => Tropic.Step.cost q11 q48) (Tropic.fork q11 5 (fun h => q50) fun h => Tropic.Step.cost q11 q50))) (Tropic.fork q11 9 (Tropic.fork q11 7 (fun h => q39)
                                       (Tropic.fork q11 8 (fun h => Tropic.Step.cost q11 q39) fun h => Ej 50)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q42) fun h => q38) (Tropic.fork q11 12 (fun h => q57) fun h => q58))))
                                       (Tropic.fork q11 20 (Tropic.fork q11 16 (Tropic.fork q11 14 (fun h => Scale.v compileScale) (Tropic.fork q11 15 (fun h => q18) fun h => q12)) (Tropic.fork q11 18 (Tropic.fork q11 17 (fun h => q13)
     fun h => q56) (Tropic.fork q11 19 (fun h => q59) fun h => q40))) (Tropic.fork q11 24 (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q60) fun h => q36) (Tropic.fork q11 23 (fun h => q61) fun h => q62)) (Tropic.fork q11 26
     (Tropic.fork q11 25 (fun h => q63) fun h => q17) (Tropic.fork q11 27 (fun h => q14) fun h => q64)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 3))))))) 37 rfl rfl
   have q80 := Tropic.Mag.forceOut _ _ _ _ _ _ q68 _ _ q74 q73 q47 _ q78 q79
   have q81 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 8) 9 rfl)
   have q82 := @Iff.mp _ (¬Tropic.Cmp q11 q48 q50 q45) (@Iff.refl _) q81
   have q83 := Tropic.spot_intro q11 ({ base := 37, env := Tropic.fork q11 13 (Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q45) (Tropic.fork q11 1 (fun h => Ej 5) fun h => Tropic.Step.cost q11 (Ej 5)))
                                          (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q48) fun h => Tropic.Step.cost q11 q48) (Tropic.fork q11 5 (fun h => q50) fun h => Tropic.Step.cost q11 q50))) (Tropic.fork q11 9 (Tropic.fork q11 7
                                          (fun h => q39) (Tropic.fork q11 8 (fun h => Tropic.Step.cost q11 q39) fun h => Ej 50)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q42) fun h => q38) (Tropic.fork q11 12 (fun h => q57)
                                          fun h => q58)))) (Tropic.fork q11 20 (Tropic.fork q11 16 (Tropic.fork q11 14 (fun h => Scale.v compileScale) (Tropic.fork q11 15 (fun h => q18) fun h => q12)) (Tropic.fork q11 18 (Tropic.fork q11 17
     (fun h => q13) fun h => q56) (Tropic.fork q11 19 (fun h => q59) fun h => q40))) (Tropic.fork q11 24 (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q60) fun h => q36) (Tropic.fork q11 23 (fun h => q61) fun h => q62))
     (Tropic.fork q11 26 (Tropic.fork q11 25 (fun h => q63) fun h => q17) (Tropic.fork q11 27 (fun h => q14) fun h => q64)))) }) 5 q50 37 rfl rfl
   have q84 := Tropic.spot_intro q11 ({ base := 37, env := Tropic.fork q11 13 (Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q45) (Tropic.fork q11 1 (fun h => Ej 5) fun h => Tropic.Step.cost q11 (Ej 5)))
                                          (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q48) fun h => Tropic.Step.cost q11 q48) (Tropic.fork q11 5 (fun h => q50) fun h => Tropic.Step.cost q11 q50))) (Tropic.fork q11 9 (Tropic.fork q11 7
                                          (fun h => q39) (Tropic.fork q11 8 (fun h => Tropic.Step.cost q11 q39) fun h => Ej 50)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q42) fun h => q38) (Tropic.fork q11 12 (fun h => q57)
                                          fun h => q58)))) (Tropic.fork q11 20 (Tropic.fork q11 16 (Tropic.fork q11 14 (fun h => Scale.v compileScale) (Tropic.fork q11 15 (fun h => q18) fun h => q12)) (Tropic.fork q11 18 (Tropic.fork q11 17
     (fun h => q13) fun h => q56) (Tropic.fork q11 19 (fun h => q59) fun h => q40))) (Tropic.fork q11 24 (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q60) fun h => q36) (Tropic.fork q11 23 (fun h => q61) fun h => q62))
     (Tropic.fork q11 26 (Tropic.fork q11 25 (fun h => q63) fun h => q17) (Tropic.fork q11 27 (fun h => q14) fun h => q64)))) }) 6 (Tropic.Step.cost q11 q50) 37 rfl rfl
   have q85 := Tropic.Mag.weak _ _ _ q16 _ _ q83 _ _ q84 (Tropic.Step.cost_lb q11 q50) (Tropic.Step.cmp_z _ _ _ _ q82) (Tropic.Mag.twoMark q11 q52)
   have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q11 _ q52 q50 _ (@Tropic.spot_intro q11 _ 6 _ 37 rfl rfl) (@Tropic.Mag.rightMark q11 q52 q49 q50 (Tropic.Mag.leftMark _ _ _ _ q53))) _ q85
   have q87 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ q52 _ (@Tropic.Mag.ofOne q11 _ _ q68)) _ q86
   have q88 := Tropic.checked q11 ({ base := 37, env := Tropic.fork q11 13 (Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q45) (Tropic.fork q11 1 (fun h => Ej 5) fun h => Tropic.Step.cost q11 (Ej 5))) (Tropic.fork q11 4
                                       (Tropic.fork q11 3 (fun h => q48) fun h => Tropic.Step.cost q11 q48) (Tropic.fork q11 5 (fun h => q50) fun h => Tropic.Step.cost q11 q50))) (Tropic.fork q11 9 (Tropic.fork q11 7 (fun h => q39)
                                       (Tropic.fork q11 8 (fun h => Tropic.Step.cost q11 q39) fun h => Ej 50)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q42) fun h => q38) (Tropic.fork q11 12 (fun h => q57) fun h => q58))))
                                       (Tropic.fork q11 20 (Tropic.fork q11 16 (Tropic.fork q11 14 (fun h => Scale.v compileScale) (Tropic.fork q11 15 (fun h => q18) fun h => q12)) (Tropic.fork q11 18 (Tropic.fork q11 17 (fun h => q13)
     fun h => q56) (Tropic.fork q11 19 (fun h => q59) fun h => q40))) (Tropic.fork q11 24 (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q60) fun h => q36) (Tropic.fork q11 23 (fun h => q61) fun h => q62)) (Tropic.fork q11 26
     (Tropic.fork q11 25 (fun h => q63) fun h => q17) (Tropic.fork q11 27 (fun h => q14) fun h => q64)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 5))))))) 37 rfl rfl
   have q89 := Tropic.Mag.forceOut _ _ _ _ _ _ q68 _ _ q83 q82 q47 _ q87 q88
   have q90 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q71 q80) q89
   have q91 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 9) 10 rfl)
   have q92 := @Iff.mp _ (¬Tropic.Cmp q11 q50 q39 q45) (@Iff.refl _) q91
   have q93 := Tropic.spot_intro q11 ({ base := 37, env := Tropic.fork q11 13 (Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q45) (Tropic.fork q11 1 (fun h => Ej 5) fun h => Tropic.Step.cost q11 (Ej 5)))
                                          (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q48) fun h => Tropic.Step.cost q11 q48) (Tropic.fork q11 5 (fun h => q50) fun h => Tropic.Step.cost q11 q50))) (Tropic.fork q11 9 (Tropic.fork q11 7
                                          (fun h => q39) (Tropic.fork q11 8 (fun h => Tropic.Step.cost q11 q39) fun h => Ej 50)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q42) fun h => q38) (Tropic.fork q11 12 (fun h => q57)
                                          fun h => q58)))) (Tropic.fork q11 20 (Tropic.fork q11 16 (Tropic.fork q11 14 (fun h => Scale.v compileScale) (Tropic.fork q11 15 (fun h => q18) fun h => q12)) (Tropic.fork q11 18 (Tropic.fork q11 17
     (fun h => q13) fun h => q56) (Tropic.fork q11 19 (fun h => q59) fun h => q40))) (Tropic.fork q11 24 (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q60) fun h => q36) (Tropic.fork q11 23 (fun h => q61) fun h => q62))
     (Tropic.fork q11 26 (Tropic.fork q11 25 (fun h => q63) fun h => q17) (Tropic.fork q11 27 (fun h => q14) fun h => q64)))) }) 7 q39 37 rfl rfl
   have q94 := Tropic.spot_intro q11 ({ base := 37, env := Tropic.fork q11 13 (Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q45) (Tropic.fork q11 1 (fun h => Ej 5) fun h => Tropic.Step.cost q11 (Ej 5)))
                                          (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q48) fun h => Tropic.Step.cost q11 q48) (Tropic.fork q11 5 (fun h => q50) fun h => Tropic.Step.cost q11 q50))) (Tropic.fork q11 9 (Tropic.fork q11 7
                                          (fun h => q39) (Tropic.fork q11 8 (fun h => Tropic.Step.cost q11 q39) fun h => Ej 50)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q42) fun h => q38) (Tropic.fork q11 12 (fun h => q57)
                                          fun h => q58)))) (Tropic.fork q11 20 (Tropic.fork q11 16 (Tropic.fork q11 14 (fun h => Scale.v compileScale) (Tropic.fork q11 15 (fun h => q18) fun h => q12)) (Tropic.fork q11 18 (Tropic.fork q11 17
     (fun h => q13) fun h => q56) (Tropic.fork q11 19 (fun h => q59) fun h => q40))) (Tropic.fork q11 24 (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q60) fun h => q36) (Tropic.fork q11 23 (fun h => q61) fun h => q62))
     (Tropic.fork q11 26 (Tropic.fork q11 25 (fun h => q63) fun h => q17) (Tropic.fork q11 27 (fun h => q14) fun h => q64)))) }) 8 (Tropic.Step.cost q11 q39) 37 rfl rfl
   have q95 := Tropic.Mag.weak _ _ _ q16 _ _ q93 _ _ q94 (Tropic.Step.cost_lb q11 q39) (Tropic.Step.cmp_z _ _ _ _ q92) (Tropic.Mag.twoMark q11 q52)
   have q96 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q11 _ q52 q39 _ (@Tropic.spot_intro q11 _ 8 _ 37 rfl rfl) (@Tropic.Mag.rightMark q11 q52 _ q39 q53)) _ q95
   have q97 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ q52 _ (@Tropic.Mag.ofOne q11 _ _ q68)) _ q96
   have q98 := Tropic.checked q11 ({ base := 37, env := Tropic.fork q11 13 (Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q45) (Tropic.fork q11 1 (fun h => Ej 5) fun h => Tropic.Step.cost q11 (Ej 5))) (Tropic.fork q11 4
                                       (Tropic.fork q11 3 (fun h => q48) fun h => Tropic.Step.cost q11 q48) (Tropic.fork q11 5 (fun h => q50) fun h => Tropic.Step.cost q11 q50))) (Tropic.fork q11 9 (Tropic.fork q11 7 (fun h => q39)
                                       (Tropic.fork q11 8 (fun h => Tropic.Step.cost q11 q39) fun h => Ej 50)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q42) fun h => q38) (Tropic.fork q11 12 (fun h => q57) fun h => q58))))
                                       (Tropic.fork q11 20 (Tropic.fork q11 16 (Tropic.fork q11 14 (fun h => Scale.v compileScale) (Tropic.fork q11 15 (fun h => q18) fun h => q12)) (Tropic.fork q11 18 (Tropic.fork q11 17 (fun h => q13)
     fun h => q56) (Tropic.fork q11 19 (fun h => q59) fun h => q40))) (Tropic.fork q11 24 (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q60) fun h => q36) (Tropic.fork q11 23 (fun h => q61) fun h => q62)) (Tropic.fork q11 26
     (Tropic.fork q11 25 (fun h => q63) fun h => q17) (Tropic.fork q11 27 (fun h => q14) fun h => q64)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 7))))))) 37 rfl rfl
   have q99 := Tropic.Mag.forceOut _ _ _ _ _ _ q68 _ _ q93 q92 q47 _ q97 q98
   have q100 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 10) 50 rfl)
   have q101 := @Iff.mp _ (¬Tropic.Cmp q11 q39 (Ej 50) q45) (@Iff.refl _) q100
   have q102 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q11 _ 9 _ 37 rfl rfl) _ _ q68 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q101) (@Tropic.Mag.rightMark q11 q52 _ q51 (Tropic.Mag.rootMark q11 q52))
   have q103 := Tropic.spot_intro q11 ({ base := 37, env := Tropic.fork q11 13 (Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q45) (Tropic.fork q11 1 (fun h => Ej 5) fun h => Tropic.Step.cost q11 (Ej 5)))
                                           (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q48) fun h => Tropic.Step.cost q11 q48) (Tropic.fork q11 5 (fun h => q50) fun h => Tropic.Step.cost q11 q50))) (Tropic.fork q11 9 (Tropic.fork q11 7
                                           (fun h => q39) (Tropic.fork q11 8 (fun h => Tropic.Step.cost q11 q39) fun h => Ej 50)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q42) fun h => q38) (Tropic.fork q11 12 (fun h => q57)
                                           fun h => q58)))) (Tropic.fork q11 20 (Tropic.fork q11 16 (Tropic.fork q11 14 (fun h => Scale.v compileScale) (Tropic.fork q11 15 (fun h => q18) fun h => q12)) (Tropic.fork q11 18
     (Tropic.fork q11 17 (fun h => q13) fun h => q56) (Tropic.fork q11 19 (fun h => q59) fun h => q40))) (Tropic.fork q11 24 (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q60) fun h => q36) (Tropic.fork q11 23 (fun h => q61) fun h =>
     q62)) (Tropic.fork q11 26 (Tropic.fork q11 25 (fun h => q63) fun h => q17) (Tropic.fork q11 27 (fun h => q14) fun h => q64)))) }) 9 (Ej 50) 37 rfl rfl
   have q104 := Tropic.checked q11 ({ base := 37, env := Tropic.fork q11 13 (Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q45) (Tropic.fork q11 1 (fun h => Ej 5) fun h => Tropic.Step.cost q11 (Ej 5))) (Tropic.fork q11 4
                                        (Tropic.fork q11 3 (fun h => q48) fun h => Tropic.Step.cost q11 q48) (Tropic.fork q11 5 (fun h => q50) fun h => Tropic.Step.cost q11 q50))) (Tropic.fork q11 9 (Tropic.fork q11 7 (fun h => q39)
                                        (Tropic.fork q11 8 (fun h => Tropic.Step.cost q11 q39) fun h => Ej 50)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q42) fun h => q38) (Tropic.fork q11 12 (fun h => q57) fun h => q58))))
                                        (Tropic.fork q11 20 (Tropic.fork q11 16 (Tropic.fork q11 14 (fun h => Scale.v compileScale) (Tropic.fork q11 15 (fun h => q18) fun h => q12)) (Tropic.fork q11 18 (Tropic.fork q11 17 (fun h => q13)
     fun h => q56) (Tropic.fork q11 19 (fun h => q59) fun h => q40))) (Tropic.fork q11 24 (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q60) fun h => q36) (Tropic.fork q11 23 (fun h => q61) fun h => q62)) (Tropic.fork q11 26
     (Tropic.fork q11 25 (fun h => q63) fun h => q17) (Tropic.fork q11 27 (fun h => q14) fun h => q64)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))))) 37 rfl rfl
   have q105 := Tropic.Mag.forceOut _ _ _ _ _ _ q68 _ _ q103 q101 q47 _ q102 q104
   have q106 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q90 q99) q105
   have q109 := fun (q107 : ¬Tropic.Cmp q11 q51 q39 q45) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q11 q52 _ q51 q106 (@Tropic.Mag.forceOut q11 _ q52 q51 q45 _ q68 q39 _ q93 q107 q47 _ q97 q98))
   have q110 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q39) (Classical.byContradiction q109)
   have q111 := @Iff.mp _ (¬Tropic.Cmp q11 q51 q45 q42) (@Iff.refl _) q110
   have q114 := fun (q112 : Tropic.Good q11 false false q38) => @Iff.mp (0 < q38) (¬Tropic.Good q11 true true q38) (Tropic.Op.ltNot q11 q19 q38) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q11 q38 true q112)
   have q116 := Tropic.Mag.strong _ _ q52 _ _ _ q68 _ _ (@Tropic.spot_intro q11 _ 11 q38 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q47
   have q120 := fun (q41 : Tropic.Promo q11 true q38 q42) => have q115 := (Tropic.Step.cmp_link _ q16 _ _ (Tropic.Step.promo_cmp _ _ _ _ q41) q114 :); have q117 := (Tropic.Mag.plus _ _ _ _ q116 _ (@Tropic.Mag.weak q11 _ q52 q16 q38 _
     (@Tropic.spot_intro q11 _ 11 q38 37 rfl rfl) q42 _ (@Tropic.spot_intro q11 _ 10 q42 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q41) q114 (Tropic.Mag.twoMark q11 q52)) :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q11 _ 10 q42 37 rfl rfl) _ _ q68 q111 q115 _ q117 (@Tropic.checked q11 _ _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q106 q118) :)
   let q121 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q40 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q122 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q121 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q123 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q39 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
   have q124 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q122 q123
   have q125 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q39 q40) (Tropic.X.NF.atom q11 q39) (Tropic.X.NF.atom q11 q40) q124
   have q126 := Tropic.X.D.lack q11 q38 true q42 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q39 (nat_lit 1) (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q11)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q121)) q125 q120
   have q127 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q39 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q128 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11))
   have q129 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q127 q122 q128
   have q130 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q121 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q132 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q39 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
   have q133 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q122 q132
   have q135 := @Iff.mp _ (Tropic.Good q11 false false (Tropic.Op.sub q11 q44 q38)) (Tropic.Op.eqSub q11 q44 q38) (And.left (And.right (Ej_trigger 5)))
   have q136 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q137 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q44 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
   have q138 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q136 q137
   have q139 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q44 q38) (Tropic.X.NF.atom q11 q44) (Tropic.X.NF.atom q11 q38) q138
   have q140 := Tropic.X.D.good _ _ q38 _ _ _ q139 (Tropic.Step.of_zero _ _ false q135)
   have q141 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q39 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q142 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q141 q137
   have q143 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q44 q39) (Tropic.X.NF.atom q11 q44) (Tropic.X.NF.atom q11 q39) q142
   have q144 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 q44 q39)) (Tropic.Op.leSub q11 q44 q39) (@And.left _ _ (@Ej_trigger _))
   have q145 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q44 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q146 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q141 q145 q128
   have q147 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q38 _ _ _ q143 q144) q146
   have q148 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q39 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
   have q149 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q39 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))))
   have q150 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q148 q145 q149
   have q151 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
   have q152 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q141 q151
   have q156 := fun (q37 : ¬Tropic.Promo q11 true q38 q40) => have q131 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q11 q38 _ q40 _ (Tropic.X.NF.atom q11 q40) q37) q130 :); have q134 := (Tropic.X.D.plus _ _ _ _ _ _ q131
     (Tropic.X.D.negate _ _ _ _ _ q126 q129) q133 :); have q153 := (Tropic.X.D.plus _ _ _ _ _ _ q134 (Tropic.X.D.plus _ _ _ _ _ _ q140 q147 q150) q152 :); have q154 := (Tropic.X.D.doneNeg _ _ _ _ _ q153 (Tropic.X.NF.atom q11 q38) q136 :);
     (@Iff.mp (0 < q38) (¬Tropic.Good q11 true true q38) (Tropic.Op.ltNot q11 q19 q38) (@And.left _ _ (@Q_large _)) q154 :)
   have q157 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q156)
   let q161 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q48 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q162 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q161 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q163 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q162 q137
   have q164 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q44 q48) (Tropic.X.NF.atom q11 q44) (Tropic.X.NF.atom q11 q48) q163
   have q165 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 q44 q48)) (Tropic.Op.leSub q11 q44 q48) (@And.left _ _ (@Ej_trigger _))
   have q166 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q162 q145 q128
   have q167 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q38 _ _ _ q164 q165) q166
   have q168 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q161)
   have q169 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q161) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))))
   have q170 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q168 q145 q169
   have q171 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q161 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q173 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q162 q151
   have q177 := fun (q160 : ¬Tropic.Promo q11 true q38 q48) => have q172 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q11 q38 _ q48 _ (Tropic.X.NF.atom q11 q48) q160) q171 :); have q174 := (Tropic.X.D.plus _ _ _ _ _ _ q172
     (Tropic.X.D.plus _ _ _ _ _ _ q140 q167 q170) q173 :); have q175 := (Tropic.X.D.doneNeg _ _ _ _ _ q174 (Tropic.X.NF.atom q11 q38) q136 :);
     (@Iff.mp (0 < q38) (¬Tropic.Good q11 true true q38) (Tropic.Op.ltNot q11 q19 q38) (@And.left _ _ (@Q_large _)) q175 :)
   have q181 := fun (q179 : ¬Tropic.Cmp q11 q51 q48 q45) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q11 q52 _ q51 q106 (@Tropic.Mag.forceOut q11 _ q52 q51 q45 _ q68 q48 _ q74 q179 q47 _ q78 q79))
   have q182 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q48) (Classical.byContradiction q181)
   have q183 := @Iff.mp _ (¬Tropic.Cmp q11 q51 q45 q57) (@Iff.refl _) q182
   have q187 := fun (q178 : Tropic.Promo q11 true q48 q57) => have q184 := (Tropic.Step.cmp_link _ q16 _ _ (Tropic.Step.promo_cmp _ _ _ _ q178) (Tropic.Step.cmp_z _ _ _ _ q73) :); have q185 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q11 _ 12 q57 37 rfl rfl) _ _ q68 q183 q184 _ (@Tropic.Mag.plus q11 _ q52 _ (@Tropic.Mag.strong q11 _ q52 _ q45 _ q68 q48 _ q74 q73 q47) _ (@Tropic.Mag.weak q11 _ q52 q16 q48 _ q74 q57 _
     (@Tropic.spot_intro q11 _ 12 q57 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q178) (Tropic.Step.cmp_z _ _ _ _ q73) (Tropic.Mag.twoMark q11 q52))) (@Tropic.checked q11 _ _ 37 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q106 q185) :)
   let q188 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q161) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q11) q56 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
   have q189 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q56 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q190 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q161)
   have q191 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q189 q190
   have q192 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q48 q56) (Tropic.X.NF.atom q11 q48) (Tropic.X.NF.atom q11 q56) q191
   have q193 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q171 q189 q128
   have q194 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q11 q48 true q57 q188 q192 q187) q193
   have q196 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q56 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q197 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q161)
   have q198 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q189 q197
   have q202 := fun (q159 : ¬Tropic.Cmp q11 q16 q48 q56) => have q195 := (Tropic.X.D.small q11 true q48 true q56 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q56 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) (Tropic.X.NF.atom q11 q56) q159 :); have q199 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q195 q196) q194 q198 :); have q200 := (Tropic.X.D.doneNeg _ _ _ _ _ q199
     (Tropic.X.NF.atom q11 q48) q162 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q177) q200 :)
   let q203 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q59 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   let q204 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q203
   have q205 := Tropic.Op.scaleMul _ _ _ q60 _ _ (Tropic.Op.divRow q11 q45 q56) (Tropic.Op.oneRow q11)
   have q206 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) q203
   have q207 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q206 rfl
   have q208 := Tropic.X.NF.scale q11 q59 q60 q204 q204 0 1 0 0 rfl q205 (Tropic.X.NF.atom q11 q59) q207
   have q213 := fun (q158 : ¬Tropic.Cmp q11 q16 q59 q60) => have q209 := (Tropic.X.D.small q11 false q59 false q60 q204 q208 q158 :); have q210 := (Tropic.X.D.donePos _ _ _ _ q209 (Tropic.X.NF.atom q11 q59) :); have q211 := (Iff.mp
     (Tropic.Step.inv_good q11 q56 q59 rfl false false) q210 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q202) (Tropic.Step.cmp_z _ _ _ _ q73) q211 :)
   have q216 := fun (q214 : Tropic.Good q11 false false q59) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q202) (Tropic.Step.cmp_z _ _ _ _ q73) (@Iff.mp _ _ (Tropic.Step.inv_good q11 q56 q59 rfl false false) q214)
   have q217 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q213) q216
   have q220 := fun (q218 : ¬Tropic.Good q11 true false q40) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q156) (Tropic.Step.sign_cover _ _ q218)
   have q225 := fun (q222 : ¬Tropic.Promo q11 true q48 q56) => have q223 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.plus q11 _ q48 _ _ _ (@Tropic.X.D.negate q11 _ q48 _ _ (@Tropic.X.D.lack q11 q48 _ q56 _
     (Tropic.X.NF.atom q11 q56) q222) q196) q194 q198) (Tropic.X.NF.atom q11 q48) q162 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q177) q223 :)
   have q227 := fun (q221 : ¬Tropic.Good q11 true false q59) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q225) (@Iff.mp _ _ (@Tropic.Step.inv_good q11 q56 q59 rfl _ _) (@Tropic.Step.sign_cover q11 q59 q221))
   have q228 := Tropic.X.D.good _ _ q60 _ _ _ (Tropic.X.NF.atom q11 q59) (Classical.byContradiction q227)
   have q229 := Tropic.Step.prod_sign q11 q40 q60 q36 rfl false false (Classical.byContradiction q220) (Tropic.X.D.donePos _ _ _ _ q228 q208)
   have q230 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q40 _ _ _ 1 q206
   have q231 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q230 rfl
   have q232 := Tropic.X.NF.mul q11 q40 q60 q36 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q121) q204 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q40
     (nat_lit 1) q203)) (@Eq.refl (Hy ℝ) q36) (Tropic.X.NF.atom q11 q40) q208 q231
   let q233 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q234 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q233 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q235 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q40 (nat_lit 1) q203))
   have q236 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q234 q235
   have q237 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q36 q12) q232 (Tropic.X.NF.atom q11 q12) q236
   have q238 := Tropic.Op.leSub q11 q36 q12
   have q239 := Iff.mp (@RTrop.le _ _ _) h
   have q240 := (Iff.mp q238 (by exact_mod_cast q239) : (Tropic.Good q11 true true (Tropic.Op.sub q11 q36 q12)))
   have q241 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q40 (nat_lit 1) q203) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q242 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q241 q234 q128
   have q243 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q36 _ _ _ q237 q240) q242
   have q244 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q233 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q246 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q40 (nat_lit 1) q203))
   have q247 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q234 q246
   have q248 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q40 (nat_lit 1) q203) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q251 := fun (q35 : ¬Tropic.Promo q11 true q36 q12) => have q245 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q11 q36 _ q12 _ (Tropic.X.NF.atom q11 q12) q35) q244 :); have q249 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q245 q243 q247) q232 q248 :); (Tropic.Step.prod_nz q11 q40 q60 q36 rfl (Tropic.Step.cmp_link _ q16 _ _ q157 q114) q217 (Tropic.Step.sign_zero _ _ q229 q249) :)
   have q252 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q251)
   have q253 := Tropic.Step.prod_nz q11 q40 q60 q36 rfl (Tropic.Step.cmp_link _ q16 _ _ q157 q114) q217
   have q256 := fun (q254 : ¬Tropic.Good q11 true false q17) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q17) (¬Tropic.Good q11 true true q17) (Tropic.Op.ltNot q11 q19 q17) (@Iff.mp _ _ (@RTrop.lt _ _ q8) (@And.left _ _
     (@target_size z qi1 m p j))) (Tropic.Step.sign_cover _ _ q254)
   have q257 := Tropic.X.D.good q11 true q18 false q17 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q20) (Tropic.X.NF.atom q11 q17) (Classical.byContradiction q256)
   have q258 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q257 q24) q25
   have q261 := fun (q259 : ¬Tropic.Good q11 true false q12) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q251) (Tropic.Step.sign_cover _ _ q259)
   have q262 := Tropic.Step.prod_sign q11 q18 q12 q13 rfl false false q258 (Classical.byContradiction q261)
   let q263 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q17 (nat_lit 1) q233
   have q264 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) q233
   have q265 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q17 _ _ _ 1 q264
   have q266 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q265 rfl
   have q267 := Tropic.X.NF.mul q11 q18 q12 q13 q21 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q233) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨10, 0, 0⟩) q263) (@Eq.refl (Hy ℝ) q13) q25
     (Tropic.X.NF.atom q11 q12) q266
   let q268 := Scale.R.val q4 - Scale.R.val q5
   have q269 := Tropic.Op.subRow q11 (Scale.R.val q4) (Scale.R.val q5)
   have q270 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q5) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q271 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q4) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
   have q272 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q271
   have q273 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q270 q272
   have q274 := Tropic.X.NF.sub _ _ _ _ _ _ _ q269 (Tropic.X.NF.atom q11 (Scale.R.val q4)) (Tropic.X.NF.atom q11 (Scale.R.val q5)) q273
   have q275 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q263 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
   let q276 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q5) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
   have q277 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q276
   have q278 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q275 q277
   have q279 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q276 q271
   have q280 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q278 q279
   have q281 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q268 q13) q274 q267 q280
   have q286 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) q263
   have q287 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨5, 0, 1⟩) (⟨0, 10, 0⟩) (⟨0, 25, 0⟩) q286 rfl
   have q288 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q5) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
   have q289 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨5, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 5, 1⟩) q288 (@Eq.refl Bool true)
   have q290 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 5, 1⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q5) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q11)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 25, 0⟩) q263)
   have q291 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q289 q287 q290
   have q292 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q4) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
   have q293 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨5, 0, 1⟩) (⟨1, 0, 0⟩) (⟨5, 0, 1⟩) q292 (@Eq.refl Bool true)
   have q294 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 5, 1⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q5)
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 25, 0⟩) q263)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨5, 0, 1⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q11) (Scale.R.val q4) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
   have q295 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q291 q293 q294
   have q296 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) q265 rfl
   let q297 := Scale.R.val (6 * q8) * q12
   let q298 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨6, 0, 0⟩) q263
   have q299 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) q23 rfl
   have q300 := Tropic.X.NF.scale q11 q17 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 6) q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q20) (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup q11) (⟨6, 0, 0⟩) q20) 0 6 5 0 rfl (@Tropic.Op.scaleMul q11 _ q17 _ 1 6 rfl (@Tropic.Op.castRow q11 6)) (Tropic.X.NF.atom q11 q17) q299
   have q301 := Tropic.X.NF.mul q11 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 6) q17) q12 q297 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨6, 0, 0⟩) q20) (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q233) q298 (@Eq.refl (Hy ℝ) q297) q300 (Tropic.X.NF.atom q11 q12) q296
   let q302 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q276 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 6, 0⟩) q263)) q271
   have q303 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q263 (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
   have q304 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q303 q277
   have q305 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q304 q279
   have q306 := Tropic.X.NF.sub q11 q268 q297 q14 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q276 q271) q298 q302 (Tropic.Op.subRow q11 q268 q297) q274 q301 q305
   have q307 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨0, 5, 1⟩) (⟨0, 6, 0⟩) (⟨15, 0, 0⟩) q286 rfl
   have q308 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨0, 5, 1⟩) (⟨0, 1, 0⟩) (⟨5, 0, 1⟩) q288 rfl
   have q309 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨5, 0, 1⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q5) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q11)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨15, 0, 0⟩) q263)
   have q310 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q308 q307 q309
   have q311 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨0, 5, 1⟩) (⟨1, 0, 0⟩) (⟨0, 5, 1⟩) q292 rfl
   have q312 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨5, 0, 1⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q5)
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨15, 0, 0⟩) q263)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 5, 1⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q11) (Scale.R.val q4) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
   have q313 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q310 q311 q312
   have q315 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q263 (⟨0, 25, 0⟩) (⟨15, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q316 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q5) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨0, 5, 1⟩) (⟨5, 0, 1⟩) rfl
   have q317 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 10, 0⟩) q263)
   have q318 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q316 q315 q317
   have q319 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q4) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨5, 0, 1⟩) (⟨0, 5, 1⟩) rfl
   have q320 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 10, 0⟩) q263)
   have q321 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q318 q319 q320
   have q326 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q62 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
   have q327 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q40 _ _ _ 1 q326
   have q328 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q327 (@Eq.refl Bool true)
   have q329 := Tropic.X.NF.mul _ q40 _ q63 _ _ _ (Tropic.Op.divRow q11 q40 q61) (Tropic.X.NF.atom q11 q40) (Tropic.X.NF.atom q11 q62) q328
   have q333 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q11 q49 _ q48 (@Tropic.Mag.rootMark q11 q49))
   have q334 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q65 q333) _ (@Tropic.Mag.weak q11 _ q49 q16 _ _ q69 _ _ q65 (@Tropic.Step.cost_lb q11 _) (Tropic.Step.cmp_z _ _ _ _ q46) (@Tropic.Mag.twoMark q11 q49))
   have q335 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ q49 _ (@Tropic.Mag.ofOne q11 _ _ q68)) _ q334
   have q336 := Tropic.Mag.forceOut _ _ _ _ _ _ q68 _ _ q69 q46 q47 _ q335 q70
   have q337 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q11 _ q49 q48 _ q75 (@Tropic.Mag.rightMark q11 q49 _ q48 (@Tropic.Mag.rootMark q11 q49))) _ (@Tropic.Mag.weak q11 _ q49 q16 q48 _ q74 _ _ q75 (Tropic.Step.cost_lb q11 q48)
     (Tropic.Step.cmp_z _ _ _ _ q73) (@Tropic.Mag.twoMark q11 q49))
   have q338 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ q49 _ (@Tropic.Mag.ofOne q11 _ _ q68)) _ q337
   have q339 := Tropic.Mag.forceOut _ _ _ _ _ _ q68 _ _ q74 q73 q47 _ q338 q79
   have q340 := Tropic.Step.prod_nz q11 q18 q12 q13 rfl q34 (Tropic.Step.cmp_link _ q16 _ _ q252 q253)
   have q341 := Tropic.spot_intro q11 ({ base := 37, env := Tropic.fork q11 13 (Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q45) (Tropic.fork q11 1 (fun h => Ej 5) fun h => Tropic.Step.cost q11 (Ej 5)))
                                           (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q48) fun h => Tropic.Step.cost q11 q48) (Tropic.fork q11 5 (fun h => q50) fun h => Tropic.Step.cost q11 q50))) (Tropic.fork q11 9 (Tropic.fork q11 7
                                           (fun h => q39) (Tropic.fork q11 8 (fun h => Tropic.Step.cost q11 q39) fun h => Ej 50)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q42) fun h => q38) (Tropic.fork q11 12 (fun h => q57)
                                           fun h => q58)))) (Tropic.fork q11 20 (Tropic.fork q11 16 (Tropic.fork q11 14 (fun h => Scale.v compileScale) (Tropic.fork q11 15 (fun h => q18) fun h => q12)) (Tropic.fork q11 18
     (Tropic.fork q11 17 (fun h => q13) fun h => q56) (Tropic.fork q11 19 (fun h => q59) fun h => q40))) (Tropic.fork q11 24 (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q60) fun h => q36) (Tropic.fork q11 23 (fun h => q61) fun h =>
     q62)) (Tropic.fork q11 26 (Tropic.fork q11 25 (fun h => q63) fun h => q17) (Tropic.fork q11 27 (fun h => q14) fun h => q64)))) }) 15 q18 37 rfl rfl
   have q342 := Tropic.spot_intro q11 ({ base := 37, env := Tropic.fork q11 13 (Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q45) (Tropic.fork q11 1 (fun h => Ej 5) fun h => Tropic.Step.cost q11 (Ej 5)))
                                           (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q48) fun h => Tropic.Step.cost q11 q48) (Tropic.fork q11 5 (fun h => q50) fun h => Tropic.Step.cost q11 q50))) (Tropic.fork q11 9 (Tropic.fork q11 7
                                           (fun h => q39) (Tropic.fork q11 8 (fun h => Tropic.Step.cost q11 q39) fun h => Ej 50)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q42) fun h => q38) (Tropic.fork q11 12 (fun h => q57)
                                           fun h => q58)))) (Tropic.fork q11 20 (Tropic.fork q11 16 (Tropic.fork q11 14 (fun h => Scale.v compileScale) (Tropic.fork q11 15 (fun h => q18) fun h => q12)) (Tropic.fork q11 18
     (Tropic.fork q11 17 (fun h => q13) fun h => q56) (Tropic.fork q11 19 (fun h => q59) fun h => q40))) (Tropic.fork q11 24 (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q60) fun h => q36) (Tropic.fork q11 23 (fun h => q61) fun h =>
     q62)) (Tropic.fork q11 26 (Tropic.fork q11 25 (fun h => q63) fun h => q17) (Tropic.fork q11 27 (fun h => q14) fun h => q64)))) }) 16 q12 37 rfl rfl
   have q343 := Tropic.spot_intro q11 ({ base := 37, env := Tropic.fork q11 13 (Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q45) (Tropic.fork q11 1 (fun h => Ej 5) fun h => Tropic.Step.cost q11 (Ej 5)))
                                           (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q48) fun h => Tropic.Step.cost q11 q48) (Tropic.fork q11 5 (fun h => q50) fun h => Tropic.Step.cost q11 q50))) (Tropic.fork q11 9 (Tropic.fork q11 7
                                           (fun h => q39) (Tropic.fork q11 8 (fun h => Tropic.Step.cost q11 q39) fun h => Ej 50)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q42) fun h => q38) (Tropic.fork q11 12 (fun h => q57)
                                           fun h => q58)))) (Tropic.fork q11 20 (Tropic.fork q11 16 (Tropic.fork q11 14 (fun h => Scale.v compileScale) (Tropic.fork q11 15 (fun h => q18) fun h => q12)) (Tropic.fork q11 18
     (Tropic.fork q11 17 (fun h => q13) fun h => q56) (Tropic.fork q11 19 (fun h => q59) fun h => q40))) (Tropic.fork q11 24 (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q60) fun h => q36) (Tropic.fork q11 23 (fun h => q61) fun h =>
     q62)) (Tropic.fork q11 26 (Tropic.fork q11 25 (fun h => q63) fun h => q17) (Tropic.fork q11 27 (fun h => q14) fun h => q64)))) }) 17 q13 37 rfl rfl
   have q344 := Tropic.Mag.ofMul _ _ _ _ q341 _ _ q342 _ _ q343 (@Eq.refl (Hy ℝ) q13) q340
   have q345 := Tropic.Mag.ofUnit _ _ q49 _ (Tropic.Mag.negUnit _ _ _ q344)
   have q346 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q11 _ q49 _ (@Tropic.Mag.ofUnit q11 _ q49 _ (@Tropic.Mag.ofOne q11 _ _ q68)) 2) _ q345
   have q347 := Tropic.spot_intro q11 ({ base := 37, env := Tropic.fork q11 13 (Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q45) (Tropic.fork q11 1 (fun h => Ej 5) fun h => Tropic.Step.cost q11 (Ej 5)))
                                           (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q48) fun h => Tropic.Step.cost q11 q48) (Tropic.fork q11 5 (fun h => q50) fun h => Tropic.Step.cost q11 q50))) (Tropic.fork q11 9 (Tropic.fork q11 7
                                           (fun h => q39) (Tropic.fork q11 8 (fun h => Tropic.Step.cost q11 q39) fun h => Ej 50)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q42) fun h => q38) (Tropic.fork q11 12 (fun h => q57)
                                           fun h => q58)))) (Tropic.fork q11 20 (Tropic.fork q11 16 (Tropic.fork q11 14 (fun h => Scale.v compileScale) (Tropic.fork q11 15 (fun h => q18) fun h => q12)) (Tropic.fork q11 18
     (Tropic.fork q11 17 (fun h => q13) fun h => q56) (Tropic.fork q11 19 (fun h => q59) fun h => q40))) (Tropic.fork q11 24 (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q60) fun h => q36) (Tropic.fork q11 23 (fun h => q61) fun h =>
     q62)) (Tropic.fork q11 26 (Tropic.fork q11 25 (fun h => q63) fun h => q17) (Tropic.fork q11 27 (fun h => q14) fun h => q64)))) }) 20 q40 37 rfl rfl
   have q348 := Tropic.spot_intro q11 ({ base := 37, env := Tropic.fork q11 13 (Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q45) (Tropic.fork q11 1 (fun h => Ej 5) fun h => Tropic.Step.cost q11 (Ej 5)))
                                           (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q48) fun h => Tropic.Step.cost q11 q48) (Tropic.fork q11 5 (fun h => q50) fun h => Tropic.Step.cost q11 q50))) (Tropic.fork q11 9 (Tropic.fork q11 7
                                           (fun h => q39) (Tropic.fork q11 8 (fun h => Tropic.Step.cost q11 q39) fun h => Ej 50)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q42) fun h => q38) (Tropic.fork q11 12 (fun h => q57)
                                           fun h => q58)))) (Tropic.fork q11 20 (Tropic.fork q11 16 (Tropic.fork q11 14 (fun h => Scale.v compileScale) (Tropic.fork q11 15 (fun h => q18) fun h => q12)) (Tropic.fork q11 18
     (Tropic.fork q11 17 (fun h => q13) fun h => q56) (Tropic.fork q11 19 (fun h => q59) fun h => q40))) (Tropic.fork q11 24 (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q60) fun h => q36) (Tropic.fork q11 23 (fun h => q61) fun h =>
     q62)) (Tropic.fork q11 26 (Tropic.fork q11 25 (fun h => q63) fun h => q17) (Tropic.fork q11 27 (fun h => q14) fun h => q64)))) }) 21 q60 37 rfl rfl
   have q349 := Tropic.spot_intro q11 ({ base := 37, env := Tropic.fork q11 13 (Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q45) (Tropic.fork q11 1 (fun h => Ej 5) fun h => Tropic.Step.cost q11 (Ej 5)))
                                           (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q48) fun h => Tropic.Step.cost q11 q48) (Tropic.fork q11 5 (fun h => q50) fun h => Tropic.Step.cost q11 q50))) (Tropic.fork q11 9 (Tropic.fork q11 7
                                           (fun h => q39) (Tropic.fork q11 8 (fun h => Tropic.Step.cost q11 q39) fun h => Ej 50)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q42) fun h => q38) (Tropic.fork q11 12 (fun h => q57)
                                           fun h => q58)))) (Tropic.fork q11 20 (Tropic.fork q11 16 (Tropic.fork q11 14 (fun h => Scale.v compileScale) (Tropic.fork q11 15 (fun h => q18) fun h => q12)) (Tropic.fork q11 18
     (Tropic.fork q11 17 (fun h => q13) fun h => q56) (Tropic.fork q11 19 (fun h => q59) fun h => q40))) (Tropic.fork q11 24 (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q60) fun h => q36) (Tropic.fork q11 23 (fun h => q61) fun h =>
     q62)) (Tropic.fork q11 26 (Tropic.fork q11 25 (fun h => q63) fun h => q17) (Tropic.fork q11 27 (fun h => q14) fun h => q64)))) }) 22 q36 37 rfl rfl
   have q350 := Tropic.Mag.ofMul _ _ _ _ q347 _ _ q348 _ _ q349 (@Eq.refl (Hy ℝ) q36) q253
   have q351 := Tropic.Mag.ofUnit _ _ q49 _ (Tropic.Mag.negUnit _ _ _ q350)
   have q352 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ q49 _ (@Tropic.Mag.ofInv q11 _ q56 _ (@Tropic.spot_intro q11 _ 18 q56 37 rfl rfl) q59 _ (@Tropic.spot_intro q11 _ 19 q59 37 rfl rfl) rfl
     (@Tropic.Step.cmp_link q11 q16 q48 q56 (Classical.byContradiction q202) (Tropic.Step.cmp_z _ _ _ _ q73)))) _ q351
   have q357 := fun (q355 : ¬Tropic.Cmp q11 q51 q50 q45) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q11 q52 _ q51 q106 (@Tropic.Mag.forceOut q11 _ q52 q51 q45 _ q68 q50 _ q83 q355 q47 _ q87 q88))
   have q358 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q50) (Classical.byContradiction q357)
   have q359 := @Iff.mp _ (¬Tropic.Cmp q11 q51 q45 q64) (@Iff.refl _) q358
   have q363 := fun (q354 : Tropic.Cmp q11 q16 q50 q64) => have q360 := (Tropic.Step.cmp_link _ _ _ _ q354 (Tropic.Step.cmp_z _ _ _ _ q82) :); have q361 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q11 _ 28 q64 37 rfl rfl) _ _ q68 q359 q360 _ (@Tropic.Mag.plus q11 _ q52 _ (@Tropic.Mag.strong q11 _ q52 q48 q45 _ q68 q50 _ q83 q82 q47) _ (@Tropic.Mag.weak q11 _ q52 q16 q50 _ q83 q64 _
     (@Tropic.spot_intro q11 _ 28 q64 37 rfl rfl) q354 (Tropic.Step.cmp_z _ _ _ _ q82) (Tropic.Mag.twoMark q11 q52))) (@Tropic.checked q11 _ _ 37 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q106 q361) :)
   have q364 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q61 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q365 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q50 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
   have q366 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q364 q365
   have q367 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q50 q61) (Tropic.X.NF.atom q11 q50) (Tropic.X.NF.atom q11 q61) q366
   have q368 := Tropic.X.D.small q11 false q50 false q64 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q61 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q50 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q11))))) q367 q363
   have q370 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q61 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q371 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q370 q365
   have q373 := fun (q353 : ¬Tropic.Cmp q11 q16 q50 q61) => have q369 := (Tropic.X.D.small q11 false q50 false q61 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q61 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) (Tropic.X.NF.atom q11 q61) q353 :); have q372 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q369 q368 q371) (Tropic.X.NF.atom q11 q50) :);
     (Tropic.Step.cmp_z _ _ _ _ q82 q372 :)
   have q374 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q373) (Tropic.Step.cmp_z _ _ _ _ q82)
   have q375 := Tropic.spot_intro q11 ({ base := 37, env := Tropic.fork q11 13 (Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q45) (Tropic.fork q11 1 (fun h => Ej 5) fun h => Tropic.Step.cost q11 (Ej 5)))
                                           (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q48) fun h => Tropic.Step.cost q11 q48) (Tropic.fork q11 5 (fun h => q50) fun h => Tropic.Step.cost q11 q50))) (Tropic.fork q11 9 (Tropic.fork q11 7
                                           (fun h => q39) (Tropic.fork q11 8 (fun h => Tropic.Step.cost q11 q39) fun h => Ej 50)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q42) fun h => q38) (Tropic.fork q11 12 (fun h => q57)
                                           fun h => q58)))) (Tropic.fork q11 20 (Tropic.fork q11 16 (Tropic.fork q11 14 (fun h => Scale.v compileScale) (Tropic.fork q11 15 (fun h => q18) fun h => q12)) (Tropic.fork q11 18
     (Tropic.fork q11 17 (fun h => q13) fun h => q56) (Tropic.fork q11 19 (fun h => q59) fun h => q40))) (Tropic.fork q11 24 (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q60) fun h => q36) (Tropic.fork q11 23 (fun h => q61) fun h =>
     q62)) (Tropic.fork q11 26 (Tropic.fork q11 25 (fun h => q63) fun h => q17) (Tropic.fork q11 27 (fun h => q14) fun h => q64)))) }) 23 q61 37 rfl rfl
   have q376 := Tropic.spot_intro q11 ({ base := 37, env := Tropic.fork q11 13 (Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q45) (Tropic.fork q11 1 (fun h => Ej 5) fun h => Tropic.Step.cost q11 (Ej 5)))
                                           (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q48) fun h => Tropic.Step.cost q11 q48) (Tropic.fork q11 5 (fun h => q50) fun h => Tropic.Step.cost q11 q50))) (Tropic.fork q11 9 (Tropic.fork q11 7
                                           (fun h => q39) (Tropic.fork q11 8 (fun h => Tropic.Step.cost q11 q39) fun h => Ej 50)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q42) fun h => q38) (Tropic.fork q11 12 (fun h => q57)
                                           fun h => q58)))) (Tropic.fork q11 20 (Tropic.fork q11 16 (Tropic.fork q11 14 (fun h => Scale.v compileScale) (Tropic.fork q11 15 (fun h => q18) fun h => q12)) (Tropic.fork q11 18
     (Tropic.fork q11 17 (fun h => q13) fun h => q56) (Tropic.fork q11 19 (fun h => q59) fun h => q40))) (Tropic.fork q11 24 (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q60) fun h => q36) (Tropic.fork q11 23 (fun h => q61) fun h =>
     q62)) (Tropic.fork q11 26 (Tropic.fork q11 25 (fun h => q63) fun h => q17) (Tropic.fork q11 27 (fun h => q14) fun h => q64)))) }) 24 q62 37 rfl rfl
   have q377 := Tropic.Mag.ofInv _ _ _ _ q375 _ _ q376 (@Eq.refl (Hy ℝ) q62) q374
   have q378 := Tropic.Mag.ofUnit _ _ q49 _ (Tropic.Mag.negUnit _ _ _ q377)
   have q381 := fun (q379 : Tropic.Good q11 false false q62) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q373) (Tropic.Step.cmp_z _ _ _ _ q82) (@Iff.mp _ _ (@Tropic.Step.inv_good q11 q61 q62 (@Eq.refl (Hy ℝ) q62) _ _) q379)
   have q382 := Tropic.Step.prod_nz q11 q40 q62 q63 (Tropic.Op.divRow q11 q40 q61) (Tropic.Step.cmp_link _ q16 _ _ q157 q114) q381
   have q383 := Tropic.Mag.ofMul _ _ _ _ q347 _ _ q376 _ _ (@Tropic.spot_intro q11 _ 25 q63 37 rfl rfl) (Tropic.Op.divRow q11 q40 q61) q382
   have q384 := Tropic.Mag.plus _ _ _ _ q378 _ (Tropic.Mag.ofUnit _ _ q49 _ q383)
   have q387 := fun (q385 : ¬Tropic.Cmp q11 (Scale.v compileScale) q45 q17) => @Iff.mp _ (¬¬Grow (Scale.v compileScale) 1 q17) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@target_size z qi1 m p j))) (@Iff.mpr _ _ (@Iff.refl _) q385)
   have q391 := fun (q389 : Tropic.Good q11 false false q58) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q389)
   have q397 := fun (q388 : Tropic.Cmp q11 q16 q58 q45) => have q392 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q11 _ 13 q58 37 rfl rfl) _ _ q68 q388 q391 (Tropic.Mag.twoMark q11 q44) :); have q393 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q11 _ q44 _ (@Tropic.Mag.negUnit q11 _ _ (@Tropic.Mag.ofOne q11 _ _ q68))) _ q392 :); have q394 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q11 _ 13 q58 37 rfl rfl) _ q393 (@Tropic.checked q11 _ _ 37 rfl
     (@Eq.refl Bool true)) :); have q395 := (Tropic.Mag.weak _ _ _ _ _ _ q69 _ _ q68 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q46) q394 :); have q396 := (Tropic.Mag.forceOut _ _ _ _ _ _ q68 _ _ q69 q46 q47 _ q395
     (@Tropic.checked q11 _ _ 37 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q396 :)
   have q398 := Tropic.spot_intro q11 ({ base := 37, env := Tropic.fork q11 13 (Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q45) (Tropic.fork q11 1 (fun h => Ej 5) fun h => Tropic.Step.cost q11 (Ej 5)))
                                           (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q48) fun h => Tropic.Step.cost q11 q48) (Tropic.fork q11 5 (fun h => q50) fun h => Tropic.Step.cost q11 q50))) (Tropic.fork q11 9 (Tropic.fork q11 7
                                           (fun h => q39) (Tropic.fork q11 8 (fun h => Tropic.Step.cost q11 q39) fun h => Ej 50)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q42) fun h => q38) (Tropic.fork q11 12 (fun h => q57)
                                           fun h => q58)))) (Tropic.fork q11 20 (Tropic.fork q11 16 (Tropic.fork q11 14 (fun h => Scale.v compileScale) (Tropic.fork q11 15 (fun h => q18) fun h => q12)) (Tropic.fork q11 18
     (Tropic.fork q11 17 (fun h => q13) fun h => q56) (Tropic.fork q11 19 (fun h => q59) fun h => q40))) (Tropic.fork q11 24 (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q60) fun h => q36) (Tropic.fork q11 23 (fun h => q61) fun h =>
     q62)) (Tropic.fork q11 26 (Tropic.fork q11 25 (fun h => q63) fun h => q17) (Tropic.fork q11 27 (fun h => q14) fun h => q64)))) }) 13 q58 37 rfl rfl
   have q399 := Tropic.spot_intro q11 ({ base := 37, env := Tropic.fork q11 13 (Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q45) (Tropic.fork q11 1 (fun h => Ej 5) fun h => Tropic.Step.cost q11 (Ej 5)))
                                           (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q48) fun h => Tropic.Step.cost q11 q48) (Tropic.fork q11 5 (fun h => q50) fun h => Tropic.Step.cost q11 q50))) (Tropic.fork q11 9 (Tropic.fork q11 7
                                           (fun h => q39) (Tropic.fork q11 8 (fun h => Tropic.Step.cost q11 q39) fun h => Ej 50)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q42) fun h => q38) (Tropic.fork q11 12 (fun h => q57)
                                           fun h => q58)))) (Tropic.fork q11 20 (Tropic.fork q11 16 (Tropic.fork q11 14 (fun h => Scale.v compileScale) (Tropic.fork q11 15 (fun h => q18) fun h => q12)) (Tropic.fork q11 18
     (Tropic.fork q11 17 (fun h => q13) fun h => q56) (Tropic.fork q11 19 (fun h => q59) fun h => q40))) (Tropic.fork q11 24 (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q60) fun h => q36) (Tropic.fork q11 23 (fun h => q61) fun h =>
     q62)) (Tropic.fork q11 26 (Tropic.fork q11 25 (fun h => q63) fun h => q17) (Tropic.fork q11 27 (fun h => q14) fun h => q64)))) }) 14 (Scale.v compileScale) 37 rfl rfl
   have q400 := Tropic.Mag.weak _ _ _ q16 _ _ q398 _ _ q399 (Tropic.Step.cost_ub _ _ q397) q391 (Tropic.Mag.twoMark q11 q49)
   have q401 := Tropic.Mag.plus _ _ _ _ q400 _ (@Tropic.Mag.weak q11 _ q49 _ _ _ q399 q45 _ q68 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link q11 q16 q58 _ (Tropic.Step.cost_ub _ _ q397) q391) q333)
   have q402 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ q49 _ (@Tropic.Mag.negUnit q11 _ _ (@Tropic.Mag.ofOne q11 _ _ q68))) _ q401
   have q403 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q11 _ 13 q58 37 rfl rfl) _ q402 (@Tropic.checked q11 _ _ 37 rfl (@Eq.refl Bool true))
   have q404 := Tropic.Mag.weak _ _ _ _ _ _ q68 _ _ (@Tropic.spot_intro q11 _ 26 q17 37 rfl rfl) (Classical.byContradiction q387) q47 q403
   have q405 := Tropic.Mag.plus _ _ _ _ q404 _ (@Tropic.Mag.marked q11 _ q49 q48 _ q75 (@Tropic.Mag.rightMark q11 q49 _ q48 (@Tropic.Mag.rootMark q11 q49)))
   have q406 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q346 _ q352) _ (Tropic.Mag.plus _ _ _ _ q384 _ q405)
   have q407 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 _ q49 _ (@Tropic.Mag.weak q11 _ q49 q16 q48 _ q74 _ _ q75 (Tropic.Step.cost_lb q11 q48) (Tropic.Step.cmp_z _ _ _ _ q73) (Tropic.Mag.twoMark q11 q49)) _
     (@Tropic.Mag.weak q11 _ q49 q16 q17 _ (@Tropic.spot_intro q11 _ 26 q17 37 rfl rfl) q18 _ q341 (Classical.byContradiction q30) q33 (Tropic.Mag.twoMark q11 q49))) _ (@Tropic.Mag.plus q11 _ q49 _ (@Tropic.Mag.weak q11 _ q49 q16 q59 _
     (@Tropic.spot_intro q11 _ 19 q59 37 rfl rfl) q60 _ q348 (Classical.byContradiction q213) q216 (Tropic.Mag.twoMark q11 q49)) _ (@Tropic.Mag.weak q11 _ q49 q16 q36 _ q349 q12 _ q342 q252 q253 (Tropic.Mag.twoMark q11 q49)))
   have q415 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q56 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
   have q416 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q162 q415
   have q422 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q202) (Tropic.Step.cmp_z _ _ _ _ q73)
   have q423 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ q52 _ (Tropic.Mag.negUnit _ _ _ q344)) _ (@Tropic.Mag.ofUnit q11 _ q52 _ (@Tropic.Mag.ofInv q11 _ q56 _ (@Tropic.spot_intro q11 _ 18 q56 37 rfl rfl) q59 _
     (@Tropic.spot_intro q11 _ 19 q59 37 rfl rfl) rfl q422))
   have q424 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ q52 _ (@Tropic.Mag.ofOne q11 _ _ q68)) _ q423
   have q425 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q11 _ q52 q16 q58 _ q398 _ _ q399 (Tropic.Step.cost_ub _ _ q397) q391 (Tropic.Mag.twoMark q11 q52)) _ (@Tropic.Mag.weak q11 _ q52 _ _ _ q399 q45 _ q68 (@And.left _ _ (@EjS_cmp _))
     (@Tropic.Step.cmp_link q11 q16 q58 _ (Tropic.Step.cost_ub _ _ q397) q391) q55)
   have q426 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ q52 _ (@Tropic.Mag.negUnit q11 _ _ (@Tropic.Mag.ofOne q11 _ _ q68))) _ q425
   have q427 := Tropic.Mag.forceMark _ _ _ _ _ q398 _ q426 (@Tropic.checked q11 _ _ 37 rfl (@Eq.refl Bool true))
   have q428 := Tropic.Mag.weak _ _ _ _ _ _ q68 _ _ (@Tropic.spot_intro q11 _ 26 q17 37 rfl rfl) (Classical.byContradiction q387) q47 q427
   have q429 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ q52 _ q383) _ q428
   have q430 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 _ q52 _ (@Tropic.Mag.ofUnit q11 _ q52 _ (Tropic.Mag.negUnit _ _ _ q350)) _ (@Tropic.Mag.ofUnit q11 _ q52 _ (Tropic.Mag.negUnit _ _ _ q377))) _ q429
   have q431 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 _ q52 _ (@Tropic.Mag.strong q11 _ q52 q48 q45 _ q68 q50 _ q83 q82 q47) _ (@Tropic.Mag.weak q11 _ q52 q16 q17 _ (@Tropic.spot_intro q11 _ 26 q17 37 rfl rfl) q18 _ q341
     (Classical.byContradiction q30) q33 (Tropic.Mag.twoMark q11 q52))) _ (@Tropic.Mag.plus q11 _ q52 _ (@Tropic.Mag.weak q11 _ q52 q16 q59 _ (@Tropic.spot_intro q11 _ 19 q59 37 rfl rfl) q60 _ q348 (Classical.byContradiction q213) q216
     (Tropic.Mag.twoMark q11 q52)) _ (@Tropic.Mag.weak q11 _ q52 q16 q36 _ q349 q12 _ q342 q252 q253 (Tropic.Mag.twoMark q11 q52)))
   have q439 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q40 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q62 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q11)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q440 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q276
   have q441 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q40 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q62 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q11)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q442 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q441 q440
   have q443 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q276 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 6, 0⟩) q263)
   have q444 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q442 q443
   have q445 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q276 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 6, 0⟩) q263)) q271
   have q446 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q444 q445
   have q447 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q14 q63) q306 q329 q446
   have q448 := Tropic.Op.leSub q11 q14 q63
   have q449 := Iff.mp (@RTrop.le _ _ _) k
   have q450 := (Iff.mp q448 (by exact_mod_cast q449) : (Tropic.Good q11 true true (Tropic.Op.sub q11 q14 q63)))
   have q451 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q441 q270 q128
   have q452 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q451 q303 q128
   have q453 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q4) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q454 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q452 q453 q128
   have q455 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q14 _ _ _ q447 q450) q454
   have q456 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q5) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q11))))
   have q457 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q441 q456
   have q458 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q5) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q11)))) q298
   have q459 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q457 q458
   have q460 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q5)
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) q298) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q4) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q11))))
   have q461 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q459 q460
   have q463 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q263 (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
   have q464 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q5) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q465 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q464 q463 q128
   have q466 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q4) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q467 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q465 q466 q128
   have q469 := fun (q1 : ¬q6 ≤ 10 * q8 * Slip.width y) => have q284 := (fun (q282 : ¬Tropic.Good q11 true false (Tropic.Op.sub q11 q268 q13)) => q1 (@Iff.mpr _ _ (@RTrop.le _ q6 _) (@Iff.mpr _ _ (@Tropic.Op.leSub q11 q268 q13)
     (@Tropic.Step.sign_cover q11 _ q282))) :); have q285 := (Tropic.X.D.good _ _ q13 _ _ _ q281 (Classical.byContradiction q284) :); have q325 := (fun (q9 : ¬Tropic.Promo q11 true q13 q14) => have q314 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
     (Tropic.X.D.lack q11 q13 true q14 q302 q306 q9) q313 :); have q322 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q285 q295) q314 q321 :); have q323 := (Tropic.Step.sign_zero _ _ q262
     (Tropic.X.D.doneNeg _ _ _ _ _ q322 q267 q275) :); (Tropic.Step.prod_nz q11 q18 q12 q13 rfl q34 (Tropic.Step.cmp_link _ q16 _ _ q252 q253) q323 :) :); have q437 := (fun (q330 : Tropic.Cmp q11 q16 q14 q63) =>
     have q408 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q11 _ q49 q16 q13 _ q343 q14 _ (@Tropic.spot_intro q11 _ 27 q14 37 rfl rfl) (@Tropic.Step.promo_cmp q11 q13 q14 _ (Classical.byContradiction q325)) q340
     (Tropic.Mag.twoMark q11 q49)) _ (@Tropic.Mag.weak q11 _ q49 q16 q14 _ (@Tropic.spot_intro q11 _ 27 q14 37 rfl rfl) q63 _ (@Tropic.spot_intro q11 _ 25 q63 37 rfl rfl) q330 (@Tropic.Step.cmp_link q11 q16 q13 q14
     (@Tropic.Step.promo_cmp q11 q13 q14 _ (Classical.byContradiction q325)) q340) (Tropic.Mag.twoMark q11 q49)) :); have q413 := (fun (q332 : Tropic.Cmp q11 q16 q56 q48) => have q409 := (Tropic.Mag.plus _ _ _ _ q408 _
     (@Tropic.Mag.plus q11 _ q49 _ (@Tropic.Mag.weak q11 _ q49 q16 q50 _ q83 q61 _ q375 (Classical.byContradiction q373) (Tropic.Step.cmp_z _ _ _ _ q82) (Tropic.Mag.twoMark q11 q49)) _ (@Tropic.Mag.weak q11 _ q49 q16 q56 _
     (@Tropic.spot_intro q11 _ 18 q56 37 rfl rfl) q48 _ q74 q332 (@Tropic.Step.cmp_link q11 q16 q48 q56 (Classical.byContradiction q202) (Tropic.Step.cmp_z _ _ _ _ q73)) (Tropic.Mag.twoMark q11 q49))) :);
     have q410 := (Tropic.Mag.plus _ _ _ _ q406 _ (Tropic.Mag.plus _ _ _ _ q407 _ q409) :); have q411 := (Tropic.Mag.forceOut _ _ _ _ _ _ q68 _ _ q83 q82 q47 _ q410 (@Tropic.checked q11 _ _ 37 rfl (@Eq.refl Bool true)) :);
     have q412 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q336 q339) q411 :); (Tropic.Mag.finish _ _ q412 :) :); have q414 := (Tropic.X.D.small q11 true q56 true q48 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11)
     (⟨1, 0, 0⟩) q161) (Tropic.X.NF.atom q11 q48) q413 :); have q420 := (fun (q331 : ¬Tropic.Promo q11 false q56 q57) => have q417 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q414 q171)
     (Tropic.X.D.lack _ _ _ _ _ q192 q331) q416 :); have q418 := (Tropic.X.D.doneNeg _ _ _ _ _ q417 (Tropic.X.NF.atom q11 q56) q189 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q225) q418 :) :);
     have q421 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q420) :); have q432 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q11 _ q52 q16 q13 _ q343 q14 _ (@Tropic.spot_intro q11 _ 27 q14 37 rfl rfl)
     (@Tropic.Step.promo_cmp q11 q13 q14 _ (Classical.byContradiction q325)) q340 (Tropic.Mag.twoMark q11 q52)) _ (@Tropic.Mag.weak q11 _ q52 q16 q14 _ (@Tropic.spot_intro q11 _ 27 q14 37 rfl rfl) q63 _
     (@Tropic.spot_intro q11 _ 25 q63 37 rfl rfl) q330 (@Tropic.Step.cmp_link q11 q16 q13 q14 (@Tropic.Step.promo_cmp q11 q13 q14 _ (Classical.byContradiction q325)) q340) (Tropic.Mag.twoMark q11 q52)) :);
     have q433 := (Tropic.Mag.plus _ _ _ _ q432 _ (@Tropic.Mag.plus q11 _ q52 _ (@Tropic.Mag.weak q11 _ q52 q16 q50 _ q83 q61 _ q375 (Classical.byContradiction q373) (Tropic.Step.cmp_z _ _ _ _ q82) (Tropic.Mag.twoMark q11 q52)) _
     (@Tropic.Mag.weak q11 _ q52 q16 q56 _ (@Tropic.spot_intro q11 _ 18 q56 37 rfl rfl) q57 _ (@Tropic.spot_intro q11 _ 12 q57 37 rfl rfl) q421 q422 (Tropic.Mag.twoMark q11 q52))) :); have q434 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q424 _ q430) _ (Tropic.Mag.plus _ _ _ _ q431 _ q433) :); have q435 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 _ 12 q57 37 rfl rfl) _ _ q68 q183 (Tropic.Step.cmp_link _ q16 _ _ q421 q422) _ q434
     (@Tropic.checked q11 _ _ 37 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q106 q435) :) :); have q438 := (Tropic.X.D.small q11 true q14 true q63 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11)
     (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q40 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q62 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))) q329 q437 :);
     have q462 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q438 q439) q455 q461 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q325) (Tropic.X.D.doneNeg _ _ _ _ _ q462 q306 q467) :)
   exact Classical.byContradiction q469)
