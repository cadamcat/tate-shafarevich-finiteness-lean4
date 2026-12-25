-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Desk.Pair
public import OAI.NumberTheory.EllipticRank.Flux.Charge
public import OAI.NumberTheory.EllipticRank.Ambient.Pool

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] Knobs.prod Knobs.pi

open FQ Flux

private theorem probe_floor {z : Input} {m : Mill z} {V Z : m.C.Obj}
    {I K : NSA.Obj.{0}} [z.G.Small I] [z.G.Small K] (t : Z ⟶ₕ V.pow K) :
    probe (I := I) t ⊥ = t.ker.pow I := by
  rw [probe, Obj.Sub.pow, Obj.Sub.pi_bot, tubePow, Hom.preimage_comp, Obj.Iso.preimage_eq,
    Hom.image_bot, Hom.preimage_bot, Hom.pow_ker]

namespace Roost
variable (z : Roost) {c : Quote} {f : z.M.Cart}
attribute [local implicit_reducible] Params.ports Params.loft Params.basic Params.bigger Params.cuff

abbrev high := (z.fuel .high).toMill
abbrev mid := (z.fuel .mid).toMill

/-- Total object, in the high system. -/
abbrev total := (z.H.V 1).pow Chorus

/-- Tube in high solo. -/
abbrev duct (c) (f : z.H.Cart) : z.H.Load c ⟶ₕ (z.H.V 1).pow z.K :=
  z.upper.tube c f

/-- Charge of probing a total cut via a tube (height of preimage after powering). -/
abbrev toll (c) (f : z.H.Cart) (Y : z.total.Sub) :=
  charge z.high (probe (z.duct c f) Y)

@[simp] theorem card_chorus : (hcard Chorus : ℝˢ) = Ej 12 := by
  unfold Ej Chorus; simp

theorem toll_floor (h : z.M.Client c) (f) :
    z.toll c f ⊥ = z.H.G.res (Ej 12) * z.H.costCart c f ⊥ := by
  rw [toll, probe_floor, charge_pow, card_chorus]
  exact congrArg (_ * ·) (z.upper.probe_zero (z.upstairs h) f)

/-- Transfer total cuts to middle chorus unit tape. -/
abbrev enter (Y : z.total.Sub) : (z.M.V 1).Sub := z.line.send Y

/-- Toll matches middle charge for transferred cut. -/
theorem toll_corr (h : z.M.Client c) (hf : z.M.Filled c f) (Y) :
    (z.toll c f Y).val =ₐ[z.M.G.v]
      (charge z.mid ((z.lit.tube c f).preimage ((z.enter Y).pow z.K))).val := by
  have e := (z.loadRel h).send_probe z.line (z.duct c f) Y
  have t := z.runs_tube h hf
  unfold Relay.Runs at t
  rw [t] at e
  rw [enter, ←e]
  exact (z.loadRel h).ht_send _

theorem toll_cash (h : z.M.Client c) (hf : z.M.Filled c f) :
    (z.toll c f ⊥).val =ₐ[z.M.G.v] (z.M.costCart c f ⊥).val := by
  have a := z.toll_corr h hf ⊥
  rw [enter,Relay.send_bot, Obj.Sub.pow, Obj.Sub.pi_bot, Hom.preimage_bot] at a
  rw [← z.lit.probe_zero h f]
  exact a

/-- High-solo bottom bill scales to middle-chorus bottom bill (through middle precision). -/
theorem transfer_cash (h : z.M.Client c) (hf : z.M.Filled c f) :
    Ej 12 * (z.H.costCart c f ⊥).val =ₐ[z.M.G.v] (z.M.costCart c f ⊥).val := by
  have a := z.toll_cash h hf
  rw [z.toll_floor h f,Scale.R.val_mul] at a
  have b : Ej 12 * (z.H.costCart c f ⊥).val =ₐ[z.M.G.v]
      (z.H.G.res (Ej 12)).val * (z.H.costCart c f ⊥).val := by
    change _ - _ ≺ₐ[_] 1
    rw [←sub_mul]; (set_option backward.isDefEq.respectTransparency false in
                    let q2 := (M z).toSettings
                    let q3 := Scale.v q2.G
                    let q4 := (H z).G
                    let q5 := Ej 12 - Scale.R.val (Scale.res q4 (Ej 12))
                    let q6 := Plates.costCart (H z) c f ⊥
                    let q7 := q5 * Scale.R.val q6
                    have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                    let q11 := Q 300000000
                    have q13 := fun (q8 : Tropic.Good q10 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q10 true true q11) (Tropic.Op.ltNot q10 (Tropic.Step.zero q10) q11) (@And.left _ _ (@Q_large _))
                      (Tropic.Step.of_zero q10 q11 true q8)
                    let q14 := Tropic.Step.one q10
                    have q15 := Tropic.Step.cmp_link q10 (Scale.v q2.r) q11 q14 (@And.right _ _ (@QS_cmp _)) q13
                    have q16 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 17) 50 rfl)
                    have q17 := @Iff.mp _ (¬Tropic.Cmp q10 (Ej 17) (Ej 50) q14) (@Iff.refl _) q16
                    let q18 := Tropic.Step.two q10
                    let q19 := Scale.v q4
                    have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    have q21 := @Iff.mp _ (¬Tropic.Cmp q10 q18 q19 q14) (Iff.refl (¬Grow 2 (Scale.v (H z).sharp) 1)) (And.left (Settings.on_sharp ((H z).toSettings)))
                    let q22 := Scale.v (EjS 50)
                    let q23 := Tropic.Step.cost q10 q22
                    let q24 : (Tropic.Basis q10) := { base := 11, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => Tropic.Step.cost q10 q3) fun h => q14) (Tropic.fork q10 2 (fun h => q3) fun h =>
                                                        Scale.v (EjS 17))) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => q23) fun h => Tropic.Step.cost q10 q19) (Tropic.fork q10 6 (fun h => q19) (Tropic.fork q10 7 (fun h => q22) fun h =>
                                                        Ej 50)))) (Tropic.fork q10 12 (Tropic.fork q10 10 (Tropic.fork q10 9 (fun h => q5) fun h => Scale.R.val q6) (Tropic.fork q10 11 (fun h => q7) fun h => Tropic.Op.sub q10 q3 (Scale.v
                      (EjS 17)))) (Tropic.fork q10 14 (Tropic.fork q10 13 (fun h => Tropic.Op.sub q10 q19 q22) fun h => Ej 12) (Tropic.fork q10 15 (fun h => Tropic.Step.cost q10 (Ej 12)) (Tropic.fork q10 16 (fun h => Ej 17) fun h =>
                      Tropic.Step.cost q10 (Ej 17))))) }
                    have q25 := Tropic.spot_intro q10 q24 5 (Tropic.Step.cost q10 q19) 11 rfl rfl
                    have q26 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 (Ej 17) q19)
                    have q27 := Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q10 q24 6 q19 11 rfl rfl) _ _ q25 (Tropic.Step.cost_lb q10 q19) (Tropic.Step.cmp_z _ _ _ _ q21) q26
                    have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 _ _ _ _ (@Tropic.spot_intro q10 _ 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ _ (@Tropic.Mag.rootMark q10 _))) _ q27
                    have q30 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q24 1 q14 11 rfl rfl)
                    have q31 := Tropic.Mag.ofUnit _ _ (Ej 17) _ (Tropic.Mag.negUnit _ _ _ q30)
                    have q34 := fun (q32 : Tropic.Good q10 false false q23) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q32)
                    have q39 := fun (q29 : Tropic.Cmp q10 q18 q23 q14) => have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q24 4 q23 11 rfl rfl) _ _ (Tropic.spot_intro q10 q24 1 q14 11 rfl rfl) q29 q34 (Tropic.Mag.twoMark q10
                      (Ej 17)) :); have q36 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q24 4 q23 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q31 _ q35) (@Tropic.checked q10 q24 _ 11 rfl rfl) :);
                      have q37 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q24 8 (Ej 50) 11 rfl rfl) _ _ (Tropic.spot_intro q10 q24 1 q14 11 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q17) q36 :);
                      have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q24 1 q14 11 rfl rfl) _ _ (Tropic.spot_intro q10 q24 8 (Ej 50) 11 rfl rfl) q17 q15 _ q37 (@Tropic.checked q10 q24 _ 11 rfl rfl) :);
                      (Tropic.Mag.finish _ _ q38 :)
                    have q40 := Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q10 q24 4 q23 11 rfl rfl) _ _ (Tropic.spot_intro q10 q24 7 q22 11 rfl rfl) (Tropic.Step.cost_ub _ _ q39) q34 q26
                    have q42 := Tropic.Lin.ofZero _ _ false q22 _ (@Tropic.Lin.rzNeg q10 q24 _ (@Tropic.Lin.radd q10 q24 _ _ (@Tropic.spot_intro q10 q24 13 _ 11 rfl rfl) q22 _ (Tropic.spot_intro q10 q24 7 q22 11 rfl rfl) q19 _
                      (Tropic.spot_intro q10 q24 6 q19 11 rfl rfl) (@Tropic.Op.subRow q10 q19 q22)))
                    have q44 := Tropic.spot_intro q10 q24 13 (Tropic.Op.sub q10 q19 q22) 11 rfl rfl
                    have q45 := @Iff.mp _ (Tropic.Good q10 false false (Tropic.Op.sub q10 q19 q22)) (Tropic.Op.eqSub q10 q19 q22) rfl
                    have q52 := fun (q47 : ¬Tropic.Cmp q10 q18 q19 q22) => have q48 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q24 7 q22 11 rfl rfl) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 11 7))) q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13))) (Tropic.Lin.ofGood _ _ false q19 true _ _ q44 q45) :); have q50 := (Tropic.Lin.plus _ _ _ _ _
                      (@Tropic.Lin.ofZero q10 q24 _ q19 _ (@Tropic.Lin.radd q10 q24 _ _ q44 q22 _ (Tropic.spot_intro q10 q24 7 q22 11 rfl rfl) q19 _ (Tropic.spot_intro q10 q24 6 q19 11 rfl rfl) (@Tropic.Op.subRow q10 q19 q22))) _ q49 :);
                      (Tropic.Lin.finish q10 q24 false q19 true (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.spot_intro q10 q24 6 q19 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 13))
                         (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 11 13))))) q50 0 (@Tropic.checked q10 q24 _ 11 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q21) :)
                    have q53 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) (Tropic.Step.cmp_z _ _ _ _ q21)
                    have q55 := fun (q41 : ¬Tropic.Cmp q10 q18 q22 q19) => have q43 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q24 6 q19 11 rfl rfl) q41 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 11 6))) q43 (Tropic.Pack.spot (Nat.pow 11 13)) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q44 q45) :);
                      (Tropic.Lin.finish q10 q24 false q22 true (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.spot_intro q10 q24 7 q22 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 11 13)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.spot (Nat.pow 11 13))))
                         (Tropic.Lin.plus _ _ _ _ _ q42 _ q46) 0 (@Tropic.checked q10 q24 _ 11 rfl rfl) q53 :)
                    have q56 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q24 7 q22 11 rfl rfl) _ _ (Tropic.spot_intro q10 q24 6 q19 11 rfl rfl) (Classical.byContradiction q55) q53 q26
                    have q57 := Tropic.Mag.plus _ _ _ _ q28 _ (Tropic.Mag.plus _ _ _ _ q40 _ q56)
                    have q58 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q10 _ 4 _ 11 rfl rfl) _ q57 (@Tropic.checked q10 q24 _ 11 rfl rfl)
                    have q59 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q24 8 (Ej 50) 11 rfl rfl) _ _ (Tropic.spot_intro q10 q24 1 q14 11 rfl rfl) (And.right (EjS_cmp 50)) (Tropic.Step.cmp_z _ _ _ _ q17) q58
                    have q60 := Tropic.checked q10 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) 11 rfl rfl
                    have q61 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q24 1 q14 11 rfl rfl) _ _ (Tropic.spot_intro q10 q24 8 (Ej 50) 11 rfl rfl) q17 q15 _ q59 q60
                    have q63 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Ej 17) q19) (Ej 12))
                    have q64 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q63)
                    have q65 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q25 q64) _ (@Tropic.Mag.weak q10 q24 _ q18 q19 _ (Tropic.spot_intro q10 q24 6 q19 11 rfl rfl) _ _ q25 (Tropic.Step.cost_lb q10 q19)
                      (Tropic.Step.cmp_z _ _ _ _ q21) (@Tropic.Mag.twoMark q10 _))
                    have q66 := Tropic.Mag.plus _ _ _ _ q65 _ (@Tropic.Mag.plus q10 q24 _ _ (@Tropic.Mag.weak q10 q24 _ q18 q23 _ (Tropic.spot_intro q10 q24 4 q23 11 rfl rfl) q22 _ (Tropic.spot_intro q10 q24 7 q22 11 rfl rfl)
                      (Tropic.Step.cost_ub _ _ q39) q34 (@Tropic.Mag.twoMark q10 _)) _ (@Tropic.Mag.weak q10 q24 _ q18 q22 _ (Tropic.spot_intro q10 q24 7 q22 11 rfl rfl) q19 _ (Tropic.spot_intro q10 q24 6 q19 11 rfl rfl)
                      (Classical.byContradiction q55) q53 (@Tropic.Mag.twoMark q10 _)))
                    have q67 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q24 4 q23 11 rfl rfl) _ q66 (@Tropic.checked q10 q24 _ 11 rfl rfl)
                    have q68 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q24 8 (Ej 50) 11 rfl rfl) _ _ (Tropic.spot_intro q10 q24 1 q14 11 rfl rfl) (And.right (EjS_cmp 50)) (Tropic.Step.cmp_z _ _ _ _ q17) q67
                    have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q24 1 q14 11 rfl rfl) _ _ (Tropic.spot_intro q10 q24 8 (Ej 50) 11 rfl rfl) q17 q15 _ q68 q60
                    have q70 := Tropic.spot_intro q10 q24 15 (Tropic.Step.cost q10 (Ej 12)) 11 rfl rfl
                    have q71 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 12 rfl)
                    have q72 := @Iff.mp _ (¬Tropic.Cmp q10 (Ej 0) (Ej 12) q14) (@Iff.refl _) q71
                    have q73 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Ej 17) q19) (Ej 12))
                    have q74 := Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q10 q24 14 (Ej 12) 11 rfl rfl) _ _ q70 (Tropic.Step.cost_lb q10 (Ej 12)) (Tropic.Step.cmp_z _ _ _ _ q72) q73
                    have q75 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 q24 _ _ _ (@Tropic.spot_intro q10 q24 15 _ 11 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ _ q63)) _ q74
                    have q76 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q24 _ _ q30) _ q75
                    have q78 := Tropic.spot_intro q10 q24 17 (Tropic.Step.cost q10 (Ej 17)) 11 rfl rfl
                    have q79 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 12) 17 rfl)
                    have q80 := @Iff.mp _ (¬Tropic.Cmp q10 (Ej 12) (Ej 17) q14) (@Iff.refl _) q79
                    have q81 := Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q10 q24 16 (Ej 17) 11 rfl rfl) _ _ q78 (Tropic.Step.cost_lb q10 (Ej 17)) (Tropic.Step.cmp_z _ _ _ _ q80) q73
                    have q82 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 q24 _ _ _ (@Tropic.spot_intro q10 q24 17 _ 11 rfl rfl) (@Tropic.Mag.leftMark q10 _ _ q19 (Tropic.Mag.leftMark _ _ _ _ q63))) _ q81
                    have q83 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q24 _ _ q30) _ q82
                    have q84 := Tropic.checked q10 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 17))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 16))))))) 11 rfl rfl
                    have q85 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q24 1 q14 11 rfl rfl) _ _ (Tropic.spot_intro q10 q24 16 (Ej 17) 11 rfl rfl) q80 q15 _ q83 q84
                    have q87 := fun (q62 : ¬Tropic.Cmp q10 q19 (Ej 12) q14) => have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q24 1 q14 11 rfl rfl) _ _ (Tropic.spot_intro q10 q24 14 (Ej 12) 11 rfl rfl) q62 q15 _ q76
                      (@Tropic.checked q10 q24 _ 11 rfl rfl) :); have q86 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q69 q77) q85 :); (Tropic.Mag.finish _ _ q86 :)
                    have q88 := Tropic.Op.impApp _ _ (@Scale.res_approx q4 (Ej 12)) (Classical.byContradiction q87)
                    have q89 := @Iff.mp _ (¬Tropic.Cmp q10 q19 q14 q5) (@Iff.refl _) q88
                    have q96 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q10 (Ej 17) q19) _ (Tropic.Mag.negUnit _ _ _ q30)
                    have q97 := Tropic.spot_intro q10 q24 10 (Scale.R.val q6) 11 rfl rfl
                    have q102 := Tropic.Mag.ofUnit _ _ q18 _ (Tropic.Mag.negUnit _ _ _ q30)
                    have q103 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                    have q104 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q2.h) q3 q14) (@Iff.refl _) (And.right (And.right q103))
                    have q105 := Tropic.Step.cmp_link _ q18 _ _ (Tropic.Step.cost_lb q10 q3) (Tropic.Step.cmp_z _ _ _ _ q104)
                    have q111 := @Iff.mp _ (¬Tropic.Cmp q10 q18 q3 q14) (@Iff.refl _) (@And.left _ _ (@Settings.on_sharp q2))
                    have q112 := Tropic.checked q10 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))) 11 rfl rfl
                    have q114 := fun (q101 : Tropic.Cmp q10 q18 (Tropic.Step.cost q10 q3) q14) => have q106 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q10 q24 0 _ 11 rfl rfl) _ _
                      (Tropic.spot_intro q10 q24 1 q14 11 rfl rfl) q101 q105 (Tropic.Mag.rootMark q10 q18) :); have q107 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q10 q24 0 _ 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q102 _ q106)
                      (@Tropic.checked q10 q24 _ 11 rfl rfl) :); have q108 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q24 0 _ 11 rfl rfl) q107 :); have q109 := (Tropic.Mag.plus _ _ _ _ q108 _
                      (@Tropic.Mag.weak q10 q24 q18 q18 q3 _ (Tropic.spot_intro q10 q24 2 q3 11 rfl rfl) _ _ (@Tropic.spot_intro q10 q24 0 _ 11 rfl rfl) (Tropic.Step.cost_lb q10 q3) (Tropic.Step.cmp_z _ _ _ _ q104)
                      (Tropic.Mag.rootMark q10 q18)) :); have q110 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q30) _ q109 :); have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q24 1 q14 11 rfl rfl) _ _
                      (Tropic.spot_intro q10 q24 2 q3 11 rfl rfl) q111 q15 _ q110 q112 :); (Tropic.Mag.finish _ _ q113 :)
                    have q115 := Tropic.Mag.weak _ _ _ q18 _ _ (@Tropic.spot_intro q10 q24 0 _ 11 rfl rfl) _ _ (Tropic.spot_intro q10 q24 2 q3 11 rfl rfl) (Tropic.Step.cost_ub _ _ q114) q105 q26
                    have q116 := Tropic.spot_intro q10 q24 3 (Scale.v (EjS 17)) 11 rfl rfl
                    have q119 := Tropic.Lin.ofGood _ _ false q3 true _ _ (@Tropic.spot_intro q10 q24 12 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q3 _) rfl)
                    have q123 := fun (q117 : ¬Tropic.Cmp q10 q18 q3 (Scale.v (EjS 17))) => have q118 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q116 q117 :); have q120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 11 3))) q118 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12))) q119 :); have q121 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q24 _ q3 _ (@Tropic.Lin.radd q10 q24 _ _
                      (@Tropic.spot_intro q10 q24 12 _ 11 rfl rfl) _ _ q116 q3 _ (Tropic.spot_intro q10 q24 2 q3 11 rfl rfl) (@Tropic.Op.subRow q10 q3 _))) _ q120 :);
                      (Tropic.Lin.finish q10 q24 false q3 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q10 q24 2 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 12))
                         (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 11 12))))) q121 0 (@Tropic.checked q10 q24 _ 11 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q104) :)
                    have q124 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q123) (Tropic.Step.cmp_z _ _ _ _ q104)
                    have q125 := Tropic.Mag.weak _ _ _ _ _ _ q116 _ _ (Tropic.spot_intro q10 q24 1 q14 11 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q124 (@Tropic.Mag.leftMark q10 _ _ q19 (@Tropic.Mag.rootMark q10 _))
                    have q126 := Tropic.Mag.plus _ _ _ _ q125 _ (@Tropic.Mag.weak q10 q24 _ q18 q3 _ (Tropic.spot_intro q10 q24 2 q3 11 rfl rfl) _ _ q116 (Classical.byContradiction q123) (Tropic.Step.cmp_z _ _ _ _ q104) q26)
                    have q127 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q96 _ q115) _ q126
                    have q128 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q10 q24 0 _ 11 rfl rfl) _ q127 (@Tropic.checked q10 q24 _ 11 rfl rfl)
                    have q130 := @Scale.R.mod ((Playhouse.input z.toPlayhouse View.high).G) q6
                    have q135 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 (Ej 17) q19)
                    have q140 := fun (q1 : ¬Much q3 q7 1) => have q92 := (fun (q91 : ¬Tropic.Cmp q10 q3 q14 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q91) :); have q95 := (fun (q90 : Tropic.Good q10 false false q5) =>
                      have q93 := (Tropic.Step.prod_left q10 q5 (Scale.R.val q6) q7 rfl q90 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q92) q15 q93 :) :); have q98 := (Tropic.Step.cmp_link _ _ _ _
                      (Classical.byContradiction q92) q15 :); have q99 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q24 9 q5 11 rfl rfl) _ _ q97 _ _ (Tropic.spot_intro q10 q24 11 q7 11 rfl rfl) rfl q98 :);
                      have q100 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q10 (Ej 17) q19) _ q99 :); have q129 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q24 1 q14 11 rfl rfl) _ _ (Tropic.spot_intro q10 q24 11 q7 11 rfl rfl)
                      (Classical.byContradiction q92) q15 q128 :); have q134 := (fun (q131 : Tropic.Good q10 false false (Scale.R.val q6)) => have q132 := (Tropic.Step.prod_right q10 q5 (Scale.R.val q6) q7 rfl q131 :);
                      (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q92) q15 q132 :) :); have q136 := (Tropic.Mag.weak _ _ _ _ _ _ q97 _ _ (Tropic.spot_intro q10 q24 1 q14 11 rfl rfl) q130 q134
                      (Tropic.Mag.rightMark _ _ _ _ q135) :); have q137 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q96 _ q100) _ (Tropic.Mag.plus _ _ _ _ q129 _ q136) :); have q138 := (Tropic.Mag.forceOut _ _ _ _ _ _
                      (Tropic.spot_intro q10 q24 9 q5 11 rfl rfl) _ _ (Tropic.spot_intro q10 q24 1 q14 11 rfl rfl) q89 q95 _ q137 (@Tropic.checked q10 q24 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q61 q138) :)
                    exact Classical.byContradiction q140)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := (M z).toSettings
   let q3 := Scale.v q2.G
   let q4 := Plates.costCart (H z) c f ⊥
   let q5 := Ej 12 * Scale.R.val q4
   let q6 := Scale.R.val (Plates.costCart (M z) c f ⊥)
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Tropic.Step.two q9
   let q11 := q5 - q6
   let q12 := Scale.res (H z).G (Ej 12)
   let q13 := Tropic.Step.one q9
   have q14 := Tropic.spot_intro q9 ({ base := 13, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q5 - Scale.R.val q12 * Scale.R.val q4) (Tropic.fork q9 1 (fun h => q13) fun h => q11)) (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => q6)
     fun h => q5) (Tropic.fork q9 5 (fun h => Scale.R.val q12 * Scale.R.val q4 - q6) fun h => Scale.R.val q12 * Scale.R.val q4)) }) 5 (Scale.R.val q12 * Scale.R.val q4 - q6) 13 rfl rfl
   have q15 := Tropic.spot_intro q9 ({ base := 13, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q5 - Scale.R.val q12 * Scale.R.val q4) (Tropic.fork q9 1 (fun h => q13) fun h => q11)) (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => q6)
     fun h => q5) (Tropic.fork q9 5 (fun h => Scale.R.val q12 * Scale.R.val q4 - q6) fun h => Scale.R.val q12 * Scale.R.val q4)) }) 3 q6 13 rfl rfl
   have q16 := Tropic.spot_intro q9 ({ base := 13, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q5 - Scale.R.val q12 * Scale.R.val q4) (Tropic.fork q9 1 (fun h => q13) fun h => q11)) (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => q6)
     fun h => q5) (Tropic.fork q9 5 (fun h => Scale.R.val q12 * Scale.R.val q4 - q6) fun h => Scale.R.val q12 * Scale.R.val q4)) }) 6 (Scale.R.val q12 * Scale.R.val q4) 13 rfl rfl
   have q17 := Tropic.Op.subRow q9 (Scale.R.val q12 * Scale.R.val q4) q6
   have q18 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ q16 q17)
   have q19 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q9 _ _ _ (@Tropic.spot_intro q9 _ 0 _ 13 rfl rfl) _ _ q16 q5 _ (@Tropic.spot_intro q9 _ 4 q5 13 rfl rfl) (@Tropic.Op.subRow q9 q5 _))
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 _ q11 _ (@Tropic.spot_intro q9 _ 2 q11 13 rfl rfl) q6 _ (@Tropic.spot_intro q9 _ 3 q6 13 rfl rfl) q5 _ (@Tropic.spot_intro q9 _ 4 q5 13 rfl rfl) (@Tropic.Op.subRow q9 q5 q6)) _
     (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
   let q25 := Q 300000000
   have q27 := fun (q24 : Tropic.Good q9 false false q25) => @Iff.mp (0 < q25) (¬Tropic.Good q9 true true q25) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q25) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q9 q25 true q24)
   have q28 := Tropic.Step.cmp_link q9 (Scale.v q2.r) q25 q13 (@And.right _ _ (@QS_cmp _)) q27
   have q32 := Tropic.spot_intro q9 ({ base := 13, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q5 - Scale.R.val q12 * Scale.R.val q4) (Tropic.fork q9 1 (fun h => q13) fun h => q11)) (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => q6)
     fun h => q5) (Tropic.fork q9 5 (fun h => Scale.R.val q12 * Scale.R.val q4 - q6) fun h => Scale.R.val q12 * Scale.R.val q4)) }) 0 (q5 - Scale.R.val q12 * Scale.R.val q4) 13 rfl rfl
   have q38 := Tropic.spot_intro q9 ({ base := 13, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q5 - Scale.R.val q12 * Scale.R.val q4) (Tropic.fork q9 1 (fun h => q13) fun h => q11)) (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => q6)
     fun h => q5) (Tropic.fork q9 5 (fun h => Scale.R.val q12 * Scale.R.val q4 - q6) fun h => Scale.R.val q12 * Scale.R.val q4)) }) 1 q13 13 rfl rfl
   have q39 := @Iff.mp _ (¬Tropic.Cmp q9 q3 q13 (q5 - Scale.R.val q12 * Scale.R.val q4)) (@Iff.refl _) b
   have q41 := Tropic.checked q9 ({ base := 13, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q5 - Scale.R.val q12 * Scale.R.val q4) (Tropic.fork q9 1 (fun h => q13) fun h => q11)) (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => q6)
     fun h => q5) (Tropic.fork q9 5 (fun h => Scale.R.val q12 * Scale.R.val q4 - q6) fun h => Scale.R.val q12 * Scale.R.val q4)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 2)))))) 13 rfl rfl
   have q43 := fun (q1 : ¬AlmostEq q3 q5 q6) => have q23 := (fun (q22 : ¬Tropic.Cmp q9 q3 q13 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q22) :); have q29 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q28 :); have q31 := (fun
     (q21 : Tropic.Cmp q9 q10 q11 (Scale.R.val q12 * Scale.R.val q4 - q6)) => have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (@Tropic.spot_intro q9 _ 1 q13 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) a)
     (Tropic.Step.cmp_link _ _ _ _ q21 q29) _ (@Tropic.Mag.plus q9 _ q3 _ (@Tropic.Mag.weak q9 _ q3 q3 q13 _ (@Tropic.spot_intro q9 _ 1 q13 13 rfl rfl) q11 _ (@Tropic.spot_intro q9 _ 2 q11 13 rfl rfl) (Classical.byContradiction q23) q28
     (@Tropic.Mag.rootMark q9 q3)) _ (@Tropic.Mag.weak q9 _ q3 q10 q11 _ (@Tropic.spot_intro q9 _ 2 q11 13 rfl rfl) _ _ q14 q21 q29 (@Tropic.Mag.twoMark q9 q3))) (@Tropic.checked q9 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q30 :) :);
     have q36 := (fun (q7 : ¬Tropic.Cmp q9 q10 q11 (q5 - Scale.R.val q12 * Scale.R.val q4)) => have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q14 q31) (Tropic.Pack.spot
     (Nat.pow 13 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q32 q7) :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q11 _ q20) _ q33 :); (Tropic.Lin.finish q9
     ({ base := 13, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q5 - Scale.R.val q12 * Scale.R.val q4) (Tropic.fork q9 1 (fun h => q13) fun h => q11)) (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => q6) fun h => q5) (Tropic.fork q9 5
     (fun h => Scale.R.val q12 * Scale.R.val q4 - q6) fun h => Scale.R.val q12 * Scale.R.val q4)) }) false q11 false (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q9 _ 2 q11 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot
     (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 0)))) q34 0 (@Tropic.checked q9 _ _ 13 rfl rfl) q29 :) :);
     have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q29 :); have q40 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 _ q3 q3 q13 _ q38 q11 _ (@Tropic.spot_intro q9 _ 2 q11 13 rfl rfl)
     (Classical.byContradiction q23) q28 (@Tropic.Mag.rootMark q9 q3)) _ (@Tropic.Mag.weak q9 _ q3 q10 q11 _ (@Tropic.spot_intro q9 _ 2 q11 13 rfl rfl) _ _ q32 (Classical.byContradiction q36) q29 (@Tropic.Mag.twoMark q9 q3)) :);
     have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q38 q39 q37 _ q40 q41 :); (Tropic.Mag.finish _ _ q42 :)
   exact Classical.byContradiction q43)

end Roost
end OAI.NumberTheory.EllipticRank.Desk
