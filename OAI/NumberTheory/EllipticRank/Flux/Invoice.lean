-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Free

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

open HX.Obj
namespace Menu
variable (d : Menu p)

/-- Deterministic noise distance, omitting tube test and an additive constant. -/
def ask (a : p.Seat) (r s t : z.G.R) (U V : a.X.Sub) :=
  2 * tier z 20 * (a.leaks U + a.leaks V) + r * U.travel V + s * U.dim + t * V.dim

/-- On the base seat, charge of tray trial (layout slot count) with probe as bin cut. -/
def heat (a : p.Seat) (U V : a.X.Sub) :=
  tier z 21 * (charge m U + charge m V) + d.testCost a V

/-- Cost model: heat plus priced travel to layout noise (ignoring constant). -/
def invoice (a : p.Seat) (r s t : z.G.R) (U V : a.X.Sub) :=
  d.heat a U V + m.lip * ask a r s t U V

theorem legal_ask : Legal (@ask z _ m p) := by unfold ask; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                                 fun J_5 r_4 x_5 a => Plot.app (Plot.app (Scale.legal_add J_5) (Plot.app (Plot.app (Scale.legal_add J_5) (Plot.app (Plot.app (Scale.legal_add J_5) (Plot.app (Plot.app (Scale.legal_mul J_5)
                                                 (legal_auto (2 * tier z 20) J_5)) (Plot.app (Plot.app (Scale.legal_add J_5) (Plot.app (Plot.app (Seat.legal_leaks J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app
                                                 (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                 (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) (Plot.app (Plot.app (Seat.legal_leaks J_5) (Plot.app
                                                 (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app
                                                 (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) ‹Plot x_5›)))) (Plot.app (Plot.app (Scale.legal_mul J_5) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5)
                                                 (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.app (Plot.app (Sub.legal_travel J_5)
                                                 (Plot.app (Seat.legal_X p J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
                                                 (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                 (plot_id J_5)))) ‹Plot x_5›)))) (Plot.app (Plot.app (Scale.legal_mul J_5) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5)
                                                 (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.app (Sub.legal_dim J_5) (Plot.app (Seat.legal_X p J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app
                                                 (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                 (plot_id J_5))))))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.app (Scale.legal_mul J_5) (Plot.app
  (Plot.asLegal ‹Plot x_3› J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) (Plot.app (Plot.app (Sub.legal_dim J_5) (Plot.app (Seat.legal_X p J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5)
  (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
  (plot_id J_5))))))))) ‹Plot x_5›))
theorem legal_heat : Legal (@heat z _ m p) := by unfold heat; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Scale.legal_add J_3) (Plot.app
                                                   (Plot.app (Scale.legal_mul J_3) (legal_auto (tier z 21) J_3)) (Plot.app (Plot.app (Scale.legal_add J_3) (Plot.app (Plot.app (legal_charge J_3) (Plot.app (Seat.legal_X p J_3) (Plot.app
                                                   (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app
                                                   (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (legal_charge J_3) (Plot.app (Seat.legal_X p J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
                                                   (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) ‹Plot x_3›)))) (Plot.app (Plot.app (Plot.app (legal_testCost J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3)
  (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
  (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›)
theorem legal_invoice : Legal (@invoice z _ m p) := by unfold invoice; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                                         fun J_5 r_4 x_5 a => plot_fun fun J_6 r_5 x_6 a => Plot.app (Plot.app (Scale.legal_add J_6) (Plot.app (Plot.app (Plot.app (Plot.app (legal_heat J_6) (Plot.app
                                                         (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6)
                                                         (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_6) (Plot.app (legal_ieval_const r_1 J_6)
                                                         (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))))) (Plot.app
                                                         (Plot.asLegal ‹Plot x_5› J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))) ‹Plot x_6›)) (Plot.app (Plot.app (Scale.legal_mul J_6) (legal_auto m.lip J_6)) (Plot.app (Plot.app
  (Plot.app (Plot.app (Plot.app (Plot.app (legal_ask J_6) (Plot.app (Plot.asLegal ‹Plot x_1› J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app
  (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app
  (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app
  (legal_ieval_const r_5 J_6) (plot_id J_6)))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))) (Plot.app (Plot.asLegal ‹Plot x_5› J_6) (Plot.app
  (legal_ieval_const r_5 J_6) (plot_id J_6)))) ‹Plot x_6›))

/-- Desired noise coefficients through payScale. -/
structure Numbers (τ r s t : z.G.R) : Prop where
  edge : (m.lip*r/d.denom).val =ₐ[payScale.v] 1
  lo : (m.lip*s/d.denom).val =ₐ[payScale.v] τ.val
  hi : (m.lip*t/d.denom).val =ₐ[payScale.v] (τ + d.rate/d.denom).val

/-- A quote with upper and lower guarantees. -/
structure Quoted (a : p.Seat) (r s t v : z.G.R) : Prop where
  lower : ∃ U V, d.invoice a r s t U V ≤ v
  upper (U V) : v ≤ d.invoice a r s t U V + m.δ * d.heat a U V

theorem normalized (τ r s t : z.G.R) (a : p.Seat) (U V : a.X.Sub) :
    d.invoice a r s t U V / d.denom =
      d.testCost a ⊥ / d.denom - d.free τ a U V +
      (m.lip * r / d.denom - 1) * U.travel V +
      (m.lip * s / d.denom - τ) * U.dim +
      (m.lip * t / d.denom - (τ + d.rate / d.denom)) * V.dim := by
  rw [free,D_formula]
  unfold B Seat.deficit invoice heat ask
  ring

variable {d} {τ r s t v : z.G.R} {a : p.Seat}

set_option maxHeartbeats 4000000 in
/-- Normalized cost recovers negative free potential through fee scale,
  up to a constant independent of cuts. -/
theorem normalize_approx (n : d.Numbers τ r s t) (ha : a.Rated) (U V) :
    (d.invoice a r s t U V / d.denom).val =ₐ[feeScale.v]
      (d.testCost a ⊥ / d.denom - d.free τ a U V).val := by
  rw [d.normalized τ]
  have m_tr : payScale.Mod (U.travel V).val := by
    rw [Sub.travel_inf]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q2 : (Scale.Light z.G (Input.marks z)) := Input.instLightGMarks z
     have q3 : (Nat.AtLeastTwo (0 + 1 + 1)) := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q4 : (Much (Ej 0) 1 (Ej 14)) := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
     have q5 : (IsStrictOrderedRing (Hy ℝ)) := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Tropic.Step.one q6
     have q8 : (¬Tropic.Cmp q6 (Ej 0) (Ej 14) q7) := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) (Ej 14) q7) (@Iff.refl _) q4
     have q9 : (¬q7 = 0) := Tropic.Step.cmp_link q6 (Scale.v payScale) (Ej 14) q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
     let q10 := Scale.R.val (Sub.dim U + Sub.dim V) - Scale.R.val (2 * Sub.dim (U ⊓ V))
     let q11 := Scale.R.val (Sub.dim (U ⊓ V))
     let q12 := Scale.R.val (Sub.dim U)
     let q13 := Scale.R.val (Sub.dim V)
     have q14 : (Tropic.Spot q6 { base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => Scale.R.val (dim a.X)) fun h => q11)
       (Tropic.fork q6 5 (fun h => q12) fun h => q13)) } (Tropic.Pack.spot (Nat.pow 9 0)) q7) := Tropic.spot_intro q6
       ({ base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => Scale.R.val (dim a.X)) fun h => q11) (Tropic.fork q6 5 (fun h =>
       q12) fun h => q13)) }) 0 q7 9 rfl rfl
     have q15 : (Tropic.Spot q6 { base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => Scale.R.val (dim a.X)) fun h => q11)
       (Tropic.fork q6 5 (fun h => q12) fun h => q13)) } (Tropic.Pack.spot (Nat.pow 9 1)) (Ej 14)) := Tropic.spot_intro q6
       ({ base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => Scale.R.val (dim a.X)) fun h => q11) (Tropic.fork q6 5 (fun h =>
       q12) fun h => q13)) }) 1 (Ej 14) 9 rfl rfl
     have q16 : (Tropic.Mag.Mark q6 (Tropic.Mag.join q6 (Ej 0) (Scale.v payScale)) (Tropic.Mag.join q6 (Ej 0) (Scale.v payScale))) := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Ej 0) (Scale.v payScale))
     have q17 : (Tropic.Mag.LB q6 { base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => Scale.R.val (dim a.X)) fun h => q11)
       (Tropic.fork q6 5 (fun h => q12) fun h => q13)) } (Tropic.Mag.join q6 (Ej 0) (Scale.v payScale)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 9 1))))) := Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ q14 (And.right (EjS_cmp 14)) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.rightMark _ _ _ _ q16)
     have q18 : (Tropic.Checked q6 { base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => Scale.R.val (dim a.X)) fun h => q11)
       (Tropic.fork q6 5 (fun h => q12) fun h => q13)) } (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))))) := Tropic.checked q6 ({ base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => q10)) (Tropic.fork q6 4 (Tropic.fork q6 3
       (fun h => Scale.R.val (dim a.X)) fun h => q11) (Tropic.fork q6 5 (fun h => q12) fun h => q13)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))) 9 rfl rfl
     have q19 : (Tropic.Mag.Out q6 (Tropic.Mag.join q6 (Ej 0) (Scale.v payScale)) (Ej 0)) := Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q15 q8 q9 _ q17 q18
     let q22 := Scale.v z.G
     let q23 := @Scale.R.val z.G 0
     let q24 := q23 - q11
     let q27 := Tropic.Step.two q6
     let q31 := q23 - q12
     have q39 : (@Cash.Proof.AddOK (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.z
       (Hy ℝ) (Tropic.X.NF.setup q6))) := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩)
       (⟨1, 0, 0⟩) rfl
     let q40 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     let q41 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q40
     have q42 : (@Cash.Proof.AddOK (Hy ℝ) (Tropic.X.NF.setup q6) q41 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q41) := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q41
     have q43 : (@Cash.Proof.AddOK q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.node q6.K (Tropic.X.NF.setup q6) q41 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val
       (dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X)) (nat_lit 1) (@Cash.Proof.eps
       (Hy ℝ) (Tropic.X.NF.setup q6)))) q41) := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q39 q42
     have q44 : (@Eq q6.K (q12 - Scale.R.val (dim a.X)) (@Cash.Proof.node q6.K (Tropic.X.NF.setup q6) q41 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X))
       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))) := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q12 (Scale.R.val (dim a.X))) (Tropic.X.NF.atom q6 q12) (Tropic.X.NF.atom q6 (Scale.R.val (dim a.X))) q43
     have q45 : (q12 ≤ Scale.R.val (dim a.X)) := Iff.mp (@RTrop.le z.G (Sub.dim U) (dim a.X)) (@Sub.dim_le z.G (Input.sig z) m.C a.X U)
     have q46 : (Tropic.Good q6 true true (Tropic.Op.sub q6 q12 (Scale.R.val (dim a.X)))) := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q12 (Scale.R.val (dim a.X)))) (Tropic.Op.leSub q6 q12 (Scale.R.val (dim a.X))) q45
     have q47 : (@Cash.Proof.AddOK (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q40) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q40) (@Cash.Proof.z (Hy ℝ)
       (Tropic.X.NF.setup q6))) := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q48 : (@Cash.Proof.AddOK (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))) := @Cash.Proof.azl (Hy ℝ)
       (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
     have q49 : (@Cash.Proof.AddOK q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.node q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q40) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩)
       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (@Cash.Proof.node q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
       (⟨0, 1, 0⟩) q40) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (@Cash.Proof.z (Hy ℝ)
       (Tropic.X.NF.setup q6))) := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q47 q39 q48
     have q50 : (@Tropic.X.D.Cone q6 true q12 false (@Cash.Proof.node q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q40) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre
       (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))) := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q12 _ _ _ q44 q46) q49
     have q51 : (@Cash.Proof.AddOK (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.z
       (Hy ℝ) (Tropic.X.NF.setup q6))) := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩)
       (⟨0, 1, 0⟩) rfl
     have q53 : (@Cash.Proof.AddOK (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q40) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
       (⟨0, 1, 0⟩) q40)) := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q40)
     have q54 : (@Cash.Proof.AddOK q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q6)))) (@Cash.Proof.node q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q40) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
       (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q40)) := @Cash.Proof.right1 _
       (Tropic.X.NF.setup q6) _ _ _ _ _ q39 q53
     have q55 : (@Cash.Proof.AddOK (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q40) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q40) (@Cash.Proof.z (Hy ℝ)
       (Tropic.X.NF.setup q6))) := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q59 : (Tropic.X.D.Cone q6 true q31 false q41) := Tropic.X.D.good q6 true q31 false q12 q41 (Tropic.X.NF.atom q6 q12) (@Iff.mp _ _ (@RTrop.le _ _ _) (@Sub.dim_nonneg _ _ _ _ U))
     have q60 : (Tropic.Good q6 true true q31) := Tropic.X.D.doneNeg _ _ _ _ _ q59 (@Tropic.X.NF.sub q6 _ q12 q31 _ q41 _ (@Tropic.Op.subRow q6 _ q12) rfl (Tropic.X.NF.atom q6 q12) q55) q47
     let q74 := q23 - q13
     let q81 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     let q82 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q81
     have q83 : (@Cash.Proof.AddOK (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q82 q82) := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q82
     have q84 : (@Cash.Proof.AddOK q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.node q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X))
       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) q82) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q6)))) q82) := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q39 q83
     have q85 : (@Eq q6.K (q13 - Scale.R.val (dim a.X)) (@Cash.Proof.node q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X))
       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) q82)) := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q13 (Scale.R.val (dim a.X))) (Tropic.X.NF.atom q6 q13) (Tropic.X.NF.atom q6 (Scale.R.val (dim a.X))) q84
     have q86 : (q13 ≤ Scale.R.val (dim a.X)) := Iff.mp (@RTrop.le z.G (Sub.dim V) (dim a.X)) (@Sub.dim_le z.G (Input.sig z) m.C a.X V)
     have q87 : (Tropic.Good q6 true true (Tropic.Op.sub q6 q13 (Scale.R.val (dim a.X)))) := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q13 (Scale.R.val (dim a.X)))) (Tropic.Op.leSub q6 q13 (Scale.R.val (dim a.X))) q86
     have q88 : (@Cash.Proof.AddOK (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q81) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q81) (@Cash.Proof.z (Hy ℝ)
       (Tropic.X.NF.setup q6))) := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q81 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q89 : (@Cash.Proof.AddOK q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.node q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X))
       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q81)) (@Cash.Proof.node q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩)
       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q81)) (@Cash.Proof.z (Hy ℝ)
       (Tropic.X.NF.setup q6))) := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q39 q88 q48
     have q90 : (@Tropic.X.D.Cone q6 true q13 false (@Cash.Proof.node q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X)) (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q81))) := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q13 _ _ _ q85 q87) q89
     have q92 : (@Cash.Proof.AddOK (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q81) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
       (⟨0, 1, 0⟩) q81)) := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q81)
     have q93 : (@Cash.Proof.AddOK q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q6)))) (@Cash.Proof.node q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X)) (nat_lit 1) (@Cash.Proof.eps
       (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q81)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q81)) := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q39 q92
     have q94 : (@Cash.Proof.AddOK (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q81) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q81) (@Cash.Proof.z (Hy ℝ)
       (Tropic.X.NF.setup q6))) := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q98 : (Tropic.X.D.Cone q6 true q74 false q82) := Tropic.X.D.good q6 true q74 false q13 q82 (Tropic.X.NF.atom q6 q13) (@Iff.mp _ _ (@RTrop.le _ _ _) (@Sub.dim_nonneg _ _ _ _ V))
     have q99 : (Tropic.Good q6 true true q74) := Tropic.X.D.doneNeg _ _ _ _ _ q98 (@Tropic.X.NF.sub q6 _ q13 q74 _ q82 _ (@Tropic.Op.subRow q6 _ q13) rfl (Tropic.X.NF.atom q6 q13) q94) q88
     let q110 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     have q111 : (@Cash.Proof.MulOK (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)) q110 q110) := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q110
     have q112 : (@Cash.Proof.MulOK q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.leaf q6.K (Tropic.X.NF.setup q6) (⟨0, 2, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (@Cash.Proof.leaf q6.K (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q110)
       (@Cash.Proof.leaf q6.K (Tropic.X.NF.setup q6) (⟨0, 2, 0⟩) q110)) := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q111 rfl
     have q114 : (@Cash.Proof.AddOK (Hy ℝ) (Tropic.X.NF.setup q6) q82 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 2, 0⟩) q110) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
       (⟨0, 2, 0⟩) q110) q82)) := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q82 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 2, 0⟩) q110)
     have q116 : (@Cash.Proof.AddOK (Hy ℝ) (Tropic.X.NF.setup q6) q41 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 2, 0⟩) q110) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q41 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
       (⟨0, 2, 0⟩) q110))) := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q41 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 2, 0⟩) q110)
     have q117 : (@Cash.Proof.AddOK (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q41 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 2, 0⟩) q110)) q82 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6)
       (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q41 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 2, 0⟩) q110)) q82)) := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q41
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 2, 0⟩) q110)) q82
     have q118 : (@Cash.Proof.AddOK q6.K (Tropic.X.NF.setup q6) q41 (@Cash.Proof.node q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 2, 0⟩) q110) q82) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6)
       (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q41 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 2, 0⟩) q110)) q82)) := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q116 q117
     have q119 : (@Eq q6.K (@HAdd.hAdd q6.K q6.K q6.K _ (@HSub.hSub q6.K q6.K q6.K _ (q12 + q13) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) q11)) (@HMul.hMul (NSA.Obj.El
       (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) q11)) (q12 + q13)) := Tropic.Op.subRow q6 (q12 + q13) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
       (@Scale.R.val z.G 2) q11)
     have q120 : (@Cash.Proof.AddOK (Hy ℝ) (Tropic.X.NF.setup q6) q41 q82 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q41 q82)) := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q41 q82
     have q121 : (@Eq q6.K (q12 + q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q41 q82)) := Tropic.X.NF.add q6 q12 q13 (q12 + q13) q41 q82 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q41 q82) rfl (Tropic.X.NF.atom q6 q12)
       (Tropic.X.NF.atom q6 q13) q120
     have q122 : (@Eq q6.K (@HSMul.hSMul ℕ q6.K q6.K _ 1 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) q11)) (2 • q11)) := Tropic.Op.scaleMul q6 2 q11 (@HMul.hMul (NSA.Obj.El
       (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) q11) 1 2 rfl (Tropic.Op.castRow q6 2)
     have q123 : (@Cash.Proof.MulOK q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.leaf q6.K (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (@Cash.Proof.leaf q6.K (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q110)
       (@Cash.Proof.leaf q6.K (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) q110)) := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q111 rfl
     have q124 : (@Eq q6.K (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) q110)) := Tropic.X.NF.scale q6 q11
       (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q110) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
       (⟨2, 0, 0⟩) q110) 0 2 1 0 rfl q122 (Tropic.X.NF.atom q6 q11) q123
     have q125 : (@Cash.Proof.AddOK (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 2, 0⟩) q110) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) q110) (@Cash.Proof.z (Hy ℝ)
       (Tropic.X.NF.setup q6))) := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q110 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q126 : (@Cash.Proof.AddOK q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.node q6.K (Tropic.X.NF.setup q6) q41 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 2, 0⟩) q110)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
       (⟨2, 0, 0⟩) q110) q41) := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q125 q42
     have q127 : (@Cash.Proof.AddOK q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.node q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.node q6.K (Tropic.X.NF.setup q6) q41 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 2, 0⟩) q110)) q82)
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) q110) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q41 q82)) := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q126 q120
     have q128 : (@Eq q6.K q10 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q41 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 2, 0⟩) q110)) q82)) := Tropic.X.NF.sub q6 (q12 + q13)
       (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) q11) q10 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q41 q82) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
       (⟨2, 0, 0⟩) q110) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q41 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 2, 0⟩) q110)) q82) q119 q121 q124 q127
     have q137 : (@Cash.Proof.AddOK (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q110) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
       (⟨1, 0, 0⟩) q110)) := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q110)
     have q138 : (@Cash.Proof.AddOK q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.node q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q110) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩)
       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
       (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q110)) := @Cash.Proof.left1 _
       (Tropic.X.NF.setup q6) _ _ _ _ _ q39 q137
     have q139 : (@Eq q6.K (q11 - Scale.R.val (dim a.X)) (@Cash.Proof.node q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q110) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩)
       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))) := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q11 (Scale.R.val (dim a.X)))
       (Tropic.X.NF.atom q6 q11) (Tropic.X.NF.atom q6 (Scale.R.val (dim a.X))) q138
     have q140 : (q11 ≤ Scale.R.val (dim a.X)) := Iff.mp (@RTrop.le z.G (Sub.dim (U ⊓ V)) (dim a.X)) (@Sub.dim_le z.G (Input.sig z) m.C a.X (U ⊓ V))
     have q141 : (Tropic.Good q6 true true (Tropic.Op.sub q6 q11 (Scale.R.val (dim a.X)))) := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q11 (Scale.R.val (dim a.X)))) (Tropic.Op.leSub q6 q11 (Scale.R.val (dim a.X))) q140
     have q142 : (@Cash.Proof.AddOK (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q110) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q110) (@Cash.Proof.z (Hy ℝ)
       (Tropic.X.NF.setup q6))) := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q110 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q143 : (@Cash.Proof.AddOK q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.node q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q110) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩)
       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (@Cash.Proof.node q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
       (⟨0, 1, 0⟩) q110) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (@Cash.Proof.z (Hy ℝ)
       (Tropic.X.NF.setup q6))) := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q142 q39 q48
     have q144 : (@Tropic.X.D.Cone q6 true q11 false (@Cash.Proof.node q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q110) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩)
       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))) := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q11 _ _ _ q139 q141) q143
     have q146 : (@Cash.Proof.AddOK (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q110) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
       (⟨0, 1, 0⟩) q110)) := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q110)
     have q147 : (@Cash.Proof.AddOK q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q6)))) (@Cash.Proof.node q6.K (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q110) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
       (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q110)) := @Cash.Proof.right1 _
       (Tropic.X.NF.setup q6) _ _ _ _ _ q39 q146
     have q148 : (@Cash.Proof.AddOK (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q110) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q110) (@Cash.Proof.z (Hy ℝ)
       (Tropic.X.NF.setup q6))) := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q110 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q152 : (@Tropic.X.D.Cone q6 true q24 false (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q110)) := Tropic.X.D.good q6 true q24 false q11 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q110)
       (Tropic.X.NF.atom q6 q11) (@Iff.mp _ _ (@RTrop.le _ _ _) (@Sub.dim_nonneg _ _ _ _ _))
     have q153 : (@Eq q6.K q24 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q110)) := Tropic.X.NF.sub q6 (Tropic.Step.zero q6) q11 q24 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.leaf (Hy ℝ)
       (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q110) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q110) (Tropic.Op.subRow q6 (Tropic.Step.zero q6) q11) rfl (Tropic.X.NF.atom q6 q11) q148
     have q163 : (¬Scale.Mod payScale (Scale.R.val (Sub.dim U + Sub.dim V - 2 * Sub.dim (U ⊓ V))) → False) := fun (q1 : ¬Scale.Mod payScale (Scale.R.val (Sub.dim U + Sub.dim V - 2 * Sub.dim (U ⊓ V)))) =>
       have q33 : (¬q10 = 0) := (Tropic.Step.cmp_z q6 (Scale.v payScale) q10 q7 q1 :); have q69 : (Tropic.Cmp q6 q27 q10 q12 → False) := (fun (q28 : Tropic.Cmp q6 q27 q10 q12) => have q35 : (q23 = q12 → False) := (fun (q32 : q23 = q12) =>
       have q34 : False := (Tropic.Step.cmp_link _ _ _ _ q28 q33 (@Iff.mp _ _ (@Tropic.Op.eqZero q6 q12) q32) :); (q34 :) :); have q36 : (¬Scale.Tiny z.G q31) := (Tropic.Op.impApp _ _ (@Scale.R.gap z.G 0 (Sub.dim U)) (Iff.mpr (Iff.refl
       (¬q23 = q12)) q35) :); have q38 : (¬Tropic.Cmp q6 q22 q7 q31 → False) := (fun (q30 : ¬Tropic.Cmp q6 q22 q7 q31) => have q37 : False := (@Iff.mp _ (¬¬Grow q22 1 q31) (@Iff.refl _) q36 (@Iff.mpr _ _ (@Iff.refl _) q30) :); (q37 :) :);
       have q62 : (¬Tropic.Promo q6 true q12 (Scale.R.val (dim a.X)) → False) := (fun (q29 : ¬Tropic.Promo q6 true q12 (Scale.R.val (dim a.X))) =>
       have q52 : (@Tropic.X.D.Cone q6 true q12 false (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
         (Tropic.X.NF.setup q6))))) := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q6 q12 _ _ _ (Tropic.X.NF.atom q6 (Scale.R.val (dim a.X))) q29) q51 :); have q56 : (Tropic.Good q6 true true q12) := (Tropic.X.D.doneNeg _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ q52 q50 q54) (Tropic.X.NF.atom q6 q12) q55 :); have q57 : (Tropic.X.D.Cone q6 true q31 true q41) := (Tropic.X.D.good q6 true q31 true q12 q41 (Tropic.X.NF.atom q6 q12) q56 :);
       have q58 : (Tropic.Good q6 true false q31) := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q57 q47) (@Tropic.X.NF.sub q6 _ q12 q31 _ q41 _ (@Tropic.Op.subRow q6 _ q12) rfl (Tropic.X.NF.atom q6 q12) q55) :);
       have q61 : False := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q9 (Tropic.Step.sign_zero _ _ q58 q60) :); (q61 :) :); have q63 : (Tropic.Cmp q6 2 q12 (Scale.R.val (dim a.X))) := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q62) :); have q64 : (¬Scale.R.val (dim a.X) = 0) := (Tropic.Step.cmp_link _ q27 _ _ q63 (Tropic.Step.cmp_link _ _ _ _ q28 q33) :);
       have q65 : (Tropic.Mag.LB q6 { base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => Scale.R.val (dim a.X)) fun h => q11)
         (Tropic.fork q6 5 (fun h => q12) fun h => q13)) } (Tropic.Mag.join q6 (Ej 0) (Scale.v payScale)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 9 3))))) := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 3 _ 9 rfl rfl) _ _ q14 (@Seat.Rated.mass _ qi1 _ _ _ ha) q64 (Tropic.Mag.rightMark _ _ _ _ q16) :);
       have q66 : (Tropic.Mag.LB q6 { base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => Scale.R.val (dim a.X)) fun h => q11)
         (Tropic.fork q6 5 (fun h => q12) fun h => q13)) } (Tropic.Mag.join q6 (Ej 0) (Scale.v payScale)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 9 5))))))) := (Tropic.Mag.plus _ _ _ _ q65 _ (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.weak q6 _ _ q27 q10 _ (@Tropic.spot_intro q6 _ 2 q10 9 rfl rfl) q12 _ (@Tropic.spot_intro q6 _ 5 q12 9 rfl rfl) q28 q33
       (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 _ _ q27 q12 _ (@Tropic.spot_intro q6 _ 5 q12 9 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 3 _ 9 rfl rfl) q63 (Tropic.Step.cmp_link _ _ _ _ q28 q33) (@Tropic.Mag.twoMark q6 _))) :);
       have q67 : (Tropic.Mag.Out q6 (Tropic.Mag.join q6 (Ej 0) (Scale.v payScale)) (Scale.v payScale)) := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (@Tropic.spot_intro q6 _ 2 q10 9 rfl rfl) q1 q9 _ q66 (@Tropic.checked q6 _ _ 9 rfl rfl) :);
       have q68 : False := (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q19 q67) :); (q68 :) :); have q70 : (Tropic.X.D.Cone q6 false q10 false q41) := (Tropic.X.D.small q6 false q10 false q12 q41 (Tropic.X.NF.atom q6 q12) q69 :);
       have q108 : (Tropic.Cmp q6 q27 q10 q13 → False) := (fun (q71 : Tropic.Cmp q6 q27 q10 q13) => have q77 : (q23 = q13 → False) := (fun (q75 : q23 = q13) => have q76 : False := (Tropic.Step.cmp_link _ _ _ _ q71 q33 (@Iff.mp _ _
       (@Tropic.Op.eqZero q6 q13) q75) :); (q76 :) :); have q78 : (¬Scale.Tiny z.G q74) := (Tropic.Op.impApp _ _ (@Scale.R.gap z.G 0 (Sub.dim V)) (Iff.mpr (Iff.refl (¬q23 = q13)) q77) :);
       have q80 : (¬Tropic.Cmp q6 q22 q7 q74 → False) := (fun (q73 : ¬Tropic.Cmp q6 q22 q7 q74) => have q79 : False := (@Iff.mp _ (¬¬Grow q22 1 q74) (@Iff.refl _) q78 (@Iff.mpr _ _ (@Iff.refl _) q73) :); (q79 :) :);
       have q101 : (¬Tropic.Promo q6 true q13 (Scale.R.val (dim a.X)) → False) := (fun (q72 : ¬Tropic.Promo q6 true q13 (Scale.R.val (dim a.X))) =>
       have q91 : (@Tropic.X.D.Cone q6 true q13 false (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
         (Tropic.X.NF.setup q6))))) := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q6 q13 _ _ _ (Tropic.X.NF.atom q6 (Scale.R.val (dim a.X))) q72) q51 :); have q95 : (Tropic.Good q6 true true q13) := (Tropic.X.D.doneNeg _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ q91 q90 q93) (Tropic.X.NF.atom q6 q13) q94 :); have q96 : (Tropic.X.D.Cone q6 true q74 true q82) := (Tropic.X.D.good q6 true q74 true q13 q82 (Tropic.X.NF.atom q6 q13) q95 :);
       have q97 : (Tropic.Good q6 true false q74) := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q96 q88) (@Tropic.X.NF.sub q6 _ q13 q74 _ q82 _ (@Tropic.Op.subRow q6 _ q13) rfl (Tropic.X.NF.atom q6 q13) q94) :);
       have q100 : False := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q80) q9 (Tropic.Step.sign_zero _ _ q97 q99) :); (q100 :) :); have q102 : (Tropic.Cmp q6 2 q13 (Scale.R.val (dim a.X))) := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q101) :); have q103 : (¬Scale.R.val (dim a.X) = 0) := (Tropic.Step.cmp_link _ q27 _ _ q102 (Tropic.Step.cmp_link _ _ _ _ q71 q33) :);
       have q104 : (Tropic.Mag.LB q6 { base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => Scale.R.val (dim a.X)) fun h => q11)
         (Tropic.fork q6 5 (fun h => q12) fun h => q13)) } (Tropic.Mag.join q6 (Ej 0) (Scale.v payScale)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 9 3))))) := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 3 _ 9 rfl rfl) _ _ q14 (@Seat.Rated.mass _ qi1 _ _ _ ha) q103 (Tropic.Mag.rightMark _ _ _ _ q16) :);
       have q105 : (Tropic.Mag.LB q6 { base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => Scale.R.val (dim a.X)) fun h => q11)
         (Tropic.fork q6 5 (fun h => q12) fun h => q13)) } (Tropic.Mag.join q6 (Ej 0) (Scale.v payScale)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 9 6))))))) := (Tropic.Mag.plus _ _ _ _ q104 _ (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.weak q6 _ _ q27 q10 _ (@Tropic.spot_intro q6 _ 2 q10 9 rfl rfl) q13 _ (@Tropic.spot_intro q6 _ 6 q13 9 rfl rfl) q71 q33
       (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 _ _ q27 q13 _ (@Tropic.spot_intro q6 _ 6 q13 9 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 3 _ 9 rfl rfl) q102 (Tropic.Step.cmp_link _ _ _ _ q71 q33) (@Tropic.Mag.twoMark q6 _))) :);
       have q106 : (Tropic.Mag.Out q6 (Tropic.Mag.join q6 (Ej 0) (Scale.v payScale)) (Scale.v payScale)) := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (@Tropic.spot_intro q6 _ 2 q10 9 rfl rfl) q1 q9 _ q105
       (@Tropic.checked q6 _ _ 9 rfl rfl) :); have q107 : False := (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q19 q106) :); (q107 :) :);
       have q109 : (Tropic.X.D.Cone q6 false q10 false q82) := (Tropic.X.D.small q6 false q10 false q13 q82 (Tropic.X.NF.atom q6 q13) q108 :); have q131 : (¬Tropic.Cmp q6 q27 q10 q11 → False) := (fun (q26 : ¬Tropic.Cmp q6 q27 q10 q11) =>
       have q113 : (@Tropic.X.D.Cone q6 false q10 true (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q110)) := (Tropic.X.D.small q6 false q10 true q11 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q110)
       (Tropic.X.NF.atom q6 q11) q26 :); have q115 : (@Tropic.X.D.Cone q6 false q10 false (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
                                           (⟨0, 2, 0⟩) q110) q82)) := (Tropic.X.D.plus _ _ _ _ _ _ q109 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q113 q112) q114 :); have q129 : (Tropic.Good q6 false false q10) := (Tropic.X.D.donePos _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ q70 q115 q118) q128 :); have q130 : False := (Tropic.Step.cmp_z q6 (Scale.v payScale) q10 q7 q1 q129 :); (q130 :) :); have q133 : (q23 = q11 → False) := (fun (q25 : q23 = q11) =>
       have q132 : False := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q131) q33 (@Iff.mp _ _ (@Tropic.Op.eqZero q6 q11) q25) :); (q132 :) :); have q134 : (¬Scale.Tiny z.G q24) := (Tropic.Op.impApp _ _ (@Scale.R.gap z.G 0
       (Sub.dim (U ⊓ V))) (Iff.mpr (Iff.refl (¬q23 = q11)) q133) :); have q136 : (¬Tropic.Cmp q6 q22 q7 q24 → False) := (fun (q21 : ¬Tropic.Cmp q6 q22 q7 q24) => have q135 : False := (@Iff.mp _ (¬¬Grow q22 1 q24) (@Iff.refl _) q134
       (@Iff.mpr _ _ (@Iff.refl _) q21) :); (q135 :) :); have q156 : (¬Tropic.Promo q6 true q11 (Scale.R.val (dim a.X)) → False) := (fun (q20 : ¬Tropic.Promo q6 true q11 (Scale.R.val (dim a.X))) =>
       have q145 : (@Tropic.X.D.Cone q6 true q11 false (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
         (Tropic.X.NF.setup q6))))) := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q6 q11 _ _ _ (Tropic.X.NF.atom q6 (Scale.R.val (dim a.X))) q20) q51 :); have q149 : (Tropic.Good q6 true true q11) := (Tropic.X.D.doneNeg _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ q145 q144 q147) (Tropic.X.NF.atom q6 q11) q148 :);
       have q150 : (@Tropic.X.D.Cone q6 true q24 true (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q110)) := (Tropic.X.D.good q6 true q24 true q11 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q110)
       (Tropic.X.NF.atom q6 q11) q149 :); have q151 : (Tropic.Good q6 true false q24) := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q150 q142) (@Tropic.X.NF.sub q6 _ q11 q24 _ _ _ (@Tropic.Op.subRow q6 _ q11) rfl
       (Tropic.X.NF.atom q6 q11) q148) :); have q154 : (q24 = 0) := (Tropic.Step.sign_zero _ _ q151 (Tropic.X.D.doneNeg _ _ _ _ _ q152 q153 q142) :); have q155 : False := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q136) q9 q154 :); (q155 :) :); have q157 : (Tropic.Cmp q6 2 q11 (Scale.R.val (dim a.X))) := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q156) :);
       have q158 : (¬q11 = 0) := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q131) q33 :);
       have q159 : (Tropic.Mag.LB q6 { base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => Scale.R.val (dim a.X)) fun h => q11)
         (Tropic.fork q6 5 (fun h => q12) fun h => q13)) } (Tropic.Mag.join q6 (Ej 0) (Scale.v payScale)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 9 3))))) := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 3 _ 9 rfl rfl) _ _ q14 (@Seat.Rated.mass _ qi1 _ _ _ ha) (Tropic.Step.cmp_link _ q27 _ _ q157 q158) (Tropic.Mag.rightMark _ _ _ _ q16) :);
       have q160 : (Tropic.Mag.LB q6 { base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => Scale.R.val (dim a.X)) fun h => q11)
         (Tropic.fork q6 5 (fun h => q12) fun h => q13)) } (Tropic.Mag.join q6 (Ej 0) (Scale.v payScale)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 9 4))))))) := (Tropic.Mag.plus _ _ _ _ q159 _ (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.weak q6 _ _ q27 q10 _ (@Tropic.spot_intro q6 _ 2 q10 9 rfl rfl) q11 _ (@Tropic.spot_intro q6 _ 4 q11 9 rfl rfl)
       (Classical.byContradiction q131) q33 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 _ _ q27 q11 _ (@Tropic.spot_intro q6 _ 4 q11 9 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 3 _ 9 rfl rfl) q157 q158 (@Tropic.Mag.twoMark q6 _))) :);
       have q161 : (Tropic.Mag.Out q6 (Tropic.Mag.join q6 (Ej 0) (Scale.v payScale)) (Scale.v payScale)) := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (@Tropic.spot_intro q6 _ 2 q10 9 rfl rfl) q1 q9 _ q160
       (@Tropic.checked q6 _ _ 9 rfl rfl) :); have q162 : False := (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q19 q161) :); (q162 :)
     exact Classical.byContradiction q163)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := Input.instLightGMarks z
   let q3 := denom d
   let q4 := testCost d a ⊥ / q3 - free d τ a U V
   let q5 := m.lip
   let q6 := q5 * r
   let q7 := q6 / q3 - 1
   let q8 := q7 * Sub.travel U V
   let q9 := q4 + q8
   let q10 := q5 * s
   let q11 := q10 / q3 - τ
   let q12 := q11 * Sub.dim U
   let q13 := q9 + q12
   let q14 := q5 * t
   let q15 := rate d / q3
   let q16 := q14 / q3 - (τ + q15)
   let q17 := q16 * Sub.dim V
   let q18 := Scale.R.val (q13 + q17)
   let q19 := Scale.R.val q4
   have q21 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q22 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q21 }
   let q23 := Tropic.Step.one q22
   let q24 := @Scale.R.val z.G 0
   let q25 := Scale.R.val (Sub.dim V)
   let q26 := q24 - q25
   let q29 := Tropic.Step.two q22
   let q30 := q18 - q19
   let q31 := Scale.R.val q16 * q25
   have q34 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have q35 := @Iff.mp _ (¬Tropic.Cmp q22 (Ej 0) (Ej 5) q23) (@Iff.refl _) q34
   have q36 := Tropic.Step.cmp_link q22 (Scale.v compileScale) (Ej 5) q23 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q35)
   let q37 := Scale.R.val q5
   let q38 := q37 * Scale.R.val r
   let q39 := Scale.R.val q3
   let q40 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q37 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q22)))
   let q41 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q37 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) (Scale.R.val r) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q22)))
   have q42 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q22) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) (Scale.R.val r) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q22)))
   have q43 := @Cash.Proof.preL _ (Tropic.X.NF.setup q22) q37 _ _ _ 1 q42
   have q44 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q22) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
   have q45 := Tropic.X.NF.mul q22 q37 (Scale.R.val r) q38 q40 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) (Scale.R.val r) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q22)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) q41) (@Eq.refl (Hy ℝ) q38) (Tropic.X.NF.atom q22 q37) (Tropic.X.NF.atom q22 (Scale.R.val r)) q44
   let q46 := Tropic.Op.inv q22 q39
   have q47 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q22) q41
   have q48 := @Cash.Proof.preR _ (Tropic.X.NF.setup q22) q46 _ _ _ 1 q47
   have q49 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q22) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
   have q50 := Tropic.X.NF.mul _ q38 _ (Scale.R.val q6 / q39) _ _ _ (Tropic.Op.divRow q22 q38 q39) q45 (Tropic.X.NF.atom q22 q46) q49
   let q51 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (q6 / q3)) (@Scale.R.val z.G 1)
   have q52 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q22) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q22)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q53 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q22) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q46 (nat_lit 1) q41))
   have q54 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q22) _ _ _ _ _ q52 q53
   have q55 := Tropic.X.NF.sub _ _ _ q51 _ _ _ (Tropic.Op.subRow q22 (Scale.R.val q6 / q39) q23) q50 (Tropic.X.NF.one q22) q54
   let q56 := Scale.R.val (Sub.travel U V)
   let q57 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q56 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q22))
   have q58 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q22) q57
   have q59 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q22) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q58 rfl
   have q60 := @Cash.Proof.preL _ (Tropic.X.NF.setup q22) (Scale.R.val r) _ _ _ 1 q58
   have q61 := @Cash.Proof.preL _ (Tropic.X.NF.setup q22) q37 _ _ _ 1 q60
   have q62 := @Cash.Proof.preL _ (Tropic.X.NF.setup q22) q46 _ _ _ 1 q61
   have q63 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q22) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q62 (@Eq.refl Bool true)
   let q64 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨0, 1, 0⟩) q57
   let q65 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q46 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q37 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q22) (Scale.R.val r) (nat_lit 1) q57)))
   have q66 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q22) q64 q65
   have q67 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q22) _ _ _ _ _ _ q59 q63 q66
   let q68 := Scale.R.val q7 * q56
   let q69 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q64 q65
   have q70 := Tropic.X.NF.mul q22 q51 q56 q68 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q22))) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q46 (nat_lit 1) q41))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) q57) q69 rfl q55 (Tropic.X.NF.atom q22 q56) q67
   let q72 := Tropic.Mag.join q22 (Ej 0) (Ej 5)
   let q73 := Scale.v payScale
   let q74 := Tropic.Mag.join q22 (Tropic.Mag.join q22 q72 q73) (Ej 10)
   have q75 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q22 q74)
   have q76 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q75)
   let q77 := Tropic.Step.cost q22 (Scale.v feeScale)
   let q78 := Scale.R.val (q10 / q3) - Scale.R.val τ
   let q79 := Scale.R.val (Sub.dim U)
   let q80 := Scale.R.val q11 * q79
   let q81 := Scale.R.val (dim a.X)
   let q82 := Scale.R.val (q14 / q3) - Scale.R.val (τ + q15)
   have q83 := Tropic.spot_intro q22 ({ base := 15, env := Tropic.fork q22 8 (Tropic.fork q22 3 (Tropic.fork q22 1 (Tropic.fork q22 0 (fun h => q77) fun h => q23) (Tropic.fork q22 2 (fun h => q51) fun h => q56)) (Tropic.fork q22 5
                                          (Tropic.fork q22 4 (fun h => q68) fun h => q30) (Tropic.fork q22 6 (fun h => Scale.v feeScale) (Tropic.fork q22 7 (fun h => Ej 5) fun h => Tropic.Step.cost q22 (Ej 5))))) (Tropic.fork q22 13
     (Tropic.fork q22 10 (Tropic.fork q22 9 (fun h => Ej 10) fun h => Tropic.Step.cost q22 (Ej 10)) (Tropic.fork q22 11 (fun h => Ej 14) (Tropic.fork q22 12 (fun h => q78) fun h => q79))) (Tropic.fork q22 15 (Tropic.fork q22 14 (fun h =>
     q80) fun h => q81) (Tropic.fork q22 16 (fun h => q82) (Tropic.fork q22 17 (fun h => q25) fun h => q31)))) }) 8 (Tropic.Step.cost q22 (Ej 5)) 15 rfl rfl
   have q84 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q83 q76) _ (@Tropic.Mag.weak q22 _ q74 q29 _ _ (@Tropic.spot_intro q22 _ 7 _ 15 rfl rfl) _ _ q83 (@Tropic.Step.cost_lb q22 _) (Tropic.Step.cmp_z _ _ _ _ q35)
     (@Tropic.Mag.twoMark q22 q74))
   have q85 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q22 _ _ _ (@Tropic.Mag.ofOne q22 _ _ (@Tropic.spot_intro q22 _ 1 q23 15 rfl rfl))) _ q84
   have q86 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q22 _ 1 q23 15 rfl rfl) _ _ (@Tropic.spot_intro q22 _ 7 _ 15 rfl rfl) q35 q36 _ q85 (@Tropic.checked q22 _ _ 15 rfl (@Eq.refl Bool true))
   have q87 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 10 rfl)
   have q88 := @Iff.mp _ (¬Tropic.Cmp q22 (Ej 5) (Ej 10) q23) (@Iff.refl _) q87
   have q89 := Tropic.spot_intro q22 ({ base := 15, env := Tropic.fork q22 8 (Tropic.fork q22 3 (Tropic.fork q22 1 (Tropic.fork q22 0 (fun h => q77) fun h => q23) (Tropic.fork q22 2 (fun h => q51) fun h => q56)) (Tropic.fork q22 5
                                          (Tropic.fork q22 4 (fun h => q68) fun h => q30) (Tropic.fork q22 6 (fun h => Scale.v feeScale) (Tropic.fork q22 7 (fun h => Ej 5) fun h => Tropic.Step.cost q22 (Ej 5))))) (Tropic.fork q22 13
     (Tropic.fork q22 10 (Tropic.fork q22 9 (fun h => Ej 10) fun h => Tropic.Step.cost q22 (Ej 10)) (Tropic.fork q22 11 (fun h => Ej 14) (Tropic.fork q22 12 (fun h => q78) fun h => q79))) (Tropic.fork q22 15 (Tropic.fork q22 14 (fun h =>
     q80) fun h => q81) (Tropic.fork q22 16 (fun h => q82) (Tropic.fork q22 17 (fun h => q25) fun h => q31)))) }) 9 (Ej 10) 15 rfl rfl
   have q90 := Tropic.spot_intro q22 ({ base := 15, env := Tropic.fork q22 8 (Tropic.fork q22 3 (Tropic.fork q22 1 (Tropic.fork q22 0 (fun h => q77) fun h => q23) (Tropic.fork q22 2 (fun h => q51) fun h => q56)) (Tropic.fork q22 5
                                          (Tropic.fork q22 4 (fun h => q68) fun h => q30) (Tropic.fork q22 6 (fun h => Scale.v feeScale) (Tropic.fork q22 7 (fun h => Ej 5) fun h => Tropic.Step.cost q22 (Ej 5))))) (Tropic.fork q22 13
     (Tropic.fork q22 10 (Tropic.fork q22 9 (fun h => Ej 10) fun h => Tropic.Step.cost q22 (Ej 10)) (Tropic.fork q22 11 (fun h => Ej 14) (Tropic.fork q22 12 (fun h => q78) fun h => q79))) (Tropic.fork q22 15 (Tropic.fork q22 14 (fun h =>
     q80) fun h => q81) (Tropic.fork q22 16 (fun h => q82) (Tropic.fork q22 17 (fun h => q25) fun h => q31)))) }) 10 (Tropic.Step.cost q22 (Ej 10)) 15 rfl rfl
   have q91 := Tropic.Mag.weak _ _ _ q29 _ _ q89 _ _ q90 (Tropic.Step.cost_lb q22 (Ej 10)) (Tropic.Step.cmp_z _ _ _ _ q88) (Tropic.Mag.twoMark q22 q74)
   have q92 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q22 _ q74 _ _ (@Tropic.spot_intro q22 _ 10 _ 15 rfl rfl) (@Tropic.Mag.rightMark q22 q74 _ _ (Tropic.Mag.rootMark q22 q74))) _ q91
   have q93 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q22 _ q74 _ (@Tropic.Mag.ofOne q22 _ _ (@Tropic.spot_intro q22 _ 1 q23 15 rfl rfl))) _ q92
   have q94 := Tropic.spot_intro q22 ({ base := 15, env := Tropic.fork q22 8 (Tropic.fork q22 3 (Tropic.fork q22 1 (Tropic.fork q22 0 (fun h => q77) fun h => q23) (Tropic.fork q22 2 (fun h => q51) fun h => q56)) (Tropic.fork q22 5
                                          (Tropic.fork q22 4 (fun h => q68) fun h => q30) (Tropic.fork q22 6 (fun h => Scale.v feeScale) (Tropic.fork q22 7 (fun h => Ej 5) fun h => Tropic.Step.cost q22 (Ej 5))))) (Tropic.fork q22 13
     (Tropic.fork q22 10 (Tropic.fork q22 9 (fun h => Ej 10) fun h => Tropic.Step.cost q22 (Ej 10)) (Tropic.fork q22 11 (fun h => Ej 14) (Tropic.fork q22 12 (fun h => q78) fun h => q79))) (Tropic.fork q22 15 (Tropic.fork q22 14 (fun h =>
     q80) fun h => q81) (Tropic.fork q22 16 (fun h => q82) (Tropic.fork q22 17 (fun h => q25) fun h => q31)))) }) 1 q23 15 rfl rfl
   have q95 := Tropic.checked q22 ({ base := 15, env := Tropic.fork q22 8 (Tropic.fork q22 3 (Tropic.fork q22 1 (Tropic.fork q22 0 (fun h => q77) fun h => q23) (Tropic.fork q22 2 (fun h => q51) fun h => q56)) (Tropic.fork q22 5
                                       (Tropic.fork q22 4 (fun h => q68) fun h => q30) (Tropic.fork q22 6 (fun h => Scale.v feeScale) (Tropic.fork q22 7 (fun h => Ej 5) fun h => Tropic.Step.cost q22 (Ej 5))))) (Tropic.fork q22 13
     (Tropic.fork q22 10 (Tropic.fork q22 9 (fun h => Ej 10) fun h => Tropic.Step.cost q22 (Ej 10)) (Tropic.fork q22 11 (fun h => Ej 14) (Tropic.fork q22 12 (fun h => q78) fun h => q79))) (Tropic.fork q22 15 (Tropic.fork q22 14 (fun h =>
     q80) fun h => q81) (Tropic.fork q22 16 (fun h => q82) (Tropic.fork q22 17 (fun h => q25) fun h => q31)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 9))))))) 15 rfl rfl
   have q96 := Tropic.Mag.forceOut _ _ _ _ _ _ q94 _ _ q89 q88 q36 _ q93 q95
   have q106 := fun (q104 : Tropic.Good q22 false false q77) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q104)
   have q119 := Tropic.spot_intro q22 ({ base := 15, env := Tropic.fork q22 8 (Tropic.fork q22 3 (Tropic.fork q22 1 (Tropic.fork q22 0 (fun h => q77) fun h => q23) (Tropic.fork q22 2 (fun h => q51) fun h => q56)) (Tropic.fork q22 5
                                           (Tropic.fork q22 4 (fun h => q68) fun h => q30) (Tropic.fork q22 6 (fun h => Scale.v feeScale) (Tropic.fork q22 7 (fun h => Ej 5) fun h => Tropic.Step.cost q22 (Ej 5))))) (Tropic.fork q22 13
     (Tropic.fork q22 10 (Tropic.fork q22 9 (fun h => Ej 10) fun h => Tropic.Step.cost q22 (Ej 10)) (Tropic.fork q22 11 (fun h => Ej 14) (Tropic.fork q22 12 (fun h => q78) fun h => q79))) (Tropic.fork q22 15 (Tropic.fork q22 14 (fun h =>
     q80) fun h => q81) (Tropic.fork q22 16 (fun h => q82) (Tropic.fork q22 17 (fun h => q25) fun h => q31)))) }) 0 q77 15 rfl rfl
   have q120 := Tropic.spot_intro q22 ({ base := 15, env := Tropic.fork q22 8 (Tropic.fork q22 3 (Tropic.fork q22 1 (Tropic.fork q22 0 (fun h => q77) fun h => q23) (Tropic.fork q22 2 (fun h => q51) fun h => q56)) (Tropic.fork q22 5
                                           (Tropic.fork q22 4 (fun h => q68) fun h => q30) (Tropic.fork q22 6 (fun h => Scale.v feeScale) (Tropic.fork q22 7 (fun h => Ej 5) fun h => Tropic.Step.cost q22 (Ej 5))))) (Tropic.fork q22 13
     (Tropic.fork q22 10 (Tropic.fork q22 9 (fun h => Ej 10) fun h => Tropic.Step.cost q22 (Ej 10)) (Tropic.fork q22 11 (fun h => Ej 14) (Tropic.fork q22 12 (fun h => q78) fun h => q79))) (Tropic.fork q22 15 (Tropic.fork q22 14 (fun h =>
     q80) fun h => q81) (Tropic.fork q22 16 (fun h => q82) (Tropic.fork q22 17 (fun h => q25) fun h => q31)))) }) 6 (Scale.v feeScale) 15 rfl rfl
   have q129 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 10) 14 rfl)
   have q130 := @Iff.mp _ (¬Tropic.Cmp q22 (Ej 10) (Ej 14) q23) (@Iff.refl _) q129
   have q131 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q22 _ 11 _ 15 rfl rfl) _ _ q94 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q130) (Tropic.Mag.rightMark _ _ _ _ q75)
   have q132 := Tropic.spot_intro q22 ({ base := 15, env := Tropic.fork q22 8 (Tropic.fork q22 3 (Tropic.fork q22 1 (Tropic.fork q22 0 (fun h => q77) fun h => q23) (Tropic.fork q22 2 (fun h => q51) fun h => q56)) (Tropic.fork q22 5
                                           (Tropic.fork q22 4 (fun h => q68) fun h => q30) (Tropic.fork q22 6 (fun h => Scale.v feeScale) (Tropic.fork q22 7 (fun h => Ej 5) fun h => Tropic.Step.cost q22 (Ej 5))))) (Tropic.fork q22 13
     (Tropic.fork q22 10 (Tropic.fork q22 9 (fun h => Ej 10) fun h => Tropic.Step.cost q22 (Ej 10)) (Tropic.fork q22 11 (fun h => Ej 14) (Tropic.fork q22 12 (fun h => q78) fun h => q79))) (Tropic.fork q22 15 (Tropic.fork q22 14 (fun h =>
     q80) fun h => q81) (Tropic.fork q22 16 (fun h => q82) (Tropic.fork q22 17 (fun h => q25) fun h => q31)))) }) 11 (Ej 14) 15 rfl rfl
   have q133 := Tropic.checked q22 ({ base := 15, env := Tropic.fork q22 8 (Tropic.fork q22 3 (Tropic.fork q22 1 (Tropic.fork q22 0 (fun h => q77) fun h => q23) (Tropic.fork q22 2 (fun h => q51) fun h => q56)) (Tropic.fork q22 5
                                        (Tropic.fork q22 4 (fun h => q68) fun h => q30) (Tropic.fork q22 6 (fun h => Scale.v feeScale) (Tropic.fork q22 7 (fun h => Ej 5) fun h => Tropic.Step.cost q22 (Ej 5))))) (Tropic.fork q22 13
     (Tropic.fork q22 10 (Tropic.fork q22 9 (fun h => Ej 10) fun h => Tropic.Step.cost q22 (Ej 10)) (Tropic.fork q22 11 (fun h => Ej 14) (Tropic.fork q22 12 (fun h => q78) fun h => q79))) (Tropic.fork q22 15 (Tropic.fork q22 14 (fun h =>
     q80) fun h => q81) (Tropic.fork q22 16 (fun h => q82) (Tropic.fork q22 17 (fun h => q25) fun h => q31)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))))) 15 rfl rfl
   have q134 := Tropic.Mag.forceOut _ _ _ _ _ _ q94 _ _ q132 q130 q36 _ q131 q133
   let q138 := q37 * Scale.R.val s
   let q139 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q37 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) (Scale.R.val s) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q22)))
   have q140 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q22) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) (Scale.R.val s) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q22)))
   have q141 := @Cash.Proof.preL _ (Tropic.X.NF.setup q22) q37 _ _ _ 1 q140
   have q142 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q22) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q141 rfl
   have q143 := Tropic.X.NF.mul q22 q37 (Scale.R.val s) q138 q40 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) (Scale.R.val s) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q22)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) q139) (@Eq.refl (Hy ℝ) q138) (Tropic.X.NF.atom q22 q37) (Tropic.X.NF.atom q22 (Scale.R.val s)) q142
   let q144 := Scale.R.val q10 / q39
   have q145 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q22) q139
   have q146 := @Cash.Proof.preR _ (Tropic.X.NF.setup q22) q46 _ _ _ 1 q145
   have q147 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q22) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q146 rfl
   have q148 := Tropic.X.NF.mul _ q138 _ q144 _ _ _ (Tropic.Op.divRow q22 q138 q39) q143 (Tropic.X.NF.atom q22 q46) q147
   let q149 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q46 (nat_lit 1) q139)
   let q150 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) (Scale.R.val τ) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q22)))
   let q151 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q149 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) (Scale.R.val τ) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q22))))
   have q152 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q22) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) (Scale.R.val τ) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q22))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q153 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q22) q149
   have q154 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q22) _ _ _ _ _ q152 q153
   have q155 := Tropic.X.NF.sub q22 q144 (Scale.R.val τ) q78 q149 q150 q151 (Tropic.Op.subRow q22 q144 (Scale.R.val τ)) q148 (Tropic.X.NF.atom q22 (Scale.R.val τ)) q154
   let q156 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q79 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q22))
   have q157 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q22) q156
   have q158 := @Cash.Proof.preL _ (Tropic.X.NF.setup q22) (Scale.R.val s) _ _ _ 1 q157
   have q159 := @Cash.Proof.preL _ (Tropic.X.NF.setup q22) q37 _ _ _ 1 q158
   have q160 := @Cash.Proof.preL _ (Tropic.X.NF.setup q22) q46 _ _ _ 1 q159
   have q161 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q22) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q160 rfl
   have q162 := @Cash.Proof.preL _ (Tropic.X.NF.setup q22) (Scale.R.val τ) _ _ _ 1 q157
   have q163 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q22) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q162 rfl
   let q164 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q46 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q37 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q22) (Scale.R.val s) (nat_lit 1) q156)))
   let q165 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) (Scale.R.val τ) (nat_lit 1) q156)
   have q166 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q22) q164 q165
   have q167 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q22) _ _ _ _ _ _ q161 q163 q166
   let q168 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q165 q164
   have q169 := Tropic.X.NF.mul q22 q78 q79 q80 q151 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) q156) q168 rfl q155 (Tropic.X.NF.atom q22 q79) q167
   let q172 := q24 - q79
   let q180 := Tropic.Mag.join q22 (Tropic.Mag.join q22 q72 (Ej 10)) q73
   have q181 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q22 q180)
   have q182 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q181)
   have q183 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q83 q182) _ (@Tropic.Mag.weak q22 _ q180 q29 _ _ (@Tropic.spot_intro q22 _ 7 _ 15 rfl rfl) _ _ q83 (@Tropic.Step.cost_lb q22 _) (Tropic.Step.cmp_z _ _ _ _ q35)
     (@Tropic.Mag.twoMark q22 q180))
   have q184 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q22 _ _ _ (@Tropic.Mag.ofOne q22 _ _ q94)) _ q183
   have q185 := Tropic.Mag.forceOut _ _ _ _ _ _ q94 _ _ (@Tropic.spot_intro q22 _ 7 _ 15 rfl rfl) q35 q36 _ q184 (@Tropic.checked q22 _ _ 15 rfl (@Eq.refl Bool true))
   have q186 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q22 _ q180 _ (@Tropic.Mag.ofOne q22 _ _ q94)) _ (@Tropic.Mag.plus q22 _ q180 _ (@Tropic.Mag.marked q22 _ q180 _ _ q90 (@Tropic.Mag.rightMark q22 q180 q72 _ q181)) _
     (@Tropic.Mag.weak q22 _ q180 q29 _ _ q89 _ _ q90 (Tropic.Step.cost_lb q22 (Ej 10)) (Tropic.Step.cmp_z _ _ _ _ q88) (@Tropic.Mag.twoMark q22 q180)))
   have q187 := Tropic.Mag.forceOut _ _ _ _ _ _ q94 _ _ q89 q88 q36 _ q186 q95
   have q188 := Tropic.Mag.forceOut _ _ _ _ _ _ q94 _ _ q132 q130 q36 _ (@Tropic.Mag.weak q22 _ q180 q73 _ _ q132 q23 _ q94 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q130) (@Tropic.Mag.rightMark q22 q180 _ q73
     (Tropic.Mag.rootMark q22 q180))) q133
   have q189 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q185 q187) q188
   have q194 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q22 _ q72 _ _ q83 (@Tropic.Mag.rightMark q22 q72 _ _ (@Tropic.Mag.rootMark q22 q72))) _ (@Tropic.Mag.weak q22 _ q72 q29 _ _ (@Tropic.spot_intro q22 _ 7 _ 15 rfl rfl) _ _ q83
     (@Tropic.Step.cost_lb q22 _) (Tropic.Step.cmp_z _ _ _ _ q35) (@Tropic.Mag.twoMark q22 q72))
   have q195 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q22 _ q72 _ (@Tropic.Mag.ofOne q22 _ _ q94)) _ q194
   have q196 := Tropic.Mag.forceOut _ _ _ _ _ _ q94 _ _ (@Tropic.spot_intro q22 _ 7 _ 15 rfl rfl) q35 q36 _ q195 (@Tropic.checked q22 _ _ 15 rfl (@Eq.refl Bool true))
   have q202 := fun (q193 : Tropic.Cmp q22 q29 q77 q23) => have q197 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q22 _ q72 _ (@Tropic.Mag.negUnit q22 _ _ (@Tropic.Mag.ofOne q22 _ _ q94))) _
     (@Tropic.Mag.weak q22 _ q72 q29 q77 _ q119 q23 _ q94 q193 q106 (@Tropic.Mag.twoMark q22 q72)) :); have q198 := (Tropic.Mag.forceMark _ _ _ _ _ q119 _ q197 (@Tropic.checked q22 _ _ 15 rfl (@Eq.refl Bool true)) :);
     have q199 := (Tropic.Mag.weak _ _ _ _ _ _ q89 _ _ q94 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q88) q198 :); have q200 := (Tropic.Mag.forceOut _ _ _ _ _ _ q94 _ _ q89 q88 q36 _ q199 (@Tropic.checked q22 _ _ 15 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q196 q200) :)
   have q203 := Tropic.Mag.weak _ _ _ q29 _ _ q119 _ _ q120 (Tropic.Step.cost_ub _ _ q202) q106 (Tropic.Mag.twoMark q22 q180)
   have q204 := Tropic.Mag.plus _ _ _ _ q203 _ (@Tropic.Mag.weak q22 _ q180 _ _ _ q120 q23 _ q94 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link q22 q29 q77 _ (Tropic.Step.cost_ub _ _ q202) q106)
     (@Tropic.Mag.rightMark q22 q180 q72 _ q181))
   have q205 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q22 _ q180 _ (@Tropic.Mag.negUnit q22 _ _ (@Tropic.Mag.ofOne q22 _ _ q94))) _ q204
   have q206 := Tropic.Mag.forceMark _ _ _ _ _ q119 _ q205 (@Tropic.checked q22 _ _ 15 rfl (@Eq.refl Bool true))
   let q219 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q81 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q22)))
   have q221 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q22) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q81 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q22))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q222 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q22) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q81 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q22))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q223 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q22) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) q156)
   have q224 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q22) _ _ _ _ _ q222 q223
   have q225 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q22 q79 q81) (Tropic.X.NF.atom q22 q79) (Tropic.X.NF.atom q22 q81) q224
   have q226 := Iff.mp (@RTrop.le z.G (Sub.dim U) (dim a.X)) (@Sub.dim_le z.G (Input.sig z) m.C a.X U)
   have q227 := @Iff.mp _ (Tropic.Good q22 true true (Tropic.Op.sub q22 q79 q81)) (Tropic.Op.leSub q22 q79 q81) q226
   have q228 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q22) q156 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q229 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q22) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q22))
   have q230 := @Cash.Proof.both _ (Tropic.X.NF.setup q22) _ _ _ _ _ _ _ q222 q228 q229
   have q231 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q79 _ _ _ q225 q227) q230
   have q232 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q22) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨0, 1, 0⟩) q156)
   have q233 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q22) _ _ _ _ _ q222 q232
   have q235 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q22) q156 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q239 := Tropic.X.D.good q22 true q172 false q79 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) q156) (Tropic.X.NF.atom q22 q79) (@Iff.mp _ _ (@RTrop.le _ _ _) (@Sub.dim_nonneg _ _ _ _ U))
   have q240 := Tropic.X.NF.sub q22 (Tropic.Step.zero q22) q79 q172 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q22)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) q156) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22)
     (⟨0, 1, 0⟩) q156) (Tropic.Op.subRow q22 (Tropic.Step.zero q22) q79) rfl (Tropic.X.NF.atom q22 q79) q235
   let q245 := q37 * Scale.R.val t
   let q246 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q37 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) (Scale.R.val t) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q22)))
   have q247 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q22) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) (Scale.R.val t) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q22)))
   have q248 := @Cash.Proof.preL _ (Tropic.X.NF.setup q22) q37 _ _ _ 1 q247
   have q249 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q22) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q248 rfl
   have q250 := Tropic.X.NF.mul q22 q37 (Scale.R.val t) q245 q40 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) (Scale.R.val t) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q22)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) q246) (@Eq.refl (Hy ℝ) q245) (Tropic.X.NF.atom q22 q37) (Tropic.X.NF.atom q22 (Scale.R.val t)) q249
   let q251 := Scale.R.val q14 / q39
   have q252 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q22) q246
   have q253 := @Cash.Proof.preR _ (Tropic.X.NF.setup q22) q46 _ _ _ 1 q252
   have q254 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q22) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q253 rfl
   have q255 := Tropic.X.NF.mul _ q245 _ q251 _ _ _ (Tropic.Op.divRow q22 q245 q39) q250 (Tropic.X.NF.atom q22 q46) q254
   let q256 := Scale.R.val (rate d)
   have q257 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q22) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q256 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q22)))
   have q258 := @Cash.Proof.preR _ (Tropic.X.NF.setup q22) q46 _ _ _ 1 q257
   have q259 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q22) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q258 rfl
   have q260 := Tropic.X.NF.mul _ q256 _ (q256 / q39) _ _ _ (Tropic.Op.divRow q22 q256 q39) (Tropic.X.NF.atom q22 q256) (Tropic.X.NF.atom q22 q46) q259
   let q261 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q46 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q256 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q22)))
   let q262 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) q261
   let q263 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q262 q150
   have q264 := @Eq.refl (Hy ℝ) (Scale.R.val τ + Scale.R.val q15)
   have q265 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q22) q150 q262
   have q266 := Tropic.X.NF.add q22 (Scale.R.val τ) (q256 / q39) (Scale.R.val τ + Scale.R.val q15) q150 q262 q263 q264 (Tropic.X.NF.atom q22 (Scale.R.val τ)) q260 q265
   let q267 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q46 (nat_lit 1) q246)
   let q268 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨0, 1, 0⟩) q261) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨0, 1, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) (Scale.R.val τ) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q22))))) q267
   have q269 := Tropic.Op.subRow q22 q251 (Scale.R.val τ + Scale.R.val q15)
   have q270 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q22) q267
   have q271 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q22) q261 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q272 := @Cash.Proof.both _ (Tropic.X.NF.setup q22) _ _ _ _ _ _ _ q271 q152 q229
   have q273 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q22) _ _ _ _ _ q272 q270
   have q274 := Tropic.X.NF.sub q22 q251 (Scale.R.val τ + Scale.R.val q15) q82 q267 q263 q268 q269 q255 q266 q273
   let q275 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q22))
   have q276 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q22) q275
   have q277 := @Cash.Proof.preL _ (Tropic.X.NF.setup q22) q256 _ _ _ 1 q276
   have q278 := @Cash.Proof.preL _ (Tropic.X.NF.setup q22) q46 _ _ _ 1 q277
   have q279 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q22) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q278 (@Eq.refl Bool true)
   have q280 := @Cash.Proof.preL _ (Tropic.X.NF.setup q22) (Scale.R.val τ) _ _ _ 1 q276
   have q281 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q22) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q280 rfl
   have q282 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q22) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q46 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q256
     (nat_lit 1) q275))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) (Scale.R.val τ) (nat_lit 1) q275))
   have q283 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q22) _ _ _ _ _ _ q279 q281 q282
   have q284 := @Cash.Proof.preL _ (Tropic.X.NF.setup q22) (Scale.R.val t) _ _ _ 1 q276
   have q285 := @Cash.Proof.preL _ (Tropic.X.NF.setup q22) q37 _ _ _ 1 q284
   have q286 := @Cash.Proof.preL _ (Tropic.X.NF.setup q22) q46 _ _ _ 1 q285
   have q287 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q22) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q286 (@Eq.refl Bool true)
   let q288 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) (Scale.R.val τ) (nat_lit 1) q275)) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q22) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q46 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q256 (nat_lit 1) q275)))
   let q289 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q46 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q37 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q22) (Scale.R.val t) (nat_lit 1) q275)))
   have q290 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q22) q288 q289
   have q291 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q22) _ _ _ _ _ _ q283 q287 q290
   let q292 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q288 q289
   have q293 := Tropic.X.NF.mul q22 q82 q25 q31 q268 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) q275) q292 rfl q274 (Tropic.X.NF.atom q22 q25) q291
   have q295 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q22) q164 q289
   have q296 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q22) q165 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q289 q164)
   have q297 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q22) _ _ _ _ _ q295 q296
   have q298 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q22) q288 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q165 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q289 q164))
   have q299 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q22) _ _ _ _ _ q297 q298
   have q300 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q22) q69 q288
   have q301 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q22) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q288 q69) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q165 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q289 q164))
   have q302 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q22) _ _ _ _ _ q300 q301
   let q304 := Scale.R.val (testCost d a ⊥)
   have q305 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q22) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q46 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q22)))
   have q306 := @Cash.Proof.preL _ (Tropic.X.NF.setup q22) q304 _ _ _ 1 q305
   have q307 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q22) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q306 (@Eq.refl Bool true)
   have q308 := Tropic.X.NF.mul _ q304 _ (q304 / q39) _ _ _ (Tropic.Op.divRow q22 q304 q39) (Tropic.X.NF.atom q22 q304) (Tropic.X.NF.atom q22 q46) q307
   let q309 := Scale.R.val (free d τ a U V)
   let q310 := Scale.R.val (testCost d a ⊥ / q3) - q309
   let q311 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q304 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q46 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q22))))
   let q312 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q309 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q22)))
   let q313 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q311 q312
   have q314 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q22) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q309 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q22))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q315 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q22) q311
   have q316 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q22) _ _ _ _ _ q314 q315
   have q317 := Tropic.X.NF.sub q22 (q304 / q39) q309 q310 q311 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q22) q309 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q22)))) q313 (Tropic.Op.subRow q22 (q304 / q39) q309) q308 (Tropic.X.NF.atom q22 q309) q316
   let q318 := q19 + Scale.R.val q8
   let q319 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q64 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q65 q311)
   let q320 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q319 q312
   have q321 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q22) q319 q312
   have q322 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q22) q311 q65
   have q323 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q22) q64 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q65 q311)
   have q324 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q22) _ _ _ _ _ q322 q323
   have q325 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q22) _ _ _ _ _ q324 q321
   have q326 := Tropic.X.NF.add q22 q310 q68 q318 q313 q69 q320 (@Eq.refl (Hy ℝ) q318) q317 q70 q325
   let q327 := Scale.R.val q9 + Scale.R.val q12
   let q328 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q319 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q165 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q312 q164))
   have q329 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q22) q312 q164
   have q330 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q22) q165 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q312 q164)
   have q331 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q22) _ _ _ _ _ q329 q330
   have q332 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q22) q319 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q165 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q312 q164))
   have q333 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q22) _ _ _ _ _ q331 q332
   have q334 := Tropic.X.NF.add q22 q318 q80 q327 q320 q168 q328 (@Eq.refl (Hy ℝ) q327) q326 q169 q333
   have q335 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q22) q319 q288
   have q336 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q22) q312 q289
   have q337 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q22) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q312 q289) q164
   have q338 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q22) _ _ _ _ _ q336 q337
   have q339 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q22) q165 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q312 q289) q164)
   have q340 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q22) _ _ _ _ _ q338 q339
   have q341 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q22) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q288 q319) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q165 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22)
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q312 q289) q164))
   have q342 := @Cash.Proof.both _ (Tropic.X.NF.setup q22) _ _ _ _ _ _ _ q335 q340 q341
   let q343 := Scale.R.val q13 + Scale.R.val q17
   let q344 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q288 q319) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q165 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22)
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q22) q312 q289) q164))
   have q345 := Tropic.X.NF.add q22 q327 q31 q343 q328 q292 q344 rfl q334 q293 q342
   have q346 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q22) q288 q319
   have q347 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q22) q65 q311
   have q348 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q22) _ _ _ _ _ q347 q323
   have q349 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q22) _ _ _ _ _ q348 q346
   have q350 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q22) q289 q312
   have q351 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q22) _ _ _ _ _ q350 q337
   have q352 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q22) _ _ _ _ _ q351 q339
   have q353 := @Cash.Proof.both _ (Tropic.X.NF.setup q22) _ _ _ _ _ _ _ q349 q352 q341
   have q354 := Tropic.X.NF.sub _ q343 q310 q30 _ _ _ (@Tropic.Op.subRow q22 _ _) q345 q317 q353
   have q379 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q22) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) q275)
   have q380 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q22) _ _ _ _ _ q222 q379
   have q381 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q22 q25 q81) (Tropic.X.NF.atom q22 q25) (Tropic.X.NF.atom q22 q81) q380
   have q382 := Iff.mp (@RTrop.le z.G (Sub.dim V) (dim a.X)) (@Sub.dim_le z.G (Input.sig z) m.C a.X V)
   have q383 := @Iff.mp _ (Tropic.Good q22 true true (Tropic.Op.sub q22 q25 q81)) (Tropic.Op.leSub q22 q25 q81) q382
   have q384 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q22) q275 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q385 := @Cash.Proof.both _ (Tropic.X.NF.setup q22) _ _ _ _ _ _ _ q384 q222 q229
   have q386 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q25 _ _ _ q381 q383) q385
   have q387 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q22) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨0, 1, 0⟩) q275)
   have q388 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q22) _ _ _ _ _ q222 q387
   have q390 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q22) q275 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q394 := Tropic.X.D.good q22 true q26 false q25 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) q275) (Tropic.X.NF.atom q22 q25) (@Iff.mp _ _ (@RTrop.le _ _ _) (@Sub.dim_nonneg _ _ _ _ V))
   have q395 := Tropic.X.NF.sub q22 (Tropic.Step.zero q22) q25 q26 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q22)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) q275) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22)
     (⟨0, 1, 0⟩) q275) (Tropic.Op.subRow q22 (Tropic.Step.zero q22) q25) rfl (Tropic.X.NF.atom q22 q25) q390
   have q398 := fun (q1 : ¬AlmostEq (Scale.v feeScale) q18 q19) => have q33 := (fun (q32 : ¬Tropic.Cmp q22 (Scale.v feeScale) q23 q30) => q1 (@Iff.mpr _ _ (@Iff.refl _) q32) :); have q98 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q33) q36 :); have q136 := (fun (q71 : Tropic.Cmp q22 q29 q30 q68) => have q100 := (fun (q97 : Tropic.Good q22 false false q51) => Tropic.Step.cmp_link _ _ _ _ q71 q98
     (Tropic.Step.prod_left q22 q51 q56 q68 rfl q97) :); have q101 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q22 _ q74 _ (@Tropic.Mag.negUnit q22 _ _ (@Tropic.Mag.ofOne q22 _ _ q94))) _ (@Tropic.Mag.ofUnit q22 _ q74 _
     (@Tropic.Mag.ofMul q22 _ q51 _ (@Tropic.spot_intro q22 _ 2 q51 15 rfl rfl) q56 _ (@Tropic.spot_intro q22 _ 3 q56 15 rfl rfl) q68 _ (@Tropic.spot_intro q22 _ 4 q68 15 rfl rfl) rfl (@Tropic.Step.cmp_link q22 q29 q30 q68 q71 q98))) :);
     have q103 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q22 _ q73 _ (@Tropic.Mag.negUnit q22 _ _ (@Tropic.Mag.ofOne q22 _ _ q94))) _ (@Tropic.Mag.ofUnit q22 _ q73 _ (@Tropic.Mag.ofMul q22 _ q51 _
     (@Tropic.spot_intro q22 _ 2 q51 15 rfl rfl) q56 _ (@Tropic.spot_intro q22 _ 3 q56 15 rfl rfl) q68 _ (@Tropic.spot_intro q22 _ 4 q68 15 rfl rfl) rfl (@Tropic.Step.cmp_link q22 q29 q30 q68 q71 q98))) :); have q113 := (fun
     (q111 : Tropic.Good q22 false false q56) => Tropic.Step.cmp_link _ _ _ _ q71 q98 (Tropic.Step.prod_right q22 q51 q56 q68 rfl q111) :); have q114 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q22 _ 3 q56 15 rfl rfl) _ _ q94 m_tr q113 (Tropic.Mag.rootMark q22 q73) :); have q115 := (Tropic.Mag.plus _ _ _ _ q114 _ (@Tropic.Mag.weak q22 _ q73 q29 q30 _ (@Tropic.spot_intro q22 _ 5 q30 15 rfl rfl) q68 _
     (@Tropic.spot_intro q22 _ 4 q68 15 rfl rfl) q71 q98 (Tropic.Mag.twoMark q22 q73)) :); have q118 := (fun (q102 : Tropic.Cmp q22 q29 q77 q23) => have q107 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q22 _ 0 q77 15 rfl rfl) _ _ q94 q102 q106 (Tropic.Mag.twoMark q22 q73) :); have q108 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q22 _ q73 _ (@Tropic.Mag.negUnit q22 _ _
     (@Tropic.Mag.ofOne q22 _ _ q94))) _ q107 :); have q109 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q22 _ 0 q77 15 rfl rfl) _ q108 (@Tropic.checked q22 _ _ 15 rfl (@Eq.refl Bool true)) :);
     have q110 := (Tropic.Mag.weak _ _ _ _ _ _ q94 _ _ (@Tropic.spot_intro q22 _ 5 q30 15 rfl rfl) (Classical.byContradiction q33) q36 q109 :); have q116 := (Tropic.Mag.plus _ _ _ _ q103 _ (Tropic.Mag.plus _ _ _ _ q110 _ q115) :);
     have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q22 _ 2 q51 15 rfl rfl) _ _ q94 (@Iff.mp _ _ (@Iff.refl _) (@Numbers.edge z qi1 m p d τ r s t n)) q100 _ q116 (@Tropic.checked q22 _ _ 15 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ q117 :) :); have q121 := (Tropic.Mag.weak _ _ _ q29 _ _ q119 _ _ q120 (Tropic.Step.cost_ub _ _ q118) q106 (Tropic.Mag.twoMark q22 q74) :); have q122 := (Tropic.Mag.plus _ _ _ _ q121 _
     (@Tropic.Mag.weak q22 _ q74 _ _ _ q120 q23 _ q94 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link q22 q29 q77 _ (Tropic.Step.cost_ub _ _ q118) q106) (@Tropic.Mag.rightMark q22 q74 _ _ (Tropic.Mag.rootMark q22 q74))) :);
     have q123 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q22 _ q74 _ (@Tropic.Mag.negUnit q22 _ _ (@Tropic.Mag.ofOne q22 _ _ q94))) _ q122 :); have q124 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q22 _ 0 q77 15 rfl rfl) _ q123 (@Tropic.checked q22 _ _ 15 rfl (@Eq.refl Bool true)) :); have q125 := (Tropic.Mag.weak _ _ _ _ _ _ q94 _ _ (@Tropic.spot_intro q22 _ 5 q30 15 rfl rfl)
     (Classical.byContradiction q33) q36 q124 :); have q126 := (Tropic.Mag.plus _ _ _ _ q125 _ (@Tropic.Mag.plus q22 _ q74 _ (@Tropic.Mag.weak q22 _ q74 q73 q56 _ (@Tropic.spot_intro q22 _ 3 q56 15 rfl rfl) q23 _ q94 m_tr q113
     (@Tropic.Mag.rightMark q22 q74 q72 q73 q75)) _ (@Tropic.Mag.weak q22 _ q74 q29 q30 _ (@Tropic.spot_intro q22 _ 5 q30 15 rfl rfl) q68 _ (@Tropic.spot_intro q22 _ 4 q68 15 rfl rfl) q71 q98 (Tropic.Mag.twoMark q22 q74))) :);
     have q127 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q22 _ 2 q51 15 rfl rfl) _ _ q94 (@Iff.mp _ _ (@Iff.refl _) (@Numbers.edge z qi1 m p d τ r s t n)) q100 _ (Tropic.Mag.plus _ _ _ _ q101 _ q126)
     (@Tropic.checked q22 _ _ 15 rfl (@Eq.refl Bool true)) :); have q128 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q86 q96) q127 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q128 q134) :) :);
     have q137 := (Tropic.X.D.small q22 false q30 false q68 q69 q70 q136 :); have q207 := (Tropic.Mag.weak _ _ _ _ _ _ q94 _ _ (@Tropic.spot_intro q22 _ 5 q30 15 rfl rfl) (Classical.byContradiction q33) q36 q206 :); have q243 := (fun
     (q170 : Tropic.Cmp q22 q29 q30 q80) => have q175 := (fun (q173 : q24 = q79) => have q174 := (Tropic.Step.prod_right q22 q78 q79 q80 rfl (@Iff.mp _ _ (@Tropic.Op.eqZero q22 q79) q173) :);
     (Tropic.Step.cmp_link _ _ _ _ q170 q98 q174 :) :); have q176 := (Tropic.Op.impApp _ _ (@Scale.R.gap z.G 0 (Sub.dim U)) (Iff.mpr (Iff.refl (¬q24 = q79)) q175) :); have q178 := (fun (q171 : ¬Tropic.Cmp q22 (Scale.v z.G) q23 q172) =>
     @Iff.mp _ (¬¬Grow (Scale.v z.G) 1 q172) (@Iff.refl _) q176 (@Iff.mpr _ _ (@Iff.refl _) q171) :); have q192 := (fun (q190 : Tropic.Good q22 false false q78) => Tropic.Step.cmp_link _ _ _ _ q170 q98
     (Tropic.Step.prod_left q22 q78 q79 q80 rfl q190) :); have q208 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q22 _ q180 _ (@Tropic.Mag.ofMul q22 _ q78 _ (@Tropic.spot_intro q22 _ 12 q78 15 rfl rfl) q79 _
     (@Tropic.spot_intro q22 _ 13 q79 15 rfl rfl) q80 _ (@Tropic.spot_intro q22 _ 14 q80 15 rfl rfl) rfl (@Tropic.Step.cmp_link q22 q29 q30 q80 q170 q98))) _ q207 :); have q209 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q22 _ q180 _
     (@Tropic.Mag.negUnit q22 _ _ (@Tropic.Mag.ofOne q22 _ _ q94))) _ q208 :); have q212 := (fun (q210 : Tropic.Good q22 false false q79) => Tropic.Step.cmp_link _ _ _ _ q170 q98 (Tropic.Step.prod_right q22 q78 q79 q80 rfl q210) :);
     have q218 := (fun (q179 : Tropic.Promo q22 true q79 q81) => have q213 := (Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.promo_cmp _ _ _ _ q179) q212 :); have q214 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q22 _ 15 q81 15 rfl rfl) _ _ q94 (@Seat.Rated.mass _ qi1 _ _ _ ha) q213 (@Tropic.Mag.rightMark q22 q180 _ q73 (Tropic.Mag.rootMark q22 q180)) :); have q215 := (Tropic.Mag.plus _ _ _ _ q214 _
     (@Tropic.Mag.plus q22 _ q180 _ (@Tropic.Mag.weak q22 _ q180 q29 q30 _ (@Tropic.spot_intro q22 _ 5 q30 15 rfl rfl) q80 _ (@Tropic.spot_intro q22 _ 14 q80 15 rfl rfl) q170 q98 (Tropic.Mag.twoMark q22 q180)) _
     (@Tropic.Mag.weak q22 _ q180 q29 q79 _ (@Tropic.spot_intro q22 _ 13 q79 15 rfl rfl) q81 _ (@Tropic.spot_intro q22 _ 15 q81 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q179) q212 (Tropic.Mag.twoMark q22 q180))) :);
     have q216 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q22 _ 12 q78 15 rfl rfl) _ _ q94 (@Iff.mp _ _ (@Iff.refl _) (@Numbers.lo z qi1 m p d τ r s t n)) q192 _ (Tropic.Mag.plus _ _ _ _ q209 _ q215)
     (@Tropic.checked q22 _ _ 15 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q189 q216) :) :); have q220 := (Tropic.X.D.lack q22 q79 true q81 q219 (Tropic.X.NF.atom q22 q81) q218 :);
     have q234 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q220 q221) q231 q233 :); have q236 := (Tropic.X.D.doneNeg _ _ _ _ _ q234 (Tropic.X.NF.atom q22 q79) q235 :); have q237 := (Tropic.X.D.good q22 true q172 true q79
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) q156) (Tropic.X.NF.atom q22 q79) q236 :); have q238 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q237 q228) (@Tropic.X.NF.sub q22 _ q79 q172 _ _ _
     (@Tropic.Op.subRow q22 _ q79) rfl (Tropic.X.NF.atom q22 q79) q235) :); have q241 := (Tropic.Step.sign_zero _ _ q238 (Tropic.X.D.doneNeg _ _ _ _ _ q239 q240 q228) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q178) q36 q241 :) :); have q244 := (Tropic.X.D.small q22 false q30 false q80 q168 q169 q243 :); have q356 := (fun (q28 : ¬Tropic.Cmp q22 q29 q30 q31) =>
     have q294 := (Tropic.X.D.small q22 false q30 false q31 q292 q293 q28 :); have q303 := (Tropic.X.D.plus _ _ _ _ _ _ q137 (Tropic.X.D.plus _ _ _ _ _ _ q244 q294 q299) q302 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q33) q36 (Tropic.X.D.donePos _ _ _ _ q303 q354) :) :); have q359 := (fun (q27 : q24 = q25) => have q357 := (Tropic.Step.prod_right q22 q82 q25 q31 rfl (@Iff.mp _ _ (@Tropic.Op.eqZero q22 q25) q27) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q356) q98 q357 :) :); have q360 := (Tropic.Op.impApp _ _ (@Scale.R.gap z.G 0 (Sub.dim V)) (Iff.mpr (Iff.refl (¬q24 = q25)) q359) :); have q362 := (fun (q20 : ¬Tropic.Cmp q22
     (Scale.v z.G) q23 q26) => @Iff.mp _ (¬¬Grow (Scale.v z.G) 1 q26) (@Iff.refl _) q360 (@Iff.mpr _ _ (@Iff.refl _) q20) :); have q366 := (fun (q364 : Tropic.Good q22 false false q82) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q356) q98 (Tropic.Step.prod_left q22 q82 q25 q31 rfl q364) :); have q367 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q22 _ q180 _ (@Tropic.Mag.ofMul q22 _ q82 _
     (@Tropic.spot_intro q22 _ 16 q82 15 rfl rfl) q25 _ (@Tropic.spot_intro q22 _ 17 q25 15 rfl rfl) q31 _ (@Tropic.spot_intro q22 _ 18 q31 15 rfl rfl) rfl (@Tropic.Step.cmp_link q22 q29 q30 q31
     (Classical.byContradiction q356) q98))) _ q207 :); have q368 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q22 _ q180 _ (@Tropic.Mag.negUnit q22 _ _ (@Tropic.Mag.ofOne q22 _ _ q94))) _ q367 :); have q371 := (fun
     (q369 : Tropic.Good q22 false false q25) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q356) q98 (Tropic.Step.prod_right q22 q82 q25 q31 rfl q369) :); have q377 := (fun (q363 : Tropic.Promo q22 true q25 q81) =>
     have q372 := (Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.promo_cmp _ _ _ _ q363) q371 :); have q373 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q22 _ 15 q81 15 rfl rfl) _ _ q94 (@Seat.Rated.mass _ qi1 _ _ _ ha) q372
     (@Tropic.Mag.rightMark q22 q180 _ q73 (Tropic.Mag.rootMark q22 q180)) :); have q374 := (Tropic.Mag.plus _ _ _ _ q373 _ (@Tropic.Mag.plus q22 _ q180 _ (@Tropic.Mag.weak q22 _ q180 q29 q30 _
     (@Tropic.spot_intro q22 _ 5 q30 15 rfl rfl) q31 _ (@Tropic.spot_intro q22 _ 18 q31 15 rfl rfl) (Classical.byContradiction q356) q98 (Tropic.Mag.twoMark q22 q180)) _ (@Tropic.Mag.weak q22 _ q180 q29 q25 _
     (@Tropic.spot_intro q22 _ 17 q25 15 rfl rfl) q81 _ (@Tropic.spot_intro q22 _ 15 q81 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q363) q371 (Tropic.Mag.twoMark q22 q180))) :); have q375 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q22 _ 16 q82 15 rfl rfl) _ _ q94 (@Iff.mp _ _ (@Iff.refl _) (@Numbers.hi z qi1 m p d τ r s t n)) q366 _ (Tropic.Mag.plus _ _ _ _ q368 _ q374) (@Tropic.checked q22 _ _ 15 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q189 q375) :) :); have q378 := (Tropic.X.D.lack q22 q25 true q81 q219 (Tropic.X.NF.atom q22 q81) q377 :); have q389 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q378 q221) q386 q388 :); have q391 := (Tropic.X.D.doneNeg _ _ _ _ _ q389 (Tropic.X.NF.atom q22 q25) q390 :); have q392 := (Tropic.X.D.good q22 true q26 true q25 (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q22) (⟨1, 0, 0⟩) q275) (Tropic.X.NF.atom q22 q25) q391 :); have q393 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q392 q384) (@Tropic.X.NF.sub q22 _ q25 q26 _ _ _ (@Tropic.Op.subRow q22 _ q25) rfl
     (Tropic.X.NF.atom q22 q25) q390) :); have q396 := (Tropic.Step.sign_zero _ _ q393 (Tropic.X.D.doneNeg _ _ _ _ _ q394 q395 q384) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q362) q36 q396 :)
   exact Classical.byContradiction q398)

theorem heat_mod (d : Menu p) (ha : a.Rated) {U V} (u : a.Safe U) (w : a.Safe V) :
    payScale.Mod (d.heat a U V / d.denom).val := by
  have b (W) : tier z 21 * charge m W ≤ a.deficit W :=
    le_add_of_nonneg_right (mul_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1
                                            have q2 := Input.instLightGMarks z
                                            have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
                                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                            let q6 := Tropic.Step.one q5
                                            have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 14) q6) (@Iff.refl _) q3
                                            have q8 := Tropic.Step.cmp_link q5 (Scale.v payScale) (Ej 14) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                            let q9 := Ej 20
                                            have q10 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Ej 0) (Ej 14)) (Ej 16)) q9) (Scale.v z.G))
                                            have q11 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10)
                                            have q12 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11)
                                            let q13 := Scale.R.val (Scale.res z.G q9)
                                            let q14 := q9 - q13
                                            let q15 := Q 510000000
                                            let q16 := Tropic.Step.cost q5 q15
                                            have q17 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                                                                  (Tropic.fork q5 3 (fun h => Ej 16) fun h => Tropic.Step.cost q5 (Ej 16)))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q9) (Tropic.fork q5 6 (fun h =>
                                              Tropic.Step.cost q5 q9) fun h => Ej 50)) (Tropic.fork q5 8 (fun h => q14) (Tropic.fork q5 9 (fun h => q16) fun h => q15))) }) 2 (Tropic.Step.cost q5 (Ej 14)) 9 rfl rfl
                                            have q18 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q17 q12) _ (@Tropic.Mag.weak q5 _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 _ 9 rfl rfl) _ _ q17 (@Tropic.Step.cost_lb q5 _)
                                              (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.twoMark q5 _))
                                            have q19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 9 rfl rfl))) _ q18
                                            have q20 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                                                                  (Tropic.fork q5 3 (fun h => Ej 16) fun h => Tropic.Step.cost q5 (Ej 16)))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q9) (Tropic.fork q5 6 (fun h =>
                                              Tropic.Step.cost q5 q9) fun h => Ej 50)) (Tropic.fork q5 8 (fun h => q14) (Tropic.fork q5 9 (fun h => q16) fun h => q15))) }) 0 q6 9 rfl rfl
                                            have q21 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                                                                  (Tropic.fork q5 3 (fun h => Ej 16) fun h => Tropic.Step.cost q5 (Ej 16)))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q9) (Tropic.fork q5 6 (fun h =>
                                              Tropic.Step.cost q5 q9) fun h => Ej 50)) (Tropic.fork q5 8 (fun h => q14) (Tropic.fork q5 9 (fun h => q16) fun h => q15))) }) 1 (Ej 14) 9 rfl rfl
                                            have q22 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                                                               (Tropic.fork q5 3 (fun h => Ej 16) fun h => Tropic.Step.cost q5 (Ej 16)))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q9) (Tropic.fork q5 6 (fun h =>
                                              Tropic.Step.cost q5 q9) fun h => Ej 50)) (Tropic.fork q5 8 (fun h => q14) (Tropic.fork q5 9 (fun h => q16) fun h => q15))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                            have q23 := Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ q21 q7 q8 _ q19 q22
                                            have q24 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 16 rfl)
                                            have q25 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 14) (Ej 16) q6) (@Iff.refl _) q24
                                            let q26 := Tropic.Step.two q5
                                            have q27 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                                                                  (Tropic.fork q5 3 (fun h => Ej 16) fun h => Tropic.Step.cost q5 (Ej 16)))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q9) (Tropic.fork q5 6 (fun h =>
                                              Tropic.Step.cost q5 q9) fun h => Ej 50)) (Tropic.fork q5 8 (fun h => q14) (Tropic.fork q5 9 (fun h => q16) fun h => q15))) }) 3 (Ej 16) 9 rfl rfl
                                            have q28 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                                                                  (Tropic.fork q5 3 (fun h => Ej 16) fun h => Tropic.Step.cost q5 (Ej 16)))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q9) (Tropic.fork q5 6 (fun h =>
                                              Tropic.Step.cost q5 q9) fun h => Ej 50)) (Tropic.fork q5 8 (fun h => q14) (Tropic.fork q5 9 (fun h => q16) fun h => q15))) }) 4 (Tropic.Step.cost q5 (Ej 16)) 9 rfl rfl
                                            have q29 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Ej 0) (Ej 14)) (Ej 16)) q9) (Scale.v z.G))
                                            have q30 := Tropic.Mag.weak _ _ _ q26 _ _ q27 _ _ q28 (Tropic.Step.cost_lb q5 (Ej 16)) (Tropic.Step.cmp_z _ _ _ _ q25) q29
                                            have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q11)) _ q30
                                            have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q20)) _ q31
                                            have q33 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                                                               (Tropic.fork q5 3 (fun h => Ej 16) fun h => Tropic.Step.cost q5 (Ej 16)))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q9) (Tropic.fork q5 6 (fun h =>
                                              Tropic.Step.cost q5 q9) fun h => Ej 50)) (Tropic.fork q5 8 (fun h => q14) (Tropic.fork q5 9 (fun h => q16) fun h => q15))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))))) 9 rfl rfl
                                            have q34 := Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ q27 q25 q8 _ q32 q33
                                            have q35 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 16) 20 rfl)
                                            have q36 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 16) q9 q6) (@Iff.refl _) q35
                                            have q37 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                                                                  (Tropic.fork q5 3 (fun h => Ej 16) fun h => Tropic.Step.cost q5 (Ej 16)))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q9) (Tropic.fork q5 6 (fun h =>
                                              Tropic.Step.cost q5 q9) fun h => Ej 50)) (Tropic.fork q5 8 (fun h => q14) (Tropic.fork q5 9 (fun h => q16) fun h => q15))) }) 5 q9 9 rfl rfl
                                            have q38 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                                                                  (Tropic.fork q5 3 (fun h => Ej 16) fun h => Tropic.Step.cost q5 (Ej 16)))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q9) (Tropic.fork q5 6 (fun h =>
                                              Tropic.Step.cost q5 q9) fun h => Ej 50)) (Tropic.fork q5 8 (fun h => q14) (Tropic.fork q5 9 (fun h => q16) fun h => q15))) }) 6 (Tropic.Step.cost q5 q9) 9 rfl rfl
                                            have q39 := Tropic.Mag.weak _ _ _ q26 _ _ q37 _ _ q38 (Tropic.Step.cost_lb q5 q9) (Tropic.Step.cmp_z _ _ _ _ q36) q29
                                            have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q9 _ (@Tropic.spot_intro q5 _ 6 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q9 (Tropic.Mag.leftMark _ _ _ _ q10))) _ q39
                                            have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q20)) _ q40
                                            have q42 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                                                               (Tropic.fork q5 3 (fun h => Ej 16) fun h => Tropic.Step.cost q5 (Ej 16)))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q9) (Tropic.fork q5 6 (fun h =>
                                              Tropic.Step.cost q5 q9) fun h => Ej 50)) (Tropic.fork q5 8 (fun h => q14) (Tropic.fork q5 9 (fun h => q16) fun h => q15))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))))) 9 rfl rfl
                                            have q43 := Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ q37 q36 q8 _ q41 q42
                                            have q44 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q23 q34) q43
                                            have q45 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 20) 50 rfl)
                                            have q46 := @Iff.mp _ (¬Tropic.Cmp q5 q9 (Ej 50) q6) (@Iff.refl _) q45
                                            have q47 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 7 _ 9 rfl rfl) _ _ q20 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q46) (@Tropic.Mag.rightMark q5 _ _ _ q10)
                                            have q48 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                                                                  (Tropic.fork q5 3 (fun h => Ej 16) fun h => Tropic.Step.cost q5 (Ej 16)))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q9) (Tropic.fork q5 6 (fun h =>
                                              Tropic.Step.cost q5 q9) fun h => Ej 50)) (Tropic.fork q5 8 (fun h => q14) (Tropic.fork q5 9 (fun h => q16) fun h => q15))) }) 7 (Ej 50) 9 rfl rfl
                                            have q49 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                                                               (Tropic.fork q5 3 (fun h => Ej 16) fun h => Tropic.Step.cost q5 (Ej 16)))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q9) (Tropic.fork q5 6 (fun h =>
                                              Tropic.Step.cost q5 q9) fun h => Ej 50)) (Tropic.fork q5 8 (fun h => q14) (Tropic.fork q5 9 (fun h => q16) fun h => q15))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 7))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))))) 9 rfl rfl
                                            have q50 := Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ q48 q46 q8 _ q47 q49
                                            have q53 := fun (q51 : ¬Tropic.Cmp q5 (Scale.v z.G) q9 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q5 _ _ _ (Tropic.Mag.joinOut _ _ _ _ q44 q50)
                                              (@Tropic.Mag.forceOut q5 _ _ _ q6 _ q20 q9 _ q37 q51 q8 _ q41 q42))
                                            have q54 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q9) (Classical.byContradiction q53)
                                            have q55 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.G) q6 q14) (@Iff.refl _) q54
                                            let q58 := Scale.R.val m.lip
                                            have q61 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                                              (⟨1, 0, 0⟩) rfl
                                            have q62 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 14) (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                            have q63 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q61 q62
                                            have q64 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (Ej 14) q58) (Tropic.X.NF.atom q5 (Ej 14)) (Tropic.X.NF.atom q5 q58) q63
                                            have q65 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Ej 14) q58)) (Tropic.Op.leSub q5 (Ej 14) q58) (@And.right _ _ (@lip_size z qi1 m))
                                            have q66 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩)
                                              (⟨0, 1, 0⟩) rfl
                                            have q67 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                                            have q68 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q61 q66 q67
                                            have q69 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q15 _ _ _ q64 q65) q68
                                            have q70 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩)
                                              (⟨0, 1, 0⟩) rfl
                                            have q72 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 14) (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                            have q73 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q61 q72
                                            have q74 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Ej 0) q15)) (Tropic.Op.eqSub q5 (Ej 0) q15) (And.left (And.right (Ej_trigger 16)))
                                            have q75 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                                              (⟨1, 0, 0⟩) rfl
                                            have q76 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 0) (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                            have q77 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q75 q76
                                            have q78 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (Ej 0) q15) (Tropic.X.NF.atom q5 (Ej 0)) (Tropic.X.NF.atom q5 q15) q77
                                            have q79 := Tropic.X.D.good _ _ q15 _ _ _ q78 (Tropic.Step.of_zero _ _ false q74)
                                            have q80 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                                              (⟨1, 0, 0⟩) rfl
                                            have q81 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q80 q76
                                            have q82 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (Ej 0) (Ej 14)) (Tropic.X.NF.atom q5 (Ej 0)) (Tropic.X.NF.atom q5 (Ej 14)) q81
                                            have q83 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Ej 0) (Ej 14))) (Tropic.Op.leSub q5 (Ej 0) (Ej 14)) (@And.left _ _ (@Ej_trigger _))
                                            have q84 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩)
                                              (⟨0, 1, 0⟩) rfl
                                            have q85 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q84 q80 q67
                                            have q86 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q15 _ _ _ q82 q83) q85
                                            have q87 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q15 (nat_lit 1) (@Cash.Proof.eps
                                              (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                              (Tropic.X.NF.setup q5))))
                                            have q88 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                              (Tropic.X.NF.setup q5) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                              (Tropic.X.NF.setup q5) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
                                            have q89 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q84 q87 q88
                                            have q90 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q15 (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                            have q91 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q80 q90
                                            have q95 := fun (q60 : ¬Tropic.Promo q5 true q15 q58) => have q71 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q5 q15 _ q58 _ (Tropic.X.NF.atom q5 q58) q60) q70 :);
                                              have q92 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q71 q69 q73) (Tropic.X.D.plus _ _ _ _ _ _ q79 q86 q89) q91 :); have q93 := (Tropic.X.D.doneNeg _ _ _ _ _ q92
                                              (Tropic.X.NF.atom q5 q15) q75 :); (@Iff.mp (0 < q15) (¬Tropic.Good q5 true true q15) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q15) (@And.left _ _ (@Q_large _)) q93 :)
                                            have q97 := fun (q59 : ¬Tropic.Good q5 true false q58) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q95) (Tropic.Step.sign_cover _ _ q59)
                                            have q98 := Tropic.X.D.good q5 true (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) q58) false q58 (@Cash.Proof.leaf (Hy ℝ)
                                              (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q58)
                                              (Classical.byContradiction q97)
                                            have q99 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                            have q100 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q99 rfl
                                            have q101 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q98 q100) (@Tropic.X.NF.scale q5 q58 _ _ _ 0 2 1 0 rfl (@Tropic.Op.scaleMul q5 _ q58 _ 1 2 rfl (@Tropic.Op.castRow q5 2))
                                              (Tropic.X.NF.atom q5 q58) q100)
                                            let q102 := Scale.R.val (2 * m.lip) * Scale.R.val (tier z 20)
                                            let q106 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                            have q108 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q106 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q109 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q106 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q110 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q9 (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                            have q111 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q109 q110
                                            have q112 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q9 q13) (Tropic.X.NF.atom q5 q9) (Tropic.X.NF.atom q5 q13) q111
                                            have q114 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩)
                                              (⟨0, 1, 0⟩) rfl
                                            have q115 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q109 q114 q67
                                            have q116 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q9 (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                            have q117 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q109 q116
                                            have q119 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                                              (⟨1, 0, 0⟩) rfl
                                            have q120 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q119 q76
                                            have q121 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (Ej 0) q9) (Tropic.X.NF.atom q5 (Ej 0)) (Tropic.X.NF.atom q5 q9) q120
                                            have q122 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Ej 0) q9)) (Tropic.Op.leSub q5 (Ej 0) q9) (@And.left _ _ (@Ej_trigger _))
                                            have q123 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q84 q119 q67
                                            have q124 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q15 _ _ _ q121 q122) q123
                                            have q125 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q15 (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                            have q126 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q84 q125
                                            have q127 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q15 (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q9 (nat_lit 1) (@Cash.Proof.eps
                                              (Hy ℝ) (Tropic.X.NF.setup q5))))
                                            have q128 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q126 q127
                                            have q129 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q119 q90
                                            have q137 := fun (q135 : Tropic.Good q5 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q5 true true q15) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q15) (@And.left _ _ (@Q_large _))
                                              (Tropic.Step.of_zero q5 q15 true q135)
                                            have q138 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Ej 0) (Ej 14)) (Ej 16)) q9) (Scale.v z.G)) _ (@Tropic.Mag.negUnit q5 _ _
                                              (@Tropic.Mag.ofOne q5 _ _ q20))
                                            have q139 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                                                                   (Tropic.fork q5 3 (fun h => Ej 16) fun h => Tropic.Step.cost q5 (Ej 16)))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q9) (Tropic.fork q5 6 (fun h =>
                                              Tropic.Step.cost q5 q9) fun h => Ej 50)) (Tropic.fork q5 8 (fun h => q14) (Tropic.fork q5 9 (fun h => q16) fun h => q15))) }) 9 q16 9 rfl rfl
                                            have q140 := Tropic.Mag.scaleLB _ _ (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Ej 0) (Ej 14)) (Ej 16)) q9) (Scale.v z.G)) _ _ q139
                                            have q144 := fun (q142 : Tropic.Good q5 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q142)
                                            have q150 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                                                                   (Tropic.fork q5 3 (fun h => Ej 16) fun h => Tropic.Step.cost q5 (Ej 16)))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q9) (Tropic.fork q5 6 (fun h =>
                                              Tropic.Step.cost q5 q9) fun h => Ej 50)) (Tropic.fork q5 8 (fun h => q14) (Tropic.fork q5 9 (fun h => q16) fun h => q15))) }) 10 q15 9 rfl rfl
                                            have q151 := @Iff.mp _ (¬Tropic.Cmp q5 q26 q15 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                            have q152 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                                                                (Tropic.fork q5 3 (fun h => Ej 16) fun h => Tropic.Step.cost q5 (Ej 16)))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q9) (Tropic.fork q5 6 (fun h =>
                                              Tropic.Step.cost q5 q9) fun h => Ej 50)) (Tropic.fork q5 8 (fun h => q14) (Tropic.fork q5 9 (fun h => q16) fun h => q15))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 9 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 9)))
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 10))))))) 9 rfl rfl
                                            have q154 := fun (q141 : Tropic.Cmp q5 q26 q16 q6) => have q145 := (Tropic.Mag.weak _ _ _ _ _ _ q139 _ _ q20 q141 q144 (Tropic.Mag.rootMark q5 q26) :); have q146 := (Tropic.Mag.plus _ _ _ _
                                              (@Tropic.Mag.ofUnit q5 _ q26 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q20))) _ q145 :); have q147 := (Tropic.Mag.forceMark _ _ _ _ _ q139 _ q146
                                              (@Tropic.checked q5 _ _ 9 rfl rfl) :); have q148 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q139 q147) _ (@Tropic.Mag.weak q5 _ q26 q26 q15 _
                                              (@Tropic.spot_intro q5 _ 10 q15 9 rfl rfl) q16 _ q139 (@Tropic.Step.cost_lb q5 q15) q137 (Tropic.Mag.rootMark q5 q26)) :); have q149 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q26 _
                                              (@Tropic.Mag.ofOne q5 _ _ q20)) _ q148 :); have q153 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ q150 q151 q8 _ q149 q152 :); (Tropic.Mag.finish _ _ q153 :)
                                            have q155 := Tropic.Mag.weak _ _ _ q26 _ _ q139 _ _ (@Tropic.spot_intro q5 _ 10 q15 9 rfl rfl) (Tropic.Step.cost_ub _ _ q154) q144 q29
                                            have q160 := fun (q1 : ¬0 ≤ 2 * m.lip * tier z 20) => have q105 := (fun (q57 : Tropic.Good q5 true false q13) => have q103 := (Tropic.Step.prod_sign q5 (@HMul.hMul (NSA.Obj.El (fixed ℝ))
                                              (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) q58) q13 q102 rfl false false q101 q57 :); have q104 := (@Iff.mpr _ (Tropic.Good q5 true false q102) (@RTrop.le z.G 0
                                              (2 * m.lip * tier z 20)) q103 :); (q1 q104 :) :); have q107 := (Tropic.X.D.good q5 true q15 true q13 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q106) (Tropic.X.NF.atom q5 q13)
                                              (Tropic.Step.sign_cover _ _ q105) :); have q133 := (fun (q56 : ¬Tropic.Promo q5 true q15 q14) => have q113 := (Tropic.X.D.lack q5 q15 true q14 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5)
                                              (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q106) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q9 (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))) q112 q56 :); have q118 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q107 q108) (Tropic.X.D.negate _ _ _ _ _ q113 q115) q117 :);
                                              have q130 := (Tropic.X.D.plus _ _ _ _ _ _ q118 (Tropic.X.D.plus _ _ _ _ _ _ q79 q124 q128) q129 :); have q131 := (Tropic.X.D.doneNeg _ _ _ _ _ q130 (Tropic.X.NF.atom q5 q15) q75 :); (@Iff.mp
                                              (0 < q15) (¬Tropic.Good q5 true true q15) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q15) (@And.left _ _ (@Q_large _)) q131 :) :); have q134 := (Tropic.Step.promo_cmp _ _ _ _
                                              (Classical.byContradiction q133) :); have q156 := (Tropic.Mag.plus _ _ _ _ q155 _ (@Tropic.Mag.weak q5 _ _ q26 q15 _ q150 q14 _ (@Tropic.spot_intro q5 _ 8 q14 9 rfl rfl) q134 q137 q29) :);
                                              have q157 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q138 _ q140) _ q156 :); have q158 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 8 q14 9 rfl rfl) _ _ q20 q55
                                              (Tropic.Step.cmp_link _ q26 _ _ q134 q137) _ q157 (@Tropic.checked q5 _ _ 9 rfl rfl) :); have q159 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q44 q50) q158 :);
                                              (Tropic.Mag.finish _ _ q159 :)
                                            exact Classical.byContradiction q160)) (a.leaks_nonneg _))
  have u' := (d.safe_iff a U).mp u
  have w' := (d.safe_iff a V).mp w
  rw [heat,add_div,mul_add,add_div]
  unfold B at u' w'
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := tier z 21
   let q3 := q2 * charge m U
   let q4 := q2 * charge m V
   let q5 := q3 / denom d + q4 / denom d
   have q6 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Tropic.Step.one q8
   have q10 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 0) (Ej 5) q9) (@Iff.refl _) q6
   have q11 := Tropic.Step.cmp_link q8 (Scale.v compileScale) (Ej 5) q9 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
   let q12 := Scale.R.val q5 + Scale.R.val (testCost d a V / denom d)
   let q13 := Ej 21
   let q14 := Scale.R.val (Scale.res z.G q13)
   let q15 := q13 - q14
   let q16 := Q 510000000
   let q17 := Scale.R.val (charge m U)
   let q18 := Scale.R.val q2 * q17
   let q19 := Scale.R.val (denom d)
   let q20 := Tropic.Op.inv q8 q19
   let q21 := Scale.R.val q3 / q19
   let q22 := Scale.R.val (Seat.deficit a U)
   let q23 := -q22
   let q24 := Scale.R.val (testCost d a V)
   let q25 := q24 / q19
   let q26 := Scale.R.val q2 * Scale.R.val (charge m V)
   let q27 := Scale.R.val q4 / q19
   let q28 := Scale.R.val (Seat.deficit a V)
   let q29 := -q28
   have q30 := Tropic.spot_intro q8 ({ base := 17, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q12) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q16) fun h =>
                                         Ej 50))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => Tropic.Step.cost q8 q13) fun h => Ej 5)) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 (Ej 5))
                                         (Tropic.fork q8 9 (fun h => Ej 14) fun h => q18)))) (Tropic.fork q8 15 (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => q20) fun h => q21) (Tropic.fork q8 13 (fun h => q23) (Tropic.fork q8 14
     (fun h => Scale.R.val (-Seat.deficit a U) / q19) fun h => q22))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => q25) (Tropic.fork q8 17 (fun h => q26) fun h => q27)) (Tropic.fork q8 19 (fun h => q29) (Tropic.fork q8 20 (fun h =>
     Scale.R.val (-Seat.deficit a V) / q19) fun h => q28)))) }) 0 q9 17 rfl rfl
   have q31 := Tropic.spot_intro q8 ({ base := 17, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q12) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q16) fun h =>
                                         Ej 50))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => Tropic.Step.cost q8 q13) fun h => Ej 5)) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 (Ej 5))
                                         (Tropic.fork q8 9 (fun h => Ej 14) fun h => q18)))) (Tropic.fork q8 15 (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => q20) fun h => q21) (Tropic.fork q8 13 (fun h => q23) (Tropic.fork q8 14
     (fun h => Scale.R.val (-Seat.deficit a U) / q19) fun h => q22))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => q25) (Tropic.fork q8 17 (fun h => q26) fun h => q27)) (Tropic.fork q8 19 (fun h => q29) (Tropic.fork q8 20 (fun h =>
     Scale.R.val (-Seat.deficit a V) / q19) fun h => q28)))) }) 1 q12 17 rfl rfl
   have q32 := Tropic.X.G.upper q8 (XRTrop.residue z.G) q12 (XRTrop.val z.G (q5 + testCost d a V / denom d)) (@Eq.refl Bool true)
   let q34 := Scale.v z.G
   have q35 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Scale.v payScale) q34)
   have q37 := Tropic.checked q8 ({ base := 17, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q12) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q16) fun h => Ej 50)))
                                      (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => Tropic.Step.cost q8 q13) fun h => Ej 5)) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 (Ej 5)) (Tropic.fork q8 9
                                      (fun h => Ej 14) fun h => q18)))) (Tropic.fork q8 15 (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => q20) fun h => q21) (Tropic.fork q8 13 (fun h => q23) (Tropic.fork q8 14 (fun h => Scale.R.val
     (-Seat.deficit a U) / q19) fun h => q22))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => q25) (Tropic.fork q8 17 (fun h => q26) fun h => q27)) (Tropic.fork q8 19 (fun h => q29) (Tropic.fork q8 20 (fun h => Scale.R.val
     (-Seat.deficit a V) / q19) fun h => q28)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))) 17 rfl rfl
   have q40 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Scale.v payScale) q13) q34)
   have q43 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 21) 50 rfl)
   have q44 := @Iff.mp _ (¬Tropic.Cmp q8 q13 (Ej 50) q9) (@Iff.refl _) q43
   have q45 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 4 _ 17 rfl rfl) _ _ q30 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.rightMark _ _ _ _ q40)
   have q46 := Tropic.spot_intro q8 ({ base := 17, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q12) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q16) fun h =>
                                         Ej 50))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => Tropic.Step.cost q8 q13) fun h => Ej 5)) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 (Ej 5))
                                         (Tropic.fork q8 9 (fun h => Ej 14) fun h => q18)))) (Tropic.fork q8 15 (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => q20) fun h => q21) (Tropic.fork q8 13 (fun h => q23) (Tropic.fork q8 14
     (fun h => Scale.R.val (-Seat.deficit a U) / q19) fun h => q22))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => q25) (Tropic.fork q8 17 (fun h => q26) fun h => q27)) (Tropic.fork q8 19 (fun h => q29) (Tropic.fork q8 20 (fun h =>
     Scale.R.val (-Seat.deficit a V) / q19) fun h => q28)))) }) 4 (Ej 50) 17 rfl rfl
   have q47 := Tropic.checked q8 ({ base := 17, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q12) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q16) fun h => Ej 50)))
                                      (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => Tropic.Step.cost q8 q13) fun h => Ej 5)) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 (Ej 5)) (Tropic.fork q8 9
                                      (fun h => Ej 14) fun h => q18)))) (Tropic.fork q8 15 (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => q20) fun h => q21) (Tropic.fork q8 13 (fun h => q23) (Tropic.fork q8 14 (fun h => Scale.R.val
     (-Seat.deficit a U) / q19) fun h => q22))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => q25) (Tropic.fork q8 17 (fun h => q26) fun h => q27)) (Tropic.fork q8 19 (fun h => q29) (Tropic.fork q8 20 (fun h => Scale.R.val
     (-Seat.deficit a V) / q19) fun h => q28)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) 17 rfl rfl
   have q48 := Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q46 q44 q11 _ q45 q47
   have q49 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 19) 21 rfl)
   have q50 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 19) q13 q9) (@Iff.refl _) q49
   let q51 := Tropic.Step.two q8
   have q52 := Tropic.spot_intro q8 ({ base := 17, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q12) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q16) fun h =>
                                         Ej 50))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => Tropic.Step.cost q8 q13) fun h => Ej 5)) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 (Ej 5))
                                         (Tropic.fork q8 9 (fun h => Ej 14) fun h => q18)))) (Tropic.fork q8 15 (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => q20) fun h => q21) (Tropic.fork q8 13 (fun h => q23) (Tropic.fork q8 14
     (fun h => Scale.R.val (-Seat.deficit a U) / q19) fun h => q22))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => q25) (Tropic.fork q8 17 (fun h => q26) fun h => q27)) (Tropic.fork q8 19 (fun h => q29) (Tropic.fork q8 20 (fun h =>
     Scale.R.val (-Seat.deficit a V) / q19) fun h => q28)))) }) 5 q13 17 rfl rfl
   have q53 := Tropic.spot_intro q8 ({ base := 17, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q12) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q16) fun h =>
                                         Ej 50))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => Tropic.Step.cost q8 q13) fun h => Ej 5)) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 (Ej 5))
                                         (Tropic.fork q8 9 (fun h => Ej 14) fun h => q18)))) (Tropic.fork q8 15 (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => q20) fun h => q21) (Tropic.fork q8 13 (fun h => q23) (Tropic.fork q8 14
     (fun h => Scale.R.val (-Seat.deficit a U) / q19) fun h => q22))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => q25) (Tropic.fork q8 17 (fun h => q26) fun h => q27)) (Tropic.fork q8 19 (fun h => q29) (Tropic.fork q8 20 (fun h =>
     Scale.R.val (-Seat.deficit a V) / q19) fun h => q28)))) }) 6 (Tropic.Step.cost q8 q13) 17 rfl rfl
   have q54 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Scale.v payScale) q13) q34)
   have q55 := Tropic.Mag.weak _ _ _ q51 _ _ q52 _ _ q53 (Tropic.Step.cost_lb q8 q13) (Tropic.Step.cmp_z _ _ _ _ q50) q54
   have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ _ q13 _ (@Tropic.spot_intro q8 _ 6 _ 17 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ q13 (@Tropic.Mag.leftMark q8 _ _ q34 q40))) _ q55
   have q57 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q30)) _ q56
   let q64 := Tropic.Step.zero q8
   have q67 := Tropic.spot_intro q8 ({ base := 17, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q12) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q16) fun h =>
                                         Ej 50))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => Tropic.Step.cost q8 q13) fun h => Ej 5)) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 (Ej 5))
                                         (Tropic.fork q8 9 (fun h => Ej 14) fun h => q18)))) (Tropic.fork q8 15 (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => q20) fun h => q21) (Tropic.fork q8 13 (fun h => q23) (Tropic.fork q8 14
     (fun h => Scale.R.val (-Seat.deficit a U) / q19) fun h => q22))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => q25) (Tropic.fork q8 17 (fun h => q26) fun h => q27)) (Tropic.fork q8 19 (fun h => q29) (Tropic.fork q8 20 (fun h =>
     Scale.R.val (-Seat.deficit a V) / q19) fun h => q28)))) }) 8 (Tropic.Step.cost q8 (Ej 5)) 17 rfl rfl
   let q68 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Ej 0) (Ej 5)) (Scale.v payScale)
   have q69 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q68)
   have q70 := Tropic.Mag.marked _ _ _ _ _ q67 (Tropic.Mag.rightMark _ _ _ _ q69)
   have q71 := Tropic.Mag.plus _ _ _ _ q70 _ (@Tropic.Mag.weak q8 _ q68 q51 _ _ (@Tropic.spot_intro q8 _ 7 _ 17 rfl rfl) _ _ q67 (@Tropic.Step.cost_lb q8 _) (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.twoMark q8 q68))
   have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q30)) _ q71
   have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ (@Tropic.spot_intro q8 _ 7 _ 17 rfl rfl) q10 q11 _ q72 (@Tropic.checked q8 _ _ 17 rfl (@Eq.refl Bool true))
   have q74 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 14 rfl)
   have q75 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 5) (Ej 14) q9) (@Iff.refl _) q74
   have q76 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 9 _ 17 rfl rfl) _ _ q30 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q75) (@Tropic.Mag.rightMark q8 q68 _ _ (Tropic.Mag.rootMark q8 q68))
   have q77 := Tropic.spot_intro q8 ({ base := 17, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q12) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q16) fun h =>
                                         Ej 50))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => Tropic.Step.cost q8 q13) fun h => Ej 5)) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 (Ej 5))
                                         (Tropic.fork q8 9 (fun h => Ej 14) fun h => q18)))) (Tropic.fork q8 15 (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => q20) fun h => q21) (Tropic.fork q8 13 (fun h => q23) (Tropic.fork q8 14
     (fun h => Scale.R.val (-Seat.deficit a U) / q19) fun h => q22))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => q25) (Tropic.fork q8 17 (fun h => q26) fun h => q27)) (Tropic.fork q8 19 (fun h => q29) (Tropic.fork q8 20 (fun h =>
     Scale.R.val (-Seat.deficit a V) / q19) fun h => q28)))) }) 9 (Ej 14) 17 rfl rfl
   have q78 := Tropic.checked q8 ({ base := 17, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q12) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q16) fun h => Ej 50)))
                                      (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => Tropic.Step.cost q8 q13) fun h => Ej 5)) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 (Ej 5)) (Tropic.fork q8 9
                                      (fun h => Ej 14) fun h => q18)))) (Tropic.fork q8 15 (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => q20) fun h => q21) (Tropic.fork q8 13 (fun h => q23) (Tropic.fork q8 14 (fun h => Scale.R.val
     (-Seat.deficit a U) / q19) fun h => q22))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => q25) (Tropic.fork q8 17 (fun h => q26) fun h => q27)) (Tropic.fork q8 19 (fun h => q29) (Tropic.fork q8 20 (fun h => Scale.R.val
     (-Seat.deficit a V) / q19) fun h => q28)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))))) 17 rfl rfl
   have q79 := Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q77 q75 q11 _ q76 q78
   let q81 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   let q82 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q81
   have q83 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
   have q84 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q14 _ _ _ 1 q83
   have q85 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 rfl
   have q86 := Tropic.X.NF.mul q8 q14 q17 q18 q82 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q14 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))) (@Eq.refl
     (Hy ℝ) q18) (Tropic.X.NF.atom q8 q14) (Tropic.X.NF.atom q8 q17) q85
   have q87 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
   have q88 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q17 _ _ _ 1 q87
   have q89 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q14 _ _ _ 1 q88
   have q90 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q89 (@Eq.refl Bool true)
   have q91 := Tropic.X.NF.mul _ q18 _ q21 _ _ _ (Tropic.Op.divRow q8 q18 q19) q86 (Tropic.X.NF.atom q8 q20) q90
   let q95 := @Scale.R.val z.G 0
   let q96 := q95 - q22
   have q100 := Iff.mp (@RTrop.le z.G q3 (Seat.deficit a U)) (b U)
   have q101 := @Iff.mp (Scale.R.val q3 ≤ q22) (Tropic.Good q8 true true (Tropic.Op.sub q8 q18 q22)) (Tropic.Op.leSub q8 q18 q22) q100
   let q102 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   have q103 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q102 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q104 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q14 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))
   have q105 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q103 q104
   have q106 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q18 q22) q86 (Tropic.X.NF.atom q8 q22) q105
   have q107 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8))
   have q108 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q14 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q109 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q103 q108 q107
   have q110 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q18 _ _ _ q106 q101) q109
   have q111 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q113 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q14 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))
   have q114 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q103 q113
   have q116 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q14 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q131 := Tropic.X.D.good q8 true q96 false q22 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q102) (Tropic.X.NF.atom q8 q22) (@Iff.mp _ _ (@RTrop.le _ _ _) (@Seat.deficit_nonneg z qi1 m p a U))
   have q132 := Tropic.X.NF.sub q8 q64 q22 q96 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q102) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q102)
     (Tropic.Op.subRow q8 q64 q22) rfl (Tropic.X.NF.atom q8 q22) q103
   have q137 := Iff.mp (@RTrop.lt z.G 0 (denom d)) (@And.left _ _ (@denom_size z qi1 m p d))
   have q139 := fun (q136 : Tropic.Good q8 false false q20) => @Iff.mp (q95 < q19) (¬Tropic.Good q8 true true q19) (Tropic.Op.ltNot q8 q64 q19) q137 (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q19 q20 rfl _ _)
     (@Tropic.Step.of_zero q8 q20 _ q136))
   have q141 := Tropic.spot_intro q8 ({ base := 17, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q12) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q16) fun h =>
                                          Ej 50))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => Tropic.Step.cost q8 q13) fun h => Ej 5)) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 (Ej 5))
                                          (Tropic.fork q8 9 (fun h => Ej 14) fun h => q18)))) (Tropic.fork q8 15 (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => q20) fun h => q21) (Tropic.fork q8 13 (fun h => q23) (Tropic.fork q8 14
     (fun h => Scale.R.val (-Seat.deficit a U) / q19) fun h => q22))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => q25) (Tropic.fork q8 17 (fun h => q26) fun h => q27)) (Tropic.fork q8 19 (fun h => q29) (Tropic.fork q8 20 (fun h =>
     Scale.R.val (-Seat.deficit a V) / q19) fun h => q28)))) }) 13 q23 17 rfl rfl
   have q142 := Tropic.spot_intro q8 ({ base := 17, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q12) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q16) fun h =>
                                          Ej 50))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => Tropic.Step.cost q8 q13) fun h => Ej 5)) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 (Ej 5))
                                          (Tropic.fork q8 9 (fun h => Ej 14) fun h => q18)))) (Tropic.fork q8 15 (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => q20) fun h => q21) (Tropic.fork q8 13 (fun h => q23) (Tropic.fork q8 14
     (fun h => Scale.R.val (-Seat.deficit a U) / q19) fun h => q22))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => q25) (Tropic.fork q8 17 (fun h => q26) fun h => q27)) (Tropic.fork q8 19 (fun h => q29) (Tropic.fork q8 20 (fun h =>
     Scale.R.val (-Seat.deficit a V) / q19) fun h => q28)))) }) 11 q20 17 rfl rfl
   have q143 := Tropic.spot_intro q8 ({ base := 17, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q12) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q16) fun h =>
                                          Ej 50))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => Tropic.Step.cost q8 q13) fun h => Ej 5)) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 (Ej 5))
                                          (Tropic.fork q8 9 (fun h => Ej 14) fun h => q18)))) (Tropic.fork q8 15 (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => q20) fun h => q21) (Tropic.fork q8 13 (fun h => q23) (Tropic.fork q8 14
     (fun h => Scale.R.val (-Seat.deficit a U) / q19) fun h => q22))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => q25) (Tropic.fork q8 17 (fun h => q26) fun h => q27)) (Tropic.fork q8 19 (fun h => q29) (Tropic.fork q8 20 (fun h =>
     Scale.R.val (-Seat.deficit a V) / q19) fun h => q28)))) }) 14 (Scale.R.val (-Seat.deficit a U) / q19) 17 rfl rfl
   let q160 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Scale.R.val (charge m V)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   have q161 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q160
   have q162 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q14 _ _ _ 1 q161
   have q163 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q162 rfl
   have q164 := Tropic.X.NF.mul q8 q14 (Scale.R.val (charge m V)) q26 q82 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q160) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q8) q14 (nat_lit 1) q160)) (@Eq.refl (Hy ℝ) q26) (Tropic.X.NF.atom q8 q14) (Tropic.X.NF.atom q8 (Scale.R.val (charge m V))) q163
   have q165 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q8) q160
   have q166 := @Cash.Proof.preR _ (Tropic.X.NF.setup q8) q20 _ _ _ 1 q165
   have q167 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q14 _ _ _ 1 q166
   have q168 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q167 (@Eq.refl Bool true)
   have q169 := Tropic.X.NF.mul _ q26 _ q27 _ _ _ (Tropic.Op.divRow q8 q26 q19) q164 (Tropic.X.NF.atom q8 q20) q168
   have q171 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
   have q172 := @Cash.Proof.preR _ (Tropic.X.NF.setup q8) q20 _ _ _ 1 q171
   have q173 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q172 rfl
   have q174 := Tropic.X.NF.mul _ q24 _ q25 _ _ _ (Tropic.Op.divRow q8 q24 q19) (Tropic.X.NF.atom q8 q24) (Tropic.X.NF.atom q8 q20) q173
   have q180 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q14 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20
     (nat_lit 1) q160))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q8)))))
   have q181 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q14 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17
     (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8)
     (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q14 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) q160))))
   have q183 := @Eq.refl (Hy ℝ) (Scale.R.val (q3 / denom d) + Scale.R.val (q4 / denom d))
   have q184 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q14 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17
     (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q8) q14 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) q160)))
   have q185 := Tropic.X.NF.add q8 q21 q27 (Scale.R.val (q3 / denom d) + Scale.R.val (q4 / denom d)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q14 (nat_lit 1) (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q8) q17 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q14 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) q160))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8)
     (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q14 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) q160))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q8) q14 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q8))))))) q183 q91 q169 q184
   have q186 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q14
     (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) q160)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q14 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q8) q17 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))))
   have q187 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q180 q186
   have q188 := Tropic.X.NF.add q8 (Scale.R.val (q3 / denom d) + Scale.R.val (q4 / denom d)) q25 q12 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q8) q14 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) q160))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q14 (nat_lit 1)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8)
     (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))) (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q8) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q14 (nat_lit 1) (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) q160)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q14 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17
     (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))))) (@Eq.refl (Hy ℝ) q12) q185 q174 q187
   have q192 := Tropic.spot_intro q8 ({ base := 17, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q12) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q16) fun h =>
                                          Ej 50))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => Tropic.Step.cost q8 q13) fun h => Ej 5)) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 (Ej 5))
                                          (Tropic.fork q8 9 (fun h => Ej 14) fun h => q18)))) (Tropic.fork q8 15 (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => q20) fun h => q21) (Tropic.fork q8 13 (fun h => q23) (Tropic.fork q8 14
     (fun h => Scale.R.val (-Seat.deficit a U) / q19) fun h => q22))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => q25) (Tropic.fork q8 17 (fun h => q26) fun h => q27)) (Tropic.fork q8 19 (fun h => q29) (Tropic.fork q8 20 (fun h =>
     Scale.R.val (-Seat.deficit a V) / q19) fun h => q28)))) }) 17 q26 17 rfl rfl
   have q193 := Tropic.spot_intro q8 ({ base := 17, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q12) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q16) fun h =>
                                          Ej 50))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => Tropic.Step.cost q8 q13) fun h => Ej 5)) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 (Ej 5))
                                          (Tropic.fork q8 9 (fun h => Ej 14) fun h => q18)))) (Tropic.fork q8 15 (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => q20) fun h => q21) (Tropic.fork q8 13 (fun h => q23) (Tropic.fork q8 14
     (fun h => Scale.R.val (-Seat.deficit a U) / q19) fun h => q22))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => q25) (Tropic.fork q8 17 (fun h => q26) fun h => q27)) (Tropic.fork q8 19 (fun h => q29) (Tropic.fork q8 20 (fun h =>
     Scale.R.val (-Seat.deficit a V) / q19) fun h => q28)))) }) 18 q27 17 rfl rfl
   let q197 := q95 - q28
   have q201 := Iff.mp (@RTrop.le z.G q4 (Seat.deficit a V)) (b V)
   have q202 := @Iff.mp (Scale.R.val q4 ≤ q28) (Tropic.Good q8 true true (Tropic.Op.sub q8 q26 q28)) (Tropic.Op.leSub q8 q26 q28) q201
   let q203 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   have q204 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q203 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q205 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q14 (nat_lit 1) q160))
   have q206 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q204 q205
   have q207 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q26 q28) q164 (Tropic.X.NF.atom q8 q28) q206
   have q208 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q14 (nat_lit 1) q160) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q209 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q204 q208 q107
   have q210 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q26 _ _ _ q207 q202) q209
   have q211 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q203 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q213 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q14 (nat_lit 1) q160))
   have q214 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q204 q213
   have q216 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q14 (nat_lit 1) q160) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q233 := Tropic.X.D.good q8 true q197 false q28 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q203) (Tropic.X.NF.atom q8 q28) (@Iff.mp _ _ (@RTrop.le _ _ _) (@Seat.deficit_nonneg z qi1 m p a V))
   have q234 := Tropic.X.NF.sub q8 q64 q28 q197 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q203) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q203)
     (Tropic.Op.subRow q8 q64 q28) rfl (Tropic.X.NF.atom q8 q28) q204
   have q249 := Tropic.spot_intro q8 ({ base := 17, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q12) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q16) fun h =>
                                          Ej 50))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => Tropic.Step.cost q8 q13) fun h => Ej 5)) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 (Ej 5))
                                          (Tropic.fork q8 9 (fun h => Ej 14) fun h => q18)))) (Tropic.fork q8 15 (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => q20) fun h => q21) (Tropic.fork q8 13 (fun h => q23) (Tropic.fork q8 14
     (fun h => Scale.R.val (-Seat.deficit a U) / q19) fun h => q22))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => q25) (Tropic.fork q8 17 (fun h => q26) fun h => q27)) (Tropic.fork q8 19 (fun h => q29) (Tropic.fork q8 20 (fun h =>
     Scale.R.val (-Seat.deficit a V) / q19) fun h => q28)))) }) 21 q28 17 rfl rfl
   have q250 := Tropic.spot_intro q8 ({ base := 17, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q12) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q16) fun h =>
                                          Ej 50))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => Tropic.Step.cost q8 q13) fun h => Ej 5)) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 (Ej 5))
                                          (Tropic.fork q8 9 (fun h => Ej 14) fun h => q18)))) (Tropic.fork q8 15 (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => q20) fun h => q21) (Tropic.fork q8 13 (fun h => q23) (Tropic.fork q8 14
     (fun h => Scale.R.val (-Seat.deficit a U) / q19) fun h => q22))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => q25) (Tropic.fork q8 17 (fun h => q26) fun h => q27)) (Tropic.fork q8 19 (fun h => q29) (Tropic.fork q8 20 (fun h =>
     Scale.R.val (-Seat.deficit a V) / q19) fun h => q28)))) }) 19 q29 17 rfl rfl
   have q259 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q81 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q260 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q261 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q262 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q260 q261
   have q263 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q13 q14) (Tropic.X.NF.atom q8 q13) (Tropic.X.NF.atom q8 q14) q262
   have q265 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q266 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q265 q260 q107
   have q267 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q268 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q260 q267
   have q270 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 (Ej 0) q16)) (Tropic.Op.eqSub q8 (Ej 0) q16) (And.left (And.right (Ej_trigger 5)))
   have q271 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q272 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q273 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q271 q272
   have q274 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 (Ej 0) q16) (Tropic.X.NF.atom q8 (Ej 0)) (Tropic.X.NF.atom q8 q16) q273
   have q275 := Tropic.X.D.good _ _ q16 _ _ _ q274 (Tropic.Step.of_zero _ _ false q270)
   have q276 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q277 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q278 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q276 q277
   have q279 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 (Ej 0) q13) (Tropic.X.NF.atom q8 (Ej 0)) (Tropic.X.NF.atom q8 q13) q278
   have q280 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (Ej 0) q13)) (Tropic.Op.leSub q8 (Ej 0) q13) (@And.left _ _ (@Ej_trigger _))
   have q281 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q282 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q276 q281 q107
   have q283 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q279 q280) q282
   have q284 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q281 q261
   have q285 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q286 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q284 q285
   have q287 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q288 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q276 q287
   have q296 := fun (q294 : Tropic.Good q8 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q8 true true q16) (Tropic.Op.ltNot q8 q64 q16) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q16 true q294)
   have q297 := Tropic.Mag.strong _ _ (Tropic.Mag.join q8 (Scale.v payScale) q34) _ _ _ q30 _ _ (@Tropic.spot_intro q8 _ 3 q16 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q11
   have q301 := fun (q1 : ¬Scale.Mod payScale (Scale.R.val (q5 + testCost d a V / denom d))) => have q33 := (Tropic.Step.cmp_z q8 (Scale.v payScale) q12 q9 q1 :); have q36 := (Tropic.Mag.weak q8
     ({ base := 17, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q12) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q16) fun h => Ej 50))) (Tropic.fork q8 7
          (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => Tropic.Step.cost q8 q13) fun h => Ej 5)) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 (Ej 5)) (Tropic.fork q8 9 (fun h => Ej 14) fun h => q18)))) (Tropic.fork q8 15
     (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => q20) fun h => q21) (Tropic.fork q8 13 (fun h => q23) (Tropic.fork q8 14 (fun h => Scale.R.val (-Seat.deficit a U) / q19) fun h => q22))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h =>
     q25) (Tropic.fork q8 17 (fun h => q26) fun h => q27)) (Tropic.fork q8 19 (fun h => q29) (Tropic.fork q8 20 (fun h => Scale.R.val (-Seat.deficit a V) / q19) fun h => q28)))) }) (Tropic.Mag.join q8 (Scale.v payScale) q34) q34 q12
     (Tropic.Pack.spot (Nat.pow 17 1)) q31 q9 (Tropic.Pack.spot (Nat.pow 17 0)) q30 q32 q33 (Tropic.Mag.rightMark _ _ _ _ q35) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q31 q1 q11 _ q36 q37 :); have q41 := (Tropic.Mag.weak q8
     ({ base := 17, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q12) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q16) fun h => Ej 50))) (Tropic.fork q8 7
          (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => Tropic.Step.cost q8 q13) fun h => Ej 5)) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 (Ej 5)) (Tropic.fork q8 9 (fun h => Ej 14) fun h => q18)))) (Tropic.fork q8 15
     (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => q20) fun h => q21) (Tropic.fork q8 13 (fun h => q23) (Tropic.fork q8 14 (fun h => Scale.R.val (-Seat.deficit a U) / q19) fun h => q22))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h =>
     q25) (Tropic.fork q8 17 (fun h => q26) fun h => q27)) (Tropic.fork q8 19 (fun h => q29) (Tropic.fork q8 20 (fun h => Scale.R.val (-Seat.deficit a V) / q19) fun h => q28)))) }) (Tropic.Mag.join q8 (Tropic.Mag.join q8
     (Scale.v payScale) q13) q34) q34 q12 (Tropic.Pack.spot (Nat.pow 17 1)) q31 q9 (Tropic.Pack.spot (Nat.pow 17 0)) q30 q32 q33 (Tropic.Mag.rightMark _ _ _ _ q40) :);
     have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q31 q1 q11 _ q41 q37 :); have q60 := (fun (q39 : ¬Tropic.Cmp q8 q34 q13 q9) => have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _
     (@Tropic.spot_intro q8 _ 5 q13 17 rfl rfl) q39 q11 _ q57 (@Tropic.checked q8 _ _ 17 rfl (@Eq.refl Bool true)) :); have q59 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q42 q48) q58 :); (Tropic.Mag.finish _ _ q59 :) :);
     have q61 := (Tropic.Op.impApp _ _ (@Scale.res_approx z.G q13) (Classical.byContradiction q60) :); have q62 := (@Iff.mp _ (¬Tropic.Cmp q8 q34 q9 q15) (@Iff.refl _) q61 :); have q178 := (fun (q175 : Tropic.Cmp q8 q51 q12 q25) =>
     have q176 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q31 q1 q11 _ (@Tropic.Mag.plus q8 _ q68 _ (@Tropic.Mag.weak q8 _ q68 _ q25 _ (@Tropic.spot_intro q8 _ 16 q25 17 rfl rfl) q9 _ q30 (@Seat.Rated.test_bound z qi1 m p a ha d V w)
     (@Tropic.Step.cmp_link q8 q51 q12 q25 q175 q33) (@Tropic.Mag.rightMark q8 q68 _ _ (Tropic.Mag.rootMark q8 q68))) _ (@Tropic.Mag.weak q8 _ q68 q51 q12 _ q31 q25 _ (@Tropic.spot_intro q8 _ 16 q25 17 rfl rfl) q175 q33
     (Tropic.Mag.twoMark q8 q68))) (@Tropic.checked q8 _ _ 17 rfl (@Eq.refl Bool true)) :); have q177 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q73 q79) q176 :); (Tropic.Mag.finish _ _ q177 :) :);
     have q179 := (Tropic.X.D.small q8 false q12 false q25 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q24
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))) q174 q178 :); have q255 := (fun (q66 : Tropic.Good q8 true false q14) => have q99 := (Tropic.Step.prod_sign q8 q14 q17 q18 rfl false false q66 (@Iff.mp _ _
     (@RTrop.le _ _ _) (@charge_nonneg z m _ U)) :); have q158 := (fun (q92 : Tropic.Cmp q8 q51 q12 q21) => have q119 := (fun (q98 : ¬Tropic.Cmp q8 q51 q18 q22) => have q112 := (Tropic.X.D.small q8 true q18 true q22 (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q102) (Tropic.X.NF.atom q8 q22) q98 :); have q115 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q112 q111) q110 q114 :); have q117 := (Tropic.Step.sign_zero _ _ q99
     (Tropic.X.D.doneNeg _ _ _ _ _ q115 q86 q116) :); have q118 := (Tropic.Step.prod_left q8 q18 q20 q21 (Tropic.Op.divRow q8 q18 q19) q117 :); (Tropic.Step.cmp_link _ _ _ _ q92 q33 q118 :) :); have q122 := (fun
     (q120 : Tropic.Good q8 false false q18) => have q121 := (Tropic.Step.prod_left q8 q18 q20 q21 (Tropic.Op.divRow q8 q18 q19) q120 :); (Tropic.Step.cmp_link _ _ _ _ q92 q33 q121 :) :); have q124 := (fun (q97 : q95 = q22) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q119) q122 (@Iff.mp _ _ (@Tropic.Op.eqZero q8 q22) q97) :); have q125 := (Tropic.Op.impApp _ _ (@Scale.R.gap z.G 0 (Seat.deficit a U)) (Iff.mpr (Iff.refl (¬q95 = q22)) q124) :);
     have q127 := (fun (q94 : ¬Tropic.Cmp q8 q34 q9 q96) => @Iff.mp _ (¬¬Grow q34 1 q96) (@Iff.refl _) q125 (@Iff.mpr _ _ (@Iff.refl _) q94) :); have q135 := (fun (q93 : Tropic.Good q8 false false q23) =>
     have q128 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.good q8 _ q22 _ q23 _ (@Tropic.X.NF.sub q8 q64 q22 q23 _ _ _ (@Tropic.Op.negRow q8 q22) rfl (Tropic.X.NF.atom q8 q22) q103) (@Tropic.Step.of_zero q8 q23 _ q93))
     (Tropic.X.NF.atom q8 q22) q103 :); have q129 := (Tropic.X.D.good q8 true q96 true q22 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q102) (Tropic.X.NF.atom q8 q22) q128 :); have q130 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q129 q111) (@Tropic.X.NF.sub q8 q64 q22 q96 _ _ _ (@Tropic.Op.subRow q8 q64 q22) rfl (Tropic.X.NF.atom q8 q22) q103) :); have q133 := (Tropic.Step.sign_zero _ _ q130
     (Tropic.X.D.doneNeg _ _ _ _ _ q131 q132 q111) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q127) q11 q133 :) :); have q140 := (Tropic.Step.prod_nz q8 q23 q20 (Scale.R.val (-Seat.deficit a U) / q19)
     (Tropic.Op.divRow q8 q23 q19) q135 q139 :); have q144 := (Tropic.Mag.ofMul _ _ _ _ q141 _ _ q142 _ _ q143 (Tropic.Op.divRow q8 q23 q19) q140 :); have q145 := (Tropic.Mag.ofUnit _ _ q68 _ (Tropic.Mag.negUnit _ _ _ q144) :);
     have q146 := (Tropic.Mag.plus _ _ _ _ q145 _ (@Tropic.Mag.weak q8 _ q68 _ _ _ q143 q9 _ q30 u' q140 (@Tropic.Mag.rightMark q8 q68 _ _ (Tropic.Mag.rootMark q8 q68))) :); have q147 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q8 _ q68 _ (@Tropic.Mag.ofMul q8 _ q18 _ (@Tropic.spot_intro q8 _ 10 q18 17 (@Eq.refl (Hy ℝ) q18) rfl) q20 _ (@Tropic.spot_intro q8 _ 11 q20 17 rfl rfl) q21 _ (@Tropic.spot_intro q8 _ 12 q21 17 rfl rfl)
     (Tropic.Op.divRow q8 q18 q19) (@Tropic.Step.cmp_link q8 q51 q12 q21 q92 q33))) _ q146 :); have q152 := (fun (q148 : ¬Tropic.Cmp q8 q51 q22 q23) => have q149 := (Tropic.X.D.small q8 false q22 true q23 (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q102) (@Tropic.X.NF.sub q8 q64 q22 q23 _ _ _ (@Tropic.Op.negRow q8 q22) rfl (Tropic.X.NF.atom q8 q22) q103) q148 :); have q150 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q149 q103)
     (Tropic.X.NF.atom q8 q22) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q119) q122 q150 :) :); have q153 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q119) q122 :);
     have q154 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 15 q22 17 rfl rfl) _ _ q141 (Classical.byContradiction q152) q153 (Tropic.Mag.twoMark q8 q68) :); have q155 := (Tropic.Mag.plus _ _ _ _ q154 _
     (@Tropic.Mag.plus q8 _ q68 _ (@Tropic.Mag.weak q8 _ q68 q51 q12 _ q31 q21 _ (@Tropic.spot_intro q8 _ 12 q21 17 rfl rfl) q92 q33 (Tropic.Mag.twoMark q8 q68)) _ (@Tropic.Mag.weak q8 _ q68 q51 q18 _ (@Tropic.spot_intro q8 _ 10 q18 17
     (@Eq.refl (Hy ℝ) q18) rfl) q22 _ (@Tropic.spot_intro q8 _ 15 q22 17 rfl rfl) (Classical.byContradiction q119) q122 (Tropic.Mag.twoMark q8 q68))) :); have q156 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q31 q1 q11 _
     (Tropic.Mag.plus _ _ _ _ q147 _ q155) (@Tropic.checked q8 _ _ 17 rfl (@Eq.refl Bool true)) :); have q157 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q73 q79) q156 :); (Tropic.Mag.finish _ _ q157 :) :);
     have q159 := (Tropic.X.D.small q8 false q12 false q21 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q14 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17
     (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))) q91 q158 :); have q190 := (fun (q80 : ¬Tropic.Cmp q8 q51 q12 q27) =>
     have q170 := (Tropic.X.D.small q8 false q12 false q27 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q14 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20
     (nat_lit 1) q160))) q169 q80 :); have q182 := (Tropic.X.D.plus _ _ _ _ _ _ q159 (Tropic.X.D.plus _ _ _ _ _ _ q170 q179 q180) q181 :); (Tropic.Step.cmp_z q8 (Scale.v payScale) q12 q9 q1 (Tropic.X.D.donePos _ _ _ _ q182 q188) :) :);
     have q191 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q190) q33 :); have q194 := (Tropic.Mag.ofMul _ _ _ _ q192 _ _ q142 _ _ q193 (Tropic.Op.divRow q8 q26 q19) q191 :); have q200 := (Tropic.Step.prod_sign q8 q14
     (Scale.R.val (charge m V)) q26 rfl false false q66 (@Iff.mp _ _ (@RTrop.le _ _ _) (@charge_nonneg z m _ V)) :); have q220 := (fun (q199 : ¬Tropic.Cmp q8 q51 q26 q28) => have q212 := (Tropic.X.D.small q8 true q26 true q28
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q203) (Tropic.X.NF.atom q8 q28) q199 :); have q215 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q212 q211) q210 q214 :);
     have q217 := (Tropic.Step.sign_zero _ _ q200 (Tropic.X.D.doneNeg _ _ _ _ _ q215 q164 q216) :); have q218 := (Tropic.Step.prod_left q8 q26 q20 q27 (Tropic.Op.divRow q8 q26 q19) q217 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q190) q33 q218 :) :); have q224 := (fun (q221 : Tropic.Good q8 false false q26) => have q222 := (Tropic.Step.prod_left q8 q26 q20 q27 (Tropic.Op.divRow q8 q26 q19) q221 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q190) q33 q222 :) :); have q226 := (fun (q198 : q95 = q28) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q220) q224 (@Iff.mp _ _ (@Tropic.Op.eqZero q8 q28) q198) :);
     have q227 := (Tropic.Op.impApp _ _ (@Scale.R.gap z.G 0 (Seat.deficit a V)) (Iff.mpr (Iff.refl (¬q95 = q28)) q226) :); have q229 := (fun (q196 : ¬Tropic.Cmp q8 q34 q9 q197) => @Iff.mp _ (¬¬Grow q34 1 q197) (@Iff.refl _) q227
     (@Iff.mpr _ _ (@Iff.refl _) q196) :); have q237 := (fun (q195 : Tropic.Good q8 false false q29) => have q230 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.good q8 _ q28 _ q29 _ (@Tropic.X.NF.sub q8 q64 q28 q29 _ _ _
     (@Tropic.Op.negRow q8 q28) rfl (Tropic.X.NF.atom q8 q28) q204) (@Tropic.Step.of_zero q8 q29 _ q195)) (Tropic.X.NF.atom q8 q28) q204 :); have q231 := (Tropic.X.D.good q8 true q197 true q28 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8)
     (⟨1, 0, 0⟩) q203) (Tropic.X.NF.atom q8 q28) q230 :); have q232 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q231 q211) (@Tropic.X.NF.sub q8 q64 q28 q197 _ _ _ (@Tropic.Op.subRow q8 q64 q28) rfl
     (Tropic.X.NF.atom q8 q28) q204) :); have q235 := (Tropic.Step.sign_zero _ _ q232 (Tropic.X.D.doneNeg _ _ _ _ _ q233 q234 q211) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q229) q11 q235 :) :);
     have q238 := (Tropic.Step.prod_nz q8 q29 q20 (Scale.R.val (-Seat.deficit a V) / q19) (Tropic.Op.divRow q8 q29 q19) q237 q139 :); have q239 := (Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q8 _ 19 q29 17 rfl rfl) _ _ q142 _ _
     (@Tropic.spot_intro q8 _ 20 _ 17 rfl rfl) (Tropic.Op.divRow q8 q29 q19) q238 :); have q240 := (Tropic.Mag.ofUnit _ _ q68 _ (Tropic.Mag.negUnit _ _ _ q239) :); have q241 := (Tropic.Mag.plus _ _ _ _ q240 _
     (@Tropic.Mag.weak q8 _ q68 _ _ _ (@Tropic.spot_intro q8 _ 20 _ 17 rfl rfl) q9 _ q30 w' q238 (@Tropic.Mag.rightMark q8 q68 _ _ (Tropic.Mag.rootMark q8 q68))) :); have q242 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.ofUnit _ _ q68 _ q194) _ q241 :); have q247 := (fun (q243 : ¬Tropic.Cmp q8 q51 q28 q29) => have q244 := (Tropic.X.D.small q8 false q28 true q29 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q203)
     (@Tropic.X.NF.sub q8 q64 q28 q29 _ _ _ (@Tropic.Op.negRow q8 q28) rfl (Tropic.X.NF.atom q8 q28) q204) q243 :); have q245 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q244 q204) (Tropic.X.NF.atom q8 q28) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q220) q224 q245 :) :); have q248 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q220) q224 :); have q251 := (Tropic.Mag.weak _ _ _ _ _ _ q249 _ _ q250
     (Classical.byContradiction q247) q248 (Tropic.Mag.twoMark q8 q68) :); have q252 := (Tropic.Mag.plus _ _ _ _ q251 _ (@Tropic.Mag.plus q8 _ q68 _ (@Tropic.Mag.weak q8 _ q68 q51 q12 _ q31 q27 _ q193 (Classical.byContradiction q190) q33
     (Tropic.Mag.twoMark q8 q68)) _ (@Tropic.Mag.weak q8 _ q68 q51 q26 _ q192 q28 _ q249 (Classical.byContradiction q220) q224 (Tropic.Mag.twoMark q8 q68))) :); have q253 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q31 q1 q11 _
     (Tropic.Mag.plus _ _ _ _ q242 _ q252) (@Tropic.checked q8 _ _ 17 rfl (@Eq.refl Bool true)) :); have q254 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q73 q79) q253 :); (Tropic.Mag.finish _ _ q254 :) :); have q257 := (fun
     (q65 : Tropic.Promo q8 true q16 q14) => Tropic.Step.promo_sign _ _ _ _ q65 (Tropic.Step.sign_cover _ _ q255) :); have q258 := (Tropic.X.D.lack q8 q16 true q14 q82 (Tropic.X.NF.atom q8 q14) q257 :); have q292 := (fun
     (q63 : ¬Tropic.Promo q8 true q16 q15) => have q264 := (Tropic.X.D.lack q8 q16 true q15 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q8) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q81)) q263 q63 :); have q269 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q258 q259) (Tropic.X.D.negate _ _ _ _ _ q264 q266) q268 :); have q289 := (Tropic.X.D.plus _ _ _ _ _ _ q269 (Tropic.X.D.plus _ _ _ _ _ _ q275 q283 q286) q288 :);
     have q290 := (Tropic.X.D.doneNeg _ _ _ _ _ q289 (Tropic.X.NF.atom q8 q16) q271 :); (@Iff.mp (0 < q16) (¬Tropic.Good q8 true true q16) (Tropic.Op.ltNot q8 q64 q16) (@And.left _ _ (@Q_large _)) q290 :) :);
     have q293 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q292) :); have q298 := (Tropic.Mag.plus _ _ _ _ q297 _ (@Tropic.Mag.weak q8 _ _ q51 q16 _ (@Tropic.spot_intro q8 _ 3 q16 17 rfl rfl) q15 _
     (@Tropic.spot_intro q8 _ 2 q15 17 rfl rfl) q293 q296 (@Tropic.Mag.twoMark q8 _)) :); have q299 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 2 q15 17 rfl rfl) _ _ q30 q62 (Tropic.Step.cmp_link _ q51 _ _ q293 q296) _ q298
     (@Tropic.checked q8 _ _ 17 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q38 q299) :)
   exact Classical.byContradiction q301)

set_option maxHeartbeats 4000000 in
/-- Turning an invoice contender into a peak: safe challengers can afford
  the boost. -/
theorem Quoted.peak (q : d.Quoted a r s t v) (n : d.Numbers τ r s t)
    (ha : a.Rated) (hτ : 0 ≤ τ) {U V} (h : d.invoice a r s t U V - v ≤ 1) :
    d.Peak τ a (sorted a U V) := by
  apply peak_of_free d ha hτ
  intro x hu hw
  rw [←free_pot]
  have l := div_le_div_of_nonneg_right h d.denom_pos.le
  have k := div_le_div_of_nonneg_right (q.upper x.lo x.hi) d.denom_pos.le
  rw [sub_div] at l
  rw [add_div,mul_div_assoc] at k
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1
   have qq2 := Input.instLightGMarks z
   let qq3 := Scale.R.val (free d τ a x.lo x.hi)
   let qq4 := Scale.R.val (free d τ a U V)
   have qq5 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
   let qq8 := Tropic.Step.one qq7
   have qq9 := @Iff.mp _ (¬Tropic.Cmp qq7 (Ej 0) (Ej 5) qq8) (@Iff.refl _) qq5
   have qq10 := Tropic.Step.cmp_link qq7 (Scale.v compileScale) (Ej 5) qq8 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq9)
   let qq11 := Tropic.Mag.join qq7 (Ej 0) (Ej 5)
   let qq12 := Tropic.Mag.join qq7 qq11 (Ej 10)
   let qq13 := Tropic.Mag.join qq7 qq12 (Scale.v payScale)
   have qq14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark qq7 qq13)
   have qq15 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq14)
   let qq16 := Tropic.Step.cost qq7 (Scale.v feeScale)
   let qq17 := Scale.R.val m.δ
   let qq18 := qq3 - qq4
   let qq19 := max qq18 0
   let qq20 := denom d
   let qq21 := Scale.R.val qq20
   let qq22 := Tropic.Op.inv qq7 qq21
   let qq23 := Scale.R.val (heat d a x.lo x.hi)
   let qq24 := qq23 / qq21
   let qq25 := Tropic.Op.mul qq7 qq17 qq23
   let qq26 := Tropic.Op.mul qq7 qq19 qq21
   let qq27 := Tropic.Step.cost qq7 (Scale.v compileScale)
   let qq28 := Ej 19
   let qq29 := Scale.R.val (Scale.res z.G qq28)
   let qq30 := Tropic.Op.inv qq7 qq29
   let qq31 := qq21 / Scale.R.val (tier z 19)
   let qq32 := Tropic.Op.mul qq7 qq30 qq28
   let qq33 := qq28 - qq29
   let qq34 := Scale.R.val (invoice d a r s t U V / qq20)
   let qq35 := testCost d a ⊥ / qq20
   let qq36 := qq34 - Scale.R.val (qq35 - free d τ a U V)
   let qq37 := Tropic.Op.mul qq7 qq21 qq36
   let qq38 := invoice d a r s t x.lo x.hi
   let qq39 := Scale.R.val (qq38 / qq20) - Scale.R.val (qq35 - free d τ a x.lo x.hi)
   let qq40 := Tropic.Op.mul qq7 qq21 qq39
   have qq41 := Tropic.spot_intro qq7 ({ base := 21, env := Tropic.fork qq7 14 (Tropic.fork qq7 6 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq16) (Tropic.fork qq7 1 (fun h => qq8) fun h => Scale.v feeScale)) (Tropic.fork qq7 4
                                           (Tropic.fork qq7 3 (fun h => Ej 5) fun h => Tropic.Step.cost qq7 (Ej 5)) (Tropic.fork qq7 5 (fun h => Ej 10) fun h => Tropic.Step.cost qq7 (Ej 10)))) (Tropic.fork qq7 10 (Tropic.fork qq7 8
                                           (Tropic.fork qq7 7 (fun h => Ej 14) fun h => qq17) (Tropic.fork qq7 9 (fun h => qq19) fun h => qq21)) (Tropic.fork qq7 12 (Tropic.fork qq7 11 (fun h => qq22) fun h => qq23) (Tropic.fork qq7 13
                                           (fun h => qq24) fun h => qq25)))) (Tropic.fork qq7 22 (Tropic.fork qq7 18 (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq26) fun h => qq27) (Tropic.fork qq7 17 (fun h => Scale.v compileScale)
     fun h => Tropic.Step.cost qq7 (Ej 14))) (Tropic.fork qq7 20 (Tropic.fork qq7 19 (fun h => qq28) fun h => qq30) (Tropic.fork qq7 21 (fun h => qq31) fun h => qq32))) (Tropic.fork qq7 26 (Tropic.fork qq7 24 (Tropic.fork qq7 23 (fun h =>
     Tropic.Step.cost qq7 qq28) fun h => Ej 50) (Tropic.fork qq7 25 (fun h => qq33) fun h => Tropic.Op.mul qq7 qq30 qq33)) (Tropic.fork qq7 28 (Tropic.fork qq7 27 (fun h => qq36) fun h => qq37) (Tropic.fork qq7 29 (fun h => qq39) fun h =>
     qq40)))) }) 4 (Tropic.Step.cost qq7 (Ej 5)) 21 rfl rfl
   have qq42 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq41 qq15) _ (@Tropic.Mag.weak qq7 _ qq13 _ _ _ (@Tropic.spot_intro qq7 _ 3 _ 21 rfl rfl) _ _ qq41 (@Tropic.Step.cost_lb qq7 _) (Tropic.Step.cmp_z _ _ _ _ qq9)
     (@Tropic.Mag.twoMark qq7 qq13))
   have qq43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ _ _ (@Tropic.Mag.ofOne qq7 _ _ (@Tropic.spot_intro qq7 _ 1 qq8 21 rfl rfl))) _ qq42
   have qq44 := Tropic.spot_intro qq7 ({ base := 21, env := Tropic.fork qq7 14 (Tropic.fork qq7 6 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq16) (Tropic.fork qq7 1 (fun h => qq8) fun h => Scale.v feeScale)) (Tropic.fork qq7 4
                                           (Tropic.fork qq7 3 (fun h => Ej 5) fun h => Tropic.Step.cost qq7 (Ej 5)) (Tropic.fork qq7 5 (fun h => Ej 10) fun h => Tropic.Step.cost qq7 (Ej 10)))) (Tropic.fork qq7 10 (Tropic.fork qq7 8
                                           (Tropic.fork qq7 7 (fun h => Ej 14) fun h => qq17) (Tropic.fork qq7 9 (fun h => qq19) fun h => qq21)) (Tropic.fork qq7 12 (Tropic.fork qq7 11 (fun h => qq22) fun h => qq23) (Tropic.fork qq7 13
                                           (fun h => qq24) fun h => qq25)))) (Tropic.fork qq7 22 (Tropic.fork qq7 18 (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq26) fun h => qq27) (Tropic.fork qq7 17 (fun h => Scale.v compileScale)
     fun h => Tropic.Step.cost qq7 (Ej 14))) (Tropic.fork qq7 20 (Tropic.fork qq7 19 (fun h => qq28) fun h => qq30) (Tropic.fork qq7 21 (fun h => qq31) fun h => qq32))) (Tropic.fork qq7 26 (Tropic.fork qq7 24 (Tropic.fork qq7 23 (fun h =>
     Tropic.Step.cost qq7 qq28) fun h => Ej 50) (Tropic.fork qq7 25 (fun h => qq33) fun h => Tropic.Op.mul qq7 qq30 qq33)) (Tropic.fork qq7 28 (Tropic.fork qq7 27 (fun h => qq36) fun h => qq37) (Tropic.fork qq7 29 (fun h => qq39) fun h =>
     qq40)))) }) 1 qq8 21 rfl rfl
   have qq45 := Tropic.spot_intro qq7 ({ base := 21, env := Tropic.fork qq7 14 (Tropic.fork qq7 6 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq16) (Tropic.fork qq7 1 (fun h => qq8) fun h => Scale.v feeScale)) (Tropic.fork qq7 4
                                           (Tropic.fork qq7 3 (fun h => Ej 5) fun h => Tropic.Step.cost qq7 (Ej 5)) (Tropic.fork qq7 5 (fun h => Ej 10) fun h => Tropic.Step.cost qq7 (Ej 10)))) (Tropic.fork qq7 10 (Tropic.fork qq7 8
                                           (Tropic.fork qq7 7 (fun h => Ej 14) fun h => qq17) (Tropic.fork qq7 9 (fun h => qq19) fun h => qq21)) (Tropic.fork qq7 12 (Tropic.fork qq7 11 (fun h => qq22) fun h => qq23) (Tropic.fork qq7 13
                                           (fun h => qq24) fun h => qq25)))) (Tropic.fork qq7 22 (Tropic.fork qq7 18 (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq26) fun h => qq27) (Tropic.fork qq7 17 (fun h => Scale.v compileScale)
     fun h => Tropic.Step.cost qq7 (Ej 14))) (Tropic.fork qq7 20 (Tropic.fork qq7 19 (fun h => qq28) fun h => qq30) (Tropic.fork qq7 21 (fun h => qq31) fun h => qq32))) (Tropic.fork qq7 26 (Tropic.fork qq7 24 (Tropic.fork qq7 23 (fun h =>
     Tropic.Step.cost qq7 qq28) fun h => Ej 50) (Tropic.fork qq7 25 (fun h => qq33) fun h => Tropic.Op.mul qq7 qq30 qq33)) (Tropic.fork qq7 28 (Tropic.fork qq7 27 (fun h => qq36) fun h => qq37) (Tropic.fork qq7 29 (fun h => qq39) fun h =>
     qq40)))) }) 3 (Ej 5) 21 rfl rfl
   have qq46 := Tropic.checked qq7 ({ base := 21, env := Tropic.fork qq7 14 (Tropic.fork qq7 6 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq16) (Tropic.fork qq7 1 (fun h => qq8) fun h => Scale.v feeScale)) (Tropic.fork qq7 4
                                        (Tropic.fork qq7 3 (fun h => Ej 5) fun h => Tropic.Step.cost qq7 (Ej 5)) (Tropic.fork qq7 5 (fun h => Ej 10) fun h => Tropic.Step.cost qq7 (Ej 10)))) (Tropic.fork qq7 10 (Tropic.fork qq7 8
                                        (Tropic.fork qq7 7 (fun h => Ej 14) fun h => qq17) (Tropic.fork qq7 9 (fun h => qq19) fun h => qq21)) (Tropic.fork qq7 12 (Tropic.fork qq7 11 (fun h => qq22) fun h => qq23) (Tropic.fork qq7 13
                                        (fun h => qq24) fun h => qq25)))) (Tropic.fork qq7 22 (Tropic.fork qq7 18 (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq26) fun h => qq27) (Tropic.fork qq7 17 (fun h => Scale.v compileScale)
     fun h => Tropic.Step.cost qq7 (Ej 14))) (Tropic.fork qq7 20 (Tropic.fork qq7 19 (fun h => qq28) fun h => qq30) (Tropic.fork qq7 21 (fun h => qq31) fun h => qq32))) (Tropic.fork qq7 26 (Tropic.fork qq7 24 (Tropic.fork qq7 23 (fun h =>
     Tropic.Step.cost qq7 qq28) fun h => Ej 50) (Tropic.fork qq7 25 (fun h => qq33) fun h => Tropic.Op.mul qq7 qq30 qq33)) (Tropic.fork qq7 28 (Tropic.fork qq7 27 (fun h => qq36) fun h => qq37) (Tropic.fork qq7 29 (fun h => qq39) fun h =>
     qq40)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))) 21 rfl rfl
   have qq47 := Tropic.Mag.forceOut _ _ _ _ _ _ qq44 _ _ qq45 qq9 qq10 _ qq43 qq46
   have qq48 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 10 rfl)
   have qq49 := @Iff.mp _ (¬Tropic.Cmp qq7 (Ej 5) (Ej 10) qq8) (@Iff.refl _) qq48
   let qq50 := Tropic.Step.two qq7
   have qq51 := Tropic.spot_intro qq7 ({ base := 21, env := Tropic.fork qq7 14 (Tropic.fork qq7 6 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq16) (Tropic.fork qq7 1 (fun h => qq8) fun h => Scale.v feeScale)) (Tropic.fork qq7 4
                                           (Tropic.fork qq7 3 (fun h => Ej 5) fun h => Tropic.Step.cost qq7 (Ej 5)) (Tropic.fork qq7 5 (fun h => Ej 10) fun h => Tropic.Step.cost qq7 (Ej 10)))) (Tropic.fork qq7 10 (Tropic.fork qq7 8
                                           (Tropic.fork qq7 7 (fun h => Ej 14) fun h => qq17) (Tropic.fork qq7 9 (fun h => qq19) fun h => qq21)) (Tropic.fork qq7 12 (Tropic.fork qq7 11 (fun h => qq22) fun h => qq23) (Tropic.fork qq7 13
                                           (fun h => qq24) fun h => qq25)))) (Tropic.fork qq7 22 (Tropic.fork qq7 18 (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq26) fun h => qq27) (Tropic.fork qq7 17 (fun h => Scale.v compileScale)
     fun h => Tropic.Step.cost qq7 (Ej 14))) (Tropic.fork qq7 20 (Tropic.fork qq7 19 (fun h => qq28) fun h => qq30) (Tropic.fork qq7 21 (fun h => qq31) fun h => qq32))) (Tropic.fork qq7 26 (Tropic.fork qq7 24 (Tropic.fork qq7 23 (fun h =>
     Tropic.Step.cost qq7 qq28) fun h => Ej 50) (Tropic.fork qq7 25 (fun h => qq33) fun h => Tropic.Op.mul qq7 qq30 qq33)) (Tropic.fork qq7 28 (Tropic.fork qq7 27 (fun h => qq36) fun h => qq37) (Tropic.fork qq7 29 (fun h => qq39) fun h =>
     qq40)))) }) 5 (Ej 10) 21 rfl rfl
   have qq52 := Tropic.spot_intro qq7 ({ base := 21, env := Tropic.fork qq7 14 (Tropic.fork qq7 6 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq16) (Tropic.fork qq7 1 (fun h => qq8) fun h => Scale.v feeScale)) (Tropic.fork qq7 4
                                           (Tropic.fork qq7 3 (fun h => Ej 5) fun h => Tropic.Step.cost qq7 (Ej 5)) (Tropic.fork qq7 5 (fun h => Ej 10) fun h => Tropic.Step.cost qq7 (Ej 10)))) (Tropic.fork qq7 10 (Tropic.fork qq7 8
                                           (Tropic.fork qq7 7 (fun h => Ej 14) fun h => qq17) (Tropic.fork qq7 9 (fun h => qq19) fun h => qq21)) (Tropic.fork qq7 12 (Tropic.fork qq7 11 (fun h => qq22) fun h => qq23) (Tropic.fork qq7 13
                                           (fun h => qq24) fun h => qq25)))) (Tropic.fork qq7 22 (Tropic.fork qq7 18 (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq26) fun h => qq27) (Tropic.fork qq7 17 (fun h => Scale.v compileScale)
     fun h => Tropic.Step.cost qq7 (Ej 14))) (Tropic.fork qq7 20 (Tropic.fork qq7 19 (fun h => qq28) fun h => qq30) (Tropic.fork qq7 21 (fun h => qq31) fun h => qq32))) (Tropic.fork qq7 26 (Tropic.fork qq7 24 (Tropic.fork qq7 23 (fun h =>
     Tropic.Step.cost qq7 qq28) fun h => Ej 50) (Tropic.fork qq7 25 (fun h => qq33) fun h => Tropic.Op.mul qq7 qq30 qq33)) (Tropic.fork qq7 28 (Tropic.fork qq7 27 (fun h => qq36) fun h => qq37) (Tropic.fork qq7 29 (fun h => qq39) fun h =>
     qq40)))) }) 6 (Tropic.Step.cost qq7 (Ej 10)) 21 rfl rfl
   have qq53 := Tropic.Mag.weak _ _ _ qq50 _ _ qq51 _ _ qq52 (Tropic.Step.cost_lb qq7 (Ej 10)) (Tropic.Step.cmp_z _ _ _ _ qq49) (Tropic.Mag.twoMark qq7 qq13)
   have qq54 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq7 _ qq13 _ _ (@Tropic.spot_intro qq7 _ 6 _ 21 rfl rfl) (@Tropic.Mag.rightMark qq7 qq13 qq11 _ qq14)) _ qq53
   have qq55 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ qq13 _ (@Tropic.Mag.ofOne qq7 _ _ qq44)) _ qq54
   have qq56 := Tropic.checked qq7 ({ base := 21, env := Tropic.fork qq7 14 (Tropic.fork qq7 6 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq16) (Tropic.fork qq7 1 (fun h => qq8) fun h => Scale.v feeScale)) (Tropic.fork qq7 4
                                        (Tropic.fork qq7 3 (fun h => Ej 5) fun h => Tropic.Step.cost qq7 (Ej 5)) (Tropic.fork qq7 5 (fun h => Ej 10) fun h => Tropic.Step.cost qq7 (Ej 10)))) (Tropic.fork qq7 10 (Tropic.fork qq7 8
                                        (Tropic.fork qq7 7 (fun h => Ej 14) fun h => qq17) (Tropic.fork qq7 9 (fun h => qq19) fun h => qq21)) (Tropic.fork qq7 12 (Tropic.fork qq7 11 (fun h => qq22) fun h => qq23) (Tropic.fork qq7 13
                                        (fun h => qq24) fun h => qq25)))) (Tropic.fork qq7 22 (Tropic.fork qq7 18 (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq26) fun h => qq27) (Tropic.fork qq7 17 (fun h => Scale.v compileScale)
     fun h => Tropic.Step.cost qq7 (Ej 14))) (Tropic.fork qq7 20 (Tropic.fork qq7 19 (fun h => qq28) fun h => qq30) (Tropic.fork qq7 21 (fun h => qq31) fun h => qq32))) (Tropic.fork qq7 26 (Tropic.fork qq7 24 (Tropic.fork qq7 23 (fun h =>
     Tropic.Step.cost qq7 qq28) fun h => Ej 50) (Tropic.fork qq7 25 (fun h => qq33) fun h => Tropic.Op.mul qq7 qq30 qq33)) (Tropic.fork qq7 28 (Tropic.fork qq7 27 (fun h => qq36) fun h => qq37) (Tropic.fork qq7 29 (fun h => qq39) fun h =>
     qq40)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))))) 21 rfl rfl
   have qq57 := Tropic.Mag.forceOut _ _ _ _ _ _ qq44 _ _ qq51 qq49 qq10 _ qq55 qq56
   have qq58 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 10) 14 rfl)
   have qq59 := @Iff.mp _ (¬Tropic.Cmp qq7 (Ej 10) (Ej 14) qq8) (@Iff.refl _) qq58
   have qq60 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark qq7 qq13)
   have qq61 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq7 _ 7 _ 21 rfl rfl) _ _ qq44 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq59) qq60
   have qq62 := Tropic.spot_intro qq7 ({ base := 21, env := Tropic.fork qq7 14 (Tropic.fork qq7 6 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq16) (Tropic.fork qq7 1 (fun h => qq8) fun h => Scale.v feeScale)) (Tropic.fork qq7 4
                                           (Tropic.fork qq7 3 (fun h => Ej 5) fun h => Tropic.Step.cost qq7 (Ej 5)) (Tropic.fork qq7 5 (fun h => Ej 10) fun h => Tropic.Step.cost qq7 (Ej 10)))) (Tropic.fork qq7 10 (Tropic.fork qq7 8
                                           (Tropic.fork qq7 7 (fun h => Ej 14) fun h => qq17) (Tropic.fork qq7 9 (fun h => qq19) fun h => qq21)) (Tropic.fork qq7 12 (Tropic.fork qq7 11 (fun h => qq22) fun h => qq23) (Tropic.fork qq7 13
                                           (fun h => qq24) fun h => qq25)))) (Tropic.fork qq7 22 (Tropic.fork qq7 18 (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq26) fun h => qq27) (Tropic.fork qq7 17 (fun h => Scale.v compileScale)
     fun h => Tropic.Step.cost qq7 (Ej 14))) (Tropic.fork qq7 20 (Tropic.fork qq7 19 (fun h => qq28) fun h => qq30) (Tropic.fork qq7 21 (fun h => qq31) fun h => qq32))) (Tropic.fork qq7 26 (Tropic.fork qq7 24 (Tropic.fork qq7 23 (fun h =>
     Tropic.Step.cost qq7 qq28) fun h => Ej 50) (Tropic.fork qq7 25 (fun h => qq33) fun h => Tropic.Op.mul qq7 qq30 qq33)) (Tropic.fork qq7 28 (Tropic.fork qq7 27 (fun h => qq36) fun h => qq37) (Tropic.fork qq7 29 (fun h => qq39) fun h =>
     qq40)))) }) 7 (Ej 14) 21 rfl rfl
   have qq63 := Tropic.checked qq7 ({ base := 21, env := Tropic.fork qq7 14 (Tropic.fork qq7 6 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq16) (Tropic.fork qq7 1 (fun h => qq8) fun h => Scale.v feeScale)) (Tropic.fork qq7 4
                                        (Tropic.fork qq7 3 (fun h => Ej 5) fun h => Tropic.Step.cost qq7 (Ej 5)) (Tropic.fork qq7 5 (fun h => Ej 10) fun h => Tropic.Step.cost qq7 (Ej 10)))) (Tropic.fork qq7 10 (Tropic.fork qq7 8
                                        (Tropic.fork qq7 7 (fun h => Ej 14) fun h => qq17) (Tropic.fork qq7 9 (fun h => qq19) fun h => qq21)) (Tropic.fork qq7 12 (Tropic.fork qq7 11 (fun h => qq22) fun h => qq23) (Tropic.fork qq7 13
                                        (fun h => qq24) fun h => qq25)))) (Tropic.fork qq7 22 (Tropic.fork qq7 18 (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq26) fun h => qq27) (Tropic.fork qq7 17 (fun h => Scale.v compileScale)
     fun h => Tropic.Step.cost qq7 (Ej 14))) (Tropic.fork qq7 20 (Tropic.fork qq7 19 (fun h => qq28) fun h => qq30) (Tropic.fork qq7 21 (fun h => qq31) fun h => qq32))) (Tropic.fork qq7 26 (Tropic.fork qq7 24 (Tropic.fork qq7 23 (fun h =>
     Tropic.Step.cost qq7 qq28) fun h => Ej 50) (Tropic.fork qq7 25 (fun h => qq33) fun h => Tropic.Op.mul qq7 qq30 qq33)) (Tropic.fork qq7 28 (Tropic.fork qq7 27 (fun h => qq36) fun h => qq37) (Tropic.fork qq7 29 (fun h => qq39) fun h =>
     qq40)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 7))))) 21 rfl rfl
   have qq64 := Tropic.Mag.forceOut _ _ _ _ _ _ qq44 _ _ qq62 qq59 qq10 _ qq61 qq63
   have qq65 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq47 qq57) qq64
   let qq72 := Tropic.Step.zero qq7
   have qq73 := Iff.mp (@RTrop.lt z.G 0 qq20) (@And.left _ _ (@denom_size z qqi1 m p d))
   have qq74 := Tropic.Step.inv_good qq7 qq21 qq22 rfl false false
   have qq77 := fun (qq71 : Tropic.Good qq7 false false qq21) => have qq75 := (Iff.mp (Tropic.Step.inv_good qq7 qq21 qq22 rfl true true) (Tropic.Step.of_zero _ _ true (Iff.mpr qq74 qq71)) :);
     (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) qq21) (¬Tropic.Good qq7 true true qq21) (Tropic.Op.ltNot qq7 qq72 qq21) qq73 qq75 :)
   let qq80 := Tropic.Op.sub qq7 qq19 qq72
   have qq81 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))
   have qq82 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) _ (Tropic.Op.subRow qq7 qq19 qq72) (Tropic.X.NF.atom qq7 qq19) (@Eq.refl (Hy ℝ) qq72) qq81
   have qq87 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq88 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq93 := Tropic.Step.inv_good qq7 qq21 qq22 rfl true false
   have qq96 := fun (qq94 : ¬Tropic.Good qq7 true false qq22) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) qq21) (¬Tropic.Good qq7 true true qq21) (Tropic.Op.ltNot qq7 qq72 qq21) qq73 (@Iff.mp _ _
     (Tropic.Step.inv_good qq7 qq21 qq22 rfl true true) (@Tropic.Step.sign_cover qq7 qq22 qq94))
   let qq99 := Tropic.Mag.join qq7 qq12 (Ej 14)
   have qq100 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark qq7 qq99)
   have qq101 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq100)
   have qq102 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq41 qq101) _ (@Tropic.Mag.weak qq7 _ qq99 qq50 _ _ qq45 _ _ qq41 (@Tropic.Step.cost_lb qq7 _) (Tropic.Step.cmp_z _ _ _ _ qq9) (@Tropic.Mag.twoMark qq7 qq99))
   have qq103 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ _ _ (@Tropic.Mag.ofOne qq7 _ _ qq44)) _ qq102
   have qq104 := Tropic.Mag.forceOut _ _ _ _ _ _ qq44 _ _ qq45 qq9 qq10 _ qq103 qq46
   have qq105 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ qq99 _ (@Tropic.Mag.ofOne qq7 _ _ qq44)) _ (@Tropic.Mag.plus qq7 _ qq99 _ (@Tropic.Mag.marked qq7 _ qq99 _ _ qq52 (@Tropic.Mag.rightMark qq7 qq99 qq11 _ qq100)) _
     (@Tropic.Mag.weak qq7 _ qq99 qq50 _ _ qq51 _ _ qq52 (Tropic.Step.cost_lb qq7 (Ej 10)) (Tropic.Step.cmp_z _ _ _ _ qq49) (@Tropic.Mag.twoMark qq7 qq99)))
   have qq106 := Tropic.Mag.forceOut _ _ _ _ _ _ qq44 _ _ qq51 qq49 qq10 _ qq105 qq56
   have qq107 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ qq99 _ (@Tropic.Mag.ofOne qq7 _ _ qq44)) _ (@Tropic.Mag.plus qq7 _ qq99 _ (@Tropic.Mag.marked qq7 _ qq99 _ _ (@Tropic.spot_intro qq7 _ 18 _ 21 rfl rfl)
     (@Tropic.Mag.rightMark qq7 qq99 qq12 _ (Tropic.Mag.rootMark qq7 qq99))) _ (@Tropic.Mag.weak qq7 _ qq99 qq50 _ _ qq62 _ _ (@Tropic.spot_intro qq7 _ 18 _ 21 rfl rfl) (@Tropic.Step.cost_lb qq7 _) (Tropic.Step.cmp_z _ _ _ _ qq59)
     (@Tropic.Mag.twoMark qq7 qq99)))
   have qq108 := Tropic.Mag.forceOut _ _ _ _ _ _ qq44 _ _ qq62 qq59 qq10 _ qq107 (@Tropic.checked qq7 _ _ 21 rfl rfl)
   have qq109 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq104 qq106) qq108
   have qq111 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq7 _ qq11 _ _ qq41 (@Tropic.Mag.rightMark qq7 qq11 _ _ (@Tropic.Mag.rootMark qq7 qq11))) _ (@Tropic.Mag.weak qq7 _ qq11 qq50 _ _ qq45 _ _ qq41 (@Tropic.Step.cost_lb qq7 _)
     (Tropic.Step.cmp_z _ _ _ _ qq9) (@Tropic.Mag.twoMark qq7 qq11))
   have qq112 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ qq11 _ (@Tropic.Mag.ofOne qq7 _ _ qq44)) _ qq111
   have qq113 := Tropic.Mag.forceOut _ _ _ _ _ _ qq44 _ _ qq45 qq9 qq10 _ qq112 qq46
   have qq116 := fun (qq114 : Tropic.Good qq7 false false qq16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq114)
   have qq123 := fun (qq110 : Tropic.Cmp qq7 qq50 qq16 qq8) => have qq117 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq7 _ 0 qq16 21 rfl rfl) _ _ qq44 qq110 qq116 (Tropic.Mag.twoMark qq7 qq11) :);
     have qq118 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ qq11 _ (@Tropic.Mag.negUnit qq7 _ _ (@Tropic.Mag.ofOne qq7 _ _ qq44))) _ qq117 :); have qq119 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro qq7 _ 0 qq16 21 rfl rfl) _ qq118 (@Tropic.checked qq7 _ _ 21 rfl rfl) :); have qq120 := (Tropic.Mag.weak _ _ _ _ _ _ qq51 _ _ qq44 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq49) qq119 :);
     have qq121 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq44 _ _ qq51 qq49 qq10 _ qq120 (@Tropic.checked qq7 _ _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq113 qq121) :)
   have qq124 := Tropic.spot_intro qq7 ({ base := 21, env := Tropic.fork qq7 14 (Tropic.fork qq7 6 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq16) (Tropic.fork qq7 1 (fun h => qq8) fun h => Scale.v feeScale)) (Tropic.fork qq7 4
                                            (Tropic.fork qq7 3 (fun h => Ej 5) fun h => Tropic.Step.cost qq7 (Ej 5)) (Tropic.fork qq7 5 (fun h => Ej 10) fun h => Tropic.Step.cost qq7 (Ej 10)))) (Tropic.fork qq7 10 (Tropic.fork qq7 8
                                            (Tropic.fork qq7 7 (fun h => Ej 14) fun h => qq17) (Tropic.fork qq7 9 (fun h => qq19) fun h => qq21)) (Tropic.fork qq7 12 (Tropic.fork qq7 11 (fun h => qq22) fun h => qq23) (Tropic.fork qq7 13
                                            (fun h => qq24) fun h => qq25)))) (Tropic.fork qq7 22 (Tropic.fork qq7 18 (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq26) fun h => qq27) (Tropic.fork qq7 17 (fun h => Scale.v compileScale)
     fun h => Tropic.Step.cost qq7 (Ej 14))) (Tropic.fork qq7 20 (Tropic.fork qq7 19 (fun h => qq28) fun h => qq30) (Tropic.fork qq7 21 (fun h => qq31) fun h => qq32))) (Tropic.fork qq7 26 (Tropic.fork qq7 24 (Tropic.fork qq7 23 (fun h =>
     Tropic.Step.cost qq7 qq28) fun h => Ej 50) (Tropic.fork qq7 25 (fun h => qq33) fun h => Tropic.Op.mul qq7 qq30 qq33)) (Tropic.fork qq7 28 (Tropic.fork qq7 27 (fun h => qq36) fun h => qq37) (Tropic.fork qq7 29 (fun h => qq39) fun h =>
     qq40)))) }) 0 qq16 21 rfl rfl
   have qq125 := Tropic.spot_intro qq7 ({ base := 21, env := Tropic.fork qq7 14 (Tropic.fork qq7 6 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq16) (Tropic.fork qq7 1 (fun h => qq8) fun h => Scale.v feeScale)) (Tropic.fork qq7 4
                                            (Tropic.fork qq7 3 (fun h => Ej 5) fun h => Tropic.Step.cost qq7 (Ej 5)) (Tropic.fork qq7 5 (fun h => Ej 10) fun h => Tropic.Step.cost qq7 (Ej 10)))) (Tropic.fork qq7 10 (Tropic.fork qq7 8
                                            (Tropic.fork qq7 7 (fun h => Ej 14) fun h => qq17) (Tropic.fork qq7 9 (fun h => qq19) fun h => qq21)) (Tropic.fork qq7 12 (Tropic.fork qq7 11 (fun h => qq22) fun h => qq23) (Tropic.fork qq7 13
                                            (fun h => qq24) fun h => qq25)))) (Tropic.fork qq7 22 (Tropic.fork qq7 18 (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq26) fun h => qq27) (Tropic.fork qq7 17 (fun h => Scale.v compileScale)
     fun h => Tropic.Step.cost qq7 (Ej 14))) (Tropic.fork qq7 20 (Tropic.fork qq7 19 (fun h => qq28) fun h => qq30) (Tropic.fork qq7 21 (fun h => qq31) fun h => qq32))) (Tropic.fork qq7 26 (Tropic.fork qq7 24 (Tropic.fork qq7 23 (fun h =>
     Tropic.Step.cost qq7 qq28) fun h => Ej 50) (Tropic.fork qq7 25 (fun h => qq33) fun h => Tropic.Op.mul qq7 qq30 qq33)) (Tropic.fork qq7 28 (Tropic.fork qq7 27 (fun h => qq36) fun h => qq37) (Tropic.fork qq7 29 (fun h => qq39) fun h =>
     qq40)))) }) 2 (Scale.v feeScale) 21 rfl rfl
   have qq126 := Tropic.Mag.weak _ _ _ qq50 _ _ qq124 _ _ qq125 (Tropic.Step.cost_ub _ _ qq123) qq116 (Tropic.Mag.twoMark qq7 qq99)
   have qq127 := Tropic.Mag.plus _ _ _ _ qq126 _ (@Tropic.Mag.weak qq7 _ qq99 _ _ _ qq125 qq8 _ qq44 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link qq7 qq50 qq16 _ (Tropic.Step.cost_ub _ _ qq123) qq116)
     (@Tropic.Mag.rightMark qq7 qq99 qq11 _ qq100))
   have qq128 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ qq99 _ (@Tropic.Mag.negUnit qq7 _ _ (@Tropic.Mag.ofOne qq7 _ _ qq44))) _ qq127
   have qq129 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq7 _ 0 qq16 21 rfl rfl) _ qq128 (@Tropic.checked qq7 _ _ 21 rfl rfl)
   have qq133 := Iff.mp (@RTrop.lt z.G 0 (qq20 / tier z 19)) (@And.left _ _ (@And.right _ _ (@denom_size z qqi1 m p d)))
   let qq137 := Scale.R.val (qq20 / tier z 19)
   have qq139 := fun (qq132 : Tropic.Good qq7 false false qq30) => have qq134 := (Tropic.Step.of_zero qq7 qq29 true (@Iff.mp _ _ (@Tropic.Step.inv_good qq7 qq29 qq30 rfl _ _) qq132) :); have qq135 := (Iff.mpr
     (Tropic.Step.inv_good qq7 qq29 qq30 rfl true true) qq134 :); have qq136 := (Tropic.Step.prod_sign qq7 qq21 qq30 qq31 (Tropic.Op.divRow qq7 qq21 qq29) false true (Iff.mp qq93 (Classical.byContradiction qq96)) qq135 :);
     (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) qq137) (¬Tropic.Good qq7 true true qq31) (Tropic.Op.ltNot qq7 qq72 qq31) qq133 qq136 :)
   have qq140 := Tropic.Step.prod_nz qq7 qq21 qq30 qq31 (Tropic.Op.divRow qq7 qq21 qq29) qq77 qq139
   have qq141 := Tropic.spot_intro qq7 ({ base := 21, env := Tropic.fork qq7 14 (Tropic.fork qq7 6 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq16) (Tropic.fork qq7 1 (fun h => qq8) fun h => Scale.v feeScale)) (Tropic.fork qq7 4
                                            (Tropic.fork qq7 3 (fun h => Ej 5) fun h => Tropic.Step.cost qq7 (Ej 5)) (Tropic.fork qq7 5 (fun h => Ej 10) fun h => Tropic.Step.cost qq7 (Ej 10)))) (Tropic.fork qq7 10 (Tropic.fork qq7 8
                                            (Tropic.fork qq7 7 (fun h => Ej 14) fun h => qq17) (Tropic.fork qq7 9 (fun h => qq19) fun h => qq21)) (Tropic.fork qq7 12 (Tropic.fork qq7 11 (fun h => qq22) fun h => qq23) (Tropic.fork qq7 13
                                            (fun h => qq24) fun h => qq25)))) (Tropic.fork qq7 22 (Tropic.fork qq7 18 (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq26) fun h => qq27) (Tropic.fork qq7 17 (fun h => Scale.v compileScale)
     fun h => Tropic.Step.cost qq7 (Ej 14))) (Tropic.fork qq7 20 (Tropic.fork qq7 19 (fun h => qq28) fun h => qq30) (Tropic.fork qq7 21 (fun h => qq31) fun h => qq32))) (Tropic.fork qq7 26 (Tropic.fork qq7 24 (Tropic.fork qq7 23 (fun h =>
     Tropic.Step.cost qq7 qq28) fun h => Ej 50) (Tropic.fork qq7 25 (fun h => qq33) fun h => Tropic.Op.mul qq7 qq30 qq33)) (Tropic.fork qq7 28 (Tropic.fork qq7 27 (fun h => qq36) fun h => qq37) (Tropic.fork qq7 29 (fun h => qq39) fun h =>
     qq40)))) }) 10 qq21 21 rfl rfl
   have qq142 := Tropic.spot_intro qq7 ({ base := 21, env := Tropic.fork qq7 14 (Tropic.fork qq7 6 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq16) (Tropic.fork qq7 1 (fun h => qq8) fun h => Scale.v feeScale)) (Tropic.fork qq7 4
                                            (Tropic.fork qq7 3 (fun h => Ej 5) fun h => Tropic.Step.cost qq7 (Ej 5)) (Tropic.fork qq7 5 (fun h => Ej 10) fun h => Tropic.Step.cost qq7 (Ej 10)))) (Tropic.fork qq7 10 (Tropic.fork qq7 8
                                            (Tropic.fork qq7 7 (fun h => Ej 14) fun h => qq17) (Tropic.fork qq7 9 (fun h => qq19) fun h => qq21)) (Tropic.fork qq7 12 (Tropic.fork qq7 11 (fun h => qq22) fun h => qq23) (Tropic.fork qq7 13
                                            (fun h => qq24) fun h => qq25)))) (Tropic.fork qq7 22 (Tropic.fork qq7 18 (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq26) fun h => qq27) (Tropic.fork qq7 17 (fun h => Scale.v compileScale)
     fun h => Tropic.Step.cost qq7 (Ej 14))) (Tropic.fork qq7 20 (Tropic.fork qq7 19 (fun h => qq28) fun h => qq30) (Tropic.fork qq7 21 (fun h => qq31) fun h => qq32))) (Tropic.fork qq7 26 (Tropic.fork qq7 24 (Tropic.fork qq7 23 (fun h =>
     Tropic.Step.cost qq7 qq28) fun h => Ej 50) (Tropic.fork qq7 25 (fun h => qq33) fun h => Tropic.Op.mul qq7 qq30 qq33)) (Tropic.fork qq7 28 (Tropic.fork qq7 27 (fun h => qq36) fun h => qq37) (Tropic.fork qq7 29 (fun h => qq39) fun h =>
     qq40)))) }) 20 qq30 21 rfl rfl
   have qq143 := Tropic.spot_intro qq7 ({ base := 21, env := Tropic.fork qq7 14 (Tropic.fork qq7 6 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq16) (Tropic.fork qq7 1 (fun h => qq8) fun h => Scale.v feeScale)) (Tropic.fork qq7 4
                                            (Tropic.fork qq7 3 (fun h => Ej 5) fun h => Tropic.Step.cost qq7 (Ej 5)) (Tropic.fork qq7 5 (fun h => Ej 10) fun h => Tropic.Step.cost qq7 (Ej 10)))) (Tropic.fork qq7 10 (Tropic.fork qq7 8
                                            (Tropic.fork qq7 7 (fun h => Ej 14) fun h => qq17) (Tropic.fork qq7 9 (fun h => qq19) fun h => qq21)) (Tropic.fork qq7 12 (Tropic.fork qq7 11 (fun h => qq22) fun h => qq23) (Tropic.fork qq7 13
                                            (fun h => qq24) fun h => qq25)))) (Tropic.fork qq7 22 (Tropic.fork qq7 18 (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq26) fun h => qq27) (Tropic.fork qq7 17 (fun h => Scale.v compileScale)
     fun h => Tropic.Step.cost qq7 (Ej 14))) (Tropic.fork qq7 20 (Tropic.fork qq7 19 (fun h => qq28) fun h => qq30) (Tropic.fork qq7 21 (fun h => qq31) fun h => qq32))) (Tropic.fork qq7 26 (Tropic.fork qq7 24 (Tropic.fork qq7 23 (fun h =>
     Tropic.Step.cost qq7 qq28) fun h => Ej 50) (Tropic.fork qq7 25 (fun h => qq33) fun h => Tropic.Op.mul qq7 qq30 qq33)) (Tropic.fork qq7 28 (Tropic.fork qq7 27 (fun h => qq36) fun h => qq37) (Tropic.fork qq7 29 (fun h => qq39) fun h =>
     qq40)))) }) 21 qq31 21 rfl rfl
   have qq144 := Tropic.Mag.ofMul _ _ _ _ qq141 _ _ qq142 _ _ qq143 (Tropic.Op.divRow qq7 qq21 qq29) qq140
   have qq146 := And.right (@And.right _ _ (@And.right _ _ (@denom_size z qqi1 m p d)))
   have qq148 := fun (qq145 : ¬Tropic.Cmp qq7 (Scale.v compileScale) qq8 qq31) => @Iff.mp _ (¬¬Grow (Scale.v compileScale) 1 qq137) (@Iff.refl _) qq146 (@Iff.mpr _ _ (@Iff.refl _) qq145)
   have qq152 := fun (qq150 : Tropic.Good qq7 false false qq27) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq150)
   have qq158 := fun (qq149 : Tropic.Cmp qq7 qq50 qq27 qq8) => have qq153 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq7 _ 16 qq27 21 rfl rfl) _ _ qq44 qq149 qq152 (Tropic.Mag.twoMark qq7 (Ej 0)) :);
     have qq154 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ _ _ (@Tropic.Mag.negUnit qq7 _ _ (@Tropic.Mag.ofOne qq7 _ _ qq44))) _ qq153 :); have qq155 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro qq7 _ 16 qq27 21 rfl rfl) _ qq154 (@Tropic.checked qq7 _ _ 21 rfl rfl) :); have qq156 := (Tropic.Mag.weak _ _ _ _ _ _ qq45 _ _ qq44 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq9) qq155 :);
     have qq157 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq44 _ _ qq45 qq9 qq10 _ qq156 (@Tropic.checked qq7 _ _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ qq157 :)
   have qq159 := Tropic.spot_intro qq7 ({ base := 21, env := Tropic.fork qq7 14 (Tropic.fork qq7 6 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq16) (Tropic.fork qq7 1 (fun h => qq8) fun h => Scale.v feeScale)) (Tropic.fork qq7 4
                                            (Tropic.fork qq7 3 (fun h => Ej 5) fun h => Tropic.Step.cost qq7 (Ej 5)) (Tropic.fork qq7 5 (fun h => Ej 10) fun h => Tropic.Step.cost qq7 (Ej 10)))) (Tropic.fork qq7 10 (Tropic.fork qq7 8
                                            (Tropic.fork qq7 7 (fun h => Ej 14) fun h => qq17) (Tropic.fork qq7 9 (fun h => qq19) fun h => qq21)) (Tropic.fork qq7 12 (Tropic.fork qq7 11 (fun h => qq22) fun h => qq23) (Tropic.fork qq7 13
                                            (fun h => qq24) fun h => qq25)))) (Tropic.fork qq7 22 (Tropic.fork qq7 18 (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq26) fun h => qq27) (Tropic.fork qq7 17 (fun h => Scale.v compileScale)
     fun h => Tropic.Step.cost qq7 (Ej 14))) (Tropic.fork qq7 20 (Tropic.fork qq7 19 (fun h => qq28) fun h => qq30) (Tropic.fork qq7 21 (fun h => qq31) fun h => qq32))) (Tropic.fork qq7 26 (Tropic.fork qq7 24 (Tropic.fork qq7 23 (fun h =>
     Tropic.Step.cost qq7 qq28) fun h => Ej 50) (Tropic.fork qq7 25 (fun h => qq33) fun h => Tropic.Op.mul qq7 qq30 qq33)) (Tropic.fork qq7 28 (Tropic.fork qq7 27 (fun h => qq36) fun h => qq37) (Tropic.fork qq7 29 (fun h => qq39) fun h =>
     qq40)))) }) 16 qq27 21 rfl rfl
   have qq160 := Tropic.spot_intro qq7 ({ base := 21, env := Tropic.fork qq7 14 (Tropic.fork qq7 6 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq16) (Tropic.fork qq7 1 (fun h => qq8) fun h => Scale.v feeScale)) (Tropic.fork qq7 4
                                            (Tropic.fork qq7 3 (fun h => Ej 5) fun h => Tropic.Step.cost qq7 (Ej 5)) (Tropic.fork qq7 5 (fun h => Ej 10) fun h => Tropic.Step.cost qq7 (Ej 10)))) (Tropic.fork qq7 10 (Tropic.fork qq7 8
                                            (Tropic.fork qq7 7 (fun h => Ej 14) fun h => qq17) (Tropic.fork qq7 9 (fun h => qq19) fun h => qq21)) (Tropic.fork qq7 12 (Tropic.fork qq7 11 (fun h => qq22) fun h => qq23) (Tropic.fork qq7 13
                                            (fun h => qq24) fun h => qq25)))) (Tropic.fork qq7 22 (Tropic.fork qq7 18 (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq26) fun h => qq27) (Tropic.fork qq7 17 (fun h => Scale.v compileScale)
     fun h => Tropic.Step.cost qq7 (Ej 14))) (Tropic.fork qq7 20 (Tropic.fork qq7 19 (fun h => qq28) fun h => qq30) (Tropic.fork qq7 21 (fun h => qq31) fun h => qq32))) (Tropic.fork qq7 26 (Tropic.fork qq7 24 (Tropic.fork qq7 23 (fun h =>
     Tropic.Step.cost qq7 qq28) fun h => Ej 50) (Tropic.fork qq7 25 (fun h => qq33) fun h => Tropic.Op.mul qq7 qq30 qq33)) (Tropic.fork qq7 28 (Tropic.fork qq7 27 (fun h => qq36) fun h => qq37) (Tropic.fork qq7 29 (fun h => qq39) fun h =>
     qq40)))) }) 17 (Scale.v compileScale) 21 rfl rfl
   have qq161 := Tropic.Mag.weak _ _ _ qq50 _ _ qq159 _ _ qq160 (Tropic.Step.cost_ub _ _ qq158) qq152 (Tropic.Mag.twoMark qq7 qq99)
   have qq162 := Tropic.Mag.plus _ _ _ _ qq161 _ (@Tropic.Mag.weak qq7 _ qq99 _ _ _ qq160 qq8 _ qq44 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link qq7 qq50 qq27 _ (Tropic.Step.cost_ub _ _ qq158) qq152) qq101)
   have qq163 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ qq99 _ (@Tropic.Mag.negUnit qq7 _ _ (@Tropic.Mag.ofOne qq7 _ _ qq44))) _ qq162
   have qq164 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq7 _ 16 qq27 21 rfl rfl) _ qq163 (@Tropic.checked qq7 _ _ 21 rfl rfl)
   have qq165 := Tropic.Mag.weak _ _ _ _ _ _ qq44 _ _ qq143 (Classical.byContradiction qq148) qq10 qq164
   have qq166 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq99 _ qq144) _ qq165
   have qq167 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 19 rfl)
   have qq168 := @Iff.mp _ (¬Tropic.Cmp qq7 (Ej 14) qq28 qq8) (@Iff.refl _) qq167
   have qq169 := Tropic.Step.prod_nz _ _ _ _ rfl qq139 (Tropic.Step.cmp_z _ _ _ _ qq168)
   have qq170 := Tropic.Mag.ofMul _ _ _ _ qq142 _ _ (@Tropic.spot_intro qq7 _ 19 qq28 21 rfl rfl) _ _ (@Tropic.spot_intro qq7 _ 22 qq32 21 rfl rfl) rfl qq169
   have qq171 := Tropic.Mag.ofUnit _ _ qq99 _ (Tropic.Mag.negUnit _ _ _ qq170)
   have qq175 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq30 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))
   have qq176 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq7) qq29 _ _ _ 1 qq175
   have qq177 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq176 (@Eq.refl Bool true)
   have qq178 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))
   have qq179 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq7) qq30 _ _ _ 1 qq178
   have qq180 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq179 rfl
   have qq181 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq29 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup qq7) qq30 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq30 (nat_lit 1) (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup qq7) qq28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))))
   have qq182 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ qq177 qq180 qq181
   have qq183 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq29 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq184 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))
   have qq185 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq183 qq184
   have qq186 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq28 qq29) (Tropic.X.NF.atom qq7 qq28) (Tropic.X.NF.atom qq7 qq29) qq185
   have qq187 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (Hy ℝ) (Tropic.Op.mul qq7 qq30 qq33)) (Tropic.X.NF.atom qq7 qq30) qq186 qq182
   have qq189 := Tropic.Mag.rootMark qq7 (Tropic.Mag.join qq7 (Tropic.Mag.join qq7 qq99 qq28) (Scale.v z.G))
   have qq190 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq189)
   have qq191 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq190)
   have qq192 := Tropic.Mag.marked _ _ _ _ _ qq41 (Tropic.Mag.rightMark _ _ _ _ qq191)
   have qq193 := Tropic.Mag.plus _ _ _ _ qq192 _ (@Tropic.Mag.weak qq7 _ _ qq50 _ _ qq45 _ _ qq41 (@Tropic.Step.cost_lb qq7 _) (Tropic.Step.cmp_z _ _ _ _ qq9) (@Tropic.Mag.twoMark qq7 _))
   have qq194 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ _ _ (@Tropic.Mag.ofOne qq7 _ _ qq44)) _ qq193
   have qq195 := Tropic.Mag.forceOut _ _ _ _ _ _ qq44 _ _ qq45 qq9 qq10 _ qq194 qq46
   have qq196 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ _ _ (@Tropic.Mag.ofOne qq7 _ _ qq44)) _ (@Tropic.Mag.plus qq7 _ _ _ (@Tropic.Mag.marked qq7 _ _ _ _ qq52 (@Tropic.Mag.rightMark qq7 _ qq11 _
     (Tropic.Mag.leftMark _ _ _ _ qq190))) _ (@Tropic.Mag.weak qq7 _ _ qq50 _ _ qq51 _ _ qq52 (Tropic.Step.cost_lb qq7 (Ej 10)) (Tropic.Step.cmp_z _ _ _ _ qq49) (@Tropic.Mag.twoMark qq7 _)))
   have qq197 := Tropic.Mag.forceOut _ _ _ _ _ _ qq44 _ _ qq51 qq49 qq10 _ qq196 qq56
   have qq198 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ _ _ (@Tropic.Mag.ofOne qq7 _ _ qq44)) _ (@Tropic.Mag.plus qq7 _ _ _ (@Tropic.Mag.marked qq7 _ _ _ _ (@Tropic.spot_intro qq7 _ 18 _ 21 rfl rfl)
     (@Tropic.Mag.rightMark qq7 _ qq12 _ qq190)) _ (@Tropic.Mag.weak qq7 _ _ qq50 _ _ qq62 _ _ (@Tropic.spot_intro qq7 _ 18 _ 21 rfl rfl) (@Tropic.Step.cost_lb qq7 _) (Tropic.Step.cmp_z _ _ _ _ qq59) (@Tropic.Mag.twoMark qq7 _)))
   have qq199 := Tropic.Mag.forceOut _ _ _ _ _ _ qq44 _ _ qq62 qq59 qq10 _ qq198 (@Tropic.checked qq7 _ _ 21 rfl (@Eq.refl Bool true))
   have qq200 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq195 qq197) qq199
   have qq201 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ _ _ (@Tropic.Mag.ofOne qq7 _ _ qq44)) _ (@Tropic.Mag.plus qq7 _ _ _ (@Tropic.Mag.marked qq7 _ _ qq28 _ (@Tropic.spot_intro qq7 _ 23 _ 21 rfl rfl)
     (@Tropic.Mag.rightMark qq7 _ qq99 qq28 (Tropic.Mag.leftMark _ _ _ _ qq189))) _ (@Tropic.Mag.weak qq7 _ _ qq50 qq28 _ (@Tropic.spot_intro qq7 _ 19 qq28 21 rfl rfl) _ _ (@Tropic.spot_intro qq7 _ 23 _ 21 rfl rfl)
     (@Tropic.Step.cost_lb qq7 qq28) (Tropic.Step.cmp_z _ _ _ _ qq168) (@Tropic.Mag.twoMark qq7 _)))
   have qq202 := Tropic.Mag.forceOut _ _ _ _ _ _ qq44 _ _ (@Tropic.spot_intro qq7 _ 19 qq28 21 rfl rfl) qq168 qq10 _ qq201 (@Tropic.checked qq7 _ _ 21 rfl (@Eq.refl Bool true))
   have qq203 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 19) 50 rfl)
   have qq204 := @Iff.mp _ (¬Tropic.Cmp qq7 qq28 (Ej 50) qq8) (@Iff.refl _) qq203
   have qq205 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq7 _ 24 _ 21 rfl rfl) _ _ qq44 (@high_size _ qqi1) (Tropic.Step.cmp_z _ _ _ _ qq204) (@Tropic.Mag.rightMark qq7 _ _ _ qq189)
   have qq206 := Tropic.spot_intro qq7 ({ base := 21, env := Tropic.fork qq7 14 (Tropic.fork qq7 6 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq16) (Tropic.fork qq7 1 (fun h => qq8) fun h => Scale.v feeScale)) (Tropic.fork qq7 4
                                            (Tropic.fork qq7 3 (fun h => Ej 5) fun h => Tropic.Step.cost qq7 (Ej 5)) (Tropic.fork qq7 5 (fun h => Ej 10) fun h => Tropic.Step.cost qq7 (Ej 10)))) (Tropic.fork qq7 10 (Tropic.fork qq7 8
                                            (Tropic.fork qq7 7 (fun h => Ej 14) fun h => qq17) (Tropic.fork qq7 9 (fun h => qq19) fun h => qq21)) (Tropic.fork qq7 12 (Tropic.fork qq7 11 (fun h => qq22) fun h => qq23) (Tropic.fork qq7 13
                                            (fun h => qq24) fun h => qq25)))) (Tropic.fork qq7 22 (Tropic.fork qq7 18 (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq26) fun h => qq27) (Tropic.fork qq7 17 (fun h => Scale.v compileScale)
     fun h => Tropic.Step.cost qq7 (Ej 14))) (Tropic.fork qq7 20 (Tropic.fork qq7 19 (fun h => qq28) fun h => qq30) (Tropic.fork qq7 21 (fun h => qq31) fun h => qq32))) (Tropic.fork qq7 26 (Tropic.fork qq7 24 (Tropic.fork qq7 23 (fun h =>
     Tropic.Step.cost qq7 qq28) fun h => Ej 50) (Tropic.fork qq7 25 (fun h => qq33) fun h => Tropic.Op.mul qq7 qq30 qq33)) (Tropic.fork qq7 28 (Tropic.fork qq7 27 (fun h => qq36) fun h => qq37) (Tropic.fork qq7 29 (fun h => qq39) fun h =>
     qq40)))) }) 24 (Ej 50) 21 rfl rfl
   have qq207 := Tropic.checked qq7 ({ base := 21, env := Tropic.fork qq7 14 (Tropic.fork qq7 6 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq16) (Tropic.fork qq7 1 (fun h => qq8) fun h => Scale.v feeScale)) (Tropic.fork qq7 4
                                         (Tropic.fork qq7 3 (fun h => Ej 5) fun h => Tropic.Step.cost qq7 (Ej 5)) (Tropic.fork qq7 5 (fun h => Ej 10) fun h => Tropic.Step.cost qq7 (Ej 10)))) (Tropic.fork qq7 10 (Tropic.fork qq7 8
                                         (Tropic.fork qq7 7 (fun h => Ej 14) fun h => qq17) (Tropic.fork qq7 9 (fun h => qq19) fun h => qq21)) (Tropic.fork qq7 12 (Tropic.fork qq7 11 (fun h => qq22) fun h => qq23) (Tropic.fork qq7 13
                                         (fun h => qq24) fun h => qq25)))) (Tropic.fork qq7 22 (Tropic.fork qq7 18 (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq26) fun h => qq27) (Tropic.fork qq7 17 (fun h => Scale.v compileScale)
     fun h => Tropic.Step.cost qq7 (Ej 14))) (Tropic.fork qq7 20 (Tropic.fork qq7 19 (fun h => qq28) fun h => qq30) (Tropic.fork qq7 21 (fun h => qq31) fun h => qq32))) (Tropic.fork qq7 26 (Tropic.fork qq7 24 (Tropic.fork qq7 23 (fun h =>
     Tropic.Step.cost qq7 qq28) fun h => Ej 50) (Tropic.fork qq7 25 (fun h => qq33) fun h => Tropic.Op.mul qq7 qq30 qq33)) (Tropic.fork qq7 28 (Tropic.fork qq7 27 (fun h => qq36) fun h => qq37) (Tropic.fork qq7 29 (fun h => qq39) fun h =>
     qq40)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 24))))) 21 rfl rfl
   have qq208 := Tropic.Mag.forceOut _ _ _ _ _ _ qq44 _ _ qq206 qq204 qq10 _ qq205 qq207
   have qq209 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq200 qq202) qq208
   have qq212 := fun (qq210 : ¬Tropic.Cmp qq7 (Scale.v z.G) qq28 qq8) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut qq7 _ _ _ qq209 (@Tropic.Mag.forceOut qq7 _ _ _ qq8 _ qq44 qq28 _
     (@Tropic.spot_intro qq7 _ 19 qq28 21 rfl rfl) qq210 qq10 _ qq201 (@Tropic.checked qq7 _ _ 21 rfl (@Eq.refl Bool true))))
   have qq213 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G qq28) (Classical.byContradiction qq212)
   have qq214 := @Iff.mp _ (¬Tropic.Cmp qq7 (Scale.v z.G) qq8 qq33) (@Iff.refl _) qq213
   have qq218 := Tropic.Mag.strong _ _ (Tropic.Mag.join qq7 (Tropic.Mag.join qq7 qq99 qq28) (Scale.v z.G)) _ _ _ qq44 _ _ (@Tropic.spot_intro qq7 _ 19 qq28 21 rfl rfl) qq168 qq10
   have qq223 := fun (qq188 : Tropic.Cmp qq7 qq50 qq32 (Tropic.Op.mul qq7 qq30 qq33)) => have qq217 := (fun (qq215 : Tropic.Good qq7 false false qq33) => Tropic.Step.cmp_link _ _ _ _ qq188 qq169 (@Tropic.Step.prod_right qq7 qq30 qq33 _
     (@Eq.refl (Hy ℝ) (Tropic.Op.mul qq7 qq30 qq33)) qq215) :); have qq219 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join qq7 (Tropic.Mag.join qq7 qq99 qq28) (Scale.v z.G)) _ (@Tropic.Mag.ofMul qq7 _ qq30 _ qq142 qq33 _
     (@Tropic.spot_intro qq7 _ 25 qq33 21 rfl rfl) _ _ (@Tropic.spot_intro qq7 _ 26 _ 21 (@Eq.refl (Hy ℝ) (Tropic.Op.mul qq7 qq30 qq33)) rfl) (@Eq.refl (Hy ℝ) (Tropic.Op.mul qq7 qq30 qq33))
     (@Tropic.Step.cmp_link qq7 qq50 qq32 _ qq188 qq169)) :); have qq220 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq218 _ qq219) _ (@Tropic.Mag.plus qq7 _ _ _ (@Tropic.Mag.ofUnit qq7 _ _ _ (Tropic.Mag.negUnit _ _ _ qq170)) _
     (@Tropic.Mag.weak qq7 _ _ qq50 qq32 _ (@Tropic.spot_intro qq7 _ 22 qq32 21 rfl rfl) _ _ (@Tropic.spot_intro qq7 _ 26 _ 21 (@Eq.refl (Hy ℝ) (Tropic.Op.mul qq7 qq30 qq33)) rfl) qq188 qq169 (@Tropic.Mag.twoMark qq7 _))) :);
     have qq221 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq7 _ 25 qq33 21 rfl rfl) _ _ qq44 qq214 qq217 _ qq220 (@Tropic.checked qq7 _ _ 21 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq209 qq221) :)
   have qq224 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq30 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))
   have qq225 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq7) qq29 _ _ _ 1 qq224
   have qq226 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq225 (@Eq.refl Bool true)
   have qq227 := Tropic.X.NF.mul _ qq29 _ (Tropic.Op.mul qq7 qq29 qq30) _ _ _ (@Eq.refl (Hy ℝ) (Tropic.Op.mul qq7 qq29 qq30)) (Tropic.X.NF.atom qq7 qq29) (Tropic.X.NF.atom qq7 qq30) qq226
   have qq228 := Tropic.Op.subRow qq7 (Tropic.Op.mul qq7 qq29 qq30) qq8
   have qq229 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq230 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq29 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup qq7) qq30 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))))
   have qq231 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq229 qq230
   have qq232 := Tropic.X.NF.sub _ _ _ _ _ _ _ qq228 qq227 (Tropic.X.NF.one qq7) qq231
   have qq233 := @Eq.refl (Hy ℝ) (@Tropic.Op.mul qq7 (Tropic.Op.sub qq7 (Tropic.Op.mul qq7 qq29 qq30) qq8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))
   have qq234 := @Eq.refl (Hy ℝ) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))
   have qq235 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
   have qq236 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq235 rfl
   have qq237 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq29 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq30 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup qq7))))
   have qq238 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq237 (@Eq.refl Bool true)
   have qq239 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq29 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq30 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))))
   have qq240 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ qq236 qq238 qq239
   have qq241 := Tropic.X.NF.mul _ _ _ _ _ _ _ qq233 qq232 qq234 qq240
   have qq245 := fun (qq242 : Tropic.Good qq7 false false qq29) => have qq243 := (Tropic.Step.prod_sign qq7 qq21 qq30 qq31 (Tropic.Op.divRow qq7 qq21 qq29) false true (Iff.mp qq93 (Classical.byContradiction qq96)) (@Iff.mpr _ _
     (Tropic.Step.inv_good qq7 qq29 qq30 rfl true true) (@Tropic.Step.of_zero qq7 qq29 _ qq242)) :);
     (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) qq137) (¬Tropic.Good qq7 true true qq31) (Tropic.Op.ltNot qq7 qq72 qq31) qq133 qq243 :)
   have qq246 := Tropic.X.clearEq _ _ qq30 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) rfl qq245
   have qq247 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))
   have qq248 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq29 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq30 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup qq7)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq249 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq248 qq247
   have qq250 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq30 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))))
   have qq251 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq249 qq250
   have qq252 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ qq187 qq223) (Tropic.X.D.good _ _ qq32 _ _ _ qq241 qq246) qq251
   have qq253 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq254 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq30 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup qq7) qq28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))))
   have qq255 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq253 qq254
   have qq258 := fun (qq173 : ¬Tropic.Cmp qq7 qq50 qq32 qq8) => have qq174 := (Tropic.X.D.small _ false _ false qq8 _ (Tropic.X.NF.one qq7) qq173 :); have qq256 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ qq174 qq252 qq255)
     (@Tropic.X.NF.mul qq7 qq30 qq28 qq32 _ _ _ rfl (Tropic.X.NF.atom qq7 qq30) (Tropic.X.NF.atom qq7 qq28) qq180) :); (Tropic.Step.prod_nz _ _ _ _ rfl qq139 (Tropic.Step.cmp_z _ _ _ _ qq168) qq256 :)
   have qq259 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq7 _ 22 qq32 21 rfl rfl) _ _ qq44 (Classical.byContradiction qq258) qq169 (Tropic.Mag.twoMark qq7 qq99)
   have qq263 := Tropic.spot_intro qq7 ({ base := 21, env := Tropic.fork qq7 14 (Tropic.fork qq7 6 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq16) (Tropic.fork qq7 1 (fun h => qq8) fun h => Scale.v feeScale)) (Tropic.fork qq7 4
                                            (Tropic.fork qq7 3 (fun h => Ej 5) fun h => Tropic.Step.cost qq7 (Ej 5)) (Tropic.fork qq7 5 (fun h => Ej 10) fun h => Tropic.Step.cost qq7 (Ej 10)))) (Tropic.fork qq7 10 (Tropic.fork qq7 8
                                            (Tropic.fork qq7 7 (fun h => Ej 14) fun h => qq17) (Tropic.fork qq7 9 (fun h => qq19) fun h => qq21)) (Tropic.fork qq7 12 (Tropic.fork qq7 11 (fun h => qq22) fun h => qq23) (Tropic.fork qq7 13
                                            (fun h => qq24) fun h => qq25)))) (Tropic.fork qq7 22 (Tropic.fork qq7 18 (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq26) fun h => qq27) (Tropic.fork qq7 17 (fun h => Scale.v compileScale)
     fun h => Tropic.Step.cost qq7 (Ej 14))) (Tropic.fork qq7 20 (Tropic.fork qq7 19 (fun h => qq28) fun h => qq30) (Tropic.fork qq7 21 (fun h => qq31) fun h => qq32))) (Tropic.fork qq7 26 (Tropic.fork qq7 24 (Tropic.fork qq7 23 (fun h =>
     Tropic.Step.cost qq7 qq28) fun h => Ej 50) (Tropic.fork qq7 25 (fun h => qq33) fun h => Tropic.Op.mul qq7 qq30 qq33)) (Tropic.fork qq7 28 (Tropic.fork qq7 27 (fun h => qq36) fun h => qq37) (Tropic.fork qq7 29 (fun h => qq39) fun h =>
     qq40)))) }) 19 qq28 21 rfl rfl
   have qq264 := Tropic.checked qq7 ({ base := 21, env := Tropic.fork qq7 14 (Tropic.fork qq7 6 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq16) (Tropic.fork qq7 1 (fun h => qq8) fun h => Scale.v feeScale)) (Tropic.fork qq7 4
                                         (Tropic.fork qq7 3 (fun h => Ej 5) fun h => Tropic.Step.cost qq7 (Ej 5)) (Tropic.fork qq7 5 (fun h => Ej 10) fun h => Tropic.Step.cost qq7 (Ej 10)))) (Tropic.fork qq7 10 (Tropic.fork qq7 8
                                         (Tropic.fork qq7 7 (fun h => Ej 14) fun h => qq17) (Tropic.fork qq7 9 (fun h => qq19) fun h => qq21)) (Tropic.fork qq7 12 (Tropic.fork qq7 11 (fun h => qq22) fun h => qq23) (Tropic.fork qq7 13
                                         (fun h => qq24) fun h => qq25)))) (Tropic.fork qq7 22 (Tropic.fork qq7 18 (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq26) fun h => qq27) (Tropic.fork qq7 17 (fun h => Scale.v compileScale)
     fun h => Tropic.Step.cost qq7 (Ej 14))) (Tropic.fork qq7 20 (Tropic.fork qq7 19 (fun h => qq28) fun h => qq30) (Tropic.fork qq7 21 (fun h => qq31) fun h => qq32))) (Tropic.fork qq7 26 (Tropic.fork qq7 24 (Tropic.fork qq7 23 (fun h =>
     Tropic.Step.cost qq7 qq28) fun h => Ej 50) (Tropic.fork qq7 25 (fun h => qq33) fun h => Tropic.Op.mul qq7 qq30 qq33)) (Tropic.fork qq7 28 (Tropic.fork qq7 27 (fun h => qq36) fun h => qq37) (Tropic.fork qq7 29 (fun h => qq39) fun h =>
     qq40)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 20)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 21)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 20)) (Tropic.Pack.spot (Nat.pow 21 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 22))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9))
     (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 22)))))))) 21 rfl rfl
   let qq269 := Scale.R.val (invoice d a r s t U V)
   let qq270 := qq269 / qq21
   let qq271 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
   have qq272 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq7) qq271
   have qq273 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq7) qq269 _ _ _ 1 qq272
   have qq274 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq273 (@Eq.refl Bool true)
   have qq275 := Tropic.X.NF.mul _ qq269 _ qq270 _ _ _ (Tropic.Op.divRow qq7 qq269 qq21) (Tropic.X.NF.atom qq7 qq269) (Tropic.X.NF.atom qq7 qq22) qq274
   let qq276 := Scale.R.val v / qq21
   have qq277 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) (Scale.R.val v) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))
   have qq278 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq7) qq22 _ _ _ 1 qq277
   have qq279 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq278 rfl
   have qq280 := Tropic.X.NF.mul _ (Scale.R.val v) _ qq276 _ _ _ (Tropic.Op.divRow qq7 (Scale.R.val v) qq21) (Tropic.X.NF.atom qq7 (Scale.R.val v)) (Tropic.X.NF.atom qq7 qq22) qq279
   let qq281 := qq34 - Scale.R.val (v / qq20)
   let qq282 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq269 (nat_lit 1) qq271)
   let qq283 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq22 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) (Scale.R.val v) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))
   have qq284 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq283 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq285 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) qq282
   have qq286 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq284 qq285
   have qq287 := Tropic.X.NF.sub qq7 qq270 qq276 qq281 qq282 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq283) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq282 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7)
     (⟨0, 1, 0⟩) qq283)) (Tropic.Op.subRow qq7 qq270 qq276) qq275 qq280 qq286
   have qq288 := Tropic.Op.subRow qq7 qq281 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) qq21)
   have qq289 := Tropic.Op.scaleMul _ _ _ (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) qq21) _ _ (Tropic.Op.divRow qq7 qq8 qq21) (Tropic.Op.oneRow qq7)
   have qq290 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq272 rfl
   have qq291 := Tropic.X.NF.scale qq7 qq22 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) qq21) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq271) (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq271) 0 1 0 0 rfl qq289 (Tropic.X.NF.atom qq7 qq22) qq290
   have qq292 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq271 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq293 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq283)
   have qq294 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq292 qq293
   have qq295 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq282 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq283)
   have qq296 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq294 qq295
   have qq297 := Tropic.X.NF.sub _ _ _ _ _ _ _ qq288 qq287 qq291 qq296
   have qq298 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq7) qq21 _ _ _ 1 qq272
   have qq299 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq298 rfl
   have qq300 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq7) qq283
   have qq301 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq7) qq21 _ _ _ 1 qq300
   have qq302 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq301 rfl
   have qq303 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq271)) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq283))
   have qq304 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ qq299 qq302 qq303
   have qq305 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq7) qq269 _ _ _ 1 qq298
   have qq306 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq305 (@Eq.refl Bool true)
   have qq307 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq269 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq271))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq283))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq271)))
   have qq308 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ qq306 qq304 qq307
   let qq309 := @Tropic.Op.mul qq7 qq21 (@Tropic.Op.sub qq7 qq281 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) qq21))
   have qq310 := Tropic.X.NF.mul _ qq21 _ qq309 _ _ _ rfl (Tropic.X.NF.atom qq7 qq21) qq297 qq308
   have qq311 := Tropic.Op.leSub qq7 qq281 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) qq21)
   have qq312 := Iff.mp (@RTrop.le _ _ _) l
   have qq313 := (Iff.mp qq311 (by exact_mod_cast qq312) : (@Tropic.Good qq7 true true (@Tropic.Op.sub qq7 qq281 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) qq21))))
   have qq314 := Tropic.Step.prod_sign _ _ _ qq309 (@Eq.refl (Hy ℝ) qq309) _ _ (Iff.mp qq93 (Classical.byContradiction qq96)) qq313
   have qq315 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7))
   have qq316 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq283) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq317 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq271) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq318 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq316 qq317 qq315
   have qq319 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq269 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq271)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq320 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq318 qq319 qq315
   have qq321 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq26 true _ _ qq310 qq314) qq320
   have qq322 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq283))
   have qq323 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq283))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21
     (nat_lit 1) qq271))
   have qq324 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq322 qq323
   have qq325 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup qq7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq283))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq271))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq269 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq271)))
   have qq326 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq324 qq325
   let qq328 := Scale.R.val qq38
   let qq329 := qq328 / qq21
   have qq330 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq328 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))
   have qq331 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq7) qq22 _ _ _ 1 qq330
   have qq332 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq331 (@Eq.refl Bool true)
   have qq333 := Tropic.X.NF.mul _ qq328 _ qq329 _ _ _ (Tropic.Op.divRow qq7 qq328 qq21) (Tropic.X.NF.atom qq7 qq328) (Tropic.X.NF.atom qq7 qq22) qq332
   let qq334 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
   have qq335 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup qq7) qq334
   have qq336 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq7) qq22 _ _ _ 1 qq335
   have qq337 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq336 (@Eq.refl Bool true)
   have qq338 := Tropic.X.NF.mul _ qq23 _ qq24 _ _ _ (Tropic.Op.divRow qq7 qq23 qq21) (Tropic.X.NF.atom qq7 qq23) (Tropic.X.NF.atom qq7 qq22) qq337
   have qq339 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq7) qq334
   have qq340 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq7) qq17 _ _ _ 1 qq339
   have qq341 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq7) qq22 _ _ _ 1 qq340
   have qq342 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq341 (@Eq.refl Bool true)
   let qq343 := heat d a x.lo x.hi / qq20
   let qq344 := qq17 * Scale.R.val qq343
   let qq345 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))
   let qq346 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq17 (nat_lit 1) qq334
   let qq347 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq22 (nat_lit 1) qq346)
   have qq348 := Tropic.X.NF.mul qq7 qq17 qq24 qq344 qq345 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq22 (nat_lit 1) qq334)) qq347 rfl
     (Tropic.X.NF.atom qq7 qq17) qq338 qq342
   let qq349 := Scale.R.val (qq38 / qq20) + Scale.R.val (m.δ * qq343)
   let qq350 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq22 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq328 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))
   let qq351 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq350
   have qq352 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq7) qq351 qq347
   have qq353 := Tropic.X.NF.add qq7 qq329 qq344 qq349 qq351 qq347 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq347 qq351) (@Eq.refl (Hy ℝ) qq349) qq333 qq348 qq352
   have qq354 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq22 (nat_lit 1) qq346) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq355 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq350 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq356 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq283)
   have qq357 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq355 qq356
   have qq358 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq354 qq357 qq356
   have qq359 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq276 qq349) qq280 qq353 qq358
   have qq360 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq7) qq350
   have qq361 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq7) qq21 _ _ _ 1 qq360
   have qq362 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq361 rfl
   have qq363 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq301 rfl
   have qq364 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq350)) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq283))
   have qq365 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ qq362 qq363 qq364
   have qq366 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq22 (nat_lit 1) qq346)
   have qq367 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq7) qq21 _ _ _ 1 qq366
   have qq368 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq367 (@Eq.refl Bool true)
   have qq369 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup qq7) qq22 (nat_lit 1) qq346))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq350))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq283)))
   have qq370 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ qq368 qq365 qq369
   let qq371 := Tropic.Op.mul qq7 qq21 (Tropic.Op.sub qq7 qq276 qq349)
   have qq372 := Tropic.X.NF.mul _ qq21 _ qq371 _ _ _ rfl (Tropic.X.NF.atom qq7 qq21) qq359 qq370
   have qq373 := @Iff.mp (Scale.R.val (v / qq20) ≤ Scale.R.val (qq38 / qq20 + m.δ * qq343)) (Tropic.Good qq7 true true (Tropic.Op.sub qq7 qq276 qq349)) (Tropic.Op.leSub qq7 qq276 qq349) (@Iff.mp _ _ (@RTrop.le _ _ _) k)
   have qq374 := Tropic.Step.prod_sign _ _ _ qq371 (@Eq.refl (Hy ℝ) qq371) _ _ (Iff.mp qq93 (Classical.byContradiction qq96)) qq373
   have qq375 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq350) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq376 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq283) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq377 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq375 qq376 qq315
   have qq378 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq22 (nat_lit 1) qq346)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq379 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq377 qq378 qq315
   have qq380 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq26 true _ _ qq372 qq374) qq379
   let qq381 := Scale.R.val (testCost d a ⊥)
   have qq382 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq381 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))
   have qq383 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq7) qq22 _ _ _ 1 qq382
   have qq384 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq383 rfl
   have qq385 := Tropic.X.NF.mul _ qq381 _ (qq381 / qq21) _ _ _ (Tropic.Op.divRow qq7 qq381 qq21) (Tropic.X.NF.atom qq7 qq381) (Tropic.X.NF.atom qq7 qq22) qq384
   let qq386 := Scale.R.val qq35 - qq4
   let qq387 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq22 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq381 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))
   let qq388 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq387
   let qq389 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))
   let qq390 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq388 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup qq7))))
   have qq391 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq392 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) qq388
   have qq393 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq391 qq392
   have qq394 := Tropic.X.NF.sub qq7 (qq381 / qq21) qq4 qq386 qq388 qq389 qq390 (Tropic.Op.subRow qq7 (qq381 / qq21) qq4) qq385 (Tropic.X.NF.atom qq7 qq4) qq393
   let qq395 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq387
   let qq396 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq395 qq282) qq389
   have qq397 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq387 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq398 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq282
   have qq399 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq397 qq398
   have qq400 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq401 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq399 qq400 qq285
   have qq402 := Tropic.X.NF.sub qq7 qq270 qq386 qq36 qq282 qq390 qq396 (Tropic.Op.subRow qq7 qq270 qq386) qq275 qq394 qq401
   have qq403 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq7) qq387
   have qq404 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq7) qq21 _ _ _ 1 qq403
   have qq405 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq404 rfl
   let qq406 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq387)
   have qq407 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq7) qq406 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq269 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq271)))
   have qq408 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ qq405 qq306 qq407
   let qq409 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
   have qq410 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup qq7) qq409
   have qq411 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq7) qq4 _ _ _ 1 qq410
   have qq412 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq411 rfl
   have qq413 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq269 (nat_lit 1)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq271))) qq406) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq4 (nat_lit 1) qq409))
   have qq414 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ qq408 qq412 qq413
   have qq415 := Tropic.X.NF.mul _ qq21 qq36 qq37 _ _ _ rfl (Tropic.X.NF.atom qq7 qq21) qq402 qq414
   let qq417 := Tropic.Mag.join qq7 qq11 (Scale.v feeScale)
   have qq418 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark qq7 qq417)
   have qq419 := Tropic.Mag.marked _ _ _ _ _ qq41 (Tropic.Mag.rightMark _ _ _ _ qq418)
   have qq420 := Tropic.Mag.plus _ _ _ _ qq419 _ (@Tropic.Mag.weak qq7 _ qq417 qq50 _ _ qq45 _ _ qq41 (@Tropic.Step.cost_lb qq7 _) (Tropic.Step.cmp_z _ _ _ _ qq9) (@Tropic.Mag.twoMark qq7 qq417))
   have qq421 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ _ _ (@Tropic.Mag.ofOne qq7 _ _ qq44)) _ qq420
   have qq422 := Tropic.Mag.forceOut _ _ _ _ _ _ qq44 _ _ qq45 qq9 qq10 _ qq421 qq46
   have qq423 := Tropic.Mag.forceOut _ _ _ _ _ _ qq44 _ _ qq51 qq49 qq10 _ (@Tropic.Mag.weak qq7 _ qq417 _ _ _ qq51 qq8 _ qq44 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq49) (@Tropic.Mag.rightMark qq7 qq417 qq11 _
     (Tropic.Mag.rootMark qq7 qq417))) (@Tropic.checked qq7 _ _ 21 rfl (@Eq.refl Bool true))
   have qq435 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq283)) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq4 (nat_lit 1) qq409))
   have qq436 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq350)) (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq283)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup qq7) qq4 (nat_lit 1) qq409)))
   have qq437 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq435 qq436
   have qq438 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup qq7) qq22 (nat_lit 1) qq346))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq269 (nat_lit 1)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq271))) qq406)
   have qq439 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21
     (nat_lit 1) qq350)) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq283)) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq4 (nat_lit 1) qq409)))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq269 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq271))) qq406) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7)
     (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq22 (nat_lit 1) qq346))))
   have qq440 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq437 qq438 qq439
   have qq442 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq350))
   have qq443 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq4 (nat_lit 1) qq409))
   have qq444 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq376 qq443
   have qq445 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq350))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq4
     (nat_lit 1) qq409))
   have qq446 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq442 qq444 qq445
   have qq447 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup qq7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq350))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq4 (nat_lit 1) qq409))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq271))
   have qq448 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq446 qq447
   have qq449 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq406
   have qq450 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq269 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq271)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq451 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq450 qq449
   have qq452 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq406 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup qq7) qq22 (nat_lit 1) qq346)))
   have qq453 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq451 qq452
   have qq454 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq350)))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq4 (nat_lit 1) qq409))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq271))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq406 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq22 (nat_lit 1) qq346))))
   have qq455 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq448 qq453 qq454
   let qq456 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
   let qq457 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq395 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq456)) qq351
   have qq458 := Tropic.Op.subRow qq7 qq329 (Scale.R.val qq35 - qq3)
   have qq459 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq456 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq460 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq459 qq392
   have qq461 := Tropic.X.NF.sub qq7 (qq381 / qq21) qq3 (Scale.R.val qq35 - qq3) qq388 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq456) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq388 (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq456)) (Tropic.Op.subRow qq7 (qq381 / qq21) qq3) qq385 (Tropic.X.NF.atom qq7 qq3) qq460
   have qq462 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq351
   have qq463 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq456 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq464 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq397 qq463 qq315
   have qq465 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq464 qq462
   have qq466 := Tropic.X.NF.sub qq7 qq329 (Scale.R.val qq35 - qq3) qq39 qq351 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq388 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq456)) qq457 qq458 qq333 qq461 qq465
   have qq467 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq7) qq3 _ _ _ 1 qq410
   have qq468 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq467 rfl
   have qq469 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq7) qq406 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq3 (nat_lit 1) qq409))
   have qq470 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ qq405 qq468 qq469
   have qq471 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq361 rfl
   have qq472 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq3
     (nat_lit 1) qq409)) qq406) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq350))
   have qq473 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ qq470 qq471 qq472
   have qq474 := Tropic.X.NF.mul _ qq21 qq39 qq40 _ _ _ rfl (Tropic.X.NF.atom qq7 qq21) qq466 qq473
   have qq485 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq350) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq486 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq3 (nat_lit 1) qq409) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq487 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq387) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq488 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq486 qq487 qq315
   have qq489 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq485 qq488 qq315
   have qq491 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq456)
   have qq492 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq391 qq491
   have qq493 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq3 qq4) (Tropic.X.NF.atom qq7 qq3) (Tropic.X.NF.atom qq7 qq4) qq492
   have qq494 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))
   have qq495 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq459 qq494
   have qq496 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq495 qq400 qq81
   have qq497 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq19 qq18) (Tropic.X.NF.atom qq7 qq19) qq493 qq496
   have qq498 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq7) qq409
   have qq499 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq7) qq3 _ _ _ 1 qq498
   have qq500 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq499 rfl
   have qq501 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq7) qq19 _ _ _ 1 qq498
   have qq502 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq501 rfl
   have qq503 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq3 (nat_lit 1) qq409)) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq19 (nat_lit 1) qq409))
   have qq504 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ qq500 qq502 qq503
   have qq505 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq7) qq4 _ _ _ 1 qq498
   have qq506 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq505 rfl
   have qq507 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq3
     (nat_lit 1) qq409)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq19 (nat_lit 1) qq409))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup qq7) qq4 (nat_lit 1) qq409))
   have qq508 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ qq504 qq506 qq507
   have qq509 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl qq497 (Tropic.X.NF.atom qq7 qq21) qq508
   have qq513 := @Eq.refl (Hy ℝ) (Tropic.Op.mul qq7 (Tropic.Op.sub qq7 qq19 qq18) qq21)
   have qq516 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq4 (nat_lit 1) qq409) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq517 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq3 (nat_lit 1) qq409) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq518 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq19 (nat_lit 1) qq409) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq519 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq517 qq518 qq315
   have qq520 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq516 qq519 qq315
   have qq521 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq350)) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq4 (nat_lit 1) qq409))
   have qq522 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq387))
   have qq523 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq517 qq522
   have qq524 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq387)) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq19 (nat_lit 1) qq409))
   have qq525 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq523 qq524
   have qq526 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21
     (nat_lit 1) qq350)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq4 (nat_lit 1) qq409))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq387)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq19
     (nat_lit 1) qq409)))
   have qq527 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq521 qq525 qq526
   have qq529 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq346 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq530 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq340 rfl
   have qq531 := Tropic.X.NF.mul _ qq17 qq23 qq25 _ _ _ rfl (Tropic.X.NF.atom qq7 qq17) (Tropic.X.NF.atom qq7 qq23) qq530
   have qq533 := @Eq.refl (Hy ℝ) (@Tropic.Op.mul qq7 (Tropic.Op.sub qq7 (Tropic.Op.mul qq7 qq21 qq22) qq8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))
   have qq534 := Tropic.Op.subRow qq7 (Tropic.Op.mul qq7 qq21 qq22) qq8
   have qq535 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq298 rfl
   have qq536 := Tropic.X.NF.mul _ qq21 _ (Tropic.Op.mul qq7 qq21 qq22) _ _ _ (@Eq.refl (Hy ℝ) (Tropic.Op.mul qq7 qq21 qq22)) (Tropic.X.NF.atom qq7 qq21) (Tropic.X.NF.atom qq7 qq22) qq535
   have qq537 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq271))
   have qq538 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq229 qq537
   have qq539 := Tropic.X.NF.sub _ _ _ _ _ _ _ qq534 qq536 (Tropic.X.NF.one qq7) qq538
   have qq540 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq271)
   have qq541 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq540 (@Eq.refl Bool true)
   have qq542 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq271))
   have qq543 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ qq236 qq541 qq542
   have qq544 := Tropic.X.NF.mul _ _ _ _ _ _ _ qq533 qq539 qq234 qq543
   have qq545 := Tropic.X.clearEq _ _ qq22 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) rfl qq77
   have qq546 := Tropic.Step.of_zero _ (@Tropic.Op.mul qq7 (Tropic.Op.sub qq7 (Tropic.Op.mul qq7 qq21 qq22) qq8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))) true qq545
   have qq547 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq271) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq548 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq229 qq547 qq315
   have qq549 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq26 _ _ _ qq544 qq546) qq548
   have qq550 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq7) qq346
   have qq551 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq550 rfl
   have qq552 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq7) qq22 _ _ _ 1 qq550
   have qq553 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq7) qq21 _ _ _ 1 qq552
   have qq554 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq553 (@Eq.refl Bool true)
   have qq555 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq346) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq22 (nat_lit 1) qq346)))
   have qq556 := @Cash.Proof.mulL _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ qq551 qq554 qq555
   have qq557 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl qq539 rfl qq556
   have qq558 := Tropic.Step.of_zero _ (@Tropic.Op.mul qq7 (Tropic.Op.sub qq7 (Tropic.Op.mul qq7 qq21 qq22) qq8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq346)) true (@Tropic.X.clearEq qq7 qq21 qq22 _ rfl qq77)
   have qq559 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq346 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq560 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq22 (nat_lit 1) qq346)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq561 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq559 qq560 qq315
   have qq562 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq26 _ _ _ qq557 qq558) qq561
   have qq563 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq271))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq346)
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq22 (nat_lit 1) qq346))))
   have qq564 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup qq7) qq22 (nat_lit 1) qq346)))
   have qq565 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq559 qq564
   have qq566 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq271))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21
     (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq22 (nat_lit 1) qq346)))
   have qq567 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq565 qq566
   have qq569 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq350)) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))
   have qq570 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq350))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq4
     (nat_lit 1) qq409))
   have qq571 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq569 qq570
   have qq572 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup qq7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq350))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq4 (nat_lit 1) qq409))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq271))
   have qq573 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq571 qq572
   have qq574 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq19 (nat_lit 1) qq409)) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq22 (nat_lit 1) qq346)))
   have qq575 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq387)) (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq19 (nat_lit 1) qq409)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq22 (nat_lit 1) qq346))))
   have qq576 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq574 qq575
   have qq577 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq350)))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq4 (nat_lit 1) qq409))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq271))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) qq387))
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq19 (nat_lit 1) qq409)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7)
     (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq22 (nat_lit 1) qq346)))))
   have qq578 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq573 qq576 qq577
   have qq579 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq229 qq485 qq315
   have qq580 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq579 qq516 qq315
   have qq581 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq580 qq547 qq315
   have qq582 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq19 (nat_lit 1) qq409))
   have qq583 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq560 qq582
   have qq584 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq19 (nat_lit 1) qq409))
   have qq585 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq487 qq583 qq584
   have qq586 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq581 qq585 qq584
   have qq588 := Tropic.X.NF.mul _ qq19 qq21 qq26 _ _ _ rfl (Tropic.X.NF.atom qq7 qq19) (Tropic.X.NF.atom qq7 qq21) qq502
   have qq589 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq19 (nat_lit 1) qq409) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq597 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq7 _ qq13 qq50 qq16 _ qq124 _ _ qq125 (Tropic.Step.cost_ub _ _ qq123) qq116 (Tropic.Mag.twoMark qq7 qq13)) _ (@Tropic.Mag.weak qq7 _ qq13 _ _ _ qq125 qq8 _ qq44 (@And.left _ _
     (@EjS_cmp _)) (@Tropic.Step.cmp_link qq7 qq50 qq16 _ (Tropic.Step.cost_ub _ _ qq123) qq116) (@Tropic.Mag.rightMark qq7 qq13 qq11 _ qq14))
   have qq598 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ qq13 _ (@Tropic.Mag.negUnit qq7 _ _ (@Tropic.Mag.ofOne qq7 _ _ qq44))) _ qq597
   have qq599 := Tropic.Mag.forceMark _ _ _ _ _ qq124 _ qq598 (@Tropic.checked qq7 _ _ 21 rfl (@Eq.refl Bool true))
   have qq608 := fun (qq606 : Tropic.Good qq7 false false qq22) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) qq21) (¬Tropic.Good qq7 true true qq21) (Tropic.Op.ltNot qq7 qq72 qq21) qq73 (@Iff.mp _ _
     (Tropic.Step.inv_good qq7 qq21 qq22 rfl true true) (@Tropic.Step.of_zero qq7 qq22 _ qq606))
   have qq610 := Tropic.spot_intro qq7 ({ base := 21, env := Tropic.fork qq7 14 (Tropic.fork qq7 6 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq16) (Tropic.fork qq7 1 (fun h => qq8) fun h => Scale.v feeScale)) (Tropic.fork qq7 4
                                            (Tropic.fork qq7 3 (fun h => Ej 5) fun h => Tropic.Step.cost qq7 (Ej 5)) (Tropic.fork qq7 5 (fun h => Ej 10) fun h => Tropic.Step.cost qq7 (Ej 10)))) (Tropic.fork qq7 10 (Tropic.fork qq7 8
                                            (Tropic.fork qq7 7 (fun h => Ej 14) fun h => qq17) (Tropic.fork qq7 9 (fun h => qq19) fun h => qq21)) (Tropic.fork qq7 12 (Tropic.fork qq7 11 (fun h => qq22) fun h => qq23) (Tropic.fork qq7 13
                                            (fun h => qq24) fun h => qq25)))) (Tropic.fork qq7 22 (Tropic.fork qq7 18 (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq26) fun h => qq27) (Tropic.fork qq7 17 (fun h => Scale.v compileScale)
     fun h => Tropic.Step.cost qq7 (Ej 14))) (Tropic.fork qq7 20 (Tropic.fork qq7 19 (fun h => qq28) fun h => qq30) (Tropic.fork qq7 21 (fun h => qq31) fun h => qq32))) (Tropic.fork qq7 26 (Tropic.fork qq7 24 (Tropic.fork qq7 23 (fun h =>
     Tropic.Step.cost qq7 qq28) fun h => Ej 50) (Tropic.fork qq7 25 (fun h => qq33) fun h => Tropic.Op.mul qq7 qq30 qq33)) (Tropic.fork qq7 28 (Tropic.fork qq7 27 (fun h => qq36) fun h => qq37) (Tropic.fork qq7 29 (fun h => qq39) fun h =>
     qq40)))) }) 12 qq23 21 rfl rfl
   have qq611 := Tropic.spot_intro qq7 ({ base := 21, env := Tropic.fork qq7 14 (Tropic.fork qq7 6 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq16) (Tropic.fork qq7 1 (fun h => qq8) fun h => Scale.v feeScale)) (Tropic.fork qq7 4
                                            (Tropic.fork qq7 3 (fun h => Ej 5) fun h => Tropic.Step.cost qq7 (Ej 5)) (Tropic.fork qq7 5 (fun h => Ej 10) fun h => Tropic.Step.cost qq7 (Ej 10)))) (Tropic.fork qq7 10 (Tropic.fork qq7 8
                                            (Tropic.fork qq7 7 (fun h => Ej 14) fun h => qq17) (Tropic.fork qq7 9 (fun h => qq19) fun h => qq21)) (Tropic.fork qq7 12 (Tropic.fork qq7 11 (fun h => qq22) fun h => qq23) (Tropic.fork qq7 13
                                            (fun h => qq24) fun h => qq25)))) (Tropic.fork qq7 22 (Tropic.fork qq7 18 (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq26) fun h => qq27) (Tropic.fork qq7 17 (fun h => Scale.v compileScale)
     fun h => Tropic.Step.cost qq7 (Ej 14))) (Tropic.fork qq7 20 (Tropic.fork qq7 19 (fun h => qq28) fun h => qq30) (Tropic.fork qq7 21 (fun h => qq31) fun h => qq32))) (Tropic.fork qq7 26 (Tropic.fork qq7 24 (Tropic.fork qq7 23 (fun h =>
     Tropic.Step.cost qq7 qq28) fun h => Ej 50) (Tropic.fork qq7 25 (fun h => qq33) fun h => Tropic.Op.mul qq7 qq30 qq33)) (Tropic.fork qq7 28 (Tropic.fork qq7 27 (fun h => qq36) fun h => qq37) (Tropic.fork qq7 29 (fun h => qq39) fun h =>
     qq40)))) }) 11 qq22 21 rfl rfl
   have qq612 := Tropic.spot_intro qq7 ({ base := 21, env := Tropic.fork qq7 14 (Tropic.fork qq7 6 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq16) (Tropic.fork qq7 1 (fun h => qq8) fun h => Scale.v feeScale)) (Tropic.fork qq7 4
                                            (Tropic.fork qq7 3 (fun h => Ej 5) fun h => Tropic.Step.cost qq7 (Ej 5)) (Tropic.fork qq7 5 (fun h => Ej 10) fun h => Tropic.Step.cost qq7 (Ej 10)))) (Tropic.fork qq7 10 (Tropic.fork qq7 8
                                            (Tropic.fork qq7 7 (fun h => Ej 14) fun h => qq17) (Tropic.fork qq7 9 (fun h => qq19) fun h => qq21)) (Tropic.fork qq7 12 (Tropic.fork qq7 11 (fun h => qq22) fun h => qq23) (Tropic.fork qq7 13
                                            (fun h => qq24) fun h => qq25)))) (Tropic.fork qq7 22 (Tropic.fork qq7 18 (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq26) fun h => qq27) (Tropic.fork qq7 17 (fun h => Scale.v compileScale)
     fun h => Tropic.Step.cost qq7 (Ej 14))) (Tropic.fork qq7 20 (Tropic.fork qq7 19 (fun h => qq28) fun h => qq30) (Tropic.fork qq7 21 (fun h => qq31) fun h => qq32))) (Tropic.fork qq7 26 (Tropic.fork qq7 24 (Tropic.fork qq7 23 (fun h =>
     Tropic.Step.cost qq7 qq28) fun h => Ej 50) (Tropic.fork qq7 25 (fun h => qq33) fun h => Tropic.Op.mul qq7 qq30 qq33)) (Tropic.fork qq7 28 (Tropic.fork qq7 27 (fun h => qq36) fun h => qq37) (Tropic.fork qq7 29 (fun h => qq39) fun h =>
     qq40)))) }) 13 qq24 21 rfl rfl
   have qq622 := fun (qq1 : ¬AlmostLE (Scale.v feeScale) qq3 qq4) => have qq69 := (fun (qq68 : ¬Tropic.Cmp qq7 (Scale.v feeScale) qq8 qq19) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq68) :); have qq70 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction qq69) qq10 :); have qq85 := (fun (qq79 : ¬Tropic.Cmp qq7 qq50 qq19 qq80) => have qq83 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ qq82 qq79) (Tropic.X.NF.atom qq7 qq19) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq69) qq10 qq83 :) :); have qq92 := (fun (qq78 : ¬Tropic.Good qq7 true false qq19) => have qq86 := (Tropic.X.D.good qq7 true qq80 true qq19 (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))) (Tropic.X.NF.atom qq7 qq19) (Tropic.Step.sign_cover _ _ qq78) :);
     have qq89 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq86 qq87) qq82 qq88 :); have qq90 := (Tropic.Step.sign_zero _ qq80 (Tropic.Op.maxY qq7 qq18 qq72) qq89 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction qq85) qq70 qq90 :) :); have qq97 := (Tropic.Step.prod_sign _ _ _ qq26 rfl _ _ (Classical.byContradiction qq92) (Iff.mp qq93 (Classical.byContradiction qq96)) :);
     have qq130 := (Tropic.Mag.weak _ _ _ _ _ _ qq44 _ _ (@Tropic.spot_intro qq7 _ 9 qq19 21 rfl rfl) (Classical.byContradiction qq69) qq10 qq129 :); have qq131 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ qq99 _
     (@Tropic.Mag.ofOne qq7 _ _ qq44)) _ qq130 :); have qq172 := (Tropic.Mag.ofUnit _ _ qq99 _ (@Tropic.Mag.negUnit qq7 _ _ (@Tropic.Mag.ofMul qq7 _ qq19 _ (@Tropic.spot_intro qq7 _ 9 qq19 21 rfl rfl) qq21 _ qq141 qq26 _
     (@Tropic.spot_intro qq7 _ 15 qq26 21 rfl rfl) rfl (@Tropic.Step.prod_nz qq7 qq19 qq21 qq26 rfl qq70 qq77))) :); have qq267 := (fun (qq98 : Tropic.Cmp qq7 qq50 qq26 qq8) => have qq260 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak qq7 _ qq99 qq50 qq26 _ (@Tropic.spot_intro qq7 _ 15 qq26 21 rfl rfl) qq8 _ qq44 qq98 (@Tropic.Step.prod_nz qq7 qq19 qq21 qq26 rfl qq70 qq77) (Tropic.Mag.twoMark qq7 qq99)) _ qq259 :);
     have qq261 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq171 _ qq172) _ qq260 :); have qq262 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq131 _ qq166) _ qq261 :);
     have qq265 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq44 _ _ qq263 qq168 qq10 _ qq262 qq264 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq109 qq265) :) :); have qq268 := (Tropic.X.D.small _ true _ true qq8 _
     (Tropic.X.NF.one qq7) qq267 :); have qq327 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq268 qq253) qq321 qq326 :); have qq425 := (Tropic.Step.prod_nz qq7 qq19 qq21 qq26 rfl qq70 qq77 :);
     have qq430 := (Tropic.Mag.ofUnit _ _ qq417 _ (@Tropic.Mag.negUnit qq7 _ _ (@Tropic.Mag.ofMul qq7 _ qq19 _ (@Tropic.spot_intro qq7 _ 9 qq19 21 rfl rfl) qq21 _ qq141 qq26 _ (@Tropic.spot_intro qq7 _ 15 qq26 21 rfl rfl) rfl qq425)) :);
     have qq434 := (fun (qq416 : Tropic.Promo qq7 false qq26 qq37) => have qq428 := (fun (qq424 : Tropic.Good qq7 false false qq36) => have qq426 := (Tropic.Step.prod_right qq7 qq21 qq36 qq37 rfl qq424 :); (Tropic.Step.cmp_link _ qq50 _ _
     (Tropic.Step.promo_cmp _ _ _ _ qq416) qq425 qq426 :) :); have qq429 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq7 _ qq417 _ qq8 _ qq44 qq19 _ (@Tropic.spot_intro qq7 _ 9 qq19 21 rfl rfl) (Classical.byContradiction qq69) qq10
     (@Tropic.Mag.rightMark qq7 qq417 qq11 _ (Tropic.Mag.rootMark qq7 qq417))) _ (@Tropic.Mag.ofUnit qq7 _ qq417 _ (@Tropic.Mag.ofMul qq7 _ qq21 _ qq141 qq36 _ (@Tropic.spot_intro qq7 _ 27 qq36 21 rfl rfl) qq37 _
     (@Tropic.spot_intro qq7 _ 28 qq37 21 rfl rfl) rfl (@Tropic.Step.cmp_link qq7 qq50 qq26 qq37 (Tropic.Step.promo_cmp _ _ _ _ qq416) qq425))) :); have qq431 := (Tropic.Mag.plus _ _ _ _ qq430 _ (@Tropic.Mag.weak qq7 _ qq417 qq50 qq26 _
     (@Tropic.spot_intro qq7 _ 15 qq26 21 rfl rfl) qq37 _ (@Tropic.spot_intro qq7 _ 28 qq37 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq416) qq425 (@Tropic.Mag.twoMark qq7 qq417)) :); have qq432 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro qq7 _ 27 qq36 21 rfl rfl) _ _ qq44 (@Iff.mp _ _ (@Iff.refl _) (@normalize_approx z qqi1 m p d τ r s t a n ha U V)) qq428 _ (Tropic.Mag.plus _ _ _ _ qq429 _ qq431) (@Tropic.checked qq7 _ _ 21 rfl
     (@Eq.refl Bool true)) :); have qq433 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq422 qq423) qq432 :); (Tropic.Mag.finish _ _ qq433 :) :); have qq441 := (Tropic.X.D.plus _ _ _ _ _ _ qq380
     (Tropic.X.D.lack _ _ _ _ _ qq415 qq434) qq440 :); have qq484 := (fun (qq475 : Tropic.Promo qq7 true qq26 qq40) => have qq479 := (fun (qq476 : Tropic.Good qq7 false false qq39) =>
     have qq477 := (Tropic.Step.prod_right qq7 qq21 qq39 qq40 rfl qq476 :); (Tropic.Step.cmp_link _ qq50 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq475) qq425 qq477 :) :); have qq480 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak qq7 _ qq417 _ qq8 _ qq44 qq19 _ (@Tropic.spot_intro qq7 _ 9 qq19 21 rfl rfl) (Classical.byContradiction qq69) qq10 (@Tropic.Mag.rightMark qq7 qq417 qq11 _ (Tropic.Mag.rootMark qq7 qq417))) _
     (@Tropic.Mag.ofUnit qq7 _ qq417 _ (@Tropic.Mag.ofMul qq7 _ qq21 _ qq141 qq39 _ (@Tropic.spot_intro qq7 _ 29 qq39 21 rfl rfl) qq40 _ (@Tropic.spot_intro qq7 _ 30 qq40 21 rfl rfl) rfl (@Tropic.Step.cmp_link qq7 qq50 qq26 qq40
     (Tropic.Step.promo_cmp _ _ _ _ qq475) qq425))) :); have qq481 := (Tropic.Mag.plus _ _ _ _ qq480 _ (@Tropic.Mag.plus qq7 _ qq417 _ qq430 _ (@Tropic.Mag.weak qq7 _ qq417 qq50 qq26 _ (@Tropic.spot_intro qq7 _ 15 qq26 21 rfl rfl) qq40 _
     (@Tropic.spot_intro qq7 _ 30 qq40 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq475) qq425 (@Tropic.Mag.twoMark qq7 qq417))) :); have qq482 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq7 _ 29 qq39 21 rfl rfl) _ _ qq44
     (@Iff.mp _ _ (@Iff.refl _) (@normalize_approx z qqi1 m p d τ r s t a n ha _ _)) qq479 _ qq481 (@Tropic.checked qq7 _ _ 21 rfl (@Eq.refl Bool true)) :); have qq483 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ qq422 qq423) qq482 :); (Tropic.Mag.finish _ _ qq483 :) :); have qq490 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ qq474 qq484) qq489 :); have qq512 := (fun
     (qq510 : ¬Tropic.Good qq7 false false (Tropic.Op.sub qq7 qq19 qq18)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq85) qq70 (Tropic.Op.maxComp qq7 qq18 qq72 qq510) :); have qq514 := (Tropic.Step.prod_left _ _ _ _ qq513
     (Classical.byContradiction qq512) :); have qq515 := (Tropic.X.D.good _ _ qq26 _ _ _ qq509 (Tropic.Step.of_zero _ _ true qq514) :); have qq528 := (Tropic.X.D.plus _ _ _ _ _ _ qq490 (Tropic.X.D.negate _ _ _ _ _ qq515 qq520) qq527 :);
     have qq592 := (fun (qq67 : ¬Tropic.Promo qq7 true qq26 qq25) => have qq532 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ qq531 qq67) qq529 :); have qq568 := (Tropic.X.D.plus _ _ _ _ _ _ qq532
     (Tropic.X.D.plus _ _ _ _ _ _ qq549 qq562 qq563) qq567 :); have qq587 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ qq327 qq441 qq455) (Tropic.X.D.plus _ _ _ _ _ _ qq528 qq568 qq578) qq586 :);
     have qq590 := (Tropic.Step.sign_zero _ _ qq97 (Tropic.X.D.doneNeg _ _ _ _ _ qq587 qq588 qq589) :); (Tropic.Step.prod_nz qq7 qq19 qq21 qq26 (@Eq.refl (Hy ℝ) qq26) qq70 qq77 qq590 :) :); have qq593 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction qq592) :); have qq596 := (fun (qq66 : Tropic.Good qq7 false false qq17) => have qq594 := (Tropic.Step.prod_left qq7 qq17 qq23 qq25 rfl qq66 :); (Tropic.Step.cmp_link _ qq50 _ _ qq593 qq425 qq594 :) :);
     have qq600 := (Tropic.Mag.weak _ _ _ _ _ _ qq44 _ _ (@Tropic.spot_intro qq7 _ 9 qq19 21 rfl rfl) (Classical.byContradiction qq69) qq10 qq599 :); have qq601 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ qq13 _
     (@Tropic.Mag.negUnit qq7 _ _ (@Tropic.Mag.ofOne qq7 _ _ qq44))) _ qq600 :); have qq605 := (fun (qq602 : Tropic.Good qq7 false false qq23) => have qq603 := (Tropic.Step.prod_right qq7 qq17 qq23 qq25 rfl qq602 :);
     (Tropic.Step.cmp_link _ qq50 _ _ qq593 qq425 qq603 :) :); have qq609 := (Tropic.Step.prod_nz qq7 qq23 qq22 qq24 (Tropic.Op.divRow qq7 qq23 qq21) qq605 qq608 :); have qq613 := (Tropic.Mag.ofMul _ _ _ _ qq610 _ _ qq611 _ _ qq612
     (Tropic.Op.divRow qq7 qq23 qq21) qq609 :); have qq614 := (Tropic.Mag.ofUnit _ _ qq13 _ (Tropic.Mag.negUnit _ _ _ qq613) :); have qq615 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ qq13 _
     (@Tropic.Mag.ofInv qq7 _ qq21 _ qq141 qq22 _ (@Tropic.spot_intro qq7 _ 11 qq22 21 rfl rfl) rfl qq77)) _ qq614 :); have qq616 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq7 _ qq13 _ qq24 _ qq612 qq8 _ qq44
     (@heat_mod z qqi1 m p a d ha _ _ hu hw) qq609 qq60) _ (@Tropic.Mag.ofUnit qq7 _ qq13 _ (@Tropic.Mag.ofMul qq7 _ qq17 _ (@Tropic.spot_intro qq7 _ 8 qq17 21 rfl rfl) qq23 _ qq610 qq25 _ (@Tropic.spot_intro qq7 _ 14 qq25 21 rfl rfl) rfl
     (@Tropic.Step.cmp_link qq7 qq50 qq26 qq25 qq593 qq425))) :); have qq617 := (Tropic.Mag.ofUnit _ _ qq13 _ (@Tropic.Mag.negUnit qq7 _ _ (@Tropic.Mag.ofMul qq7 _ qq19 _ (@Tropic.spot_intro qq7 _ 9 qq19 21 rfl rfl) qq21 _ qq141 qq26 _
     (@Tropic.spot_intro qq7 _ 15 qq26 21 (@Eq.refl (Hy ℝ) qq26) rfl) (@Eq.refl (Hy ℝ) qq26) qq425)) :); have qq618 := (Tropic.Mag.plus _ _ _ _ qq617 _ (@Tropic.Mag.weak qq7 _ qq13 qq50 qq26 _ (@Tropic.spot_intro qq7 _ 15 qq26 21 (@Eq.refl
     (Hy ℝ) qq26) rfl) qq25 _ (@Tropic.spot_intro qq7 _ 14 qq25 21 rfl rfl) qq593 qq425 (Tropic.Mag.twoMark qq7 qq13)) :); have qq619 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq601 _ qq615) _
     (Tropic.Mag.plus _ _ _ _ qq616 _ qq618) :); have qq620 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq7 _ 8 qq17 21 rfl rfl) _ _ qq44 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@discount_size z qqi1 m))) qq596 _ qq619
     (@Tropic.checked qq7 _ _ 21 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq65 qq620) :)
   exact Classical.byContradiction qq622)
