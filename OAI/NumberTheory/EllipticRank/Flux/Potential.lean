-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Cap
public import OAI.NumberTheory.EllipticRank.HX.SectorOps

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

/-- Source reward at tilt t. -/
def left (t : z.G.R) (a : p.Seat) (U : a.X.Sub) : z.G.R :=
  d.B a U + (1-t)*U.dim

/-- Destination reward at tilt t. -/
def right (t : z.G.R) (a : p.Seat) (U : a.X.Sub) : z.G.R :=
  d.B a U + d.D a U + (-1-t)*U.dim

/-- Pair potential to maximize. -/
def pot (t : z.G.R) (a : p.Seat) (x : a.X.Sector) :=
  d.left t a x.lo + d.right t a x.hi

theorem legal_left : Legal (@left z _ m p) := by unfold left; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Scale.legal_add J_3) (Plot.app
                                                   (Plot.app (Plot.app (legal_B J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                   (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›)) (Plot.app (Plot.app (Scale.legal_mul J_3) (Plot.app (Plot.app
  (Scale.legal_sub J_3) (legal_auto 1 J_3)) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Sub.legal_dim J_3) (Plot.app
  (Seat.legal_X p J_3) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›))
theorem legal_right : Legal (@right z _ m p) := by unfold right; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Scale.legal_add J_3)
                                                     (Plot.app (Plot.app (Scale.legal_add J_3) (Plot.app (Plot.app (Plot.app (legal_B J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                                     (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                     (plot_id J_3)))) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app (legal_D J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3)
                                                     (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›))) (Plot.app (Plot.app
  (Scale.legal_mul J_3) (Plot.app (Plot.app (Scale.legal_sub J_3) (legal_auto (-1) J_3)) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app
  (Plot.app (Sub.legal_dim J_3) (Plot.app (Seat.legal_X p J_3) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›))
theorem legal_pot : Legal (@pot z _ m p) := by unfold pot; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Scale.legal_add J_3) (Plot.app
                                                 (Plot.app (Plot.app (Plot.app (legal_left J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                 (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app
                                                 (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Plot.app (Sector.legal_lo J_3) (Plot.app (Seat.legal_X p J_3) (Plot.app
                                                 (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_right J_3) (Plot.app
  (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3)
  (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Plot.app (Sector.legal_hi J_3) (Plot.app (Seat.legal_X p J_3) (Plot.app
  (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›))

variable (t : z.G.R)

theorem score_left : Score (d.left t) := d.score_B.add (Score.dim_rate _)
theorem score_right : Score (d.right t) := (d.score_B.add d.score_D).add (Score.dim_rate _)

variable (a : p.Seat)

@[simp] theorem left_bot : d.left t a ⊥ = 0 := (d.score_left t).bot a
@[simp] theorem right_bot : d.right t a ⊥ = 0 := (d.score_right t).bot a
@[simp] theorem pot_bot : d.pot t a ⊥ = 0 := by simp [pot]
@[simp] theorem left_top : d.left t a ⊤ = (1-t)*a.X.dim := by simp [left]

theorem right_eq (U) :
    d.right t a U = d.left t a U + d.D a U - 2*U.dim := by
  unfold left right; ring

theorem pot_change (x) (s) :
    d.pot t a x = d.pot s a x - (t-s)*x.mass := by
  unfold pot left right Sector.mass; ring

theorem pot_zero (x) :
    d.pot 0 a x = d.B a x.lo + d.B a x.hi + d.D a x.hi - (x.hi.dim - x.lo.dim) := by
  unfold pot left right; ring

theorem pot_zero_le (x) : d.pot 0 a x ≤ d.D a x.hi := by
  rw [pot_zero]
  linarith [d.B_nonpos a x.lo, d.B_nonpos a x.hi, Sub.dim_mono x.le]

theorem pot_zero_top : d.pot 0 a ⊤ = d.D a ⊤ := by simp [pot_zero]

theorem pot_supermod (x y) :
    d.pot t a x + d.pot t a y ≤ d.pot t a (x ⊓ y) + d.pot t a (x ⊔ y) := by
  unfold pot
  rw [add_add_add_comm]
  conv => rhs; rw [add_add_add_comm]
  exact add_le_add ((d.score_left t).supermod ..) ((d.score_right t).supermod ..)

theorem pot_fragment (x : (a.pow I).X.Sector) :
    d.pot t (a.pow I) x ≤ Scale.sum fun i => d.pot t a (x.fragment i) := by
  unfold pot
  rw [Scale.sum_add]
  · exact add_le_add ((d.score_left t).fragment_bound ..) ((d.score_right t).fragment_bound ..)
  exacts [fun I_1 => plot_fun fun J r x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (legal_left J) (legal_auto d J)) (legal_auto t J)) (legal_auto a J)) (Plot.app (Plot.app (Sector.legal_lo J) (legal_auto a.X J)) (Plot.app (Plot.app
    (Plot.app (Plot.app (Plot.app (Sector.legal_fragment J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small z.G I›)) (plot_fun fun J_1 r x a_2 => legal_auto a.X J_1)) (legal_auto x J)) ‹Plot x_1›)), fun I_1 => plot_fun
    fun J r x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (legal_right J) (legal_auto d J)) (legal_auto t J)) (legal_auto a J)) (Plot.app (Plot.app (Sector.legal_hi J) (legal_auto a.X J)) (Plot.app (Plot.app (Plot.app (Plot.app
    (Plot.app (Sector.legal_fragment J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small z.G I›)) (plot_fun fun J_1 r x a_2 => legal_auto a.X J_1)) (legal_auto x J)) ‹Plot x_1›))]

theorem pot_pow (x : a.X.Sector) :
    d.pot t (a.pow I) (x.pow I) = z.G.res (hcard I) * d.pot t a x := by
  rw [pot,Sector.lo_pow,Sector.hi_pow,(d.score_left t).pow,(d.score_right t).pow,← mul_add]
  rfl

theorem pot_pack {u : I → p.Seat} {f : row u ⟶ₕ a.X} (h : Packing u a f)
    (x : ∀ i, (u i).X.Sector) (hx : Legal x) :
    d.pot t a ((Sector.pi x (by have hu : Legal u := h.legal; exact fun I_1 => plot_fun fun J r x a => Plot.app (Seat.legal_X p J) (Plot.app (hu J) ‹Plot x›)) hx).image f) =
      Scale.sum fun i => d.pot t (u i) (x i) := by
  have hu : Legal u := h.legal
  unfold pot
  simp only [Sector.lo_image,Sector.lo_pi,Sector.hi_image,Sector.hi_pi]
  rw [(d.score_left t).pack (hU := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Sector.legal_lo J) (Plot.app (Seat.legal_X p J) (Plot.app (hu J) ‹Plot x_1›))) (Plot.app (hx J) ‹Plot x_1›)) h (fun i =>
    (x i).lo), (d.score_right t).pack (hU := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Sector.legal_hi J) (Plot.app (Seat.legal_X p J) (Plot.app (hu J) ‹Plot x_1›))) (Plot.app (hx J) ‹Plot x_1›)) h (fun i =>
    (x i).hi),
    Scale.sum_add (by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (legal_left J) (legal_auto d J)) (legal_auto t J)) (Plot.app (hu J) ‹Plot x_1›)) (Plot.app (Plot.app (Sector.legal_lo J) (Plot.app
      (Seat.legal_X p J) (Plot.app (hu J) ‹Plot x_1›))) (Plot.app (hx J) ‹Plot x_1›))) (by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (legal_right J) (legal_auto d J)) (legal_auto t J)) (Plot.app
                                                                                             (hu J) ‹Plot x_1›)) (Plot.app (Plot.app (Sector.legal_hi J) (Plot.app (Seat.legal_X p J) (Plot.app (hu J) ‹Plot x_1›))) (Plot.app
      (hx J) ‹Plot x_1›)))]

variable {a} {b : p.Seat} {f : a.X ⟶ₕ b.X}

theorem pot_splice (h : Moves a b f) (x y) :
    d.pot t a x + d.pot t b y ≤
      d.pot t a (x ⊓ y.preimage f) + d.pot t b (x.image f ⊔ y) := by
  unfold pot
  rw [add_add_add_comm]
  conv => rhs; rw [add_add_add_comm]
  exact add_le_add ((d.score_left t).splice h ..) ((d.score_right t).splice h ..)

/-- Maximizer through the pricing scale. -/
def Peak (d : Menu p) (t : z.G.R) (a : p.Seat) (x : a.X.Sector) : Prop :=
  ∀ y, (d.pot t a y).val ≤ₐ[feeScale.v] (d.pot t a x).val

namespace Peak
variable {d t} {x y : a.X.Sector}

theorem transfer (h : d.Peak t a x)
    (k : (d.pot t a x).val ≤ₐ[feeScale.v] (d.pot t a y).val) : d.Peak t a y :=
  fun w => by (set_option backward.isDefEq.respectTransparency false in
               rename_i qi1
               let q2 := Scale.v feeScale
               let q3 := Scale.R.val (pot d t a w)
               let q4 := Scale.R.val (pot d t a y)
               have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
               let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
               let q8 := Tropic.Step.two q7
               let q9 := q3 - q4
               let q10 := max q9 0
               let q11 := Scale.R.val (pot d t a x)
               let q12 := q11 - q4
               let q13 := max q12 0
               let q15 := Tropic.Step.zero q7
               let q16 := Tropic.Op.sub q7 q10 q15
               let q18 := Tropic.Step.one q7
               have q20 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 10 rfl)
               have q21 := @Iff.mp _ (¬Tropic.Cmp q7 (Ej 0) (Ej 10) q18) (@Iff.refl _) q20
               have q22 := Tropic.Step.cmp_link q7 q2 (Ej 10) q18 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q21)
               let q23 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
               let q24 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q23
               have q25 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q24
               have q26 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) _ (Tropic.Op.subRow q7 q10 q15) (Tropic.X.NF.atom q7 q10) (@Eq.refl (Hy ℝ) q15) q25
               let q31 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
               have q32 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
               let q33 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
               let q34 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q33
               have q35 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q34
               have q36 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q32 q35
               have q37 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q3 q4) (Tropic.X.NF.atom q7 q3) (Tropic.X.NF.atom q7 q4) q36
               have q38 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q39 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
               have q40 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q24
               let q41 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q33
               have q42 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q7) q41 q24 q34 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q24 q39 q40
               have q43 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q42 q38 q25
               have q44 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q10 q9) (Tropic.X.NF.atom q7 q10) q37 q43
               have q49 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
               have q50 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               let q51 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q23
               have q52 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) q41 q24 q34 q51 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q39 q50 q49
               have q53 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q52 q38 q49
               let q56 := q3 - q11
               let q57 := max q56 0
               have q58 := @Iff.mp _ (¬Tropic.Cmp q7 q2 q18 q57) (@Iff.refl _) (h w)
               let q59 : (Tropic.Basis q7) := { base := 7, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q18) (Tropic.fork q7 2 (fun h => q10) fun h => q57) }
               have q62 := Tropic.checked q7 q59 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
               let q65 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q57 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
               let q66 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q65
               have q68 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               let q69 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q65
               let q70 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q31
               have q71 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) q70 q69
               let q72 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q34 q51
               let q73 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q69 q70
               have q74 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q72 q73
               have q75 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q71 q74
               let q77 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
               have q78 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
               have q79 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q78 q35
               have q80 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q3 q11) (Tropic.X.NF.atom q7 q3) (Tropic.X.NF.atom q7 q11) q79
               have q81 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q66
               have q82 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q83 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q66
               let q84 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q77
               let q85 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q77
               have q86 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q7) q66 q84 q85 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q66 q82 q83
               have q87 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q39 q86 q81
               have q88 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q57 q56) (Tropic.X.NF.atom q7 q57) q80 q87
               have q89 := Tropic.X.D.good _ true q10 false _ _ q88 (Tropic.Op.maxX q7 q56 q15)
               have q90 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q84
               let q91 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q31
               have q92 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q7) q84 q70 q91 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q84 q32 q90
               have q93 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q11 q4) (Tropic.X.NF.atom q7 q11) (Tropic.X.NF.atom q7 q4) q92
               have q94 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q78 q38 q49
               let q95 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
               have q96 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q95)
               have q97 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q94 q96
               have q98 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q13 q12) (Tropic.X.NF.atom q7 q13) q93 q97
               have q99 := Tropic.X.D.good _ true q10 false _ _ q98 (Tropic.Op.maxX q7 q12 q15)
               have q100 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q95 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q102 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q95 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
               let q103 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q85 q91
               have q104 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q103
               have q105 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q102 q104
               have q107 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q91
               have q108 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q7) q85 q91 q84 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q91 q82 q107
               have q109 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q66 q91
               let q110 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q66 q91
               have q111 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q7) q66 q84 q103 q91 q110 q108 q109
               have q112 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q41 q110
               have q113 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q111 q112
               have q114 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q115 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q51
               have q116 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q7) q34 q51 q41 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q51 q114 q115
               have q117 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
               have q118 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) q69 q70 q66 q91 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ)
                 (Tropic.X.NF.setup q7)) q117 q32 q49
               have q119 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q51
               have q120 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) q72 q73 q41 q110 q51 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q51 q116 q118 q119
               have q122 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
               have q130 := @Iff.mp _ (¬Tropic.Cmp q7 q2 q18 q13) (@Iff.refl _) k
               have q132 := Tropic.checked q7 q59 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
               have q134 := fun (q1 : ¬AlmostLE q2 q3 q4) => have q19 := (fun (q17 : ¬Tropic.Cmp q7 q2 q18 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q17) :); have q29 := (fun (q14 : ¬Tropic.Cmp q7 q8 q10 q16) =>
                 have q27 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q26 q14) (Tropic.X.NF.atom q7 q10) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q22 q27 :) :);
                 have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q22 :); have q47 := (fun (q45 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q10 q9)) => Tropic.Step.cmp_link _ _ _ _
                 (Classical.byContradiction q29) q30 (Tropic.Op.maxComp q7 q9 q15 q45) :); have q48 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q47) :); have q54 := (Tropic.X.D.negate _ _ _ _ _
                 (Tropic.X.D.good _ _ q10 _ _ _ q44 q48) q53 :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q59 1 q18 7 rfl rfl) _ _ (Tropic.spot_intro q7 q59 2 q10 7 rfl rfl) (Classical.byContradiction q19) q22
                 (Tropic.Mag.rootMark q7 q2) :); have q64 := (fun (q55 : Tropic.Cmp q7 q8 q10 q57) => have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q59 2 q10 7 rfl rfl) _ _ (Tropic.spot_intro q7 q59 3 q57 7 rfl rfl) q55 q30
                 (Tropic.Mag.twoMark q7 q2) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q59 3 q57 7 rfl rfl) _ _ (Tropic.spot_intro q7 q59 1 q18 7 rfl rfl) q58 (Tropic.Step.cmp_link _ _ _ _ q55 q30) _
                 (Tropic.Mag.plus _ _ _ _ q60 _ q61) q62 :); (Tropic.Mag.finish _ _ q63 :) :); have q67 := (Tropic.X.D.small q7 true q10 true q57 q66 (@Tropic.X.NF.atom q7 _) q64 :); have q76 := (Tropic.X.D.plus _ _ _ _ _ _ q54
                 (Tropic.X.D.negate q7 true q10 q66 q69 q67 q68) q75 :); have q128 := (fun (q5 : ¬Tropic.Cmp q7 q8 q10 q13) => have q101 := (Tropic.X.D.small _ true _ true _ _ (Tropic.X.NF.atom q7 q13) q5 :);
                 have q106 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q101 q100) q99 q105 :); have q121 := (Tropic.X.D.plus q7 true q10 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q72 q73) (@Cash.Proof.node (Hy ℝ)
                 (Tropic.X.NF.setup q7) q41 q110) q51 q76 (Tropic.X.D.plus _ _ _ _ _ _ q89 q106 q113) q120 :); have q123 := (Tropic.X.D.doneNeg q7 true q10 q51 q24 q121 (Tropic.X.NF.atom q7 q10) q122 :);
                 have q124 := (Tropic.X.D.good _ _ q16 _ _ q24 (Tropic.X.NF.atom q7 q10) q123 :); have q125 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q124 q50) q26 q122 :); have q126 := (Tropic.Step.sign_zero _ q16
                 (Tropic.Op.maxY q7 q9 q15) q125 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q30 q126 :) :); have q129 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q128) q30 :);
                 have q131 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q59 2 q10 7 rfl rfl) _ _ (Tropic.spot_intro q7 q59 0 q13 7 rfl rfl) (Classical.byContradiction q128) q30 (Tropic.Mag.twoMark q7 q2) :);
                 have q133 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q59 0 q13 7 rfl rfl) _ _ (Tropic.spot_intro q7 q59 1 q18 7 rfl rfl) q130 q129 _ (Tropic.Mag.plus _ _ _ _ q60 _ q131) q132 :);
                 (Tropic.Mag.finish _ _ q133 :)
               exact Classical.byContradiction q134)

theorem nonneg (h : d.Peak t a x) : 0 ≤ₐ[feeScale.v] (d.pot t a x).val := by
  have g := h ⊥
  rw [pot_bot] at g
  exact g

/-- Peak propagation through small powers: fragment bound on competitor,
 equality for product. -/
theorem pow [feeScale.Small I] (h : d.Peak t a x) :
    d.Peak t (a.pow I) (x.pow I) := by
  intro y
  rw [pot_pow, ← Scale.sum_const]
  have g := Scale.sum_nonpos_thru (show feeScale ≤ z.G by (set_option backward.isDefEq.respectTransparency false in
                                                           rename_i qi1 _ _
                                                           have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 10 rfl)
                                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                           have q5 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 10) (Tropic.Step.one q4)) (@Iff.refl _) q2
                                                           have q6 := Tropic.Step.cmp_link q4 (Scale.v feeScale) (Ej 10) (Tropic.Step.one q4) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q5)
                                                           have q7 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v feeScale) fun h => Ej 50) }) 0
                                                             (Tropic.Step.one q4) 5 rfl rfl
                                                           have q8 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v feeScale) fun h => Ej 50) }) 1
                                                             (Scale.v feeScale) 5 rfl rfl
                                                           have q10 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v z.G) (Ej 10))
                                                           have q12 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v feeScale) fun h => Ej 50) }) (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                                           have q14 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 10) 50 rfl)
                                                           have q15 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 10) (Ej 50) (Tropic.Step.one q4)) (@Iff.refl _) q14
                                                           have q16 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 5 rfl rfl) _ _ q7 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q15) (@Tropic.Mag.leftMark q4 _ _ _ q10)
                                                           have q17 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v feeScale) fun h => Ej 50) }) 2
                                                             (Ej 50) 5 rfl rfl
                                                           have q18 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v feeScale) fun h => Ej 50) }) (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 5 2))))) 5 rfl rfl
                                                           have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q17 q15 q6 _ q16 q18
                                                           have q21 := fun (q1 : ¬feeScale ≤ z.G) => have q9 := (Tropic.Step.cmp_z q4 (Scale.v z.G) (Scale.v feeScale) (Tropic.Step.one q4) q1 :);
                                                             have q11 := (Tropic.Mag.weak _ _ _ _ _ _ q8 _ _ q7 (And.left (EjS_cmp 10)) q9 (Tropic.Mag.rightMark _ _ _ _ q10) :);
                                                             have q13 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q8 q1 q6 _ q11 q12 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q13 q19) :)
                                                           exact Classical.byContradiction q21))
    (fun i => d.pot t a (y.fragment i) - d.pot t a x) (by exact fun I_1 => plot_fun fun J r x_1 a_1 => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Plot.app (Plot.app (Plot.app (legal_pot J) (legal_auto d J)) (legal_auto t J))
                                                            (legal_auto a J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Sector.legal_fragment J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small z.G I›)) (plot_fun
                                                            fun J_1 r x a_2 => legal_auto a.X J_1)) (legal_auto y J)) ‹Plot x_1›))) (legal_auto (pot d t a x) J))
    (fun i => by (set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1 qi2 _
                  let q2 := Scale.v feeScale
                  have q3 := Input.instLightGMarks z
                  let q4 := Scale.R.val (pot d t a (Sector.fragment y i) - pot d t a x)
                  have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                  let q7 := Tropic.Step.one q6
                  let q8 := Scale.R.val (pot d t a (Sector.fragment y i))
                  let q9 := Scale.R.val (pot d t a x)
                  let q10 := max (q8 - q9) 0
                  have q11 := @Iff.mp _ (¬Tropic.Cmp q6 q2 q7 q10) (@Iff.refl _) (h (Sector.fragment y i))
                  let q13 := Tropic.Step.two q6
                  let q14 := q4 - 0
                  let q15 := max q14 0
                  let q17 := Tropic.Step.zero q6
                  let q18 := Tropic.Op.sub q6 q15 q17
                  have q21 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 10 rfl)
                  have q22 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) (Ej 10) q7) (@Iff.refl _) q21
                  have q23 := Tropic.Step.cmp_link q6 q2 (Ej 10) q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q22)
                  let q24 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                  let q25 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q24
                  have q26 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q25
                  have q27 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) _ (Tropic.Op.subRow q6 q15 q17) (Tropic.X.NF.atom q6 q15) (@Eq.refl (Hy ℝ) q17) q26
                  let q32 := q8 - q9
                  let q33 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                  have q34 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  let q35 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                  let q36 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q35
                  have q37 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q36
                  have q38 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q34 q37
                  have q39 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q8 q9) (Tropic.X.NF.atom q6 q8) (Tropic.X.NF.atom q6 q9) q38
                  have q40 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q36 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q33))
                  have q41 := Tropic.X.NF.sub _ _ _ q14 _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) _ (Tropic.Op.subRow q6 q32 q17) q39 (@Eq.refl (Hy ℝ) q17) q40
                  have q42 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q43 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q44 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q25
                  let q45 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q35
                  have q46 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q6) q45 q25 q36 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q25 q43 q44
                  have q47 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q46 q42 q26
                  have q48 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q15 q14) (Tropic.X.NF.atom q6 q15) q41 q47
                  have q53 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
                  have q54 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  let q55 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q24
                  have q56 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q45 q25 q36 q55 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ)
                    (Tropic.X.NF.setup q6)) q43 q54 q53
                  have q57 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q56 q42 q53
                  let q59 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                  let q60 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q59
                  have q61 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q60
                  have q62 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q42 q61
                  have q63 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q60
                  have q64 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q43 q62 q63
                  have q65 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q10 q32) (Tropic.X.NF.atom q6 q10) q39 q64
                  have q66 := Tropic.X.D.good _ true q15 false _ _ q65 (Tropic.Op.maxX q6 q32 q17)
                  have q68 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q70 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  let q71 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q33
                  have q72 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q71
                  have q73 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q70 q72
                  have q74 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q45 q71
                  have q75 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q73 q74
                  have q76 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q77 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q55
                  have q78 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q6) q36 q55 q45 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q55 q76 q77
                  have q79 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q55
                  have q80 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q36 q55) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q33) q45 q71 q55 (@Cash.Proof.z (Hy ℝ)
                    (Tropic.X.NF.setup q6)) q55 q78 q34 q79
                  have q82 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  let q90 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 0 (fun h => q10) (Tropic.fork q6 1 (fun h => q7) fun h => q15) }
                  have q93 := Tropic.checked q6 q90 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                  have q95 := fun (q1 : ¬AlmostLE q2 q4 0) => have q20 := (fun (q19 : ¬Tropic.Cmp q6 q2 q7 q15) => q1 (@Iff.mpr _ _ (@Iff.refl _) q19) :); have q30 := (fun (q16 : ¬Tropic.Cmp q6 q13 q15 q18) =>
                    have q28 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q27 q16) (Tropic.X.NF.atom q6 q15) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q23 q28 :) :);
                    have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q23 :); have q51 := (fun (q49 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q15 q14)) => Tropic.Step.cmp_link _ _ _ _
                    (Classical.byContradiction q30) q31 (Tropic.Op.maxComp q6 q14 q17 q49) :); have q52 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q51) :); have q58 := (Tropic.X.D.negate _ _ _ _ _
                    (Tropic.X.D.good _ _ q15 _ _ _ q48 q52) q57 :); have q88 := (fun (q12 : ¬Tropic.Cmp q6 q13 q15 q10) => have q67 := (Tropic.X.D.small q6 true q15 true q10 q60 (Tropic.X.NF.atom q6 q10) q12 :);
                    have q69 := (Tropic.X.D.negate q6 true q15 q60 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q59) q67 q68 :); have q81 := (Tropic.X.D.plus _ _ _ _ _ _ q58 (Tropic.X.D.plus _ _ _ _ _ _ q69 q66 q75) q80 :);
                    have q83 := (Tropic.X.D.doneNeg q6 true q15 q55 q25 q81 (Tropic.X.NF.atom q6 q15) q82 :); have q84 := (Tropic.X.D.good _ _ q18 _ _ q25 (Tropic.X.NF.atom q6 q15) q83 :); have q85 := (Tropic.X.D.doneNeg _ _ _ _ _
                    (Tropic.X.D.negate _ _ _ _ _ q84 q54) q27 q82 :); have q86 := (Tropic.Step.sign_zero _ q18 (Tropic.Op.maxY q6 q14 q17) q85 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q31 q86 :) :);
                    have q89 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q88) q31 :); have q91 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q90 1 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q90 2 q15 7 rfl rfl)
                    (Classical.byContradiction q20) q23 (Tropic.Mag.rootMark q6 q2) :); have q92 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q90 2 q15 7 rfl rfl) _ _ (Tropic.spot_intro q6 q90 0 q10 7 rfl rfl)
                    (Classical.byContradiction q88) q31 (Tropic.Mag.twoMark q6 q2) :); have q94 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q90 0 q10 7 rfl rfl) _ _ (Tropic.spot_intro q6 q90 1 q7 7 rfl rfl) q11 q89 _
                    (Tropic.Mag.plus _ _ _ _ q91 _ q92) q93 :); (Tropic.Mag.finish _ _ q94 :)
                  exact Classical.byContradiction q95))
  rw [Scale.sum_sub (by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (legal_pot J) (legal_auto d J)) (legal_auto t J)) (legal_auto a J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
    (Sector.legal_fragment J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small z.G I›)) (plot_fun fun J_1 r x a_2 => legal_auto a.X J_1)) (legal_auto y J)) ‹Plot x›))
    (by exact fun I_1 => plot_fun fun J r x_1 a_1 => legal_auto (pot d t a x) J)] at g
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _
   let q2 := Scale.R.val (pot d t (Seat.pow a I) y)
   let q3 := Scale.sum fun (x_1 : NSA.Obj.El I) => pot d t a x
   let q4 := Scale.R.val q3
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.two q7
   let q9 := q2 - q4
   let q10 := max q9 0
   have q11 := Input.instLightGMarks z
   let q12 := Scale.R.val ((Scale.sum fun i => pot d t a (Sector.fragment y i)) - q3) - 0
   let q13 := max q12 0
   let q15 := Tropic.Step.zero q7
   let q16 := Tropic.Op.sub q7 q10 q15
   let q18 := Tropic.Step.one q7
   have q20 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 10 rfl)
   have q21 := @Iff.mp _ (¬Tropic.Cmp q7 (Ej 0) (Ej 10) q18) (@Iff.refl _) q20
   have q22 := Tropic.Step.cmp_link q7 (Scale.v feeScale) (Ej 10) q18 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q21)
   let q23 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   let q24 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q23
   have q25 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q24
   have q26 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) _ (Tropic.Op.subRow q7 q10 q15) (Tropic.X.NF.atom q7 q10) (@Eq.refl (Hy ℝ) q15) q25
   let q31 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   have q32 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q33 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   let q34 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q33
   have q35 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q34
   have q36 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q32 q35
   have q37 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q2 q4) (Tropic.X.NF.atom q7 q2) (Tropic.X.NF.atom q7 q4) q36
   have q38 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q39 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q40 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q24
   have q41 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q33) q24 q34 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q24 q39 q40
   have q42 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q41 q38 q25
   have q43 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q10 q9) (Tropic.X.NF.atom q7 q10) q37 q42
   have q48 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
   have q49 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q50 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q23
   have q51 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q33) q24 q34 q50 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q39 q49 q48
   have q52 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q51 q38 q48
   let q54 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   let q55 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q54
   have q57 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q58 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q31
   let q59 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q54
   have q60 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) q58 q59
   have q61 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q34 q50) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q59 q58)
   have q62 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q60 q61
   let q64 := Scale.R.val (Scale.sum fun i => pot d t a (Sector.fragment y i))
   let q65 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q64 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   let q66 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q65
   have q67 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q66
   have q68 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q32 q67
   have q69 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q64 q4) (Tropic.X.NF.atom q7 q64) (Tropic.X.NF.atom q7 q4) q68
   have q70 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q66 q58)
   have q71 := Tropic.X.NF.sub _ _ _ q12 _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) _ (Tropic.Op.subRow q7 (q64 - q4) q15) q69 (@Eq.refl (Hy ℝ) q15) q70
   have q72 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q55
   have q73 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q74 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q31
   have q75 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q65) q74 q66 q58 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q73 q38 q48
   have q76 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q75 q72
   have q77 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q13 q12) (Tropic.X.NF.atom q7 q13) q71 q76
   have q78 := Tropic.X.D.good _ true q10 false _ _ q77 (Tropic.Op.maxX q7 q12 q15)
   have q79 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q73 q35
   have q80 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q2 q64) (Tropic.X.NF.atom q7 q2) (Tropic.X.NF.atom q7 q64) q79
   have q81 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q2 q64)) (Tropic.Op.leSub q7 q2 q64) (@Iff.mp _ _ (@RTrop.le _ _ _) (@pot_fragment z qi1 m p I qi2 d t a y))
   have q82 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q83 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) q34 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q65) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q33) q66 (@Cash.Proof.z (Hy ℝ)
     (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q82 q73 q48
   have q84 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q10 _ _ _ q80 q81) q83
   have q85 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q55 q74
   have q86 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q74
   have q87 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q65) q74 q66 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q74 q73 q86
   have q88 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q87 q85
   have q89 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q33) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q55 q74)
   have q90 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q88 q89
   have q91 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q92 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) q59 q58 q55 q74 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q91 q32 q48
   have q93 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q50
   have q94 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q50
   have q95 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q7) q34 q50 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q33) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q50 q82 q94
   have q96 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q95 q92 q93
   have q98 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q106 : (Tropic.Basis q7) := { base := 7, env := Tropic.fork q7 0 (fun h => q13) (Tropic.fork q7 1 (fun h => q18) fun h => q10) }
   have q107 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v feeScale) q18 q13) (@Iff.refl _) g
   have q110 := Tropic.checked q7 q106 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have q112 := fun (q1 : ¬AlmostLE (Scale.v feeScale) q2 q4) => have q19 := (fun (q17 : ¬Tropic.Cmp q7 (Scale.v feeScale) q18 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q17) :); have q29 := (fun (q14 : ¬Tropic.Cmp q7 q8 q10 q16) =>
     have q27 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q26 q14) (Tropic.X.NF.atom q7 q10) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q22 q27 :) :); have q30 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q19) q22 :); have q46 := (fun (q44 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q10 q9)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q30 (Tropic.Op.maxComp q7 q9 q15 q44) :);
     have q47 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q46) :); have q53 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q10 _ _ _ q43 q47) q52 :); have q104 := (fun (q5 : ¬Tropic.Cmp q7 q8 q10 q13) =>
     have q56 := (Tropic.X.D.small q7 true q10 true q13 q55 (Tropic.X.NF.atom q7 q13) q5 :); have q63 := (Tropic.X.D.plus _ _ _ _ _ _ q53 (Tropic.X.D.negate _ _ _ _ _ q56 q57) q62 :); have q97 := (Tropic.X.D.plus _ _ _ _ _ _ q63
     (Tropic.X.D.plus _ _ _ _ _ _ q78 q84 q90) q96 :); have q99 := (Tropic.X.D.doneNeg q7 true q10 q50 q24 q97 (Tropic.X.NF.atom q7 q10) q98 :); have q100 := (Tropic.X.D.good _ _ q16 _ _ q24 (Tropic.X.NF.atom q7 q10) q99 :);
     have q101 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q100 q49) q26 q98 :); have q102 := (Tropic.Step.sign_zero _ q16 (Tropic.Op.maxY q7 q9 q15) q101 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q29) q30 q102 :) :); have q105 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q104) q30 :); have q108 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q106 1 q18 7 rfl rfl) _ _
     (Tropic.spot_intro q7 q106 2 q10 7 rfl rfl) (Classical.byContradiction q19) q22 (Tropic.Mag.rootMark q7 (Scale.v feeScale)) :); have q109 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q106 2 q10 7 rfl rfl) _ _
     (Tropic.spot_intro q7 q106 0 q13 7 rfl rfl) (Classical.byContradiction q104) q30 (Tropic.Mag.twoMark q7 (Scale.v feeScale)) :); have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q106 0 q13 7 rfl rfl) _ _
     (Tropic.spot_intro q7 q106 1 q18 7 rfl rfl) q107 q105 _ (Tropic.Mag.plus _ _ _ _ q108 _ q109) q110 :); (Tropic.Mag.finish _ _ q111 :)
   exact Classical.byContradiction q112)
