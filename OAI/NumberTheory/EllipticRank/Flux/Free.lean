-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Peak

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
variable (d : Menu p) (t : z.G.R) (a : p.Seat)

/-- Free two-cut objective, using a travel penalty. -/
def free (U V : a.X.Sub) :=
  d.B a U + d.B a V + d.D a V - U.travel V - t*(U.dim+V.dim)

def sorted (U V : a.X.Sub) : a.X.Sector :=
  ⟨U ⊓ V,U ⊔ V,inf_le_left.trans le_sup_left⟩

theorem legal_sorted : Legal (@sorted z _ m p) := by unfold sorted; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → Seat p) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El
                                                       (↑J_1 ⟶ᵢ ↑J)) (x_1 : (j : NSA.Obj.El ↑J_1) → Obj.Sub (x (ieval r j)).X) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (↑J_2 ⟶ᵢ ↑J_1))
                                                       (x_2 : (j : NSA.Obj.El ↑J_2) → Obj.Sub (x (ieval r (ieval r_1 j))).X) (a : Plot x_2) => Plot.app (Plot.app (Plot.app (Plot.app (Sector.legal_mk J_2) (Plot.app (Seat.legal_X p J_2)
                                                       (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J_2)
                                                       (Plot.app (Seat.legal_X p J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app
                                                       (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)) (Plot.app (Plot.app (Plot.app (Sub.legal_sup J_2) (Plot.app (Seat.legal_X p J_2)
                                                       (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
                                                       (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)) (plot_proof fun (i : NSA.Obj.El ↑J_2) => (fun {z : Input} [Regime z] {m : Mill z} {p : Job m} (a : Seat p)
  (U V : Obj.Sub a.X) => LE.le.trans inf_le_left le_sup_left) (x (ieval r (ieval r_1 i))) (x_1 (ieval r_1 i)) (x_2 i))

theorem free_pot (x : a.X.Sector) :
    d.free t a x.lo x.hi = d.pot t a x := by
  rw [free,Sub.travel_of_le x.le,pot,left,right]
  ring

theorem sorted_pot (U V) :
    d.free t a U V ≤
      d.pot t a (sorted a U V) + (d.D a V - d.D a (U ⊔ V)) := by
  rw [free,pot,left,right,Sub.travel_sup]
  dsimp [sorted]
  have e := U.dim_inf_add_sup V
  linarith [congrArg (t * ·) e,d.score_B.supermod U V]

variable {a t}

theorem safe_free (ha : a.Rated) (ht : 0 ≤ t) {U V}
    (h : 0 ≤ₐ[feeScale.v] (d.free t a U V).val) :
    a.Safe U ∧ a.Safe V := by
  rw [d.safe_iff,d.safe_iff]
  unfold free at h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Scale.R.val (B d a U)
   let q3 := Scale.R.val (B d a V)
   have q4 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 10 rfl)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) (Ej 10) q7) (@Iff.refl _) q4
   have q9 := Tropic.Step.cmp_link q6 (Scale.v feeScale) (Ej 10) q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
   let q10 := Scale.R.val (D d a V)
   let q11 := B d a U + B d a V + D d a V
   have q12 := Input.instLightGMarks z
   let q13 := q11 - Sub.travel U V
   let q14 := Sub.dim U + Sub.dim V
   let q15 := 0 - Scale.R.val (q13 - t * q14)
   let q16 := max q15 0
   have q17 := Tropic.spot_intro q6 (@Tropic.Basis.mk q6 (nat_lit 7) (@Tropic.fork q6 (nat_lit 3) (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 10) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 10)) fun h => Ej 14))
     (@Tropic.fork q6 (nat_lit 5) (@Tropic.fork q6 (nat_lit 4) (fun h => q3) (fun (x28 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ q10 (@Scale.R.val z.G 0))) (Tropic.fork q6 6 (fun h => q2) fun h => q16)))) 2 (Tropic.Step.cost q6
     (Ej 10)) 7 rfl rfl
   have q18 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Ej 0) (Ej 10)) (Scale.v payScale))
   have q19 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q18)
   have q20 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q17 q19) _ (@Tropic.Mag.weak q6 _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 _ 7 rfl rfl) _ _ q17 (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q8)
     (@Tropic.Mag.twoMark q6 _))
   have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 7 rfl rfl))) _ q20
   have q22 := Tropic.spot_intro q6 (@Tropic.Basis.mk q6 (nat_lit 7) (@Tropic.fork q6 (nat_lit 3) (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 10) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 10)) fun h => Ej 14))
     (@Tropic.fork q6 (nat_lit 5) (@Tropic.fork q6 (nat_lit 4) (fun h => q3) (fun (x28 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ q10 (@Scale.R.val z.G 0))) (Tropic.fork q6 6 (fun h => q2) fun h => q16)))) 0 q7 7 rfl rfl
   have q23 := Tropic.spot_intro q6 (@Tropic.Basis.mk q6 (nat_lit 7) (@Tropic.fork q6 (nat_lit 3) (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 10) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 10)) fun h => Ej 14))
     (@Tropic.fork q6 (nat_lit 5) (@Tropic.fork q6 (nat_lit 4) (fun h => q3) (fun (x28 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ q10 (@Scale.R.val z.G 0))) (Tropic.fork q6 6 (fun h => q2) fun h => q16)))) 1 (Ej 10) 7 rfl rfl
   have q24 := Tropic.checked q6 (@Tropic.Basis.mk q6 (nat_lit 7) (@Tropic.fork q6 (nat_lit 3) (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 10) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 10)) fun h => Ej 14))
     (@Tropic.fork q6 (nat_lit 5) (@Tropic.fork q6 (nat_lit 4) (fun h => q3) (fun (x28 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ q10 (@Scale.R.val z.G 0))) (Tropic.fork q6 6 (fun h => q2) fun h => q16)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
   have q25 := Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q23 q8 q9 _ q21 q24
   have q26 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 10) 14 rfl)
   have q27 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 10) (Ej 14) q7) (@Iff.refl _) q26
   have q28 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 3 _ 7 rfl rfl) _ _ q22 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q27) (@Tropic.Mag.rightMark q6 _ _ _ q18)
   have q29 := Tropic.spot_intro q6 (@Tropic.Basis.mk q6 (nat_lit 7) (@Tropic.fork q6 (nat_lit 3) (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 10) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 10)) fun h => Ej 14))
     (@Tropic.fork q6 (nat_lit 5) (@Tropic.fork q6 (nat_lit 4) (fun h => q3) (fun (x28 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ q10 (@Scale.R.val z.G 0))) (Tropic.fork q6 6 (fun h => q2) fun h => q16)))) 3 (Ej 14) 7 rfl rfl
   have q30 := Tropic.checked q6 (@Tropic.Basis.mk q6 (nat_lit 7) (@Tropic.fork q6 (nat_lit 3) (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 10) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 10)) fun h => Ej 14))
     (@Tropic.fork q6 (nat_lit 5) (@Tropic.fork q6 (nat_lit 4) (fun h => q3) (fun (x28 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ q10 (@Scale.R.val z.G 0))) (Tropic.fork q6 6 (fun h => q2) fun h => q16)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
   have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q29 q27 q9 _ q28 q30
   let q35 := Tropic.Step.two q6
   let q37 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val z.G 0)
   let q40 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   have q41 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q42 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q40
   have q43 := Tropic.X.D.good q6 true q2 true q3 q42 (Tropic.X.NF.atom q6 q3) (@Iff.mp _ _ (@RTrop.le _ _ _) (@B_nonpos z qi1 m p d a V))
   let q44 := Scale.R.val (Sub.travel U V)
   let q45 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q44 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
   have q46 := Tropic.X.D.good q6 true q2 false q44 q45 (Tropic.X.NF.atom q6 q44) (@Iff.mp _ _ (@RTrop.le _ _ _) (@Sub.travel_nonneg _ _ _ _ U V))
   have q47 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q40) q45
   have q48 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q43 q41) q46 q47
   have q52 := Tropic.spot_intro q6 (@Tropic.Basis.mk q6 (nat_lit 7) (@Tropic.fork q6 (nat_lit 3) (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 10) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 10)) fun h => Ej 14))
     (@Tropic.fork q6 (nat_lit 5) (@Tropic.fork q6 (nat_lit 4) (fun h => q3) (fun (x28 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ q10 (@Scale.R.val z.G 0))) (Tropic.fork q6 6 (fun h => q2) fun h => q16)))) 6 q2 7 rfl rfl
   have q53 := Tropic.spot_intro q6 (@Tropic.Basis.mk q6 (nat_lit 7) (@Tropic.fork q6 (nat_lit 3) (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 10) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 10)) fun h => Ej 14))
     (@Tropic.fork q6 (nat_lit 5) (@Tropic.fork q6 (nat_lit 4) (fun h => q3) (fun (x28 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ q10 (@Scale.R.val z.G 0))) (Tropic.fork q6 6 (fun h => q2) fun h => q16)))) 7 q16 7 rfl rfl
   have q54 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Ej 0) (Ej 10)) (Scale.v payScale))
   let q59 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
   have q61 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q62 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q44 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q63 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
   have q64 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q63
   have q65 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q62 q64
   have q66 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q63 q42
   have q67 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q65 q66
   let q68 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q69 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q68
   have q70 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q69 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q63 q42)
   have q71 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q67 q70
   let q72 := Scale.R.val q11 - q44
   have q73 := Tropic.Op.subRow q6 (Scale.R.val (B d a U + B d a V) + q10) q44
   have q74 := @Eq.refl (Hy ℝ) (Scale.R.val (B d a U + B d a V) + q10)
   have q75 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q69 q42
   have q76 := Tropic.X.NF.add q6 q2 q3 (q2 + q3) q69 q42 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q69 q42) rfl (Tropic.X.NF.atom q6 q2) (Tropic.X.NF.atom q6 q3) q75
   have q77 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q42 q63
   have q78 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q77 q70
   have q79 := Tropic.X.NF.add q6 (q2 + q3) q10 (Scale.R.val (B d a U + B d a V) + q10) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q69 q42) q63 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q69 (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q6) q63 q42)) q74 q76 (Tropic.X.NF.atom q6 q10) q78
   have q80 := Tropic.X.NF.sub _ (Scale.R.val (B d a U + B d a V) + q10) q44 q72 _ _ _ q73 q79 (Tropic.X.NF.atom q6 q44) q71
   let q81 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (Sub.dim V)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   have q82 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q81
   have q83 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) (Scale.R.val t) _ _ _ 1 q82
   have q84 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 rfl
   let q85 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (Sub.dim U)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   have q86 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q85
   have q87 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) (Scale.R.val t) _ _ _ 1 q86
   have q88 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q87 rfl
   let q89 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val t) (nat_lit 1) q81)
   let q90 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val t) (nat_lit 1) q85)
   have q91 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q89 q90
   have q92 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q84 q88 q91
   let q93 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val t) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
   let q94 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q89 q90
   have q95 := @Eq.refl (Hy ℝ) (Scale.R.val t * Scale.R.val q14)
   have q96 := @Eq.refl (Hy ℝ) (Scale.R.val (Sub.dim U) + Scale.R.val (Sub.dim V))
   have q97 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q85) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q81)
   have q98 := Tropic.X.NF.add q6 (Scale.R.val (Sub.dim U)) (Scale.R.val (Sub.dim V)) (Scale.R.val (Sub.dim U) + Scale.R.val (Sub.dim V)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q85) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q81) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q81) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q85)) q96
     (Tropic.X.NF.atom q6 (Scale.R.val (Sub.dim U))) (Tropic.X.NF.atom q6 (Scale.R.val (Sub.dim V))) q97
   have q99 := Tropic.X.NF.mul q6 (Scale.R.val t) (Scale.R.val (Sub.dim U) + Scale.R.val (Sub.dim V)) (Scale.R.val t * Scale.R.val q14) q93 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
     (⟨1, 0, 0⟩) q81) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q85)) q94 q95 (Tropic.X.NF.atom q6 (Scale.R.val t)) q98 q92
   have q100 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q69
   have q101 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val t) (nat_lit 1) q81) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q102 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q101 q100
   have q103 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q42
   have q104 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val t) (nat_lit 1) q85) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q105 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q104 q103
   let q106 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q63 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q44 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q107 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q106 q42
   have q108 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q105 q107
   have q109 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q69 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q106 q42)
   have q110 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q102 q108 q109
   let q111 := Scale.R.val q13 - Scale.R.val (t * q14)
   have q112 := Tropic.X.NF.sub _ q72 (Scale.R.val t * Scale.R.val q14) q111 _ _ _ (@Tropic.Op.subRow q6 _ _) q80 q99 q110
   have q113 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
   have q114 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q115 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val t) (nat_lit 1) q81) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q116 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q115 q114 q113
   have q117 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q118 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q44 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q119 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q117 q118 q113
   have q120 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q121 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val t) (nat_lit 1) q85) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q122 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q121 q120 q113
   have q123 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q119 q122 q113
   have q124 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q116 q123 q113
   let q125 := Tropic.Step.zero q6
   let q126 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val t)
     (nat_lit 1) q81)) q69) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q106 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6)
     (Scale.R.val t) (nat_lit 1) q85)) q42))
   have q127 := Tropic.X.NF.sub q6 q125 q111 q15 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q126 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q89 (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q68)) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) q45) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q90 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q40))))
     (@Tropic.Op.subRow q6 _ _) rfl q112 q124
   have q128 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q59
   have q129 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q130 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q129 q62 q113
   have q131 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q41 q128
   have q132 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q104 q131 q128
   have q133 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q130 q132 q128
   have q134 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q135 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q101 q134 q113
   have q136 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q135 q133 q128
   have q137 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q16 q15) (Tropic.X.NF.atom q6 q16) q127 q136
   have q138 := Tropic.X.D.good _ true q2 false _ _ q137 (Tropic.Op.maxX q6 q15 q125)
   have q139 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q42
   have q140 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q141 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q140 q139
   have q142 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val t) (nat_lit 1) q85)) q42
   have q143 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q141 q142
   have q144 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q106 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val t)
     (nat_lit 1) q85)) q42)
   have q145 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q143 q144
   have q146 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val t)
     (nat_lit 1) q81)) q69) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q106 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6)
     (Scale.R.val t) (nat_lit 1) q85)) q42))
   have q147 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q145 q146
   have q149 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q118 q64
   have q150 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val t) (nat_lit 1) q85))
   have q151 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q120 q150
   have q152 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q63 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val t) (nat_lit 1) q85))
   have q153 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q149 q151 q152
   have q154 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val t)
     (nat_lit 1) q81)) q69) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q63 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val t) (nat_lit 1) q85)))
   have q155 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q153 q154
   have q156 := Tropic.Op.subRow q6 (@max (NSA.Obj.El (fixed ℝ)) _ q10 (@Scale.R.val z.G 0)) q10
   have q157 := Tropic.X.NF.atom q6 (@max (NSA.Obj.El (fixed ℝ)) _ q10 (@Scale.R.val z.G 0))
   have q158 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (@max (NSA.Obj.El (fixed ℝ)) _ q10 (@Scale.R.val z.G 0)) (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q159 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q117 q158
   have q160 := Tropic.X.NF.sub _ _ _ _ _ _ _ q156 q157 (Tropic.X.NF.atom q6 q10) q159
   have q161 := Tropic.X.D.good _ true q2 false _ _ q160 (Tropic.Op.maxX q6 q10 q125)
   have q163 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (@max (NSA.Obj.El (fixed ℝ)) _ q10 (@Scale.R.val z.G 0)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩)
     (⟨0, 1, 0⟩) rfl
   have q164 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (@max (NSA.Obj.El (fixed ℝ)) _ q10 (@Scale.R.val z.G 0)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩)
     (⟨1, 0, 0⟩) rfl
   have q165 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q166 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q164 q165
   let q168 := Tropic.Op.mul q6 (Scale.R.val t) (Scale.R.val (Sub.dim V))
   have q169 := @Iff.mp _ (Tropic.Good q6 true false (Scale.R.val t)) (@RTrop.le z.G 0 t) ht
   have q170 := @Iff.mp _ (Tropic.Good q6 true false (Scale.R.val (Sub.dim V))) (@RTrop.le z.G 0 (Sub.dim V)) (@Sub.dim_nonneg z.G (Input.sig z) m.C a.X V)
   have q171 := Tropic.Step.prod_sign _ _ _ q168 (@Eq.refl (Hy ℝ) q168) _ _ q169 q170
   have q172 := Tropic.X.D.good _ _ q2 false _ _ (@Tropic.X.NF.mul q6 _ _ _ q93 _ q89 rfl (Tropic.X.NF.atom q6 (Scale.R.val t)) (Tropic.X.NF.atom q6 (Scale.R.val (Sub.dim V))) q84) q171
   let q173 := Tropic.Op.mul q6 (Scale.R.val t) (Scale.R.val (Sub.dim U))
   have q174 := @Iff.mp _ (Tropic.Good q6 true false (Scale.R.val (Sub.dim U))) (@RTrop.le z.G 0 (Sub.dim U)) (@Sub.dim_nonneg z.G (Input.sig z) m.C a.X U)
   have q175 := Tropic.Step.prod_sign _ _ _ q173 (@Eq.refl (Hy ℝ) q173) _ _ q169 q174
   have q176 := Tropic.X.D.good _ _ q2 false _ _ (@Tropic.X.NF.mul q6 _ _ _ q93 _ q90 rfl (Tropic.X.NF.atom q6 (Scale.R.val t)) (Tropic.X.NF.atom q6 (Scale.R.val (Sub.dim U))) q88) q175
   have q177 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) q90
   have q178 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q89 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) q90)
   have q179 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q177 q178
   have q181 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q69
   have q182 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q129 q104 q113
   have q183 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q102 q182 q181
   have q187 := Tropic.X.NF.sub q6 q2 q125 q37 q69 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q69 (Tropic.Op.subRow q6 q2 q125) (Tropic.X.NF.atom q6 q2) (@Eq.refl (Hy ℝ) q125) q181
   have q188 := Tropic.X.D.good q6 true q37 true q2 q69 (Tropic.X.NF.atom q6 q2) (@Iff.mp _ _ (@RTrop.le _ _ _) (@B_nonpos z qi1 m p d a U))
   have q189 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q188 q134) q187 q114
   have q198 := fun (q33 : ¬Tropic.Cmp q6 (Scale.v payScale) q2 q7) => have q39 := (fun (q36 : ¬Tropic.Cmp q6 (Scale.v z.G) q7 q37) => @Iff.mp _ (¬¬Grow (Scale.v z.G) 1 q37) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.R.gap _ _ _)
     (@Iff.mpr _ _ (@Iff.refl _) (@Tropic.Step.cmp_z q6 _ q2 q7 q33))) (@Iff.mpr _ _ (@Iff.refl _) q36) :); have q58 := (fun (q49 : Tropic.Cmp q6 q35 q2 q16) => have q50 := (Tropic.Step.cmp_link _ _ _ _ q49
     (Tropic.Step.cmp_z _ _ _ _ q33) :); have q51 := (Tropic.Mag.strong _ _ (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Ej 0) (Ej 10)) (Scale.v payScale)) _ _ _ (@Tropic.spot_intro q6 _ 7 q16 7 rfl rfl) _ _ q22 (@Iff.mp _ _
     (@Iff.refl _) h) q50 :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _ q52 _ _ q53 q49 (Tropic.Step.cmp_z _ _ _ _ q33) q54 :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ (@Tropic.spot_intro q6 _ 6 q2 7 rfl rfl) q33 q9 _
     (Tropic.Mag.plus _ _ _ _ q51 _ q55) (@Tropic.checked q6 _ _ 7 rfl rfl) :); have q57 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q25 q31) q56 :); (Tropic.Mag.finish _ _ q57 :) :);
     have q60 := (Tropic.X.D.small q6 true q2 true q16 q59 (Tropic.X.NF.atom q6 q16) q58 :); have q148 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q60 q61) q138 q147 :); have q192 := (fun (q34 : @Not (@Tropic.Cmp q6 q35 q2
     (@max (NSA.Obj.El (fixed ℝ)) _ q10 (@Scale.R.val z.G 0)))) => have q162 := (Tropic.X.D.small q6 true q2 true (@max (NSA.Obj.El (fixed ℝ)) _ q10 (@Scale.R.val z.G 0)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (@max (NSA.Obj.El (fixed ℝ)) _ q10 (@Scale.R.val z.G 0)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) q157 q34 :); have q167 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q162 q163) q161 q166 :); have q180 := (Tropic.X.D.plus _ _ _ _ _ _ q167 (Tropic.X.D.plus _ _ _ _ _ _ q172 q176 q91) q179 :); have q184 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q48 q148 q155) q180 q183 :); have q185 := (Tropic.X.D.donePos _ _ _ _ q184 (Tropic.X.NF.atom q6 q2) :); have q186 := (Tropic.X.D.good q6 true q37 false q2 q69 (Tropic.X.NF.atom q6 q2) q185 :);
     have q190 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q186 q187) q189 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q9 q190 :) :); have q193 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q192) (Tropic.Step.cmp_z _ _ _ _ q33) :); have q194 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 5 _ 7 rfl rfl) _ _ q22 (@Seat.Rated.D_upper _ qi1 _ _ _ ha d V) q193
     (@Tropic.Mag.rightMark q6 _ _ _ q18) :); have q195 := (Tropic.Mag.plus _ _ _ _ q194 _ (@Tropic.Mag.weak q6 _ _ q35 q2 _ q52 _ _ (@Tropic.spot_intro q6 _ 5 _ 7 rfl rfl) (Classical.byContradiction q192)
     (Tropic.Step.cmp_z _ _ _ _ q33) q54) :); have q196 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ (@Tropic.spot_intro q6 _ 6 q2 7 rfl rfl) q33 q9 _ q195 (@Tropic.checked q6 _ _ 7 rfl rfl) :); have q197 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q25 q31) q196 :); (Tropic.Mag.finish _ _ q197 :)
   let q203 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q3 (@Scale.R.val z.G 0)
   have q206 := Tropic.X.D.good q6 true q3 true q2 q69 (Tropic.X.NF.atom q6 q2) (@Iff.mp _ _ (@RTrop.le _ _ _) (@B_nonpos z qi1 m p d a U))
   have q207 := Tropic.X.D.good q6 true q3 false q44 q45 (Tropic.X.NF.atom q6 q44) (@Iff.mp _ _ (@RTrop.le _ _ _) (@Sub.travel_nonneg _ _ _ _ U V))
   have q208 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q68) q45
   have q209 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q206 q134) q207 q208
   have q217 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val t) (nat_lit 1) q81))
   have q218 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q114 q217
   have q219 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q63 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val t)
     (nat_lit 1) q85)) q42)
   have q220 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q149 q219
   have q221 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val t) (nat_lit 1) q81)) (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q6) q63 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val t) (nat_lit 1) q85)) q42))
   have q222 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q218 q220 q221
   have q223 := Tropic.X.D.good _ _ q3 false _ _ (@Tropic.X.NF.mul q6 _ _ q168 q93 _ q89 (@Eq.refl (Hy ℝ) q168) (Tropic.X.NF.atom q6 (Scale.R.val t)) (Tropic.X.NF.atom q6 (Scale.R.val (Sub.dim V))) q84) q171
   have q224 := Tropic.X.D.good _ _ q3 false _ _ (@Tropic.X.NF.mul q6 _ _ q173 q93 _ q90 (@Eq.refl (Hy ℝ) q173) (Tropic.X.NF.atom q6 (Scale.R.val t)) (Tropic.X.NF.atom q6 (Scale.R.val (Sub.dim U))) q88) q175
   have q226 := Tropic.X.D.good _ true q3 false _ _ q160 (Tropic.Op.maxX q6 q10 q125)
   have q229 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q129 q105 q103
   have q230 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q101 q229 q103
   have q234 := Tropic.X.NF.sub q6 q3 q125 q203 q42 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q42 (Tropic.Op.subRow q6 q3 q125) (Tropic.X.NF.atom q6 q3) (@Eq.refl (Hy ℝ) q125) q139
   have q235 := Tropic.X.D.good q6 true q203 true q3 q42 (Tropic.X.NF.atom q6 q3) (@Iff.mp _ _ (@RTrop.le _ _ _) (@B_nonpos z qi1 m p d a V))
   have q236 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q235 q41) q234 q120
   have q245 := fun (q1 : ¬(Scale.Mod payScale q2 ∧ Scale.Mod payScale q3)) => have q200 := (fun (q32 : Tropic.Cmp q6 (Scale.v payScale) q3 q7) => have q199 := (@And.intro (Scale.Mod payScale q2) (Scale.Mod payScale q3)
     (Classical.byContradiction q198) q32 :); (q1 q199 :) :); have q205 := (fun (q202 : ¬Tropic.Cmp q6 (Scale.v z.G) q7 q203) => @Iff.mp _ (¬¬Grow (Scale.v z.G) 1 q203) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.R.gap _ _ _) (@Iff.mpr _ _
     (@Iff.refl _) (@Tropic.Step.cmp_z q6 _ q3 q7 q200))) (@Iff.mpr _ _ (@Iff.refl _) q202) :); have q214 := (fun (q210 : Tropic.Cmp q6 q35 q3 q16) => have q211 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q6 _ _ _ q16 _ q53 q7 _ q22
     (@Iff.mp _ _ (@Iff.refl _) h) (@Tropic.Step.cmp_link q6 q35 q3 q16 q210 (@Tropic.Step.cmp_z q6 _ q3 q7 q200))) _ (@Tropic.Mag.weak q6 _ _ q35 q3 _ (@Tropic.spot_intro q6 _ 4 q3 7 rfl rfl) q16 _ q53 q210
     (@Tropic.Step.cmp_z q6 _ q3 q7 q200) q54) :); have q212 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ (@Tropic.spot_intro q6 _ 4 q3 7 rfl rfl) q200 q9 _ q211 (@Tropic.checked q6 _ _ 7 rfl rfl) :); have q213 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q25 q31) q212 :); (Tropic.Mag.finish _ _ q213 :) :); have q215 := (Tropic.X.D.small q6 true q3 true q16 q59 (Tropic.X.NF.atom q6 q16) q214 :); have q216 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q215 q61) (@Tropic.X.D.good q6 _ q3 _ _ _ q137 (Tropic.Op.maxX q6 q15 q125)) q147 :); have q239 := (fun (q201 : @Not (@Tropic.Cmp q6 q35 q3 (@max (NSA.Obj.El (fixed ℝ)) _ q10 (@Scale.R.val z.G 0)))) =>
     have q225 := (Tropic.X.D.small q6 true q3 true (@max (NSA.Obj.El (fixed ℝ)) _ q10 (@Scale.R.val z.G 0)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (@max (NSA.Obj.El
     (fixed ℝ)) _ q10 (@Scale.R.val z.G 0)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) q157 q201 :); have q227 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q225 q163) q226 q166 :);
     have q228 := (Tropic.X.D.plus _ _ _ _ _ _ q227 (Tropic.X.D.plus _ _ _ _ _ _ q223 q224 q91) q179 :); have q231 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q209 q216 q222) q228 q230 :);
     have q232 := (Tropic.X.D.donePos _ _ _ _ q231 (Tropic.X.NF.atom q6 q3) :); have q233 := (Tropic.X.D.good q6 true q203 false q3 q42 (Tropic.X.NF.atom q6 q3) q232 :); have q237 := (Tropic.Step.sign_zero _ _
     (Tropic.X.D.donePos _ _ _ _ q233 q234) q236 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q205) q9 q237 :) :); have q240 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q239)
     (Tropic.Step.cmp_z _ _ _ _ q200) :); have q241 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 5 _ 7 rfl rfl) _ _ q22 (@Seat.Rated.D_upper _ qi1 _ _ _ ha d V) q240 (@Tropic.Mag.rightMark q6 _ _ _ q18) :);
     have q242 := (Tropic.Mag.plus _ _ _ _ q241 _ (@Tropic.Mag.weak q6 _ _ q35 q3 _ (@Tropic.spot_intro q6 _ 4 q3 7 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 5 _ 7 rfl rfl) (Classical.byContradiction q239)
     (Tropic.Step.cmp_z _ _ _ _ q200) q54) :); have q243 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ (@Tropic.spot_intro q6 _ 4 q3 7 rfl rfl) q200 q9 _ q242 (@Tropic.checked q6 _ _ 7 rfl rfl) :); have q244 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q25 q31) q243 :); (Tropic.Mag.finish _ _ q244 :)
   exact Classical.byContradiction q245)

/-- If a free competitor beats all safe ordered competitors through fee scale
  then sorting it gives a peak: contender is safe and sorting doesn't hurt
  (D effectively monotone there). -/
theorem peak_of_free (ha : a.Rated) (ht : 0 ≤ t) {U V}
    (h : ∀ x : a.X.Sector, a.Safe x.lo → a.Safe x.hi →
      (d.pot t a x).val ≤ₐ[feeScale.v] (d.free t a U V).val) :
    d.Peak t a (sorted a U V) := by
  have g := h ⊥ a.safe_bot a.safe_bot
  rw [pot_bot] at g
  obtain ⟨u,v⟩ := d.safe_free ha ht g
  have k : (d.free t a U V).val ≤ₐ[feeScale.v] (d.pot t a (sorted a U V)).val := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := Scale.R.val (free d t a U V)
     let q3 := Scale.R.val (pot d t a (sorted a U V))
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Tropic.Step.two q6
     let q8 := q2 - q3
     let q9 := max q8 0
     have q10 := Input.instLightGMarks z
     let q11 := Scale.R.val (D d a (U ⊔ V))
     let q13 := Tropic.Op.sub q6 q9 (Tropic.Step.zero q6)
     let q15 := Tropic.Step.one q6
     have q17 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 10 rfl)
     have q18 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) (Ej 10) q15) (@Iff.refl _) q17
     have q19 := Tropic.Step.cmp_link q6 (Scale.v feeScale) (Ej 10) q15 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q18)
     have q20 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q21 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) _ (Tropic.Op.subRow q6 q9 (Tropic.Step.zero q6)) (Tropic.X.NF.atom q6 q9) (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6)) q20
     have q26 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q27 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q28 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q26 q27
     have q29 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q2 q3) (Tropic.X.NF.atom q6 q2) (Tropic.X.NF.atom q6 q3) q28
     have q30 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q31 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q32 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q30 q31
     have q33 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q34 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q32 q33 q20
     have q35 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q9 q8) (Tropic.X.NF.atom q6 q9) q29 q34
     have q41 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
     have q42 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q43 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q30 q42 q41
     have q44 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q43 q33 q41
     let q46 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
     let q47 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
     let q48 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (D d a V)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
     have q49 := @Eq.refl (Hy ℝ) (q3 + Scale.R.val (D d a V - D d a (U ⊔ V)))
     have q50 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q51 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q48
     have q52 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q50 q51
     have q53 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (Scale.R.val (D d a V)) q11) (Tropic.X.NF.atom q6 (Scale.R.val (D d a V))) (Tropic.X.NF.atom q6 q11) q52
     have q54 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q46 q48
     have q55 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q47 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q48 q46)
     have q56 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q54 q55
     have q57 := Tropic.X.NF.add q6 q3 (Scale.R.val (D d a V) - q11) (q3 + Scale.R.val (D d a V - D d a (U ⊔ V))) q46 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q47 q48) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q47
       (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q48 q46)) q49 (Tropic.X.NF.atom q6 q3) q53 q56
     have q58 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q59 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (D d a V)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q60 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q59 q26 q41
     have q61 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q58 q60 q41
     have q62 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q61 q27
     have q63 := Tropic.X.NF.sub _ _ _ _ _ _ _ (@Tropic.Op.subRow q6 q2 _) (Tropic.X.NF.atom q6 q2) q57 q62
     have q64 := @Iff.mp (q2 ≤ Scale.R.val (pot d t a (sorted a U V) + (D d a V - D d a (U ⊔ V)))) (Tropic.Good q6 true true (Tropic.Op.sub q6 q2 (q3 + Scale.R.val (D d a V - D d a (U ⊔ V))))) (@Tropic.Op.leSub q6 q2 _) (@Iff.mp _ _
       (@RTrop.le _ _ _) (@sorted_pot z qi1 m p d t a U V))
     have q65 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q66 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q65 q61 q41
     have q67 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q9 _ _ _ q63 q64) q66
     have q68 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q69 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q65 q68
     have q70 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q47 q48
     have q71 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q48
     have q72 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q26 q71
     have q73 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q72 q70
     have q74 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q47 q48)
     have q75 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q69 q73 q74
     have q76 := Tropic.Op.subRow q6 (max (Scale.R.val (D d a V) - q11) 0) (Scale.R.val (D d a V) - q11)
     have q77 := Tropic.X.NF.atom q6 (max (Scale.R.val (D d a V) - q11) 0)
     have q78 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q58 q59 q41
     have q79 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (max (Scale.R.val (D d a V) - q11) 0) (nat_lit 1) (@Cash.Proof.eps
       (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q80 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q78 q79
     have q81 := Tropic.Op.maxX q6 (Scale.R.val (D d a V) - q11) (Tropic.Step.zero q6)
     have q82 := Tropic.X.D.good _ true q9 false _ _ (Tropic.X.NF.sub _ _ _ _ _ _ _ q76 q77 q53 q80) q81
     have q83 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (max (Scale.R.val (D d a V) - q11) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q85 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (max (Scale.R.val (D d a V) - q11) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q86 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q11 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (D d a V)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q6)))))
     have q87 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q85 q86
     have q88 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (D d a V)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q89 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q50 q88 q41
     have q90 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q91 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q89 q90
     have q93 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q101 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => max (Scale.R.val (D d a V) - q11) 0) (Tropic.fork q6 1 (fun h => q15) fun h => q9) }) 0 (max (Scale.R.val (D d a V) - q11) 0) 7 rfl rfl
     have q102 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => max (Scale.R.val (D d a V) - q11) 0) (Tropic.fork q6 1 (fun h => q15) fun h => q9) }) 1 q15 7 rfl rfl
     have q103 := @le_sup_right (Obj.Sub a.X) Sub.instLattice.toSemilatticeSup U V
     have q104 := @Seat.Rated.D_mono _ qi1 _ _ _ ha d _ _ v (@Seat.Safe.sup _ qi1 _ _ _ _ _ u v) q103
     have q105 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v feeScale) q15 (max (Scale.R.val (D d a V) - q11) 0)) (@Iff.refl _) q104
     have q107 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => max (Scale.R.val (D d a V) - q11) 0) (Tropic.fork q6 1 (fun h => q15) fun h => q9) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
     have q109 := fun (q1 : ¬AlmostLE (Scale.v feeScale) q2 q3) => have q16 := (fun (q14 : ¬Tropic.Cmp q6 (Scale.v feeScale) q15 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q14) :); have q24 := (fun (q12 : ¬Tropic.Cmp q6 q7 q9 q13) =>
       have q22 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q21 q12) (Tropic.X.NF.atom q6 q9) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) q19 q22 :) :);
       have q25 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) q19 :); have q39 := (fun (q36 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q9 q8)) => have q37 := (Tropic.Op.maxComp q6 q8 (Tropic.Step.zero q6) q36 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q25 q37 :) :); have q40 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q39) :); have q45 := (Tropic.X.D.negate _ _ _ _ _
       (Tropic.X.D.good _ _ q9 _ _ _ q35 q40) q44 :); have q99 := (fun (q4 : ¬Tropic.Cmp q6 q7 q9 (max (Scale.R.val (D d a V) - q11) 0)) => have q84 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q77 q4) q83 :);
       have q92 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q45 q67 q75) (Tropic.X.D.plus _ _ _ _ _ _ q84 q82 q87) q91 :); have q94 := (Tropic.X.D.doneNeg _ _ _ _ _ q92 (Tropic.X.NF.atom q6 q9) q93 :);
       have q95 := (Tropic.X.D.good _ _ q13 _ _ (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       (Tropic.X.NF.atom q6 q9) q94 :); have q96 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q95 q42) q21 q93 :); have q97 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxY q6 q8 (Tropic.Step.zero q6)) q96 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q25 q97 :) :); have q100 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q99) q25 :); have q106 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.weak q6 _ _ _ q15 _ q102 q9 _ (@Tropic.spot_intro q6 _ 2 q9 7 rfl rfl) (Classical.byContradiction q16) q19 (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 _ _ q7 q9 _ (@Tropic.spot_intro q6 _ 2 q9 7 rfl rfl) _ _ q101
       (Classical.byContradiction q99) q25 (@Tropic.Mag.twoMark q6 _)) :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ q101 _ _ q102 q105 q100 _ q106 q107 :); (Tropic.Mag.finish _ _ q108 :)
     exact Classical.byContradiction q109)
  intro x
  by_cases b : 0 ≤ d.pot t a x
  · obtain ⟨l,r⟩ := d.safe_of_pot ha ht (x := x) (by (set_option backward.isDefEq.respectTransparency false in
                                                      rename_i qi1
                                                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                      let q5 := Scale.R.val (pot d t a x)
                                                      let q6 := @min (NSA.Obj.El (fixed ℝ)) _ q5 (@Scale.R.val z.G 0)
                                                      let q7 := Tropic.Step.zero q4
                                                      let q8 := Tropic.Op.sub q4 q7 q6
                                                      have q9 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩)
                                                        (⟨1, 0, 0⟩) rfl
                                                      have q10 := Tropic.X.NF.sub _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) _ _ (Tropic.Op.subRow q4 q7 q6) (@Eq.refl (Hy ℝ) q7) (Tropic.X.NF.atom q4 q6) q9
                                                      let q13 := Tropic.Step.one q4
                                                      have q21 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1)
                                                        (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                      have q22 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q9 q21
                                                      have q23 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q5 q6) (Tropic.X.NF.atom q4 q5) (Tropic.X.NF.atom q4 q6) q22
                                                      have q24 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩)
                                                        (⟨0, 1, 0⟩) rfl
                                                      have q25 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
                                                      have q26 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q24 q9 q25
                                                      have q28 := Tropic.X.D.good q4 true q6 false q5 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps
                                                        (Hy ℝ) (Tropic.X.NF.setup q4)))) (Tropic.X.NF.atom q4 q5) (@Iff.mp _ _ (@RTrop.le _ _ _) b)
                                                      have q29 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 1)
                                                        (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                      have q30 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q24 q29
                                                      have q33 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩)
                                                        (⟨0, 1, 0⟩) rfl
                                                      have q36 := fun (q1 : ¬Scale.Mod payScale (Scale.R.val (min (pot d t a x) 0))) => have q15 := (fun (q2 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q6 q8) =>
                                                        have q11 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q10 q2) q9 :); have q12 := (Tropic.X.D.donePos _ _ _ _ q11 (Tropic.X.NF.atom q4 q6) :);
                                                        (Tropic.Step.cmp_z q4 (Scale.v payScale) q6 q13 q1 q12 :) :); have q16 := (Tropic.Step.cmp_z q4 (Scale.v payScale) q6 q13 q1 :); have q19 := (fun (q17 : ¬Tropic.Good q4 false false
                                                        (Tropic.Op.sub q4 q5 q6)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) q16 (Tropic.Op.minComp q4 q5 q7 q17) :); have q20 := (Tropic.Step.of_zero _ _ true
                                                        (Classical.byContradiction q19) :); have q27 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q23 q20) q26 :); have q31 := (Tropic.X.D.donePos _ _ _ _
                                                        (Tropic.X.D.plus _ _ _ _ _ _ q28 q27 q30) (Tropic.X.NF.atom q4 q6) :); have q32 := (Tropic.X.D.good _ _ q8 _ _ (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩)
                                                        (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (Tropic.X.NF.atom q4 q6) q31 :); have q34 := (Tropic.Step.sign_zero _ q8
                                                        (Tropic.Op.minY q4 q5 q7) (Tropic.X.D.doneNeg _ _ _ _ _ q32 q10 q33) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) q16 q34 :)
                                                      exact Classical.byContradiction q36))
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := Scale.R.val (pot d t a x)
     let q3 := Scale.R.val (pot d t a (sorted a U V))
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Step.one q5
     let q7 := Scale.R.val (free d t a U V)
     let q8 := q2 - q7
     let q9 := max q8 0
     have q10 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v feeScale) q6 q9) (@Iff.refl _) (h _ l r)
     let q12 := Tropic.Step.two q5
     let q13 := q2 - q3
     let q14 := max q13 0
     let q16 := Tropic.Step.zero q5
     let q17 := Tropic.Op.sub q5 q14 q16
     have q20 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 10 rfl)
     have q21 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 10) q6) (@Iff.refl _) q20
     have q22 := Tropic.Step.cmp_link q5 (Scale.v feeScale) (Ej 10) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q21)
     let q23 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
     let q24 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q23
     have q25 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q24
     have q26 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) _ (Tropic.Op.subRow q5 q14 q16) (Tropic.X.NF.atom q5 q14) (@Eq.refl (Hy ℝ) q16) q25
     let q31 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
     have q32 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q33 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
     let q34 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q33
     have q35 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q34
     have q36 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q32 q35
     have q37 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q2 q3) (Tropic.X.NF.atom q5 q2) (Tropic.X.NF.atom q5 q3) q36
     have q38 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q39 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q40 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q24
     let q41 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q33
     have q42 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q5) q41 q24 q34 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q24 q39 q40
     have q43 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q42 q38 q25
     have q44 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q14 q13) (Tropic.X.NF.atom q5 q14) q37 q43
     have q49 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
     have q50 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q51 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q23
     have q52 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q41 q24 q34 q51 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q39 q50 q49
     have q53 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q52 q38 q49
     let q56 := q7 - q3
     let q57 := max q56 0
     let q58 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q6) (Tropic.fork q5 2 (fun h => q14) fun h => q57) }
     have q59 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v feeScale) q6 q57) (@Iff.refl _) k
     have q62 := Tropic.checked q5 q58 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
     let q65 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q57 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
     let q66 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q65
     have q68 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q69 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q65
     let q70 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q31
     have q71 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) q70 q69
     have q72 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q34 q51) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q69 q70)
     have q73 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q71 q72
     let q75 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
     let q76 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q75
     have q77 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q76
     have q78 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q32 q77
     have q79 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q7 q3) (Tropic.X.NF.atom q5 q7) (Tropic.X.NF.atom q5 q3) q78
     have q80 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q66
     have q81 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q75 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q82 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q81 q38 q49
     have q83 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q82 q80
     have q84 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q57 q56) (Tropic.X.NF.atom q5 q57) q79 q83
     have q85 := Tropic.X.D.good _ true q14 false _ _ q84 (Tropic.Op.maxX q5 q56 q16)
     have q86 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q81 q35
     have q87 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q2 q7) (Tropic.X.NF.atom q5 q2) (Tropic.X.NF.atom q5 q7) q86
     have q88 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q89 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
     let q90 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q89
     have q91 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q90
     have q92 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q88 q91
     have q93 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q90
     have q94 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q39 q92 q93
     have q95 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q9 q8) (Tropic.X.NF.atom q5 q9) q87 q94
     have q96 := Tropic.X.D.good _ true q14 false _ _ q95 (Tropic.Op.maxX q5 q8 q16)
     have q98 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q100 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q41 q76
     have q101 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q89 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q102 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q76
     have q103 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q5) q90 q76 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q89) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q76 q101 q102
     have q104 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q103 q100
     let q105 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q31
     have q106 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q105
     have q107 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q81 q106
     have q108 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q66 q105
     have q109 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q107 q108
     have q110 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q41 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q66 q105)
     have q111 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q109 q110
     have q113 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q114 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q51
     have q115 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q5) q34 q51 q41 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q51 q113 q114
     have q116 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q117 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q69 q70 q66 q105 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q116 q32 q49
     have q118 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q51
     have q119 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q34 q51) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q69 q70) q41 (@Cash.Proof.node (Hy ℝ)
       (Tropic.X.NF.setup q5) q66 q105) q51 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q51 q115 q117 q118
     have q120 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q129 := fun (q1 : ¬AlmostLE (Scale.v feeScale) q2 q3) => have q19 := (fun (q18 : ¬Tropic.Cmp q5 (Scale.v feeScale) q6 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q18) :); have q29 := (fun (q15 : ¬Tropic.Cmp q5 q12 q14 q17) =>
       have q27 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q26 q15) (Tropic.X.NF.atom q5 q14) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q22 q27 :) :);
       have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q22 :); have q47 := (fun (q45 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q14 q13)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q30
       (Tropic.Op.maxComp q5 q13 q16 q45) :); have q48 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q47) :); have q54 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q14 _ _ _ q44 q48) q53 :);
       have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q58 1 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q58 2 q14 7 rfl rfl) (Classical.byContradiction q19) q22 (Tropic.Mag.rootMark q5 (Scale.v feeScale)) :); have q64 := (fun
       (q55 : Tropic.Cmp q5 q12 q14 q57) => have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q58 2 q14 7 rfl rfl) _ _ (Tropic.spot_intro q5 q58 3 q57 7 rfl rfl) q55 q30 (Tropic.Mag.twoMark q5 (Scale.v feeScale)) :);
       have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q58 3 q57 7 rfl rfl) _ _ (Tropic.spot_intro q5 q58 1 q6 7 rfl rfl) q59 (Tropic.Step.cmp_link _ _ _ _ q55 q30) _ (Tropic.Mag.plus _ _ _ _ q60 _ q61) q62 :);
       (Tropic.Mag.finish _ _ q63 :) :); have q67 := (Tropic.X.D.small q5 true q14 true q57 q66 (@Tropic.X.NF.atom q5 _) q64 :); have q74 := (Tropic.X.D.plus _ _ _ _ _ _ q54 (Tropic.X.D.negate q5 true q14 q66 q69 q67 q68) q73 :);
       have q126 := (fun (q11 : ¬Tropic.Cmp q5 q12 q14 q9) => have q97 := (Tropic.X.D.small q5 true q14 true q9 q90 (Tropic.X.NF.atom q5 q9) q11 :); have q99 := (Tropic.X.D.negate q5 true q14 q90 (@Cash.Proof.leaf (Hy ℝ)
       (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q89) q97 q98 :); have q112 := (Tropic.X.D.plus _ _ _ _ _ _ q85 (Tropic.X.D.plus _ _ _ _ _ _ q99 q96 q104) q111 :); have q121 := (Tropic.X.D.doneNeg q5 true q14 q51 q24
       (Tropic.X.D.plus _ _ _ _ _ _ q74 q112 q119) (Tropic.X.NF.atom q5 q14) q120 :); have q122 := (Tropic.X.D.good _ _ q17 _ _ q24 (Tropic.X.NF.atom q5 q14) q121 :); have q123 := (Tropic.X.D.doneNeg _ _ _ _ _
       (Tropic.X.D.negate _ _ _ _ _ q122 q50) q26 q120 :); have q124 := (Tropic.Step.sign_zero _ q17 (Tropic.Op.maxY q5 q13 q16) q123 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q30 q124 :) :);
       have q127 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q126) q30 :); have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) q10 q127 _
       (@Tropic.Mag.plus q5 q58 _ _ q60 _ (@Tropic.Mag.weak q5 q58 _ q12 q14 _ (Tropic.spot_intro q5 q58 2 q14 7 rfl rfl) q9 _ (@Tropic.spot_intro q5 q58 0 q9 7 rfl rfl) (Classical.byContradiction q126) q30 (Tropic.Mag.twoMark q5
       (Scale.v feeScale)))) (@Tropic.checked q5 q58 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q128 :)
     exact Classical.byContradiction q129)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Scale.R.val (pot d t a x)
   let q3 := Scale.R.val (pot d t a (sorted a U V))
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.two q6
   let q8 := q2 - q3
   let q9 := max q8 0
   let q10 := Scale.R.val (free d t a U V)
   let q11 := q10 - q3
   let q12 := max q11 0
   let q14 := Tropic.Step.zero q6
   let q15 := Tropic.Op.sub q6 q9 q14
   let q17 := Tropic.Step.one q6
   have q19 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 10 rfl)
   have q20 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) (Ej 10) q17) (@Iff.refl _) q19
   have q21 := Tropic.Step.cmp_link q6 (Scale.v feeScale) (Ej 10) q17 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q20)
   let q22 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q23 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q22
   have q24 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q23
   have q25 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) _ (Tropic.Op.subRow q6 q9 q14) (Tropic.X.NF.atom q6 q9) (@Eq.refl (Hy ℝ) q14) q24
   have q32 := fun (q30 : Tropic.Good q6 true false q2) => Iff.mp (Iff.refl (¬0 ≤ pot d t a x)) b (@Iff.mpr _ _ (@RTrop.le _ _ _) q30)
   let q33 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q34 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q33
   have q35 := Tropic.X.D.good q6 true q9 true q2 q34 (Tropic.X.NF.atom q6 q2) (Tropic.Step.sign_cover _ _ q32)
   have q36 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q37 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q34
   let q38 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   have q39 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q40 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q39 q37
   have q41 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q2 q3) (Tropic.X.NF.atom q6 q2) (Tropic.X.NF.atom q6 q3) q40
   have q42 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q43 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q44 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q23
   have q45 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q33) q23 q34 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q23 q43 q44
   have q46 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q45 q42 q24
   have q47 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q9 q8) (Tropic.X.NF.atom q6 q9) q41 q46
   have q52 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
   have q53 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q54 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q22
   have q55 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q33) q23 q34 q54 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q43 q53 q52
   have q56 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q55 q42 q52
   let q58 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q59 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q58
   have q61 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q62 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q38
   let q63 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q58
   have q64 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q62 q63
   let q65 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q63 q62
   have q66 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q34 q54) q65
   have q67 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q64 q66
   have q69 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q54 q65
   have q70 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q54
   have q71 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q6) q34 q54 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q33) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q54 q43 q70
   have q72 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q71 q69
   let q74 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q75 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q74
   have q76 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q75
   have q77 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q39 q76
   have q78 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q10 q3) (Tropic.X.NF.atom q6 q10) (Tropic.X.NF.atom q6 q3) q77
   have q79 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q59
   have q80 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q81 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q80 q42 q52
   have q82 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q81 q79
   have q83 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q12 q11) (Tropic.X.NF.atom q6 q12) q78 q82
   have q84 := Tropic.X.D.good _ true q9 false _ _ q83 (Tropic.Op.maxX q6 q11 q14)
   let q86 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q10
   let q87 := max q86 (OfNat.ofNat (nat_lit 0))
   let q88 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q12) fun h => q17) (Tropic.fork q6 2 (fun h => q9) fun h => q87) }
   have q89 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v feeScale) q17 q87) (@Iff.refl _) g
   have q92 := Tropic.checked q6 q88 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   let q95 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q87 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q96 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q95
   have q98 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q95 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q100 := Tropic.X.NF.sub q6 q14 q10 q86 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q75 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q74) (Tropic.Op.subRow q6 q14 q10) rfl (Tropic.X.NF.atom q6 q10) q80
   have q101 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q102 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q96
   have q103 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q6) q96 q75 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q74) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q96 q101 q102
   have q104 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q87 q86) (Tropic.X.NF.atom q6 q87) q100 q103
   have q105 := Tropic.X.D.good _ true q9 false _ _ q104 (Tropic.Op.maxX q6 q86 q14)
   have q106 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q95 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q107 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q75
   have q108 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q6) q96 q75 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q95) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q75 q106 q107
   let q109 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q38
   have q110 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q109
   have q111 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q80 q110
   have q112 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q59 q109
   have q113 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q111 q112
   have q115 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q116 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q63 q62 q59 q109 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q115 q39 q52
   have q117 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q54
   have q118 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q6) q54 q65 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q59 q109) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q54 q116 q117
   have q119 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q127 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v feeScale) q17 q12) (@Iff.refl _) k
   have q129 := Tropic.checked q6 q88 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have q131 := fun (q1 : ¬AlmostLE (Scale.v feeScale) q2 q3) => have q18 := (fun (q16 : ¬Tropic.Cmp q6 (Scale.v feeScale) q17 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q16) :); have q28 := (fun (q13 : ¬Tropic.Cmp q6 q7 q9 q15) =>
     have q26 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q25 q13) (Tropic.X.NF.atom q6 q9) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) q21 q26 :) :); have q29 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q18) q21 :); have q50 := (fun (q48 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q9 q8)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q29 (Tropic.Op.maxComp q6 q8 q14 q48) :);
     have q51 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q50) :); have q57 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q9 _ _ _ q47 q51) q56 :); have q90 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q88 1 q17 7 rfl rfl) _ _ (Tropic.spot_intro q6 q88 2 q9 7 rfl rfl) (Classical.byContradiction q18) q21 (Tropic.Mag.rootMark q6 (Scale.v feeScale)) :); have q94 := (fun (q85 : Tropic.Cmp q6 q7 q9 q87) =>
     have q91 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q88 2 q9 7 rfl rfl) _ _ (Tropic.spot_intro q6 q88 3 q87 7 rfl rfl) q85 q29 (Tropic.Mag.twoMark q6 (Scale.v feeScale)) :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q88 3 q87 7 rfl rfl) _ _ (Tropic.spot_intro q6 q88 1 q17 7 rfl rfl) q89 (Tropic.Step.cmp_link _ _ _ _ q85 q29) _ (Tropic.Mag.plus _ _ _ _ q90 _ q91) q92 :); (Tropic.Mag.finish _ _ q93 :) :);
     have q97 := (Tropic.X.D.small q6 true q9 true q87 q96 (@Tropic.X.NF.atom q6 _) q94 :); have q99 := (Tropic.X.D.negate q6 true q9 q96 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q95) q97 q98 :);
     have q114 := (Tropic.X.D.plus _ _ _ _ _ _ q84 (Tropic.X.D.plus _ _ _ _ _ _ q99 q105 q108) q113 :); have q125 := (fun (q4 : ¬Tropic.Cmp q6 q7 q9 q12) => have q60 := (Tropic.X.D.small q6 true q9 true q12 q59
     (Tropic.X.NF.atom q6 q12) q4 :); have q68 := (Tropic.X.D.plus _ _ _ _ _ _ q57 (Tropic.X.D.negate _ _ _ _ _ q60 q61) q67 :); have q73 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q35 q36) q68 q72 :);
     have q120 := (Tropic.X.D.doneNeg q6 true q9 q54 q23 (Tropic.X.D.plus _ _ _ _ _ _ q73 q114 q118) (Tropic.X.NF.atom q6 q9) q119 :); have q121 := (Tropic.X.D.good _ _ q15 _ _ q23 (Tropic.X.NF.atom q6 q9) q120 :);
     have q122 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q121 q53) q25 q119 :); have q123 := (Tropic.Step.sign_zero _ q15 (Tropic.Op.maxY q6 q8 q14) q122 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q28) q29 q123 :) :); have q126 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q125) q29 :); have q128 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q88 2 q9 7 rfl rfl) _ _
     (Tropic.spot_intro q6 q88 0 q12 7 rfl rfl) (Classical.byContradiction q125) q29 (Tropic.Mag.twoMark q6 (Scale.v feeScale)) :); have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q88 0 q12 7 rfl rfl) _ _
     (Tropic.spot_intro q6 q88 1 q17 7 rfl rfl) q127 q126 _ (Tropic.Mag.plus _ _ _ _ q90 _ q128) q129 :); (Tropic.Mag.finish _ _ q130 :)
   exact Classical.byContradiction q131)
