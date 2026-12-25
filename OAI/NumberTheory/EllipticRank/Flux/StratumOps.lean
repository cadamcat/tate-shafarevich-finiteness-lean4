-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Stratum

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

namespace Band
variable {d} (b : d.Band)

/-- Simultaneous exchange. -/
def Exchange (x x' : (p.V.pow I).Sector) (y y' : (p.V.pow J).Sector) :=
  d.left b.tilt (p.deck I) x.lo + d.left b.tilt (p.deck J) y.lo ≤
    d.left b.tilt (p.deck I) x'.lo + d.left b.tilt (p.deck J) y'.lo ∧
  d.right b.tilt (p.deck I) x.hi + d.right b.tilt (p.deck J) y.hi ≤
    d.right b.tilt (p.deck I) x'.hi + d.right b.tilt (p.deck J) y'.hi

variable {x w x' : (p.V.pow I).Sector} {y y' : (p.V.pow J).Sector}

theorem lattice : b.Exchange x (x ⊓ w) w (x ⊔ w) :=
  ⟨(d.score_left b.tilt).supermod ..,(d.score_right b.tilt).supermod ..⟩

theorem splice {f} (h : Moves (p.deck I) (p.deck J) f) :
    b.Exchange x (x ⊓ y.preimage f) y (x.image f ⊔ y) :=
  ⟨(d.score_left b.tilt).splice h ..,(d.score_right b.tilt).splice h ..⟩

/-- Length on tight pairs. -/
def length (x : (p.V.pow I).Sector) := compileScale.res (b.level x).val

variable {b}

theorem Exchange.normal (e : b.Exchange x x' y y') :
    b.level x + b.level y ≤ b.level x' + b.level y' ∧
    b.rival x + b.rival y ≤ b.rival x' + b.rival y' := by
  unfold level rival
  constructor
  all_goals
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ b.step_pos.le
    rw [sub_add_sub_comm,sub_add_sub_comm]
  · exact sub_le_sub e.1 le_rfl
  · exact sub_le_sub e.2 le_rfl

/-- Level total can only increase, by at most decrease in total slack. -/
theorem Exchange.balance (e : b.Exchange x x' y y') :
    b.level x + b.level y ≤ b.level x' + b.level y' ∧
    b.level x' + b.level y' ≤ b.level x + b.level y +
      ((b.slack x + b.slack y) - (b.slack x' + b.slack y')) := by
  rw [b.conservation x,b.conservation y,b.conservation x',b.conservation y']
  exact ⟨e.normal.1, by linarith only [e.normal.2]⟩

variable [compileScale.Small I] [compileScale.Small J]

set_option maxHeartbeats 4000000 in
theorem Exchange.crisp (e : b.Exchange x x' y y') (hx : b.Crisp x) (hy : b.Crisp y) :
    b.Crisp x' ∧ b.Crisp y' := by
  unfold Crisp at *
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 qi5
   let q2 := Scale.R.val (slack b x')
   let q3 := Scale.R.val (slack b y')
   have q4 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) (Ej 5) q7) (@Iff.refl _) q4
   let q9 := Scale.v compileScale
   have q10 := Tropic.Step.cmp_link q6 q9 (Ej 5) q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
   let q11 := 0 - q3
   let q12 := max q11 0
   let q13 := level b x'
   let q14 := level b y'
   let q15 := Scale.R.val q13 + Scale.R.val q14
   let q16 := level b x + level b y
   let q17 := slack b x + slack b y - (slack b x' + slack b y')
   let q18 := Scale.R.val q16 + Scale.R.val q17
   let q19 := Tropic.Op.sub q6 q15 q18
   let q20 := 0 - q2
   let q21 := max q20 0
   let q22 := Scale.R.val (slack b x)
   let q23 := Tropic.Op.sub q6 q21 q20
   let q24 := Scale.R.val (slack b y)
   let q25 := Scale.R.val (level b x) + Scale.R.val (level b y)
   let q26 := Tropic.Op.sub q6 q25 q15
   let q27 : (Tropic.Basis q6) := { base := 9, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 5) (Tropic.fork q6 2 (fun h => q12) (Tropic.fork q6 3 (fun h => q3) fun h => q19))) (Tropic.fork q6 7
     (Tropic.fork q6 5 (fun h => q21) (Tropic.fork q6 6 (fun h => q2) fun h => q22)) (Tropic.fork q6 8 (fun h => q23) (Tropic.fork q6 9 (fun h => q24) fun h => q26))) }
   have q28 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Ej 0) q9)
   have q29 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q27 1 (Ej 5) 9 rfl rfl) _ _ (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) (And.right (EjS_cmp 5)) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.rightMark _ _ _ _ q28)
   have q30 := Tropic.checked q6 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9 1))))) 9 rfl rfl
   have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q6 q27 1 (Ej 5) 9 rfl rfl) q8 q10 _ q29 q30
   let q33 := Tropic.Step.two q6
   let q44 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q45 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q44
   let q47 := Tropic.Step.zero q6
   let q48 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   have q49 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q50 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q48
   let q51 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q48
   have q52 := Tropic.X.NF.sub q6 q47 q2 q20 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q50 q51 (Tropic.Op.subRow q6 q47 q2) rfl (Tropic.X.NF.atom q6 q2) q49
   have q53 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q54 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q45
   have q55 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q53 q54
   have q56 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q21 q20) (Tropic.X.NF.atom q6 q21) q52 q55
   have q57 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q58 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
   let q59 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q44
   have q60 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q50 q45 q51 q59 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q53 q57 q58
   have q62 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q51
   have q63 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q57 q62
   let q64 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q51 q59
   let q68 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val q13) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   have q69 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q70 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val q14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   have q71 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q72 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q69 q71 q58
   let q73 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (level b y)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q74 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q73
   have q75 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q74
   have q76 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q72 q75
   let q77 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (level b x)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q78 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q77
   have q79 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q78 q74
   have q80 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q76 q79
   let q81 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q78 q74
   have q82 := Tropic.X.NF.add q6 (Scale.R.val (level b x)) (Scale.R.val (level b y)) q25 q78 q74 q81 rfl (Tropic.X.NF.atom q6 (Scale.R.val (level b x))) (Tropic.X.NF.atom q6 (Scale.R.val (level b y))) q79
   let q83 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q68
   let q84 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q70
   have q85 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q83 q84
   let q86 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q83 q84
   have q87 := Tropic.X.NF.add q6 (Scale.R.val q13) (Scale.R.val q14) q15 q83 q84 q86 (@Eq.refl (Hy ℝ) q15) (Tropic.X.NF.atom q6 (Scale.R.val q13)) (Tropic.X.NF.atom q6 (Scale.R.val q14)) q85
   have q88 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q25 q15) q82 q87 q80
   have q89 := @Iff.mp (Scale.R.val q16 ≤ Scale.R.val (q13 + q14)) (Tropic.Good q6 true true q26) (Tropic.Op.leSub q6 q25 q15) (@Iff.mp _ _ (@RTrop.le _ q16 _) (@And.left _ _ (@balance z qi1 m p I J qi2 qi3 d b x x' y y' e)))
   have q90 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q91 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q73 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q92 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q72 q91 q58
   have q93 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q90 q92 q58
   have q94 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q23 _ _ _ q88 q89) q93
   let q102 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q103 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q102
   have q105 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q112 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q113 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q112
   have q115 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q112 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q116 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q102
   let q117 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q112
   have q118 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q116 q117
   let q120 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q77
   have q121 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q120 q117
   have q122 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q86 q116
   let q123 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q116 q86
   let q124 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q73
   have q125 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q123 q124
   have q126 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q122 q125
   let q127 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q120 q117
   let q128 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q123 q124
   have q129 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q127 q128
   have q130 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q121 q126 q129
   let q131 := q22 + q24
   let q132 := q2 + q3
   have q133 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q103 q113
   let q134 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q113 q103
   have q135 := Tropic.X.NF.add q6 q22 q24 q131 q103 q113 q134 rfl (Tropic.X.NF.atom q6 q22) (Tropic.X.NF.atom q6 q24) q133
   let q136 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q137 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q136
   have q138 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q50 q137
   let q139 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q50 q137
   have q140 := Tropic.X.NF.add q6 q2 q3 q132 q50 q137 q139 (@Eq.refl (Hy ℝ) q132) (Tropic.X.NF.atom q6 q2) (Tropic.X.NF.atom q6 q3) q138
   have q141 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q113
   have q142 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q49 q141
   have q143 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q113 q103
   have q144 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q136 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q145 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q103
   have q146 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q144 q145
   have q147 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q142 q146 q143
   let q148 := Scale.R.val (slack b x + slack b y) - Scale.R.val (slack b x' + slack b y')
   let q149 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q136
   let q150 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q51 q113) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q103 q149)
   have q151 := Tropic.X.NF.sub q6 q131 q132 q148 q134 q139 q150 (Tropic.Op.subRow q6 q131 q132) q135 q140 q147
   have q152 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q78 q113
   let q153 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q78 q113
   have q154 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q51 q153
   have q155 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q152 q154
   have q156 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q74 q149
   let q157 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q74 q149
   have q158 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q103 q157
   have q159 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q156 q158
   let q160 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q51 q153
   let q161 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q103 q157
   have q162 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q160 q161
   have q163 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q155 q159 q162
   have q164 := Tropic.X.NF.add q6 q25 q148 q18 q81 q150 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q160 q161) (@Eq.refl (Hy ℝ) q18) q82 q151 q163
   have q165 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q166 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q112 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q167 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q165 q166 q58
   have q168 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q50 q127 q51 q153 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q53 q167 q58
   have q169 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q86
   have q170 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q102 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q171 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q6) q116 q86 q103 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q86 q170 q169
   have q172 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q73 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q173 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q136 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q174 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q172 q173 q58
   have q175 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q86
   let q176 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q124 q137
   have q177 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q123 q176 q103 q157 q86 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q86 q171 q174 q175
   have q178 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q168 q177 q169
   have q179 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q15 q18) q87 q164 q178
   have q180 := @Iff.mp (Scale.R.val (q13 + q14) ≤ Scale.R.val (q16 + q17)) (Tropic.Good q6 true true q19) (Tropic.Op.leSub q6 q15 q18) (@Iff.mp _ _ (@RTrop.le _ _ _) (@And.right _ _ (@balance z qi1 m p I J qi2 qi3 d b x x' y y' e)))
   have q181 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q182 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q183 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q181 q182 q58
   have q184 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q170 q183 q58
   have q185 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q184 q174 q58
   have q186 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q168 q185 q58
   have q187 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q23 _ _ _ q179 q180) q186
   have q188 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q45
   have q189 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) _ (Tropic.Op.subRow q6 q21 q47) (Tropic.X.NF.atom q6 q21) rfl q188
   have q192 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q195 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q149 q59
   let q196 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q149 q59
   have q197 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q74 q196
   have q198 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q195 q197
   let q199 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q68) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q70)
   let q200 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q103 q199
   let q201 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q74 q196
   have q202 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q200 q201
   have q203 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q198 q202
   have q204 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q160 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q200 q201)
   have q205 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q203 q204
   have q207 := Tropic.X.NF.sub q6 q47 q3 q11 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q137 q149 (Tropic.Op.subRow q6 q47 q3) rfl (Tropic.X.NF.atom q6 q3) q144
   let q208 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q209 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q208
   have q210 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q209
   have q211 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q173 q210
   have q212 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q12 q11) (Tropic.X.NF.atom q6 q12) q207 q211
   have q213 := Tropic.X.D.good _ true q23 false _ _ q212 (Tropic.Op.maxX q6 q11 q47)
   have q215 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q208 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q216 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q208
   have q218 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q208 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q219 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q137
   have q220 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q6) q209 q137 q216 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q137 q218 q219
   have q221 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q59
   have q222 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q6) q149 q59 q137 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q59 q144 q221
   have q223 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q74 q59
   let q224 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q74 q59
   have q225 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q6) q74 q196 q137 q59 q224 q222 q223
   have q226 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q200 q224
   have q227 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q225 q226
   let q228 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q200 q224
   have q229 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q160 q228
   have q230 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q227 q229
   have q232 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q167 q62
   have q233 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q172 q221
   have q234 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q123 q124 q200 q224 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q59 q59 q184 q233 q221
   have q235 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q51 q59
   have q236 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q127 q128 q160 q228 q51 q59 q64 q232 q234 q235
   have q238 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q49 q192 q58
   have q247 := fun (q36 : Tropic.Cmp q6 q9 q7 q2) => have q43 := (fun (q39 : Tropic.Cmp q6 q33 q2 q21) => have q40 := (Tropic.Step.cmp_link _ _ _ _ q39 (Tropic.Step.cmp_link _ _ _ _ q36 q10) :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q27 5 q21 9 rfl rfl) _ _ (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@nn z qi1 m p I qi2 d b qi4 x')) q40 _ (@Tropic.Mag.plus q6 q27 _ _ (@Tropic.Mag.weak q6 q27 _ q9 q7 _
     (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) q2 _ (@Tropic.spot_intro q6 q27 6 q2 9 rfl rfl) q36 q10 (Tropic.Mag.rightMark _ _ _ _ q28)) _ (@Tropic.Mag.weak q6 q27 _ q33 q2 _ (@Tropic.spot_intro q6 q27 6 q2 9 rfl rfl) q21 _
     (Tropic.spot_intro q6 q27 5 q21 9 rfl rfl) q39 (Tropic.Step.cmp_link _ _ _ _ q36 q10) (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q27 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q41) :) :);
     have q46 := (Tropic.X.D.small q6 false q2 false q21 q45 (Tropic.X.NF.atom q6 q21) q43 :); have q67 := (fun (q38 : ¬Tropic.Cmp q6 q33 q2 q23) => have q61 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.small _ false _ true _ _ q56 q38) q60 :); have q65 := (Tropic.X.D.plus q6 false q2 q45 q64 q51 q46 q61 q63 :); have q66 := (Tropic.X.D.doneNeg _ _ _ _ _ q65 (Tropic.X.NF.atom q6 q2) q49 :);
     (Tropic.Step.cmp_link _ _ _ _ q36 q10 q66 :) :); have q96 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67) (Tropic.Step.cmp_link _ _ _ _ q36 q10) :); have q101 := (fun (q95 : Tropic.Promo q6 true q23 q22) =>
     have q97 := (Tropic.Step.cmp_link _ q33 _ _ (Tropic.Step.promo_cmp _ _ _ _ q95) q96 :); have q98 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q27 _ q9 q7 _ (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) q2 _
     (@Tropic.spot_intro q6 q27 6 q2 9 rfl rfl) q36 q10 (Tropic.Mag.rightMark _ _ _ _ q28)) _ (@Tropic.Mag.plus q6 q27 _ _ (@Tropic.Mag.weak q6 q27 _ q33 q2 _ (@Tropic.spot_intro q6 q27 6 q2 9 rfl rfl) q23 _
     (@Tropic.spot_intro q6 q27 8 q23 9 rfl rfl) (Classical.byContradiction q67) (Tropic.Step.cmp_link _ _ _ _ q36 q10) (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q27 _ q33 q23 _ (@Tropic.spot_intro q6 q27 8 q23 9 rfl rfl) q22 _
     (Tropic.spot_intro q6 q27 7 q22 9 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q95) q96 (@Tropic.Mag.twoMark q6 _))) :); have q99 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 7 q22 9 rfl rfl) _ _
     (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) hx) q97 _ q98 (@Tropic.checked q6 q27 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q99) :) :);
     have q104 := (Tropic.X.D.lack q6 q23 true q22 q103 (Tropic.X.NF.atom q6 q22) q101 :); have q111 := (fun (q106 : Tropic.Promo q6 true q23 q24) => have q107 := (Tropic.Step.cmp_link _ q33 _ _ (Tropic.Step.promo_cmp _ _ _ _ q106) q96 :);
     have q108 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q27 _ q9 q7 _ (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) q2 _ (@Tropic.spot_intro q6 q27 6 q2 9 rfl rfl) q36 q10 (Tropic.Mag.rightMark _ _ _ _ q28)) _
     (@Tropic.Mag.plus q6 q27 _ _ (@Tropic.Mag.weak q6 q27 _ q33 q2 _ (@Tropic.spot_intro q6 q27 6 q2 9 rfl rfl) q23 _ (@Tropic.spot_intro q6 q27 8 q23 9 rfl rfl) (Classical.byContradiction q67) (Tropic.Step.cmp_link _ _ _ _ q36 q10)
     (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q27 _ q33 q23 _ (@Tropic.spot_intro q6 q27 8 q23 9 rfl rfl) q24 _ (Tropic.spot_intro q6 q27 9 q24 9 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q106) q96 (@Tropic.Mag.twoMark q6 _))) :);
     have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 9 q24 9 rfl rfl) _ _ (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) hy) q107 _ q108 (@Tropic.checked q6 q27 _ 9 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q109) :) :); have q114 := (Tropic.X.D.lack q6 q23 true q24 q113 (Tropic.X.NF.atom q6 q24) q111 :); have q119 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q104 q105)
     (Tropic.X.D.negate _ _ _ _ _ q114 q115) q118 :); have q190 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 q21 q47) true (Tropic.Op.maxComp q6 q20 q47 q96) :); have q191 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.good _ _ q21 _ _ _ q189 q190) q57 :); have q193 := (Tropic.X.D.doneNeg q6 true q21 q59 q45 q191 (Tropic.X.NF.atom q6 q21) q192 :); have q194 := (Tropic.X.D.good _ _ q23 _ _ q45 (Tropic.X.NF.atom q6 q21) q193 :);
     have q206 := (Tropic.X.D.plus _ _ _ _ _ _ q187 (Tropic.X.D.negate _ _ _ _ _ q194 q57) q205 :); have q242 := (fun (q37 : ¬Tropic.Cmp q6 q33 q23 q12) => have q214 := (Tropic.X.D.small q6 true q23 true q12 q209
     (Tropic.X.NF.atom q6 q12) q37 :); have q217 := (Tropic.X.D.negate q6 true q23 q209 q216 q214 q215 :); have q231 := (Tropic.X.D.plus _ _ _ _ _ _ q206 (Tropic.X.D.plus _ _ _ _ _ _ q217 q213 q220) q230 :);
     have q237 := (Tropic.X.D.plus q6 true q23 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q127 q128) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q160 q228) q64 (Tropic.X.D.plus _ _ _ _ _ _ q94 q119 q130) q231 q236 :);
     have q239 := (Tropic.X.D.doneNeg q6 true q23 q64 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q50 q45) q237 q56 q238 :); have q240 := (Tropic.Step.sign_zero _ q23 (Tropic.Op.maxX q6 q20 q47) q239 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q67) (Tropic.Step.cmp_link _ _ _ _ q36 q10) q240 :) :); have q243 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q242) q96 :); have q244 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q6 q27 _ q9 q7 _ (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) q2 _ (@Tropic.spot_intro q6 q27 6 q2 9 rfl rfl) q36 q10 (Tropic.Mag.rightMark _ _ _ _ q28)) _ (@Tropic.Mag.plus q6 q27 _ _ (@Tropic.Mag.weak q6 q27 _ q33 q2 _
     (@Tropic.spot_intro q6 q27 6 q2 9 rfl rfl) q23 _ (@Tropic.spot_intro q6 q27 8 q23 9 rfl rfl) (Classical.byContradiction q67) (Tropic.Step.cmp_link _ _ _ _ q36 q10) (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q27 _ q33 q23 _
     (@Tropic.spot_intro q6 q27 8 q23 9 rfl rfl) q12 _ (Tropic.spot_intro q6 q27 2 q12 9 rfl rfl) (Classical.byContradiction q242) q96 (@Tropic.Mag.twoMark q6 _))) :); have q245 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q27 2 q12 9 rfl rfl) _ _ (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@nn z qi1 m p J qi3 d b qi5 y')) q243 _ q244 (@Tropic.checked q6 q27 _ 9 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q245) :)
   have q248 := @Iff.mpr _ (¬Tropic.Cmp q6 q9 q7 q2) (Iff.refl (¬Grow q9 1 q2)) q247
   have q281 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q50 q117
   have q282 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q50 q117) q116
   have q283 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q281 q282
   have q284 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q74
   have q285 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q144 q284
   have q286 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q200 q74
   let q287 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q200 q74
   have q288 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q6) q200 q157 q137 q74 q287 q285 q286
   have q289 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q160 q287
   have q290 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q288 q289
   have q292 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q78
   have q293 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q166 q292
   have q294 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q78
   have q295 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q50 q117 q51 q153 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q78 q78 q53 q293 q294
   have q296 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q199
   have q297 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q6) q103 q199 q116 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q199 q170 q296
   have q298 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q199 q74
   let q299 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q199 q74
   have q300 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q6) q200 q74 q116 q199 q299 q297 q298
   have q301 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q78 q299
   have q302 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q295 q300 q301
   have q311 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q51 q78
   let q312 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q51 q78
   have q313 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q312 q299
   have q314 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q311 q313
   have q326 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q120
   have q327 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q6) q120 q117 q113 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q120 q115 q326
   have q328 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q50 q120
   let q329 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q50 q120
   have q330 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q6) q50 q127 q113 q120 q329 q327 q328
   let q331 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q123 q176
   have q332 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q329 q331
   have q333 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q330 q332
   have q335 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q105 q169
   have q336 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q86 q176
   let q337 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q86 q176
   have q338 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q6) q123 q176 q103 q86 q337 q335 q336
   have q339 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q329 q337
   have q340 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q338 q339
   have q341 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q49 q90 q58
   have q342 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q91 q219
   have q343 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q199 q74 q86 q176 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q137 q137 q72 q342 q219
   have q344 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q312 q299 q329 q337 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q137 q137 q341 q343 q219
   have q364 := Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q6 _ q19 _ q26 _ q88 q89) q93
   have q365 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q120 q128
   have q366 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q6) q120 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q86 q124) q116 q128 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q120 q128) q126 q365
   have q368 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q329 q128
   have q369 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q6) q120 q128 q50 q329 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q329 q128) q328 q368
   have q377 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q117 q137
   have q380 := Tropic.X.D.good _ true q19 false _ _ q212 (Tropic.Op.maxX q6 q11 q47)
   have q382 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q124 q137
   have q383 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q123 q176
   have q384 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q6) q123 q124 q137 q176 q331 q382 q383
   have q385 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q50 q127
   let q386 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q50 q127
   have q387 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q6) q50 q120 q117 q127 q386 q121 q385
   have q388 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q386 q331
   have q389 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q387 q384 q388
   have q398 := fun (q1 : ¬(Scale.Tiny compileScale q2 ∧ Scale.Tiny compileScale q3)) => have q250 := (fun (q35 : ¬Tropic.Cmp q6 q9 q7 q3) => have q249 := (@And.intro (Scale.Tiny compileScale q2) (Scale.Tiny compileScale q3) q248
     (@Iff.mpr _ _ (@Iff.refl _) q35) :); (q1 q249 :) :); have q252 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q250) q10 :); have q255 := (fun (q251 : Tropic.Cmp q6 q33 q3 q2) =>
     have q253 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 6 q2 9 rfl rfl) _ _ (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) q247 (Tropic.Step.cmp_link _ _ _ _ q251 q252) _ (@Tropic.Mag.plus q6 q27 _ _
     (@Tropic.Mag.weak q6 q27 _ q9 q7 _ (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) q3 _ (@Tropic.spot_intro q6 q27 3 q3 9 rfl rfl) (Classical.byContradiction q250) q10 (Tropic.Mag.rightMark _ _ _ _ q28)) _ (@Tropic.Mag.weak q6 q27 _ q33 q3 _
     (@Tropic.spot_intro q6 q27 3 q3 9 rfl rfl) q2 _ (Tropic.spot_intro q6 q27 6 q2 9 rfl rfl) q251 q252 (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q27 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q31 q253) :) :); have q256 := (Tropic.X.D.small q6 false q3 true q2 q50 (Tropic.X.NF.atom q6 q2) q255 :); have q310 := (fun (q257 : Tropic.Cmp q6 q33 q3 q26) => have q264 := (fun
     (q259 : Tropic.Promo q6 false q26 q2) => have q260 := (Tropic.Step.cmp_link _ q33 _ _ (Tropic.Step.promo_cmp _ _ _ _ q259) (Tropic.Step.cmp_link _ _ _ _ q257 q252) :); have q261 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q6 q27 _ q9 q7 _ (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) q3 _ (@Tropic.spot_intro q6 q27 3 q3 9 rfl rfl) (Classical.byContradiction q250) q10 (Tropic.Mag.rightMark _ _ _ _ q28)) _ (@Tropic.Mag.plus q6 q27 _ _
     (@Tropic.Mag.weak q6 q27 _ q33 q3 _ (@Tropic.spot_intro q6 q27 3 q3 9 rfl rfl) q26 _ (@Tropic.spot_intro q6 q27 10 q26 9 rfl rfl) q257 q252 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q27 _ q33 q26 _
     (@Tropic.spot_intro q6 q27 10 q26 9 rfl rfl) q2 _ (Tropic.spot_intro q6 q27 6 q2 9 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q259) (Tropic.Step.cmp_link _ _ _ _ q257 q252) (@Tropic.Mag.twoMark q6 _))) :);
     have q262 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 6 q2 9 rfl rfl) _ _ (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) q247 q260 _ q261 (@Tropic.checked q6 q27 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q31 q262) :) :); have q265 := (Tropic.X.D.lack q6 q26 false q2 q50 (Tropic.X.NF.atom q6 q2) q264 :); have q271 := (fun (q266 : Tropic.Promo q6 true q26 q22) => have q267 := (Tropic.Step.cmp_link _ q33 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q266) (Tropic.Step.cmp_link _ _ _ _ q257 q252) :); have q268 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q27 _ q9 q7 _ (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) q3 _
     (@Tropic.spot_intro q6 q27 3 q3 9 rfl rfl) (Classical.byContradiction q250) q10 (Tropic.Mag.rightMark _ _ _ _ q28)) _ (@Tropic.Mag.plus q6 q27 _ _ (@Tropic.Mag.weak q6 q27 _ q33 q3 _ (@Tropic.spot_intro q6 q27 3 q3 9 rfl rfl) q26 _
     (@Tropic.spot_intro q6 q27 10 q26 9 rfl rfl) q257 q252 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q27 _ q33 q26 _ (@Tropic.spot_intro q6 q27 10 q26 9 rfl rfl) q22 _ (Tropic.spot_intro q6 q27 7 q22 9 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q266) (Tropic.Step.cmp_link _ _ _ _ q257 q252) (@Tropic.Mag.twoMark q6 _))) :); have q269 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 7 q22 9 rfl rfl) _ _
     (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) hx) q267 _ q268 (@Tropic.checked q6 q27 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q269) :) :);
     have q272 := (Tropic.X.D.lack q6 q26 true q22 q103 (Tropic.X.NF.atom q6 q22) q271 :); have q278 := (fun (q273 : Tropic.Promo q6 true q26 q24) => have q274 := (Tropic.Step.cmp_link _ q33 _ _ (Tropic.Step.promo_cmp _ _ _ _ q273)
     (Tropic.Step.cmp_link _ _ _ _ q257 q252) :); have q275 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q27 _ q9 q7 _ (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) q3 _ (@Tropic.spot_intro q6 q27 3 q3 9 rfl rfl)
     (Classical.byContradiction q250) q10 (Tropic.Mag.rightMark _ _ _ _ q28)) _ (@Tropic.Mag.plus q6 q27 _ _ (@Tropic.Mag.weak q6 q27 _ q33 q3 _ (@Tropic.spot_intro q6 q27 3 q3 9 rfl rfl) q26 _
     (@Tropic.spot_intro q6 q27 10 q26 9 rfl rfl) q257 q252 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q27 _ q33 q26 _ (@Tropic.spot_intro q6 q27 10 q26 9 rfl rfl) q24 _ (Tropic.spot_intro q6 q27 9 q24 9 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q273) (Tropic.Step.cmp_link _ _ _ _ q257 q252) (@Tropic.Mag.twoMark q6 _))) :); have q276 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 9 q24 9 rfl rfl) _ _
     (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) hy) q274 _ q275 (@Tropic.checked q6 q27 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q276) :) :);
     have q279 := (Tropic.X.D.lack q6 q26 true q24 q113 (Tropic.X.NF.atom q6 q24) q278 :); have q280 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q272 q105) (Tropic.X.D.negate _ _ _ _ _ q279 q115) q118 :); have q305 := (fun
     (q258 : ¬Tropic.Cmp q6 q33 q26 q12) => have q291 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.negate q6 _ q26 _ _ (@Tropic.X.D.good q6 _ q26 _ q19 _ q179 q180) q186) (@Tropic.X.D.plus q6 _ q26 q216 _ q137
     (@Tropic.X.D.negate q6 _ q26 q209 q216 (@Tropic.X.D.small q6 _ q26 _ q12 q209 (Tropic.X.NF.atom q6 q12) q258) q215) (@Tropic.X.D.good q6 _ q26 _ _ _ q212 (Tropic.Op.maxX q6 q11 q47)) q220) q290 :);
     have q303 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q265 q280 q283) q291 q302 :); have q304 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q303 q88) q89 :);
     (Tropic.Step.cmp_link _ _ _ _ q257 q252 q304 :) :); have q306 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q305) (Tropic.Step.cmp_link _ _ _ _ q257 q252) :); have q307 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q6 q27 _ q9 q7 _ (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) q3 _ (@Tropic.spot_intro q6 q27 3 q3 9 rfl rfl) (Classical.byContradiction q250) q10 (Tropic.Mag.rightMark _ _ _ _ q28)) _ (@Tropic.Mag.plus q6 q27 _ _
     (@Tropic.Mag.weak q6 q27 _ q33 q3 _ (@Tropic.spot_intro q6 q27 3 q3 9 rfl rfl) q26 _ (@Tropic.spot_intro q6 q27 10 q26 9 rfl rfl) q257 q252 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q27 _ q33 q26 _
     (@Tropic.spot_intro q6 q27 10 q26 9 rfl rfl) q12 _ (Tropic.spot_intro q6 q27 2 q12 9 rfl rfl) (Classical.byContradiction q305) (Tropic.Step.cmp_link _ _ _ _ q257 q252) (@Tropic.Mag.twoMark q6 _))) :);
     have q308 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 2 q12 9 rfl rfl) _ _ (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@nn z qi1 m p J qi3 d b qi5 y')) q306 _ q307
     (@Tropic.checked q6 q27 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q308) :) :); have q315 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q256 q53)
     (Tropic.X.D.small _ false _ false _ _ q88 q310) q314 :); have q319 := (fun (q316 : Tropic.Cmp q6 q33 q3 q22) => have q317 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 7 q22 9 rfl rfl) _ _
     (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) hx) (Tropic.Step.cmp_link _ _ _ _ q316 q252) _ (@Tropic.Mag.plus q6 q27 _ _ (@Tropic.Mag.weak q6 q27 _ q9 q7 _ (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) q3 _
     (@Tropic.spot_intro q6 q27 3 q3 9 rfl rfl) (Classical.byContradiction q250) q10 (Tropic.Mag.rightMark _ _ _ _ q28)) _ (@Tropic.Mag.weak q6 q27 _ q33 q3 _ (@Tropic.spot_intro q6 q27 3 q3 9 rfl rfl) q22 _
     (Tropic.spot_intro q6 q27 7 q22 9 rfl rfl) q316 q252 (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q27 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q317) :) :);
     have q320 := (Tropic.X.D.small q6 false q3 false q22 q103 (Tropic.X.NF.atom q6 q22) q319 :); have q324 := (fun (q321 : Tropic.Cmp q6 q33 q3 q24) => have q322 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q27 9 q24 9 rfl rfl) _ _ (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) hy) (Tropic.Step.cmp_link _ _ _ _ q321 q252) _ (@Tropic.Mag.plus q6 q27 _ _ (@Tropic.Mag.weak q6 q27 _ q9 q7 _
     (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) q3 _ (@Tropic.spot_intro q6 q27 3 q3 9 rfl rfl) (Classical.byContradiction q250) q10 (Tropic.Mag.rightMark _ _ _ _ q28)) _ (@Tropic.Mag.weak q6 q27 _ q33 q3 _
     (@Tropic.spot_intro q6 q27 3 q3 9 rfl rfl) q24 _ (Tropic.spot_intro q6 q27 9 q24 9 rfl rfl) q321 q252 (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q27 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q31 q322) :) :); have q325 := (Tropic.X.D.small q6 false q3 false q24 q113 (Tropic.X.NF.atom q6 q24) q324 :); have q348 := (fun (q34 : ¬Tropic.Cmp q6 q33 q3 q19) =>
     have q334 := (Tropic.X.D.plus _ _ _ _ _ _ q325 (@Tropic.X.D.small q6 _ q3 _ q19 _ q179 q34) q333 :); have q345 := (Tropic.X.D.plus q6 false q3 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q312 q299) (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q6) q329 q337) q137 q315 (Tropic.X.D.plus _ _ _ _ _ _ q320 q334 q340) q344 :); have q346 := (Tropic.X.D.donePos _ _ _ _ q345 (Tropic.X.NF.atom q6 q3) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q250) q10 q346 :) :); have q350 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q348) q252 :); have q355 := (fun (q349 : Tropic.Promo q6 false q19 q2) =>
     have q351 := (Tropic.Step.cmp_link _ q33 _ _ (Tropic.Step.promo_cmp _ _ _ _ q349) q350 :); have q352 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q27 _ q9 q7 _ (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) q3 _
     (@Tropic.spot_intro q6 q27 3 q3 9 rfl rfl) (Classical.byContradiction q250) q10 (Tropic.Mag.rightMark _ _ _ _ q28)) _ (@Tropic.Mag.plus q6 q27 _ _ (@Tropic.Mag.weak q6 q27 _ q33 q3 _ (@Tropic.spot_intro q6 q27 3 q3 9 rfl rfl) q19 _
     (@Tropic.spot_intro q6 q27 4 q19 9 rfl rfl) (Classical.byContradiction q348) q252 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q27 _ q33 q19 _ (@Tropic.spot_intro q6 q27 4 q19 9 rfl rfl) q2 _
     (Tropic.spot_intro q6 q27 6 q2 9 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q349) q350 (@Tropic.Mag.twoMark q6 _))) :); have q353 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 6 q2 9 rfl rfl) _ _
     (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) q247 q351 _ q352 (@Tropic.checked q6 q27 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q353) :) :); have q356 := (Tropic.X.D.lack q6 q19 false q2 q50
     (Tropic.X.NF.atom q6 q2) q355 :); have q362 := (fun (q357 : Tropic.Promo q6 true q19 q22) => have q358 := (Tropic.Step.cmp_link _ q33 _ _ (Tropic.Step.promo_cmp _ _ _ _ q357) q350 :); have q359 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q6 q27 _ q9 q7 _ (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) q3 _ (@Tropic.spot_intro q6 q27 3 q3 9 rfl rfl) (Classical.byContradiction q250) q10 (Tropic.Mag.rightMark _ _ _ _ q28)) _ (@Tropic.Mag.plus q6 q27 _ _
     (@Tropic.Mag.weak q6 q27 _ q33 q3 _ (@Tropic.spot_intro q6 q27 3 q3 9 rfl rfl) q19 _ (@Tropic.spot_intro q6 q27 4 q19 9 rfl rfl) (Classical.byContradiction q348) q252 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q27 _ q33 q19 _
     (@Tropic.spot_intro q6 q27 4 q19 9 rfl rfl) q22 _ (Tropic.spot_intro q6 q27 7 q22 9 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q357) q350 (@Tropic.Mag.twoMark q6 _))) :); have q360 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q27 7 q22 9 rfl rfl) _ _ (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) hx) q358 _ q359 (@Tropic.checked q6 q27 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q31 q360) :) :); have q363 := (Tropic.X.D.lack q6 q19 true q22 q103 (Tropic.X.NF.atom q6 q22) q362 :); have q367 := (Tropic.X.D.plus _ _ _ _ _ _ q364 (Tropic.X.D.negate _ _ _ _ _ q363 q105) q366 :);
     have q375 := (fun (q370 : Tropic.Promo q6 true q19 q24) => have q371 := (Tropic.Step.cmp_link _ q33 _ _ (Tropic.Step.promo_cmp _ _ _ _ q370) q350 :); have q372 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q27 _ q9 q7 _
     (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) q3 _ (@Tropic.spot_intro q6 q27 3 q3 9 rfl rfl) (Classical.byContradiction q250) q10 (Tropic.Mag.rightMark _ _ _ _ q28)) _ (@Tropic.Mag.plus q6 q27 _ _ (@Tropic.Mag.weak q6 q27 _ q33 q3 _
     (@Tropic.spot_intro q6 q27 3 q3 9 rfl rfl) q19 _ (@Tropic.spot_intro q6 q27 4 q19 9 rfl rfl) (Classical.byContradiction q348) q252 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q27 _ q33 q19 _
     (@Tropic.spot_intro q6 q27 4 q19 9 rfl rfl) q24 _ (Tropic.spot_intro q6 q27 9 q24 9 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q370) q350 (@Tropic.Mag.twoMark q6 _))) :); have q373 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q27 9 q24 9 rfl rfl) _ _ (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) hy) q371 _ q372 (@Tropic.checked q6 q27 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q31 q373) :) :); have q376 := (Tropic.X.D.lack q6 q19 true q24 q113 (Tropic.X.NF.atom q6 q24) q375 :); have q393 := (fun (q32 : ¬Tropic.Cmp q6 q33 q19 q12) =>
     have q378 := (Tropic.X.D.small q6 true q19 true q12 q209 (Tropic.X.NF.atom q6 q12) q32 :); have q379 := (Tropic.X.D.negate q6 true q19 q209 q216 q378 q215 :); have q381 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q376 q115) (Tropic.X.D.plus _ _ _ _ _ _ q379 q380 q220) q377 :); have q390 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q356 q367 q369) q381 q389 :); have q391 := (Tropic.Step.sign_zero _ _
     (Tropic.X.D.donePos _ _ _ _ q390 q179) q180 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q348) q252 q391 :) :); have q394 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q393) q350 :);
     have q395 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q27 _ q9 q7 _ (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) q3 _ (@Tropic.spot_intro q6 q27 3 q3 9 rfl rfl) (Classical.byContradiction q250) q10
     (Tropic.Mag.rightMark _ _ _ _ q28)) _ (@Tropic.Mag.plus q6 q27 _ _ (@Tropic.Mag.weak q6 q27 _ q33 q3 _ (@Tropic.spot_intro q6 q27 3 q3 9 rfl rfl) q19 _ (@Tropic.spot_intro q6 q27 4 q19 9 rfl rfl) (Classical.byContradiction q348) q252
     (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q27 _ q33 q19 _ (@Tropic.spot_intro q6 q27 4 q19 9 rfl rfl) q12 _ (Tropic.spot_intro q6 q27 2 q12 9 rfl rfl) (Classical.byContradiction q393) q350 (@Tropic.Mag.twoMark q6 _))) :);
     have q396 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 2 q12 9 rfl rfl) _ _ (Tropic.spot_intro q6 q27 0 q7 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@nn z qi1 m p J qi3 d b qi5 y')) q394 _ q395
     (@Tropic.checked q6 q27 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q396) :)
   exact Classical.byContradiction q398)

theorem Crisp.inf (hx : b.Crisp x) (hw : b.Crisp w) :
    b.Crisp (x ⊓ w) := (b.lattice.crisp hx hw).1

theorem Crisp.sup (hx : b.Crisp x) (hw : b.Crisp w) :
    b.Crisp (x ⊔ w) := (b.lattice.crisp hx hw).2

theorem Tight.inf (hx : b.Tight x) (hw : b.Tight w) : b.Tight (x ⊓ w) :=
  ⟨le_inf hx.1 hw.1,inf_le_left.trans hx.2.1,hx.2.2.inf hw.2.2⟩

theorem Tight.sup (hx : b.Tight x) (hw : b.Tight w) : b.Tight (x ⊔ w) :=
  ⟨hx.1.trans le_sup_left,sup_le hx.2.1 hw.2.1,hx.2.2.sup hw.2.2⟩

theorem Tight.bounded (hx : b.Tight x) : compileScale.Mod (b.level x).val := by
  have u := hx.2.2.holds (y := b.s.pow I) (hx.1.1.trans x.le)
  have v := b.tight_n.2.2.holds (y := x) (x.le.trans hx.2.1.2)
  rw [level_s] at u
  rw [level_n] at v
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := Scale.R.val (level b x)
   have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 5) q6) (@Iff.refl _) q3
   let q8 := Scale.v compileScale
   have q9 := Tropic.Step.cmp_link q5 q8 (Ej 5) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
   let q10 : (Hy ℝ) := hnatCast (hcard I)
   let q11 := Scale.R.val (Scale.res z.G q10)
   let q12 := q10 - q11
   let q13 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q2
   let q14 := max q13 0
   let q15 := Tropic.Op.sub q5 q14 q13
   let q16 := q2 - q11
   let q17 := max q16 0
   let q18 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => q12) fun h => q15)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q10)
     fun h => Ej 5) (Tropic.fork q5 6 (fun h => q14) fun h => q17)) }
   have q19 := Tropic.X.G.upper _ _ _ (XRTrop.val z.G (level b x)) rfl
   let q20 := Tropic.Mag.join q5 q8 (Scale.v z.G)
   have q21 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q20)
   have q23 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9 1))))) 9 rfl rfl
   let q32 := Tropic.Step.two q5
   let q34 := Tropic.Mag.join q5 (Ej 0) q8
   have q35 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q34)
   have q36 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 5 (Ej 5) 9 rfl rfl) _ _ (Tropic.spot_intro q5 q18 0 q6 9 rfl rfl) (And.right (EjS_cmp 5)) (Tropic.Step.cmp_z _ _ _ _ q7) q35
   have q37 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9 5))))) 9 rfl rfl
   have q38 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q18 5 (Ej 5) 9 rfl rfl) q7 q9 _ q36 q37
   let q46 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   let q47 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q46
   let q49 := Tropic.Step.zero q5
   let q50 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q51 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q52 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q50
   let q53 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q50
   have q54 := Tropic.X.NF.sub q5 q49 q2 q13 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q52 q53 (Tropic.Op.subRow q5 q49 q2) rfl (Tropic.X.NF.atom q5 q2) q51
   have q55 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q56 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q47
   have q57 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q55 q56
   have q58 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q14 q13) (Tropic.X.NF.atom q5 q14) q54 q57
   have q59 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q60 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
   let q61 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q46
   have q62 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q52 q47 q53 q61 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q55 q59 q60
   have q64 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q53
   have q65 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q5) q53 q61 q47 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q53 q59 q64
   let q66 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q53 q61
   have q70 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q47
   have q71 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) _ (Tropic.Op.subRow q5 q14 q49) (Tropic.X.NF.atom q5 q14) rfl q70
   have q75 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q84 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   let q85 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q84
   have q87 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q88 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q84
   have q89 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) q61 q88
   have q91 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q52
   let q92 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q93 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q92 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q94 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q93 q91
   have q95 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q2 q11) (Tropic.X.NF.atom q5 q2) (Tropic.X.NF.atom q5 q11) q94
   have q96 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q85
   have q97 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q98 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q92
   have q99 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q53 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q92) q52 q98 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q51 q97 q60
   have q100 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q99 q96
   have q101 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q17 q16) (Tropic.X.NF.atom q5 q17) q95 q100
   have q102 := Tropic.X.D.good _ true q15 false _ _ q101 (Tropic.Op.maxX q5 q16 q49)
   let q109 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   let q110 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q109
   have q112 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q109 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q113 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q110
   have q114 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q93 q113
   have q115 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q10 q11) (Tropic.X.NF.atom q5 q10) (Tropic.X.NF.atom q5 q11) q114
   have q117 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q109 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q118 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q98
   have q119 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q5) q98 q110 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q109) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q98 q117 q118
   have q121 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q53 q85
   have q122 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q97 q64
   have q123 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q122 q121
   have q124 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q125 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q61
   have q126 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q5) q88 q61 q85 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q61 q124 q125
   have q127 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q53 q61
   have q128 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q5) q53 q85 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q88 q61) q61 q66 q126 q127
   have q130 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q51 q75 q60
   have q142 := fun (q1 : ¬Scale.Mod compileScale q2) => have q22 := (Tropic.Mag.weak q5 q18 q20 (Scale.v z.G) q2 (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q5 q18 1 q2 9 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 9 0))
     (Tropic.spot_intro q5 q18 0 q6 9 rfl rfl) q19 (Tropic.Step.cmp_z q5 q8 q2 q6 q1) q21 :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q6 9 rfl rfl) _ _
     (Tropic.spot_intro q5 q18 1 q2 9 rfl rfl) q1 q9 _ q22 q23 :); have q27 := (fun (q25 : ¬Tropic.Cmp q5 (Scale.v z.G) q10 q6) => have q26 := (Tropic.Mag.joinOut _ _ _ _ q24 (@Tropic.Mag.forceOut q5 q18 q20 _ q6 _
     (Tropic.spot_intro q5 q18 0 q6 9 rfl rfl) q10 _ (@Tropic.spot_intro q5 q18 4 q10 9 rfl rfl) q25 q9 _ (@Tropic.Mag.weak q5 q18 q20 q8 q10 _ (@Tropic.spot_intro q5 q18 4 q10 9 rfl rfl) q6 _ (Tropic.spot_intro q5 q18 0 q6 9 rfl rfl)
     (@Scale.small_mod _ I qi3) (@Tropic.Step.cmp_z q5 _ q10 q6 q25) (@Tropic.Mag.leftMark q5 q20 q8 _ (Tropic.Mag.rootMark q5 q20))) (@Tropic.checked q5 q18 _ 9 rfl rfl)) :); (Tropic.Mag.finish _ _ q26 :) :);
     have q28 := (Tropic.Op.impApp _ _ (@Scale.res_approx z.G q10) (Classical.byContradiction q27) :); have q29 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.G) q6 q12) (@Iff.refl _) q28 :); have q45 := (fun (q33 : Tropic.Cmp q5 q32 q2 q14) =>
     have q39 := (Tropic.Step.cmp_link _ _ _ _ q33 (Tropic.Step.cmp_z q5 q8 q2 q6 q1) :); have q40 := (Tropic.Mag.strong _ _ q34 _ _ _ (Tropic.spot_intro q5 q18 6 q14 9 rfl rfl) _ _ (Tropic.spot_intro q5 q18 0 q6 9 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) u) q39 :); have q41 := (Tropic.Mag.weak q5 q18 q34 q32 q2 (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q5 q18 1 q2 9 rfl rfl) q14 (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.spot_intro q5 q18 6 q14 9 rfl rfl) q33
     (Tropic.Step.cmp_z q5 q8 q2 q6 q1) (Tropic.Mag.twoMark q5 q34) :); have q42 := (Tropic.Mag.plus q5 q18 q34 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6)))) q40 (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) q41 :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q6 9 rfl rfl) _ _
     (Tropic.spot_intro q5 q18 1 q2 9 rfl rfl) q1 q9 _ q42 (@Tropic.checked q5 q18 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q38 q43) :) :); have q48 := (Tropic.X.D.small q5 false q2 false q14 q47
     (Tropic.X.NF.atom q5 q14) q45 :); have q69 := (fun (q31 : ¬Tropic.Cmp q5 q32 q2 q15) => have q63 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q58 q31) q62 :);
     have q67 := (Tropic.X.D.plus q5 false q2 q47 q66 q53 q48 q63 q65 :); have q68 := (Tropic.X.D.doneNeg _ _ _ _ _ q67 (Tropic.X.NF.atom q5 q2) q51 :); (Tropic.Step.cmp_z q5 q8 q2 q6 q1 q68 :) :); have q72 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q69) (Tropic.Step.cmp_z q5 q8 q2 q6 q1) :); have q73 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 q14 q49) true (Tropic.Op.maxComp q5 q13 q49 q72) :); have q74 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.good _ _ q14 _ _ _ q71 q73) q59 :); have q76 := (Tropic.X.D.doneNeg q5 true q14 q61 q47 q74 (Tropic.X.NF.atom q5 q14) q75 :); have q77 := (Tropic.X.D.good _ _ q15 _ _ q47 (Tropic.X.NF.atom q5 q14) q76 :); have q83 := (fun
     (q78 : Tropic.Cmp q5 q32 q15 q17) => have q79 := (Tropic.Mag.strong _ _ q34 _ _ _ (Tropic.spot_intro q5 q18 7 q17 9 rfl rfl) _ _ (Tropic.spot_intro q5 q18 0 q6 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) v)
     (Tropic.Step.cmp_link _ _ _ _ q78 q72) :); have q80 := (Tropic.Mag.plus _ _ _ _ q79 _ (@Tropic.Mag.plus q5 q18 q34 _ (@Tropic.Mag.weak q5 q18 q34 q32 q2 _ (Tropic.spot_intro q5 q18 1 q2 9 rfl rfl) q15 _
     (@Tropic.spot_intro q5 q18 3 q15 9 rfl rfl) (Classical.byContradiction q69) (Tropic.Step.cmp_z q5 q8 q2 q6 q1) (Tropic.Mag.twoMark q5 q34)) _ (@Tropic.Mag.weak q5 q18 q34 q32 q15 _ (@Tropic.spot_intro q5 q18 3 q15 9 rfl rfl) q17 _
     (Tropic.spot_intro q5 q18 7 q17 9 rfl rfl) q78 q72 (Tropic.Mag.twoMark q5 q34))) :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q2 9 rfl rfl) q1 q9 _ q80
     (@Tropic.checked q5 q18 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q38 q81) :) :); have q86 := (Tropic.X.D.small q5 true q15 true q17 q85 (Tropic.X.NF.atom q5 q17) q83 :);
     have q90 := (Tropic.X.D.plus q5 true q15 q61 q88 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q88 q61) (Tropic.X.D.negate _ _ _ _ _ q77 q59) (Tropic.X.D.negate q5 true q15 q85 q88 q86 q87) q89 :); have q108 := (fun
     (q103 : Tropic.Cmp q5 q32 q15 q10) => have q104 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 4 q10 9 rfl rfl) _ _ (Tropic.spot_intro q5 q18 0 q6 9 rfl rfl) (@Scale.small_mod _ _ qi3)
     (Tropic.Step.cmp_link _ _ _ _ q103 q72) q35 :); have q105 := (Tropic.Mag.plus _ _ _ _ q104 _ (@Tropic.Mag.plus q5 q18 q34 _ (@Tropic.Mag.weak q5 q18 q34 q32 q2 _ (Tropic.spot_intro q5 q18 1 q2 9 rfl rfl) q15 _
     (@Tropic.spot_intro q5 q18 3 q15 9 rfl rfl) (Classical.byContradiction q69) (Tropic.Step.cmp_z q5 q8 q2 q6 q1) (Tropic.Mag.twoMark q5 q34)) _ (@Tropic.Mag.weak q5 q18 q34 q32 q15 _ (@Tropic.spot_intro q5 q18 3 q15 9 rfl rfl) q10 _
     (Tropic.spot_intro q5 q18 4 q10 9 rfl rfl) q103 q72 (Tropic.Mag.twoMark q5 q34))) :); have q106 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q2 9 rfl rfl) q1 q9 _ q105
     (@Tropic.checked q5 q18 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q38 q106) :) :); have q111 := (Tropic.X.D.small q5 true q15 true q10 q110 (Tropic.X.NF.atom q5 q10) q108 :); have q134 := (fun
     (q30 : ¬Tropic.Promo q5 false q15 q12) => have q116 := (Tropic.X.D.lack q5 q15 false q12 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q98 q110) q115 q30 :); have q120 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q111 q112) q116 q119 :); have q129 := (Tropic.X.D.plus _ _ _ _ _ _ q90 (Tropic.X.D.plus _ _ _ _ _ _ q102 q120 q123) q128 :); have q131 := (Tropic.X.D.doneNeg q5 true q15 q66 (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q5) q52 q47) q129 q58 q130 :); have q132 := (Tropic.Step.sign_zero _ q15 (Tropic.Op.maxX q5 q13 q49) q131 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q69)
     (Tropic.Step.cmp_z q5 q8 q2 q6 q1) q132 :) :); have q135 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q134) :); have q136 := (Tropic.Mag.strong _ _ q20 _ _ _ (Tropic.spot_intro q5 q18 0 q6 9 rfl rfl) _ _
     (Tropic.spot_intro q5 q18 1 q2 9 rfl rfl) q1 q9 :); have q137 := (Tropic.Mag.weak q5 q18 q20 q32 q2 (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q5 q18 1 q2 9 rfl rfl) q15 (Tropic.Pack.spot (Nat.pow 9 3))
     (Tropic.spot_intro q5 q18 3 q15 9 rfl rfl) (Classical.byContradiction q69) (Tropic.Step.cmp_z q5 q8 q2 q6 q1) (Tropic.Mag.twoMark q5 q20) :); have q138 := (Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q5 q18 3 q15 9 rfl rfl) _ _
     (Tropic.spot_intro q5 q18 2 q12 9 rfl rfl) q135 q72 (Tropic.Mag.twoMark q5 q20) :); have q139 := (Tropic.Mag.plus q5 q18 q20 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) q137
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) q138 :); have q140 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 2 q12 9 rfl rfl) _ _
     (Tropic.spot_intro q5 q18 0 q6 9 rfl rfl) q29 (Tropic.Step.cmp_link _ q32 _ _ q135 q72) _ (Tropic.Mag.plus _ _ _ _ q136 _ q139) (@Tropic.checked q5 q18 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q24 q140) :)
   exact Classical.byContradiction q142)

theorem Tight.same (hx : b.Tight x) :
    (b.length x).val =ₐ[compileScale.v] (b.level x).val := by
  unfold length; (set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1 qi2 qi3
                  let q2 := Scale.R.val (level b x)
                  let q3 := Scale.R.val (Scale.res compileScale q2)
                  have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                  let q7 := q3 - q2
                  let q8 := q2 - q3
                  let q9 := Tropic.Step.one q6
                  let q10 : (Tropic.Basis q6) := { base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q9) (Tropic.fork q6 2 (fun h => q7) (Tropic.fork q6 3 (fun h => q2) fun h => q3)) }
                  have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 2 q7 9 rfl rfl) _ _ (Tropic.spot_intro q6 q10 3 q2 9 rfl rfl) _ _ (Tropic.spot_intro q6 q10 4 q3 9 rfl rfl) (Tropic.Op.subRow q6 q3 q2)
                  have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q6 q10 4 q3 9 rfl rfl) _ _ (Tropic.spot_intro q6 q10 3 q2 9 rfl rfl) (Tropic.Op.subRow q6 q2 q3)
                  have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ (Tropic.Lin.rzNeg _ _ _ q12)
                  have q18 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 50 rfl)
                  have q19 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 5) (Ej 50) q9) (@Iff.refl _) q18
                  have q20 := Tropic.Step.cmp_link q6 (Scale.v z.G) (Ej 50) q9 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q19)
                  have q25 := Scale.res_approx (@bounded _ qi1 _ _ _ qi2 _ _ _ qi3 hx)
                  have q26 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v compileScale) q9 q8) (@Iff.refl _) q25
                  have q29 := Tropic.checked q6 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))))) 9 rfl rfl
                  have q31 := fun (q1 : ¬AlmostEq (Scale.v compileScale) q3 q2) => have q17 := (fun (q16 : ¬Tropic.Cmp q6 (Scale.v compileScale) q9 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q16) :); have q21 := (Tropic.Step.cmp_link _ _ _ _
                    (Classical.byContradiction q17) q20 :); have q23 := (fun (q4 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q7 q8) => have q14 := (Tropic.Lin.ofSmall q6 q10 false q7 false q8 (Tropic.Pack.spot (Nat.pow 9 0))
                    (Tropic.spot_intro q6 q10 0 q8 9 rfl rfl) q4 :); have q15 := (@Tropic.Lin.plus.{0} q6 q10 false q7 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
                    (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 4)))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))))) (Tropic.Lin.ofZero _ _ false q7 _ q13) (Tropic.Pack.spot (Nat.pow 9 0)) q14 :); (Tropic.Lin.finish q6 q10 false q7 true (Tropic.Pack.spot (Nat.pow 9 2))
                    (@Tropic.spot_intro q6 _ 2 q7 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 9 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))))
                    (Tropic.Pack.spot (Nat.pow 9 0))) q15 0 (@Tropic.checked q6 q10 _ 9 rfl rfl) q21 :) :); have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q21 :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _
                    (Tropic.spot_intro q6 q10 1 q9 9 rfl rfl) _ _ (Tropic.spot_intro q6 q10 2 q7 9 rfl rfl) (Classical.byContradiction q17) q20 (Tropic.Mag.rootMark q6 (Scale.v compileScale)) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _
                    (Tropic.spot_intro q6 q10 2 q7 9 rfl rfl) _ _ (Tropic.spot_intro q6 q10 0 q8 9 rfl rfl) (Classical.byContradiction q23) q21 (Tropic.Mag.twoMark q6 (Scale.v compileScale)) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _
                    (Tropic.spot_intro q6 q10 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q6 q10 1 q9 9 rfl rfl) q26 q24 _ (Tropic.Mag.plus _ _ _ _ q27 _ q28) q29 :); (Tropic.Mag.finish _ _ q30 :)
                  exact Classical.byContradiction q31)

theorem Tight.mono (hx : b.Tight x) (hw : b.Tight w) (le : x ≤ w) :
    b.length x ≤ b.length w := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   have q2 := Input.instLightGMarks z
   have q3 := LE.le.trans (And.left le) (@Sector.le z.G (Input.sig z) m.C (pow p.V I) w)
   have q4 := @Crisp.holds _ qi1 _ _ _ qi2 _ qi3 _ _ (And.right (And.right hw)) _ q3
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Scale.v compileScale
   let q8 := Tropic.Step.one q6
   let q9 := Scale.R.val (level b x)
   let q10 := Scale.R.val (level b w)
   let q11 := q9 - q10
   let q12 := max q11 0
   have q13 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 q12) (@Iff.refl _) q4
   let q15 := Scale.R.val (length b x)
   let q16 := Scale.R.val (length b w)
   let q17 := Tropic.Op.sub q6 q15 q16
   let q18 := q15 - q9
   let q19 : (Tropic.Basis q6) := { base := 21, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q12) fun h => q8) (Tropic.fork q6 2 (fun h => q17) (Tropic.fork q6 3 (fun h => q16) fun h => q15))) (Tropic.fork q6 7
     (Tropic.fork q6 5 (fun h => q18) (Tropic.fork q6 6 (fun h => q9) fun h => q16 - q10)) (Tropic.fork q6 8 (fun h => q10) (Tropic.fork q6 9 (fun h => q11) fun h => Tropic.Op.sub q6 q12 q11))) }
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q19 2 q17 21 rfl rfl) _ _ (Tropic.spot_intro q6 q19 3 q16 21 rfl rfl) _ _ (Tropic.spot_intro q6 q19 4 q15 21 rfl rfl) (Tropic.Op.subRow q6 q15 q16)
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q19 5 q18 21 rfl rfl) _ _ (Tropic.spot_intro q6 q19 6 q9 21 rfl rfl) _ _ (Tropic.spot_intro q6 q19 4 q15 21 rfl rfl) (Tropic.Op.subRow q6 q15 q9)
   have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ q21
   have q23 := Tropic.Lin.radd q6 q19 q11 (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.spot_intro q6 q19 9 q11 21 rfl rfl) q10 (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.spot_intro q6 q19 8 q10 21 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 21 6))
     (Tropic.spot_intro q6 q19 6 q9 21 rfl rfl) (Tropic.Op.subRow q6 q9 q10)
   have q24 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 10 _ 21 rfl rfl) q11 _ (Tropic.spot_intro q6 q19 9 q11 21 rfl rfl) q12 _ (@Tropic.spot_intro q6 q19 0 q12 21 rfl rfl)
     (@Tropic.Op.subRow q6 q12 q11))
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 7 _ 21 rfl rfl) q10 _ (@Tropic.spot_intro q6 q19 8 q10 21 rfl rfl) q16 _ (Tropic.spot_intro q6 q19 3 q16 21 rfl rfl)
     (@Tropic.Op.subRow q6 q16 q10))) _ (Tropic.Lin.rzPlus _ _ _ q23 _ q24)
   have q26 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q25)
   let q32 := Tropic.Step.two q6
   have q35 := @Scale.R.gap compileScale (length b x) (length b w)
   have q44 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 50 rfl)
   have q45 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 5) (Ej 50) q8) (@Iff.refl _) q44
   have q46 := Tropic.Step.cmp_link q6 (Scale.v z.G) (Ej 50) q8 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q45)
   have q49 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 q18) (@Iff.refl _) (@same _ qi1 _ _ _ qi2 _ _ _ qi3 hx)
   have q50 := Tropic.checked q6 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) 21 rfl rfl
   have q55 := Tropic.spot_intro q6 q19 7 (q16 - q10) 21 rfl rfl
   have q62 := Tropic.spot_intro q6 q19 10 (Tropic.Op.sub q6 q12 q11) 21 rfl rfl
   have q63 := Tropic.Lin.ofGood _ _ true q17 false _ _ q62 (Tropic.Op.maxX q6 q11 (Tropic.Step.zero q6))
   have q73 := Tropic.checked q6 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) 21 rfl rfl
   have q75 := fun (q1 : ¬length b x ≤ length b w) => have q31 := (fun (q28 : Tropic.Good q6 false false q17) => have q29 := (@Iff.mpr _ (Tropic.Good q6 true true q17) (Tropic.Op.leSub q6 q15 q16) (Tropic.Step.of_zero _ _ true q28) :);
     have q30 := (Iff.mpr (@RTrop.le compileScale (length b x) (length b w)) q29 :); (q1 q30 :) :); have q40 := (fun (q36 : q15 = q16) => have q37 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q15 q16) q36) :);
     have q38 := (@Iff.mpr _ (Tropic.Good q6 true true q17) (Tropic.Op.leSub q6 q15 q16) q37 :); have q39 := (Iff.mpr (@RTrop.le compileScale (length b x) (length b w)) q38 :); (q1 q39 :) :); have q41 := (Tropic.Op.impApp _ _ q35 (Iff.mpr
     (Iff.refl (¬q15 = q16)) q40) :); have q43 := (fun (q34 : ¬Tropic.Cmp q6 q7 q8 q17) => @Iff.mp _ (¬¬Grow q7 1 (q15 - q16)) (@Iff.refl _) q41 (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q19 1 q8 21 rfl rfl) _ _ (Tropic.spot_intro q6 q19 2 q17 21 rfl rfl) (Classical.byContradiction q43) q46 (Tropic.Mag.rootMark q6 q7) :); have q52 := (fun (q27 : Tropic.Promo q6 true q17 q18) =>
     have q33 := (Tropic.Step.cmp_link _ q32 _ _ (Tropic.Step.promo_cmp _ _ _ _ q27) q31 :); have q48 := (Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q6 q19 2 q17 21 rfl rfl) _ _ (Tropic.spot_intro q6 q19 5 q18 21 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q27) q31 (Tropic.Mag.twoMark q6 q7) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 5 q18 21 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q8 21 rfl rfl) q49 q33 _
     (Tropic.Mag.plus _ _ _ _ q47 _ q48) q50 :); (Tropic.Mag.finish _ _ q51 :) :); have q53 := (Tropic.Lin.ofNotPromo q6 q19 q17 true q18 (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.spot_intro q6 q19 5 q18 21 rfl rfl) q52 :);
     have q54 := (Tropic.Lin.plus _ _ _ _ _ q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) q53 :); have q59 := (fun (q56 : Tropic.Promo q6 false q17 (q16 - q10)) => have q57 := (Tropic.Step.cmp_link _ q32 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q56) q31 :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ q55 _ _ (Tropic.spot_intro q6 q19 1 q8 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@same z qi1 m p I qi2 d b w qi3 hw)) q57 _
     (@Tropic.Mag.plus q6 q19 q7 _ q47 _ (@Tropic.Mag.weak q6 q19 q7 q32 q17 _ (Tropic.spot_intro q6 q19 2 q17 21 rfl rfl) _ _ q55 (Tropic.Step.promo_cmp _ _ _ _ q56) q31 (Tropic.Mag.twoMark q6 q7)))
     (@Tropic.checked q6 q19 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :) :); have q60 := (Tropic.Lin.ofNotPromo q6 q19 q17 false (q16 - q10) (Tropic.Pack.spot (Nat.pow 21 7)) q55 q59 :); have q68 := (fun
     (q66 : Tropic.Good q6 true true q17) => have q67 := (Iff.mpr (@RTrop.le compileScale (length b x) (length b w)) (@Iff.mpr _ _ (Tropic.Op.leSub q6 q15 q16) q66) :); (q1 q67 :) :); have q70 := (fun
     (q14 : ¬Tropic.Promo q6 true q17 q12) => have q61 := (Tropic.Lin.ofNotPromo q6 q19 q17 true q12 (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.spot_intro q6 q19 0 q12 21 rfl rfl) q14 :); have q64 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q61 (Tropic.Pack.spot (Nat.pow 21 10)) q63 :); have q65 := (Tropic.Lin.plus q6 q19 true q17 (Tropic.Pack.spot (Nat.pow 21 7)) q60 (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.spot (Nat.pow 21 10))) q64 :); (Tropic.Lin.finish q6 q19 true q17 true (Tropic.Pack.spot (Nat.pow 21 2)) (@Tropic.spot_intro q6 _ 2 q17 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))))))))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.spot (Nat.pow 21 10)))))
     (Tropic.Lin.plus _ _ _ _ _ q54 _ q65) 0 (@Tropic.checked q6 q19 _ 21 rfl rfl) q68 :) :); have q71 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q70) :); have q72 := (Tropic.Mag.weak _ _ _ q32 _ _
     (Tropic.spot_intro q6 q19 2 q17 21 rfl rfl) _ _ (Tropic.spot_intro q6 q19 0 q12 21 rfl rfl) q71 q31 (Tropic.Mag.twoMark q6 q7) :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q12 21 rfl rfl) _ _
     (Tropic.spot_intro q6 q19 1 q8 21 rfl rfl) q13 (Tropic.Step.cmp_link _ q32 _ _ q71 q31) _ (Tropic.Mag.plus _ _ _ _ q47 _ q72) q73 :); (Tropic.Mag.finish _ _ q74 :)
   exact Classical.byContradiction q75)

set_option maxHeartbeats 4000000 in
/-- Exchange within tight stratum conserves length. -/
theorem Exchange.add (e : b.Exchange x x' y y')
    (hx : b.Tight x) (hy : b.Tight y) (hx' : b.Tight x') (hy' : b.Tight y') :
    b.length x' + b.length y' = b.length x + b.length y := by
  have a := e.balance
  have k : ((b.level x' + b.level y') - (b.level x + b.level y)).val =ₐ[compileScale.v] 0 := by
    have cx := hx.2.2
    have cy := hy.2.2
    unfold Crisp at cx cy
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 qi5
     let q2 := Scale.v compileScale
     let q3 := level b x'
     let q4 := level b y'
     let q5 := level b x + level b y
     let q6 := Scale.R.val (q3 + q4 - q5)
     have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
     let q10 := Tropic.Step.two q9
     let q11 := Scale.R.val (q3 + q4)
     let q12 := Scale.R.val q5
     let q13 := q11 - q12
     let q14 := Scale.R.val (slack b y')
     let q15 := 0 - q14
     let q16 := max q15 0
     let q18 := Tropic.Step.one q9
     let q19 := q6 - 0
     have q21 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
     have q22 := @Iff.mp _ (¬Tropic.Cmp q9 (Ej 0) (Ej 5) q18) (@Iff.refl _) q21
     have q23 := Tropic.Step.cmp_link q9 q2 (Ej 5) q18 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q22)
     let q24 := Scale.R.val q3 + Scale.R.val q4
     let q25 := Scale.R.val (level b x) + Scale.R.val (level b y)
     let q26 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val q3) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
     let q27 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q26
     let q28 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val q4) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
     let q29 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q28
     let q30 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q27 q29
     have q31 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q27 q29
     have q32 := Tropic.X.NF.add q9 (Scale.R.val q3) (Scale.R.val q4) q24 q27 q29 q30 (@Eq.refl (Hy ℝ) q24) (Tropic.X.NF.atom q9 (Scale.R.val q3)) (Tropic.X.NF.atom q9 (Scale.R.val q4)) q31
     let q33 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val (level b x)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
     let q34 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q33
     let q35 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val (level b y)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
     let q36 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q35
     let q37 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q34 q36
     have q38 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q34 q36
     have q39 := Tropic.X.NF.add q9 (Scale.R.val (level b x)) (Scale.R.val (level b y)) q25 q34 q36 q37 (@Eq.refl (Hy ℝ) q25) (Tropic.X.NF.atom q9 (Scale.R.val (level b x))) (Tropic.X.NF.atom q9 (Scale.R.val (level b y))) q38
     have q40 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q41 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q27
     have q42 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q40 q41
     have q43 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q44 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q29
     have q45 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q43 q44
     have q46 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q42 q45 q31
     let q47 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q27 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q33)) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9)
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q35) q29)
     have q48 := Tropic.X.NF.sub q9 q24 q25 q13 q30 q37 q47 (Tropic.Op.subRow q9 q24 q25) q32 q39 q46
     have q49 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q50 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q34
     have q51 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q49 q50
     have q52 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q53 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q36
     have q54 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q52 q53
     have q55 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q51 q54 q38
     have q56 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q25 q24) q39 q32 q55
     have q57 := @Iff.mp (q12 ≤ q11) (Tropic.Good q9 true true (Tropic.Op.sub q9 q25 q24)) (Tropic.Op.leSub q9 q25 q24) (@Iff.mp _ _ (@RTrop.le _ q5 _) (@And.left _ _ a))
     have q58 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9))
     have q59 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q60 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q49 q59 q58
     have q61 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q62 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q61 q52 q58
     have q63 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q60 q62 q58
     have q64 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q13 _ _ _ q56 q57) q63
     have q65 := Tropic.X.D.good q9 true q19 false q13 q47 q48 (Tropic.X.D.donePos _ _ _ _ q64 q48)
     let q66 := Tropic.Step.zero q9
     have q67 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q47
     have q68 := Tropic.X.NF.sub q9 q13 q66 q19 q47 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q47 (Tropic.Op.subRow q9 q13 q66) q48 (@Eq.refl (Hy ℝ) q66) q67
     let q69 := Scale.R.val (slack b x)
     have q73 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q74 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q73 q40 q58
     have q75 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q76 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q43 q75 q58
     have q77 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q74 q76 q58
     let q88 := Scale.R.val (slack b y)
     let q89 := Scale.R.val (slack b x')
     let q90 := 0 - q89
     let q91 := max q90 0
     let q92 : (Tropic.Basis q9) := { base := 9, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q16) (Tropic.fork q9 1 (fun h => q18) fun h => q19)) (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => q13) fun h => q69) (Tropic.fork q9 5
       (fun h => q88) fun h => q91)) }
     let q98 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q69 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
     let q99 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q98
     have q101 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q98 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q106 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q88 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
     let q107 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q106
     have q109 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q106 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q110 := q69 + q88
     let q111 := q89 + q14
     have q112 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q99 q107
     let q113 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q107 q99
     have q114 := Tropic.X.NF.add q9 q69 q88 q110 q99 q107 q113 rfl (Tropic.X.NF.atom q9 q69) (Tropic.X.NF.atom q9 q88) q112
     let q115 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q89 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
     let q116 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q115
     let q117 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
     let q118 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q117
     have q119 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q116 q118
     let q120 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q118 q116
     have q121 := Tropic.X.NF.add q9 q89 q14 q111 q116 q118 q120 (@Eq.refl (Hy ℝ) q111) (Tropic.X.NF.atom q9 q89) (Tropic.X.NF.atom q9 q14) q119
     have q122 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q107 q99
     have q123 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q117 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q124 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q107
     have q125 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q123 q124
     have q126 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q115 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q127 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q99
     have q128 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q126 q127
     have q129 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q125 q128 q122
     let q130 := Scale.R.val (slack b x + slack b y) - Scale.R.val (slack b x' + slack b y')
     let q131 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q117
     let q132 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q115
     let q133 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q132 q99
     let q134 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q107 q131) q133
     have q135 := Tropic.X.NF.sub q9 q110 q111 q130 q113 q120 q134 (Tropic.Op.subRow q9 q110 q111) q114 q121 q129
     let q136 := slack b x + slack b y - (slack b x' + slack b y')
     let q137 := q12 + Scale.R.val q136
     have q138 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q36 q133
     have q139 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q34 q107
     let q140 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q107 q34
     have q141 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q140 q131
     have q142 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q139 q141
     let q143 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q140 q131
     let q144 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q133 q36
     have q145 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q143 q144
     have q146 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q142 q138 q145
     have q147 := Tropic.X.NF.add q9 q25 q130 q137 q37 q134 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q143 q144) (@Eq.refl (Hy ℝ) q137) q39 q135 q146
     have q148 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q117 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q149 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q106 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q150 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q149 q40 q58
     have q151 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q150 q148 q58
     have q152 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q151 q41
     have q153 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q115 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q154 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q98 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q155 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q153 q154 q58
     have q156 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q155 q45 q44
     have q157 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q152 q156 q31
     have q158 := Tropic.X.NF.sub _ _ _ _ _ _ _ (@Tropic.Op.subRow q9 q24 _) q32 q147 q157
     have q159 := @Iff.mp (q11 ≤ Scale.R.val (q5 + q136)) (Tropic.Good q9 true true (Tropic.Op.sub q9 q24 q137)) (Tropic.Op.leSub q9 q24 q137) (@Iff.mp _ _ (@RTrop.le _ _ _) (@And.right _ _ a))
     have q160 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q73 q151 q58
     have q161 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q155 q76 q58
     have q162 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q160 q161 q58
     have q163 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q13 _ _ _ q158 q159) q162
     have q164 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q34 q131
     have q165 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q149 q50
     have q166 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q165 q164
     let q167 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q26
     let q168 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q34 q131
     have q169 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q167 q168
     have q170 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q166 q169
     let q171 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q167 q168
     let q172 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q36 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q28)
     have q173 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q171 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q133 q172)
     have q174 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q170 q173
     have q176 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q132 q172
     have q177 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q132
     have q178 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q9) q132 q99 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q98) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q132 q154 q177
     have q179 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q178 q176
     have q180 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q171 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q132 q172)
     have q181 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q179 q180
     let q186 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q91 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
     let q187 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q186
     have q189 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q186 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q191 := Tropic.X.NF.sub q9 q66 q89 q90 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q116 q132 (Tropic.Op.subRow q9 q66 q89) rfl (Tropic.X.NF.atom q9 q89) q126
     have q192 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q187
     have q193 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q9) q116 q187 q132 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q187 q153 q192
     have q194 := Tropic.X.NF.sub q9 q91 q90 (Tropic.Op.sub q9 q91 q90) q187 q132 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q116 q187) (Tropic.Op.subRow q9 q91 q90) (Tropic.X.NF.atom q9 q91) q191 q193
     have q195 := Tropic.X.D.good _ true q13 false _ _ q194 (Tropic.Op.maxX q9 q90 q66)
     have q196 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q186 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q197 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q116
     have q198 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q9) q116 q187 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q186) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q116 q196 q197
     have q199 := Tropic.X.NF.sub q9 q66 q14 q15 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q118 q131 (Tropic.Op.subRow q9 q66 q14) rfl (Tropic.X.NF.atom q9 q14) q123
     let q200 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
     have q201 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q200)
     have q202 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q148 q201
     have q203 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q16 q15) (Tropic.X.NF.atom q9 q16) q199 q202
     have q204 := Tropic.X.D.good _ true q13 false _ _ q203 (Tropic.Op.maxX q9 q15 q66)
     have q205 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q200 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q207 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q200 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q208 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q118
     have q209 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q200) q118 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q200) (@Cash.Proof.z (Hy ℝ)
       (Tropic.X.NF.setup q9)) q118 q207 q208
     have q212 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q172
     have q213 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q9) q132 q172 q116 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q172 q126 q212
     have q214 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q34
     have q215 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q123 q214
     have q216 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q167 q34
     have q217 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q9) q167 q168 q118 q34 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q167 q34) q215 q216
     have q218 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q167 q34) q172
     have q219 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q217 q213 q218
     have q229 := @Iff.mp _ (¬Tropic.Cmp q9 q2 q18 q16) (@Iff.refl _) (@nn _ qi1 m p _ qi3 d b qi5 y')
     have q230 := Tropic.checked q9 q92 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))))) 9 rfl rfl
     have q232 := fun (q1 : ¬AlmostEq q2 q6 0) => have q20 := (fun (q17 : ¬Tropic.Cmp q9 q2 q18 q19) => q1 (@Iff.mpr _ _ (@Iff.refl _) q17) :); have q81 := (fun (q71 : Tropic.Good q9 false false q13) =>
       have q72 := (Tropic.X.D.good q9 true q19 true q13 q47 q48 (Tropic.Step.of_zero q9 q13 true q71) :); have q78 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q72 q77) q68 q63 :); have q79 := (Tropic.Step.sign_zero _ _
       (Tropic.X.D.donePos _ _ _ _ q65 q68) q78 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q23 q79 :) :); have q86 := (fun (q83 : ¬Tropic.Cmp q9 q10 q19 q13) =>
       have q84 := (Tropic.X.D.small q9 false q19 false q13 q47 q48 q83 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q23 (Tropic.X.D.donePos _ _ _ _ q84 q68) :) :); have q87 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q20) q23 :); have q93 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q92 2 q19 9 rfl rfl) _ _ (Tropic.spot_intro q9 q92 3 q13 9 rfl rfl) (Classical.byContradiction q86) q87
       (Tropic.Mag.twoMark q9 q2) :); have q97 := (fun (q70 : Tropic.Promo q9 true q13 q69) => have q82 := (Tropic.Step.cmp_link _ q10 _ _ (Tropic.Step.promo_cmp _ _ _ _ q70) q81 :); have q94 := (Tropic.Mag.weak _ _ _ q10 _ _
       (Tropic.spot_intro q9 q92 3 q13 9 rfl rfl) _ _ (Tropic.spot_intro q9 q92 4 q69 9 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q70) q81 (Tropic.Mag.twoMark q9 q2) :); have q95 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 _ q2 q2 q18 _
       (@Tropic.spot_intro q9 _ 1 q18 9 rfl rfl) q19 _ (@Tropic.spot_intro q9 _ 2 q19 9 rfl rfl) (Classical.byContradiction q20) q23 (@Tropic.Mag.rootMark q9 q2)) _ (Tropic.Mag.plus _ _ _ _ q93 _ q94) :);
       have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 4 q69 9 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 1 q18 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) cx) q82 _ q95 (@Tropic.checked q9 q92 _ 9 rfl rfl) :);
       (Tropic.Mag.finish _ _ q96 :) :); have q100 := (Tropic.X.D.lack q9 q13 true q69 q99 (Tropic.X.NF.atom q9 q69) q97 :); have q105 := (fun (q102 : Tropic.Promo q9 true q13 q88) => have q103 := (Tropic.Step.cmp_link _ q10 _ _
       (Tropic.Step.promo_cmp _ _ _ _ q102) q81 :); have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q92 5 q88 9 rfl rfl) _ _ (Tropic.spot_intro q9 q92 1 q18 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) cy) q103 _
       (@Tropic.Mag.plus q9 q92 q2 _ (@Tropic.Mag.weak q9 q92 q2 q2 q18 _ (Tropic.spot_intro q9 q92 1 q18 9 rfl rfl) q19 _ (Tropic.spot_intro q9 q92 2 q19 9 rfl rfl) (Classical.byContradiction q20) q23 (@Tropic.Mag.rootMark q9 q2)) _
       (@Tropic.Mag.plus q9 q92 q2 _ q93 _ (@Tropic.Mag.weak q9 q92 q2 q10 q13 _ (Tropic.spot_intro q9 q92 3 q13 9 rfl rfl) q88 _ (Tropic.spot_intro q9 q92 5 q88 9 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q102) q81
       (Tropic.Mag.twoMark q9 q2)))) (@Tropic.checked q9 q92 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q104 :) :); have q108 := (Tropic.X.D.lack q9 q13 true q88 q107 (Tropic.X.NF.atom q9 q88) q105 :); have q175 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.negate _ _ _ _ _ q108 q109) q163 q174 :); have q182 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q100 q101) q175 q181 :); have q185 := (fun (q183 : Tropic.Cmp q9 q10 q13 q91) =>
       have q184 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q92 6 q91 9 rfl rfl) _ _ (Tropic.spot_intro q9 q92 1 q18 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@nn z qi1 m p I qi2 d b qi4 x'))
       (Tropic.Step.cmp_link _ _ _ _ q183 q81) _ (@Tropic.Mag.plus q9 q92 q2 _ (@Tropic.Mag.weak q9 q92 q2 q2 q18 _ (Tropic.spot_intro q9 q92 1 q18 9 rfl rfl) q19 _ (Tropic.spot_intro q9 q92 2 q19 9 rfl rfl)
       (Classical.byContradiction q20) q23 (@Tropic.Mag.rootMark q9 q2)) _ (@Tropic.Mag.plus q9 q92 q2 _ q93 _ (@Tropic.Mag.weak q9 q92 q2 q10 q13 _ (Tropic.spot_intro q9 q92 3 q13 9 rfl rfl) q91 _
       (Tropic.spot_intro q9 q92 6 q91 9 rfl rfl) q183 q81 (Tropic.Mag.twoMark q9 q2)))) (@Tropic.checked q9 q92 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q184 :) :); have q188 := (Tropic.X.D.small q9 true q13 true q91 q187
       (Tropic.X.NF.atom q9 q91) q185 :); have q190 := (Tropic.X.D.negate q9 true q13 q187 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q186) q188 q189 :); have q225 := (fun (q7 : ¬Tropic.Cmp q9 q10 q13 q16) =>
       have q206 := (Tropic.X.D.small _ true _ true _ _ (Tropic.X.NF.atom q9 q16) q7 :); have q210 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q206 q205) q204 q209 :); have q211 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ q190 q195 q198) q210 q119 :); have q220 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q182 q211 q219) q48 q63 :); have q221 := (Tropic.X.D.good q9 true q19 true q13 q47 q48 q220 :);
       have q222 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q221 q77) q68 q63 :); have q223 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q65 q68) q222 :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q20) q23 q223 :) :); have q226 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q225) q81 :); have q227 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q92 1 q18 9 rfl rfl) _ _
       (Tropic.spot_intro q9 q92 2 q19 9 rfl rfl) (Classical.byContradiction q20) q23 (Tropic.Mag.rootMark q9 q2) :); have q228 := (Tropic.Mag.plus _ _ _ _ q227 _ (@Tropic.Mag.plus q9 q92 q2 _ q93 _ (@Tropic.Mag.weak q9 q92 q2 q10 q13 _
       (Tropic.spot_intro q9 q92 3 q13 9 rfl rfl) q16 _ (@Tropic.spot_intro q9 q92 0 q16 9 rfl rfl) (Classical.byContradiction q225) q81 (Tropic.Mag.twoMark q9 q2))) :); have q231 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q9 q92 0 q16 9 rfl rfl) _ _ (Tropic.spot_intro q9 q92 1 q18 9 rfl rfl) q229 q226 _ q228 q230 :); (Tropic.Mag.finish _ _ q231 :)
     exact Classical.byContradiction q232)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 qi5
   let q2 := length b x' + length b y'
   let q3 := length b x + length b y
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.two q6
   let q8 := Scale.R.val (length b x')
   let q9 := Scale.R.val (length b y')
   let q10 := q8 + q9
   let q11 := Scale.R.val (length b x)
   let q12 := Scale.R.val (length b y)
   let q13 := q11 + q12
   let q14 := Tropic.Op.sub q6 q10 q13
   let q15 := Scale.R.val (level b y')
   let q16 := q9 - q15
   let q17 := Scale.R.val (level b x')
   let q18 := q17 + q15
   let q19 := Scale.R.val (level b x)
   let q20 := Scale.R.val (level b y)
   let q21 := q19 + q20
   let q22 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   have q23 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q24 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   have q25 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q26 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q27 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q26
   have q28 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q27
   have q29 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q25 q28
   let q30 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q31 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q30
   have q32 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q27 q31
   have q33 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q29 q32
   let q34 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q27 q31
   have q35 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q34
   have q36 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q23 q33 q35
   have q37 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q31 q27
   have q38 := Tropic.X.NF.add q6 q17 q15 q18 q31 q27 q34 rfl (Tropic.X.NF.atom q6 q17) (Tropic.X.NF.atom q6 q15) q37
   let q39 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q22
   let q40 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q24
   have q41 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q39 q40
   have q42 := Tropic.X.NF.add q6 q19 q20 q21 q39 q40 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q39 q40) (@Eq.refl (Hy ℝ) q21) (Tropic.X.NF.atom q6 q19) (Tropic.X.NF.atom q6 q20) q41
   let q43 := Scale.R.val (level b x' + level b y') - Scale.R.val (level b x + level b y)
   have q44 := Tropic.X.NF.sub _ q18 q21 q43 _ _ _ (Tropic.Op.subRow q6 q18 q21) q38 q42 q36
   let q47 := Scale.R.val (level b x' + level b y' - (level b x + level b y)) - 0
   let q51 := Tropic.Step.zero q6
   let q52 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q22
   let q53 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q24
   let q54 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q53 q27
   let q55 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q52 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q54 q31)
   have q56 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q55
   have q57 := Tropic.X.NF.sub q6 q43 q51 q47 q55 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q55 (Tropic.Op.subRow q6 q43 q51) q44 (@Eq.refl (Hy ℝ) q51) q56
   have q62 := Tropic.X.G.sub q6 (XRTrop.residue compileScale) q10 q13 q14 (XRTrop.val compileScale q2) (XRTrop.val compileScale q3) (Tropic.Op.subRow q6 q10 q13)
   have q63 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   let q64 := Tropic.Step.one q6
   have q65 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) (Ej 5) q64) (@Iff.refl _) q63
   let q66 := Scale.v compileScale
   have q67 := Tropic.Step.cmp_link q6 q66 (Ej 5) q64 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q65)
   let q68 := q11 - q19
   let q69 := q12 - q20
   let q70 := q8 - q17
   let q71 : (Tropic.Basis q6) := { base := 9, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q16) fun h => q64) (Tropic.fork q6 2 (fun h => q14) fun h => q47)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q43)
     fun h => q68) (Tropic.fork q6 6 (fun h => q69) fun h => q70)) }
   have q72 := Tropic.spot_intro q6 q71 1 q64 9 rfl rfl
   have q73 := Tropic.spot_intro q6 q71 2 q14 9 rfl rfl
   have q75 := Tropic.Mag.rootMark q6 q66
   have q80 := @Iff.mp _ (¬Tropic.Cmp q6 q66 q64 q47) (@Iff.refl _) k
   have q81 := Tropic.checked q6 q71 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
   let q88 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q89 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q88
   have q90 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q89
   have q91 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q23 q90
   have q92 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q11 q19) (Tropic.X.NF.atom q6 q11) (Tropic.X.NF.atom q6 q19) q91
   have q94 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q95 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
   have q96 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q23 q94 q95
   let q97 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q88
   have q98 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q31 q97
   let q99 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q31 q97
   have q100 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q54 q99
   have q101 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q98 q100
   let q102 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q54 q99
   have q103 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q102
   have q104 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q23 q101 q103
   let q109 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q110 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q109
   have q111 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q110
   have q112 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q25 q111
   have q113 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q12 q20) (Tropic.X.NF.atom q6 q12) (Tropic.X.NF.atom q6 q20) q112
   have q115 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q109 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q116 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q25 q115 q95
   have q120 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q121 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
   have q122 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q121
   have q123 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q120 q122
   have q124 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q8 q17) (Tropic.X.NF.atom q6 q8) (Tropic.X.NF.atom q6 q17) q123
   let q125 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q30
   let q126 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q125 q121
   have q128 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q129 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
   have q130 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q129
   have q131 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q128 q130
   have q132 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q9 q15) (Tropic.X.NF.atom q6 q9) (Tropic.X.NF.atom q6 q15) q131
   let q133 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q26
   have q135 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q126 q133
   have q136 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q129 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q133 q126)
   have q137 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q135 q136
   have q138 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q40 q133
   let q139 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q109
   have q140 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q139 q121
   let q141 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q121 q139
   have q142 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q125 q141
   have q143 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q140 q142
   let q144 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q40 q133
   let q145 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q125 q141
   have q146 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q144 q145
   have q147 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q138 q143 q146
   let q148 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q144 q145
   have q149 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q129 q148
   have q150 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q147 q149
   have q152 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q153 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q25 q152 q95
   have q154 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q155 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q97 q139
   let q156 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q97 q139
   have q157 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q121 q156
   have q158 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q155 q157
   let q159 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q121 q156
   have q160 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q159
   have q161 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q154 q158 q160
   have q162 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q153 q161 q160
   have q163 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q129 q159
   have q164 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q6) q129 q148 q102 q159 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q129 q159) q162 q163
   have q165 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q129 q121
   have q166 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q88 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q167 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q109 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q168 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q166 q167 q95
   have q169 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q121
   let q170 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q89 q110
   have q171 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q6) q121 q156 q170 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q121 q168 q169
   have q172 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q171 q165
   have q173 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q121 q129
   have q174 := Tropic.X.NF.add q6 q8 q9 q10 q121 q129 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q129 q121) (@Eq.refl (Hy ℝ) q10) (Tropic.X.NF.atom q6 q8) (Tropic.X.NF.atom q6 q9) q173
   have q175 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q89 q110
   have q176 := Tropic.X.NF.add q6 q11 q12 q13 q89 q110 q170 (@Eq.refl (Hy ℝ) q13) (Tropic.X.NF.atom q6 q11) (Tropic.X.NF.atom q6 q12) q175
   have q177 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q10 q13) q174 q176 q172
   have q182 := @Iff.mp _ (¬Tropic.Cmp q6 q66 q64 q16) (@Iff.refl _) (@Tight.same _ qi1 _ _ _ qi3 _ _ _ qi5 hy')
   have q184 := Tropic.checked q6 q71 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))))) 9 rfl rfl
   have q186 := fun (q1 : ¬q2 = q3) => have q50 := (fun (q48 : Tropic.Good q6 false false q14) => q1 (@Iff.mpr _ _ (@RTrop.eq compileScale q2 q3) (@Iff.mpr _ _ (Tropic.Op.eqSub q6 q10 q13) q48)) :);
     have q74 := (Tropic.X.G.lower _ _ _ q62 rfl q50 :); have q76 := (Tropic.Mag.weak q6 q71 q66 q66 q64 (Tropic.Pack.spot (Nat.pow 9 1)) q72 q14 (Tropic.Pack.spot (Nat.pow 9 2)) q73 q74 q67 q75 :); have q83 := (fun
     (q45 : Tropic.Cmp q6 q7 q14 q43) => have q60 := (fun (q46 : ¬Tropic.Cmp q6 q7 q43 q47) => have q58 := (Tropic.X.D.small q6 false q43 false q47 q55 q57 q46 :); (Tropic.Step.cmp_link _ _ _ _ q45 q50
     (Tropic.X.D.donePos _ _ _ _ q58 q44) :) :); have q61 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q60) (Tropic.Step.cmp_link _ _ _ _ q45 q50) :); have q77 := (Tropic.Mag.weak q6 q71 q66 q7 q43 (Tropic.Pack.spot
     (Nat.pow 9 4)) (Tropic.spot_intro q6 q71 4 q43 9 rfl rfl) q47 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q6 q71 3 q47 9 rfl rfl) (Classical.byContradiction q60) (Tropic.Step.cmp_link _ _ _ _ q45 q50)
     (Tropic.Mag.twoMark q6 q66) :); have q78 := (Tropic.Mag.weak _ _ _ _ _ _ q73 _ _ (Tropic.spot_intro q6 q71 4 q43 9 rfl rfl) q45 q50 (Tropic.Mag.twoMark q6 q66) :); have q79 := (Tropic.Mag.plus q6 q71 q66 (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) q77 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) q78 :);
     have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q71 3 q47 9 rfl rfl) _ _ q72 q80 q61 _ (Tropic.Mag.plus _ _ _ _ q76 _ q79) q81 :); (Tropic.Mag.finish _ _ q82 :) :);
     have q84 := (Tropic.X.D.small q6 false q14 false q43 q55 q44 q83 :); have q87 := (fun (q85 : Tropic.Cmp q6 q7 q14 q68) => have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q71 5 q68 9 rfl rfl) _ _ q72 (@Iff.mp _ _
     (@Iff.refl _) (@Tight.same z qi1 m p I qi2 d b x qi4 hx)) (Tropic.Step.cmp_link _ _ _ _ q85 q50) _ (@Tropic.Mag.plus q6 q71 q66 _ q76 _ (@Tropic.Mag.weak q6 q71 q66 q7 q14 _ q73 q68 _ (Tropic.spot_intro q6 q71 5 q68 9 rfl rfl) q85 q50
     (Tropic.Mag.twoMark q6 q66))) (@Tropic.checked q6 q71 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q86 :) :); have q93 := (Tropic.X.D.small q6 false q14 true q68 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q52 q89) q92 q87 :);
     have q105 := (Tropic.X.D.plus _ _ _ _ _ _ q84 (Tropic.X.D.negate _ _ _ _ _ q93 q96) q104 :); have q108 := (fun (q106 : Tropic.Cmp q6 q7 q14 q69) => have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q71 6 q69 9 rfl rfl) _ _ q72 (@Iff.mp _ _ (@Iff.refl _) (@Tight.same z qi1 m p J qi3 d b y qi5 hy)) (Tropic.Step.cmp_link _ _ _ _ q106 q50) _ (@Tropic.Mag.plus q6 q71 q66 _ q76 _
     (@Tropic.Mag.weak q6 q71 q66 q7 q14 _ q73 q69 _ (Tropic.spot_intro q6 q71 6 q69 9 rfl rfl) q106 q50 (Tropic.Mag.twoMark q6 q66))) (@Tropic.checked q6 q71 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q107 :) :);
     have q114 := (Tropic.X.D.small q6 false q14 true q69 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q53 q110) q113 q108 :); have q119 := (fun (q117 : Tropic.Cmp q6 q7 q14 q70) => have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q71 7 q70 9 rfl rfl) _ _ q72 (@Iff.mp _ _ (@Iff.refl _) (@Tight.same z qi1 m p I qi2 d b x' qi4 hx')) (Tropic.Step.cmp_link _ _ _ _ q117 q50) _ (@Tropic.Mag.plus q6 q71 q66 _ q76 _
     (@Tropic.Mag.weak q6 q71 q66 q7 q14 _ q73 q70 _ (Tropic.spot_intro q6 q71 7 q70 9 rfl rfl) q117 q50 (Tropic.Mag.twoMark q6 q66))) (@Tropic.checked q6 q71 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q118 :) :);
     have q127 := (Tropic.X.D.small q6 false q14 false q70 q126 q124 q119 :); have q180 := (fun (q4 : ¬Tropic.Cmp q6 q7 q14 q16) => have q134 := (Tropic.X.D.small q6 false q14 false q16 (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q6) q129 q133) q132 q4 :); have q151 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q114 q116) (Tropic.X.D.plus _ _ _ _ _ _ q127 q134 q137) q150 :); have q178 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q105 q151 q164) q177 :); have q179 := (@Iff.mpr (Scale.R.val q2 = Scale.R.val q3) (Tropic.Good q6 false false q14) (Tropic.Op.eqSub q6 q10 q13) q178 :); (q1 (Iff.mpr
     (@RTrop.eq compileScale q2 q3) q179) :) :); have q181 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q180) q50 :); have q183 := (Tropic.Mag.weak _ _ _ _ _ _ q73 _ _ (Tropic.spot_intro q6 q71 0 q16 9 rfl rfl)
     (Classical.byContradiction q180) q50 (Tropic.Mag.twoMark q6 q66) :); have q185 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q71 0 q16 9 rfl rfl) _ _ q72 q182 q181 _ (Tropic.Mag.plus _ _ _ _ q76 _ q183) q184 :);
     (Tropic.Mag.finish _ _ q185 :)
   exact Classical.byContradiction q186)

theorem Tight.modular (hx : b.Tight x) (hw : b.Tight w) :
    b.length (x ⊓ w) + b.length (x ⊔ w) = b.length x + b.length w :=
  b.lattice.add hx hw (hx.inf hw) (hx.sup hw)

variable (b)

/-- Length on tight pairs with legality. -/
def certified (x : (p.V.pow I).Sector) (h : b.Tight x) :=
  compileScale.res' (b.level x).val h.bounded

theorem legal_certified :
    Legal (fun (I : NSA.Obj.{0}) [z.G.Small I] [compileScale.Small I] =>
      b.certified (I := I)) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Obj), Plot x → ∀ (x_1 : ∀ (i : NSA.Obj.El ↑I), Scale.Small z.G (x i)), Plot x_1 → ∀ (x_2 : ∀ (i : NSA.Obj.El ↑I), Scale.Small compileScale
    (x i)), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → Sector (pow p.V (x i))), Plot x_3 → ∀ (x_4 : ∀ (i : NSA.Obj.El ↑I), Tight b (x_3 i)), Plot x_4 → Plot fun i => certified b (x_3 i) (x_4 i) from fun I => plot_fun fun J r x a => plot_fun
    fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => h J_4 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j))))) (Plot.reindex (Plot.reindex (Plot.reindex
    (Plot.reindex ‹Plot x› r) r_1) r_2) r_3) (fun j => x_1 (ieval r_1 (ieval r_2 (ieval r_3 j)))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3) (fun j => x_2 (ieval r_2 (ieval r_3 j))) (Plot.reindex
    (Plot.reindex ‹Plot x_2› r_2) r_3) (fun j => x_3 (ieval r_3 j)) (Plot.reindex ‹Plot x_3› r_3) x_4 ‹Plot x_4›
  refine fun P K lk i li j lj x lx h lh => (?_ : Plot fun i_1 => certified b (x i_1) (h i_1))
  have l : Plot (fun a => b.level (x a)) := by exact Plot.app (Plot.app (Plot.app (legal_level b P) lk) (plot_proof fun i_1 => i i_1)) lx
  obtain ⟨g,e⟩ := l.asLegal.approxRes
  apply plot_iff_legal.mpr
  change Legal (fun a => b.length (x a))
  exact legal_of_approx (fun a => g a) (by exact fun I => plot_fun fun J r x a => Plot.app (legal_ieval_const g J) ‹Plot x›) (fun a => by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := Scale.v compileScale
     let q3 := ieval g a
     have q4 := i a
     let q5 := Scale.R.val (length b (x a))
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Tropic.Step.one q7
     let q9 := Scale.R.val (level b (x a))
     let q10 := q5 - q9
     have q11 := @Iff.mp _ (¬Tropic.Cmp q7 q2 q8 q10) (@Iff.refl _) (@Tight.same _ qi1 _ _ _ q4 _ _ _ (j a) (h a))
     let q13 := Tropic.Step.two q7
     let q14 := q3 - q5
     have q17 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
     let q18 := Ej 5
     have q19 := @Iff.mp _ (¬Tropic.Cmp q7 (Ej 0) q18 q8) (@Iff.refl _) q17
     have q20 := Tropic.Step.cmp_link q7 q2 q18 q8 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q19)
     let q22 := q3 - q9
     let q23 := Tropic.Step.cost q7 q2
     let q24 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q8) (Tropic.fork q7 2 (fun h => q14) fun h => q23)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h =>
       Tropic.Step.cost q7 q18) fun h => q18) (Tropic.fork q7 6 (fun h => Ej 50) (Tropic.fork q7 7 (fun h => q22) fun h => q2))) }
     have q25 := Tropic.spot_intro q7 q24 4 (Tropic.Step.cost q7 q18) 11 rfl rfl
     let q26 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Ej 0) q18) (Scale.v z.G)
     have q27 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q26)
     have q28 := Tropic.Mag.marked _ _ _ _ _ q25 (Tropic.Mag.rightMark _ _ _ _ q27)
     have q29 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q7 q24 5 q18 11 rfl rfl) _ _ q25 (Tropic.Step.cost_lb q7 q18) (Tropic.Step.cmp_z _ _ _ _ q19) (Tropic.Mag.twoMark q7 q26)
     have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 1 q8 11 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q28 _ q29)
     have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 1 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 5 q18 11 rfl rfl) q19 q20 _ q30 (@Tropic.checked q7 q24 _ 11 rfl rfl)
     have q32 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 50 rfl)
     have q33 := @Iff.mp _ (¬Tropic.Cmp q7 q18 (Ej 50) q8) (@Iff.refl _) q32
     have q34 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q26)
     have q35 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 6 (Ej 50) 11 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 11 rfl rfl) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q33) q34
     have q36 := Tropic.checked q7 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 6))))) 11 rfl rfl
     have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 11 rfl rfl) _ _ (Tropic.spot_intro q7 q24 6 (Ej 50) 11 rfl rfl) q33 q20 _ q35 q36
     have q38 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v z.G) q8 q22) (@Iff.refl _) (e a)
     have q43 := fun (q41 : Tropic.Good q7 false false q23) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q41)
     have q55 := Tropic.Mag.strong _ _ q26 _ _ _ (Tropic.spot_intro q7 q24 1 q8 11 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 q18 11 rfl rfl) q19 q20
     have q63 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q64 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
     have q65 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q64
     have q66 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q63 q65
     have q67 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q3 q9) (Tropic.X.NF.atom q7 q3) (Tropic.X.NF.atom q7 q9) q66
     let q68 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
     let q70 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     let q71 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q70
     have q72 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q71
     have q73 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q63 q72
     have q74 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q5 q9) (Tropic.X.NF.atom q7 q5) (Tropic.X.NF.atom q7 q9) q73
     have q76 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q77 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
     have q78 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q63 q76 q77
     let q79 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q70
     have q80 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q79
     have q81 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q63 q80
     have q82 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q64 q79
     have q83 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q81 q82
     have q85 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q86 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q85 q65
     have q87 := Tropic.X.NF.sub q7 q3 q5 q14 q64 q71 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q64 q79) (Tropic.Op.subRow q7 q3 q5) (Tropic.X.NF.atom q7 q3) (Tropic.X.NF.atom q7 q5) q86
     have q92 := fun (q1 : ¬AlmostEq q2 q3 q5) => have q16 := (fun (q15 : ¬Tropic.Cmp q7 q2 q8 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q15) :); have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) q20 :);
       have q62 := (fun (q21 : Tropic.Cmp q7 q13 q14 q22) => have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 2 q14 11 rfl rfl) _ _ (Tropic.spot_intro q7 q24 7 q22 11 rfl rfl) q21 q39 (Tropic.Mag.twoMark q7 q26) :);
       have q51 := (fun (q40 : Tropic.Cmp q7 q13 q23 q8) => have q44 := (Tropic.Mag.weak q7 q24 q26 q13 q23 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q7 q24 3 q23 11 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 11 1))
       (Tropic.spot_intro q7 q24 1 q8 11 rfl rfl) q40 q43 (Tropic.Mag.twoMark q7 q26) :); have q45 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q44 _ q28) _ (@Tropic.Mag.plus q7 q24 q26 _ q29 _ (@Tropic.Mag.strong q7 q24 q26 _ q8 _
       (Tropic.spot_intro q7 q24 1 q8 11 rfl rfl) q18 _ (Tropic.spot_intro q7 q24 5 q18 11 rfl rfl) q19 q20)) :); have q46 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q24 3 q23 11 rfl rfl) _ q45
       (@Tropic.checked q7 q24 _ 11 rfl rfl) :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 11 rfl rfl) _ _ (Tropic.spot_intro q7 q24 2 q14 11 rfl rfl) (Classical.byContradiction q16) q20 q46 :);
       have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 7 q22 11 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 11 rfl rfl) q38 (Tropic.Step.cmp_link _ _ _ _ q21 q39) _ (Tropic.Mag.plus _ _ _ _ q47 _ q48)
       (@Tropic.checked q7 q24 _ 11 rfl rfl) :); have q50 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q37) q49 :); (Tropic.Mag.finish _ _ q50 :) :); have q52 := (Tropic.Mag.weak q7 q24 q26 q13 q23 (Tropic.Pack.spot
       (Nat.pow 11 3)) (Tropic.spot_intro q7 q24 3 q23 11 rfl rfl) q2 (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.spot_intro q7 q24 8 q2 11 rfl rfl) (Tropic.Step.cost_ub _ _ q51) q43 (Tropic.Mag.twoMark q7 q26) :);
       have q53 := (Tropic.Step.cmp_link _ q13 _ _ (Tropic.Step.cost_ub _ _ q51) q43 :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 8 q2 11 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 11 rfl rfl) (@And.left _ _
       (@EjS_cmp _)) q53 (Tropic.Mag.rightMark _ _ _ _ q27) :); have q56 := (Tropic.Mag.plus _ _ _ _ q29 _ (Tropic.Mag.plus _ _ _ _ q54 _ q55) :); have q57 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q52 _ q28) _ q56 :);
       have q58 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q24 3 q23 11 rfl rfl) _ q57 (@Tropic.checked q7 q24 _ 11 rfl rfl) :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 11 rfl rfl) _ _
       (Tropic.spot_intro q7 q24 2 q14 11 rfl rfl) (Classical.byContradiction q16) q20 q58 :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 7 q22 11 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 11 rfl rfl) q38
       (Tropic.Step.cmp_link _ _ _ _ q21 q39) _ (Tropic.Mag.plus _ _ _ _ q59 _ q48) (@Tropic.checked q7 q24 _ 11 rfl rfl) :); have q61 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q37) q60 :);
       (Tropic.Mag.finish _ _ q61 :) :); have q69 := (Tropic.X.D.small q7 false q14 false q22 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q64 q68) q67 q62 :); have q89 := (fun (q12 : ¬Tropic.Cmp q7 q13 q14 q10) =>
       have q75 := (Tropic.X.D.small q7 false q14 true q10 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q68 q71) q74 q12 :); have q84 := (Tropic.X.D.plus _ _ _ _ _ _ q69 (Tropic.X.D.negate _ _ _ _ _ q75 q78) q83 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) q20 (Tropic.X.D.donePos _ _ _ _ q84 q87) :) :); have q90 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q89) q39 :);
       have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q11 q90 _ (@Tropic.Mag.plus q7 q24 q2 _ (@Tropic.Mag.weak q7 q24 q2 q2 q8 _
       (Tropic.spot_intro q7 q24 1 q8 11 rfl rfl) q14 _ (Tropic.spot_intro q7 q24 2 q14 11 rfl rfl) (Classical.byContradiction q16) q20 (@Tropic.Mag.rootMark q7 q2)) _ (@Tropic.Mag.weak q7 q24 q2 q13 q14 _
       (Tropic.spot_intro q7 q24 2 q14 11 rfl rfl) q10 _ (@Tropic.spot_intro q7 q24 0 q10 11 rfl rfl) (Classical.byContradiction q89) q39 (@Tropic.Mag.twoMark q7 q2))) (@Tropic.checked q7 q24 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q91 :)
     exact Classical.byContradiction q92))

omit [compileScale.Small I] in
theorem length_s : b.length (b.s.pow I) = 0 := by
  rw [length,level_s]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := @Scale.res compileScale (@Scale.R.val z.G 0)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Scale.R.val q2
   let q7 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q6
   have q8 := XRTrop.up compileScale (Tropic.Step.zero q5) (Tropic.X.G.zero q5 XRTrop.arch)
   have q9 := Tropic.X.G.sub _ _ _ _ q7 q8 (XRTrop.val compileScale q2) (Tropic.Op.subRow q5 (Tropic.Step.zero q5) q6)
   have q10 := @Scale.res_approx compileScale (@Scale.R.val z.G 0)
   have q11 := Tropic.Op.impApp _ _ q10 (@Scale.R.mod compileScale 0)
   have q12 := Iff.refl (¬Grow (Scale.v compileScale) 1 q7)
   have q15 := fun (q3 : ¬Tropic.Good q5 false false q7) => have q13 := (Tropic.X.G.lower _ _ _ q9 rfl q3 :); (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v compileScale) (Tropic.Step.one q5) q7) q12 q11 q13 :)
   have q16 := Tropic.Step.of_zero q5 q7 true (Classical.byContradiction q15)
   have q17 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q18 := Tropic.X.NF.sub q5 (Tropic.Step.zero q5) q6 q7 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (Tropic.Op.subRow q5 (Tropic.Step.zero q5) q6) (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5)) (Tropic.X.NF.atom q5 q6) q17
   have q19 := Tropic.X.D.good q5 true q6 true q7 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) q18 q16
   have q20 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q19 q17) (Tropic.X.NF.atom q5 q6)
   have q21 := Tropic.Step.sign_zero _ _ q20 (@Tropic.X.D.doneNeg q5 _ q6 _ _ (@Tropic.X.D.good q5 _ q6 _ q7 _ q18 (@Tropic.Step.of_zero q5 q7 _ (Classical.byContradiction q15))) (Tropic.X.NF.atom q5 q6) q17)
   have q22 := @Iff.mpr _ (Tropic.Good q5 false false q6) (@RTrop.eq compileScale q2 0) q21
   exact Classical.byContradiction (fun (q1 : ¬q2 = 0) => q1 q22))

theorem length_n : b.length (b.n.pow I) = compileScale.res (hcard I) := by
  rw [length,level_n]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _ qi2
   let q2 : (Hy ℝ) := hnatCast (hcard I)
   let q3 := Scale.R.val (Scale.res z.G q2)
   let q4 := Scale.res compileScale q3
   let q5 := Scale.res compileScale q2
   have q6 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Ej 0
   let q10 := Ej 5
   let q11 := Tropic.Step.one q8
   have q12 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q10 q11) (@Iff.refl _) q6
   let q13 := Scale.v compileScale
   have q14 := Tropic.Step.cmp_link q8 q13 q10 q11 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12)
   let q15 := Tropic.Step.cost q8 q13
   let q16 := q2 - q3
   let q17 := Scale.R.val q4
   let q18 := Scale.R.val q5
   let q19 := Tropic.Op.sub q8 q17 q18
   let q20 := q3 - q17
   let q21 := q2 - q18
   let q22 : (Tropic.Basis q8) := { base := 7, env := Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q15) (Tropic.fork q8 1 (fun h => q11) fun h => q13)) (Tropic.fork q8 3 (fun h => q10) (Tropic.fork q8 4 (fun h =>
                                      Tropic.Step.cost q8 q10) fun h => Ej 50))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q16) (Tropic.fork q8 7 (fun h => q19) fun h => q2)) (Tropic.fork q8 9 (fun h => q20) (Tropic.fork q8 10 (fun h =>
     q3) fun h => q21))) }
   have q23 := Tropic.spot_intro q8 q22 4 (Tropic.Step.cost q8 q10) 7 rfl rfl
   let q24 := Tropic.Mag.join q8 (Tropic.Mag.join q8 q9 q10) (Scale.v z.G)
   have q25 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q24)
   have q26 := Tropic.Mag.marked _ _ _ _ _ q23 (Tropic.Mag.rightMark _ _ _ _ q25)
   let q27 := Tropic.Step.two q8
   have q28 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q8 q22 3 q10 7 rfl rfl) _ _ q23 (Tropic.Step.cost_lb q8 q10) (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.twoMark q8 q24)
   have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 1 q11 7 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q26 _ q28)
   have q30 := Tropic.checked q8 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))))) 7 rfl rfl
   have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 1 q11 7 rfl rfl) _ _ (Tropic.spot_intro q8 q22 3 q10 7 rfl rfl) q12 q14 _ q29 q30
   have q32 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 50 rfl)
   have q33 := @Iff.mp _ (¬Tropic.Cmp q8 q10 (Ej 50) q11) (@Iff.refl _) q32
   have q34 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 5 (Ej 50) 7 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q11 7 rfl rfl) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q33) (@Tropic.Mag.rightMark q8 q24 _ _
     (Tropic.Mag.rootMark q8 q24))
   have q35 := Tropic.checked q8 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 5))))) 7 rfl rfl
   have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 1 q11 7 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (Ej 50) 7 rfl rfl) q33 q14 _ q34 q35
   have q38 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q22 1 q11 7 rfl rfl)
   have q39 := Tropic.Mag.ofUnit _ _ q24 _ (Tropic.Mag.negUnit _ _ _ q38)
   have q41 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q38)
   have q44 := fun (q42 : Tropic.Good q8 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q42)
   have q49 := fun (q40 : Tropic.Cmp q8 q27 q15 q11) => have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q15 7 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q11 7 rfl rfl) q40 q44 (Tropic.Mag.twoMark q8 q9) :);
     have q46 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q15 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q41 _ q45) (@Tropic.checked q8 q22 _ 7 rfl rfl) :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q22 3 q10 7 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q11 7 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12) q46 :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q22 1 q11 7 rfl rfl) _ _ (Tropic.spot_intro q8 q22 3 q10 7 rfl rfl) q12 q14 _ q47 (@Tropic.checked q8 q22 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q48 :)
   have q50 := Tropic.Mag.weak q8 q22 q24 q27 q15 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.spot_intro q8 q22 0 q15 7 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q8 q22 2 q13 7 rfl rfl) (Tropic.Step.cost_ub _ _ q49) q44
     (Tropic.Mag.twoMark q8 q24)
   have q51 := Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.cost_ub _ _ q49) q44
   have q52 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 2 q13 7 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q11 7 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q51 (Tropic.Mag.rightMark _ _ _ _ q25)
   have q53 := Tropic.Mag.plus _ _ _ _ q39 _ (Tropic.Mag.plus _ _ _ _ q50 _ q52)
   have q54 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q15 7 rfl rfl) _ q53 (@Tropic.checked q8 q22 _ 7 rfl rfl)
   have q58 := fun (q37 : ¬Tropic.Cmp q8 (Scale.v z.G) q2 q11) => have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 8 q2 7 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q11 7 rfl rfl) (@Scale.small_mod _ _ qi2)
     (Tropic.Step.cmp_z _ _ _ _ q37) q54 :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 1 q11 7 rfl rfl) _ _ (Tropic.spot_intro q8 q22 8 q2 7 rfl rfl) q37 q14 _ q55 (@Tropic.checked q8 q22 _ 7 rfl rfl) :);
     have q57 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q36) q56 :); (Tropic.Mag.finish _ _ q57 :)
   have q59 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q2) (Classical.byContradiction q58)
   have q60 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v z.G) q11 q16) (@Iff.refl _) q59
   let q63 := Tropic.Mag.join q8 q9 q13
   have q64 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q63)
   have q65 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 3 q10 7 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q11 7 rfl rfl) (And.right (EjS_cmp 5)) (Tropic.Step.cmp_z _ _ _ _ q12) q64
   have q66 := Tropic.checked q8 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
   have q67 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 1 q11 7 rfl rfl) _ _ (Tropic.spot_intro q8 q22 3 q10 7 rfl rfl) q12 q14 _ q65 q66
   let q75 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   have q76 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q75 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q77 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
   have q78 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q77
   have q79 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q76 q78
   have q80 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q2 q3) (Tropic.X.NF.atom q8 q2) (Tropic.X.NF.atom q8 q3) q79
   let q81 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q75) q77
   have q83 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q84 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8))
   have q85 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q76 q83 q84
   let q87 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q75
   have q88 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q87
   have q89 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q83 q88
   have q98 := fun (q68 : ¬Tropic.Cmp q8 q13 q3 q11) => have q74 := (fun (q70 : Tropic.Cmp q8 q27 q3 q16) => have q71 := (Tropic.Step.cmp_link _ _ _ _ q70 (Tropic.Step.cmp_z _ _ _ _ q68) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q22 6 q16 7 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q11 7 rfl rfl) q60 q71 _ (@Tropic.Mag.plus q8 q22 q24 _ (@Tropic.Mag.strong q8 q22 q24 q13 q11 _ (Tropic.spot_intro q8 q22 1 q11 7 rfl rfl) q3 _
     (Tropic.spot_intro q8 q22 10 q3 7 rfl rfl) q68 q14) _ (@Tropic.Mag.weak q8 q22 q24 q27 q3 _ (Tropic.spot_intro q8 q22 10 q3 7 rfl rfl) q16 _ (Tropic.spot_intro q8 q22 6 q16 7 rfl rfl) q70 (Tropic.Step.cmp_z _ _ _ _ q68)
     (Tropic.Mag.twoMark q8 q24))) (@Tropic.checked q8 q22 _ 7 rfl rfl) :); have q73 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q36) q72 :); (Tropic.Mag.finish _ _ q73 :) :);
     have q82 := (Tropic.X.D.small q8 false q3 true q16 q81 q80 q74 :); have q92 := (fun (q69 : ¬Tropic.Cmp q8 q27 q3 q2) => have q86 := (Tropic.X.D.small q8 false q3 false q2 q77 (Tropic.X.NF.atom q8 q2) q69 :);
     have q90 := (Tropic.X.D.plus _ _ _ _ _ _ q86 (Tropic.X.D.negate _ _ _ _ _ q82 q85) q89 :); have q91 := (Tropic.X.D.donePos _ _ _ _ q90 (Tropic.X.NF.atom q8 q3) :); (Tropic.Step.cmp_z _ _ _ _ q68 q91 :) :);
     have q93 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q92) (Tropic.Step.cmp_z _ _ _ _ q68) :); have q94 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 8 q2 7 rfl rfl) _ _
     (Tropic.spot_intro q8 q22 1 q11 7 rfl rfl) (@Scale.small_mod _ _ qi2) q93 q64 :); have q95 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 10 q3 7 rfl rfl) _ _ (Tropic.spot_intro q8 q22 8 q2 7 rfl rfl)
     (Classical.byContradiction q92) (Tropic.Step.cmp_z _ _ _ _ q68) (Tropic.Mag.twoMark q8 q63) :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 1 q11 7 rfl rfl) _ _
     (Tropic.spot_intro q8 q22 10 q3 7 rfl rfl) q68 q14 _ (Tropic.Mag.plus _ _ _ _ q94 _ q95) (@Tropic.checked q8 q22 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q67 q96) :)
   have q99 := Tropic.Op.impApp _ _ (@Scale.res_approx compileScale q3) (Classical.byContradiction q98)
   have q100 := @Iff.mp _ (¬Tropic.Cmp q8 q13 q11 q20) (@Iff.refl _) q99
   have q104 := Tropic.X.G.sub _ _ _ _ _ (XRTrop.val compileScale q4) (XRTrop.val compileScale q5) (Tropic.Op.subRow q8 q17 q18)
   have q105 := Tropic.spot_intro q8 q22 1 q11 7 rfl rfl
   have q106 := Tropic.spot_intro q8 q22 7 q19 7 rfl rfl
   let q113 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   have q114 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q113 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q115 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q114 q88
   have q116 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q3 q17) (Tropic.X.NF.atom q8 q3) (Tropic.X.NF.atom q8 q17) q115
   have q118 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q119 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q118 q114 q84
   let q124 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   have q125 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q124 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q126 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q125 q78
   have q127 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q2 q18) (Tropic.X.NF.atom q8 q2) (Tropic.X.NF.atom q8 q18) q126
   let q128 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q124
   have q131 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q128 q87
   have q132 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q128 q87)
   have q133 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q131 q83 q132
   have q134 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q128
   have q135 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q8) q128 q87 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q75) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q128 q76 q134
   let q136 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q113
   have q137 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q128 q136
   have q138 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q135 q137
   have q140 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q136
   have q141 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q8) q128 q136 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q124) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q136 q125 q140
   have q142 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q17 q18) (Tropic.X.NF.atom q8 q17) (Tropic.X.NF.atom q8 q18) q141
   have q148 := fun (q1 : ¬q4 = q5) => have q103 := (fun (q101 : Tropic.Good q8 false false q19) => q1 (@Iff.mpr _ _ (@RTrop.eq compileScale q4 q5) (@Iff.mpr _ _ (Tropic.Op.eqSub q8 q17 q18) q101)) :);
     have q107 := (Tropic.X.G.lower _ _ _ q104 rfl q103 :); have q108 := (Tropic.Mag.weak q8 q22 q63 q13 q11 (Tropic.Pack.spot (Nat.pow 7 1)) q105 q19 (Tropic.Pack.spot (Nat.pow 7 7)) q106 q107 q14 q64 :); have q112 := (fun
     (q62 : Tropic.Cmp q8 q27 q19 q20) => have q109 := (Tropic.Mag.weak _ _ _ _ _ _ q106 _ _ (Tropic.spot_intro q8 q22 9 q20 7 rfl rfl) q62 q103 (Tropic.Mag.twoMark q8 q63) :); have q110 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q22 9 q20 7 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q11 7 rfl rfl) q100 (Tropic.Step.cmp_link _ _ _ _ q62 q103) _ (Tropic.Mag.plus _ _ _ _ q108 _ q109) (@Tropic.checked q8 q22 _ 7 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q67 q110) :) :); have q117 := (Tropic.X.D.small q8 false q19 true q20 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q87 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8)
     (⟨0, 1, 0⟩) q113)) q116 q112 :); have q123 := (fun (q120 : Tropic.Cmp q8 q27 q19 q21) => have q121 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 11 q21 7 rfl rfl) _ _ q105 (@Iff.mp _ _ (@Iff.refl _)
     (@Tropic.Op.impApp _ _ (@Scale.res_approx _ q2) (@Scale.small_mod _ _ qi2))) (Tropic.Step.cmp_link _ _ _ _ q120 q103) _ (@Tropic.Mag.plus q8 q22 q63 _ q108 _ (@Tropic.Mag.weak q8 q22 q63 q27 q19 _ q106 q21 _
     (Tropic.spot_intro q8 q22 11 q21 7 rfl rfl) q120 q103 (Tropic.Mag.twoMark q8 q63))) (@Tropic.checked q8 q22 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q67 q121) :) :);
     have q129 := (Tropic.X.D.small q8 false q19 false q21 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q128 q77) q127 q123 :); have q144 := (fun (q61 : ¬Tropic.Cmp q8 q27 q19 q16) => have q130 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.small _ false _ true _ _ q80 q61) q85 :); have q139 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q117 q119) (Tropic.X.D.plus _ _ _ _ _ _ q129 q130 q133) q138 :); have q143 := (@Iff.mpr _
     (Tropic.Good q8 false false q19) (Tropic.Op.eqSub q8 q17 q18) (Tropic.X.D.donePos _ _ _ _ q139 q142) :); (q1 (Iff.mpr (@RTrop.eq compileScale q4 q5) q143) :) :); have q145 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q144) q103 :); have q146 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 6 q16 7 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q11 7 rfl rfl) q60 q145 _ (@Tropic.Mag.plus q8 q22 q24 _
     (@Tropic.Mag.weak q8 q22 q24 q13 q11 _ q105 q19 _ q106 q107 q14 q54) _ (@Tropic.Mag.weak q8 q22 q24 q27 q19 _ q106 q16 _ (Tropic.spot_intro q8 q22 6 q16 7 rfl rfl) (Classical.byContradiction q144) q103 (Tropic.Mag.twoMark q8 q24)))
     (@Tropic.checked q8 q22 _ 7 rfl rfl) :); have q147 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q36) q146 :); (Tropic.Mag.finish _ _ q147 :)
   exact Classical.byContradiction q148)
