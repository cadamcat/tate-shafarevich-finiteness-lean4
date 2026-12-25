-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Flux.Potential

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
variable (d : Menu p) {a b : p.Seat}

/-- Cross-tilt splice inequality: gain includes tilt gap times mass moved. -/
theorem cross (t s : z.G.R) {f : a.X ⟶ₕ b.X} (h : Moves a b f)
    (x : a.X.Sector) (y : b.X.Sector) :
    d.pot t a x + d.pot s b y + (t-s)*(x.image f).totalLeak y ≤
      d.pot t a (x ⊓ y.preimage f) + d.pot s b (x.image f ⊔ y) := by
  rw [Sector.totalLeak_sup,d.pot_change s b y t,d.pot_change s b _ t]
  linarith [d.pot_splice t h x y]

theorem cross_lattice (t s : z.G.R) (x y : a.X.Sector) :
    d.pot t a x + d.pot s a y + (t-s)*x.totalLeak y ≤
      d.pot t a (x ⊓ y) + d.pot s a (x ⊔ y) := by
  rw [Sector.totalLeak_sup,d.pot_change s a y t,d.pot_change s a _ t]
  linarith [d.pot_supermod t a x y]

namespace Peak
variable {d} {t s : z.G.R} {x y : a.X.Sector}

theorem adjust (hx : d.Peak t a x) (hy : d.Peak s a y) (st : s ≤ t) :
    d.Peak s a (x ⊔ y) := by
  apply hy.transfer
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Scale.R.val (pot d s a y)
   have q3 := Input.instLightGMarks z
   let q4 := Scale.R.val (pot d s a (x ⊔ y))
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   let q8 := Scale.R.val (pot d t a (x ⊓ y))
   let q9 := Scale.R.val (pot d t a x)
   let q10 := q8 - q9
   let q11 := max q10 0
   have q12 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v feeScale) q7 q11) (@Iff.refl _) (hx (x ⊓ y))
   let q14 := Tropic.Step.two q6
   let q15 := q2 - q4
   let q16 := max q15 0
   let q18 := Tropic.Step.zero q6
   let q19 := Tropic.Op.sub q6 q16 q18
   have q22 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 10 rfl)
   have q23 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) (Ej 10) q7) (@Iff.refl _) q22
   have q24 := Tropic.Step.cmp_link q6 (Scale.v feeScale) (Ej 10) q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q23)
   let q25 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q26 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q25
   have q27 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q26
   have q28 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) _ (Tropic.Op.subRow q6 q16 q18) (Tropic.X.NF.atom q6 q16) (@Eq.refl (Hy ℝ) q18) q27
   let q33 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   have q34 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q35 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q36 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q35
   have q37 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q36
   have q38 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q34 q37
   have q39 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q2 q4) (Tropic.X.NF.atom q6 q2) (Tropic.X.NF.atom q6 q4) q38
   have q40 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q41 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q42 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q26
   let q43 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q35
   have q44 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q6) q43 q26 q36 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q26 q41 q42
   have q45 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q44 q40 q27
   have q46 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q16 q15) (Tropic.X.NF.atom q6 q16) q39 q45
   have q51 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
   have q52 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q53 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q25
   have q54 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q43 q26 q36 q53 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q41 q52 q51
   have q55 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q54 q40 q51
   let q57 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q58 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q57
   have q60 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q61 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q33
   let q62 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q57
   have q63 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q61 q62
   have q64 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q36 q53) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q62 q61)
   have q65 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q63 q64
   let q67 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   have q68 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q69 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
   have q70 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q69
   have q71 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q68 q70
   have q72 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q8 q9) (Tropic.X.NF.atom q6 q8) (Tropic.X.NF.atom q6 q9) q71
   have q73 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q58
   have q74 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q75 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q58
   let q76 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q67
   let q77 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q67
   have q78 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q6) q76 q58 q77 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q58 q74 q75
   have q79 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q80 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q78 q79 q73
   have q81 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q11 q10) (Tropic.X.NF.atom q6 q11) q72 q80
   have q82 := Tropic.X.D.good _ true q16 false _ _ q81 (Tropic.Op.maxX q6 q10 q18)
   let q83 := Scale.R.val (Sector.totalLeak x y)
   let q84 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q83 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   have q85 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q84
   have q86 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) (Scale.R.val t) _ _ _ 1 q85
   have q87 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 rfl
   have q88 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) (Scale.R.val s) _ _ _ 1 q85
   have q89 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q88 rfl
   let q90 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val t) (nat_lit 1) q84
   let q91 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q90
   let q92 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val s) (nat_lit 1) q84
   let q93 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q92
   have q94 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q91 q93
   have q95 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q87 q89 q94
   let q96 := Scale.R.val (t - s) * q83
   have q97 := Tropic.Op.subRow q6 (Scale.R.val t) (Scale.R.val s)
   let q98 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val s) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   have q99 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q98 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q100 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val t) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q6))))
   have q101 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q99 q100
   have q102 := Tropic.X.NF.sub _ _ _ _ _ _ _ q97 (Tropic.X.NF.atom q6 (Scale.R.val t)) (Tropic.X.NF.atom q6 (Scale.R.val s)) q101
   let q103 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q91 q93
   have q104 := Tropic.X.NF.mul q6 (Scale.R.val t - Scale.R.val s) q83 q96 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6)
     (Scale.R.val t) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q98)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q84) q103 (@Eq.refl
     (Hy ℝ) q96) q102 (Tropic.X.NF.atom q6 q83) q95
   have q105 := Tropic.Op.subRow q6 (Scale.R.val s) (Scale.R.val t)
   have q106 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val t) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q107 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q98)
   have q108 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q106 q107
   have q109 := Tropic.X.NF.sub _ _ _ _ _ _ _ q105 (Tropic.X.NF.atom q6 (Scale.R.val s)) (Tropic.X.NF.atom q6 (Scale.R.val t)) q108
   have q110 := Tropic.Op.leSub q6 (Scale.R.val s) (Scale.R.val t)
   have q111 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Scale.R.val s) (Scale.R.val t))) q110 (Iff.mp (@RTrop.le z.G s t) st)
   have q112 := Tropic.X.D.good _ _ (Scale.R.val t - Scale.R.val s) _ _ _ q109 q111
   have q113 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q98 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q114 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q106 q113 q51
   have q115 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q112 q114) q102
   have q116 := Tropic.Step.prod_sign q6 (Scale.R.val t - Scale.R.val s) q83 q96 rfl false false q115 (@Iff.mp _ _ (@RTrop.le _ _ _) (@Sector.totalLeak_nonneg _ _ _ _ x y))
   have q117 := Tropic.X.D.good q6 true q16 false q96 q103 q104 q116
   have q118 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q76 q93
   have q119 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q93
   let q120 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q33
   have q121 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q6) q61 q93 q120 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q93 q34 q119
   have q122 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q79 q121 q119
   have q123 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q122 q118
   let q124 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q91 q36
   let q125 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q76 q93
   have q126 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q124 q125
   have q127 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q123 q126
   let q128 := Scale.R.val (pot d t a x + pot d s a y) + Scale.R.val ((t - s) * Sector.totalLeak x y)
   let q129 := q8 + q4
   have q130 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q76 q36
   let q131 := q9 + q2
   let q132 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q36 q76
   have q133 := Tropic.X.NF.add q6 q9 q2 q131 q76 q36 q132 (@Eq.refl (Hy ℝ) q131) (Tropic.X.NF.atom q6 q9) (Tropic.X.NF.atom q6 q2) q130
   have q134 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q36 q91
   have q135 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q36 q76 q91 q93 q124 q125 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q124 q125) q134 q118 q126
   have q136 := Tropic.X.NF.add q6 q131 q96 q128 q132 q103 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q124 q125) (@Eq.refl (Hy ℝ) q128) q133 q104 q135
   have q137 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q69 q120
   let q138 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q69 q120
   have q139 := Tropic.X.NF.add q6 q8 q4 q129 q69 q120 q138 (@Eq.refl (Hy ℝ) q129) (Tropic.X.NF.atom q6 q8) (Tropic.X.NF.atom q6 q4) q137
   have q140 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q128 q129) q136 q139 q127
   have q141 := @Iff.mp (Scale.R.val (pot d t a x + pot d s a y + (t - s) * Sector.totalLeak x y) ≤ Scale.R.val (pot d t a (x ⊓ y) + pot d s a (x ⊔ y))) (Tropic.Good q6 true true (Tropic.Op.sub q6 q128 q129)) (Tropic.Op.leSub q6 q128 q129)
     (@Iff.mp _ _ (@RTrop.le _ _ _) (@cross_lattice z qi1 m p d a t s x y))
   have q142 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q92 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q143 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q61 q93 q120 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q92) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q34 q142 q51
   have q144 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q79 q143 q51
   have q145 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q74 q144 q51
   have q146 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q147 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q148 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q91 q36 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q90) q43 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q146 q147 q51
   have q149 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q148 q145 q51
   have q150 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q140 q141) q149
   have q151 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q77 q138
   have q152 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q120
   have q153 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q6) q120 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q92) q93 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q120 q142 q152
   have q154 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q153 q137
   have q155 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q154 q151
   have q156 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q43
   have q157 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q90) q43 q91 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q43 q146 q156
   have q158 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q43 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q77 q138)
   have q159 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q157 q155 q158
   have q160 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q58 q120
   have q161 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q120
   have q162 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q6) q69 q120 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q6)))) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q120 q79 q161
   have q163 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q78 q162 q160
   have q164 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q43 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q58 q120)
   have q165 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q163 q164
   have q166 := Tropic.X.D.plus _ _ _ _ _ _ q82 (Tropic.X.D.plus _ _ _ _ _ _ q117 q150 q159) q165
   have q167 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q53
   have q168 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q6) q36 q53 q43 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q53 q147 q167
   have q169 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q170 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q62 q61 q58 q120 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q169 q34 q51
   have q171 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q53
   have q172 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q36 q53) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q62 q61) q43 (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q6) q58 q120) q53 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q53 q168 q170 q171
   have q173 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q181 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 0 (fun h => q11) (Tropic.fork q6 1 (fun h => q7) fun h => q16) }
   have q184 := Tropic.checked q6 q181 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have q186 := fun (q1 : ¬AlmostLE (Scale.v feeScale) q2 q4) => have q21 := (fun (q20 : ¬Tropic.Cmp q6 (Scale.v feeScale) q7 q16) => q1 (@Iff.mpr _ _ (@Iff.refl _) q20) :); have q31 := (fun (q17 : ¬Tropic.Cmp q6 q14 q16 q19) =>
     have q29 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q28 q17) (Tropic.X.NF.atom q6 q16) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) q24 q29 :) :); have q32 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q21) q24 :); have q49 := (fun (q47 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q16 q15)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q32 (Tropic.Op.maxComp q6 q15 q18 q47) :);
     have q50 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q49) :); have q56 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q46 q50) q55 :); have q179 := (fun (q13 : ¬Tropic.Cmp q6 q14 q16 q11) =>
     have q59 := (Tropic.X.D.small q6 true q16 true q11 q58 (Tropic.X.NF.atom q6 q11) q13 :); have q66 := (Tropic.X.D.plus _ _ _ _ _ _ q56 (Tropic.X.D.negate _ _ _ _ _ q59 q60) q65 :); have q174 := (Tropic.X.D.doneNeg q6 true q16 q53 q26
     (Tropic.X.D.plus _ _ _ _ _ _ q66 q166 q172) (Tropic.X.NF.atom q6 q16) q173 :); have q175 := (Tropic.X.D.good _ _ q19 _ _ q26 (Tropic.X.NF.atom q6 q16) q174 :); have q176 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q175 q52) q28 q173 :); have q177 := (Tropic.Step.sign_zero _ q19 (Tropic.Op.maxY q6 q15 q18) q176 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q32 q177 :) :);
     have q180 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q179) q32 :); have q182 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q181 1 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q181 2 q16 7 rfl rfl)
     (Classical.byContradiction q21) q24 (Tropic.Mag.rootMark q6 (Scale.v feeScale)) :); have q183 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q181 2 q16 7 rfl rfl) _ _ (Tropic.spot_intro q6 q181 0 q11 7 rfl rfl)
     (Classical.byContradiction q179) q32 (Tropic.Mag.twoMark q6 (Scale.v feeScale)) :); have q185 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q181 0 q11 7 rfl rfl) _ _ (Tropic.spot_intro q6 q181 1 q7 7 rfl rfl) q12 q180 _
     (Tropic.Mag.plus _ _ _ _ q182 _ q183) q184 :); (Tropic.Mag.finish _ _ q185 :)
   exact Classical.byContradiction q186)

/-- For visible tilt gap, high-tilt peak maps into low-tilt peak
  through fee scale. -/
theorem crossLeak {f : a.X ⟶ₕ b.X} {y : b.X.Sector} (hx : d.Peak t a x) (hy : d.Peak s b y)
    (h : Moves a b f) (st : s < t) (gap : ¬ feeScale.Tiny (t-s).val) :
    feeScale.Tiny ((x.image f).totalLeak y).val := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := Input.instLightGMarks z
   let q3 := Scale.R.val (Sector.totalLeak (Sector.image f x) y)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Scale.v feeScale
   let q7 := Tropic.Step.one q5
   let q8 := Scale.R.val (pot d s b (Sector.image f x ⊔ y))
   let q9 := Scale.R.val (pot d s b y)
   let q10 := q8 - q9
   let q11 := max q10 0
   have q12 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q7 q11) (@Iff.refl _) (hy (Sector.image f x ⊔ y))
   let q14 := Tropic.Step.two q5
   let q15 := Scale.R.val (t - s) * q3
   let q17 := Scale.R.val t - Scale.R.val s
   have q18 := Iff.refl (¬Scale.Tiny feeScale (Scale.R.val (t - s)))
   have q20 := fun (q16 : ¬Tropic.Cmp q5 q6 q7 q17) => @Iff.mp _ (¬¬Grow q6 1 (Scale.R.val (t - s))) q18 gap (@Iff.mpr _ _ (@Iff.refl _) q16)
   have q21 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 10 rfl)
   have q22 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 10) q7) (@Iff.refl _) q21
   have q23 := Tropic.Step.cmp_link q5 q6 (Ej 10) q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q22)
   have q24 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q23
   have q29 := Tropic.Op.ltNot q5 (Scale.R.val s) (Scale.R.val t)
   have q31 := fun (q28 : ¬Tropic.Good q5 true false q17) => Iff.mp q29 (Iff.mp (@RTrop.lt z.G s t) st) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ _) (@Tropic.Step.sign_cover q5 q17 q28))
   have q32 := Tropic.Step.prod_sign q5 q17 q3 q15 rfl false false (Classical.byContradiction q31) (@Iff.mp _ _ (@RTrop.le _ _ _) (@Sector.totalLeak_nonneg _ _ _ _ _ y))
   let q33 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val s) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q34 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q5) q33
   have q35 := @Cash.Proof.preR _ (Tropic.X.NF.setup q5) q3 _ _ _ 1 q34
   have q36 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q35 rfl
   let q37 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val t) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q38 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q5) q37
   have q39 := @Cash.Proof.preR _ (Tropic.X.NF.setup q5) q3 _ _ _ 1 q38
   have q40 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
   let q41 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q3 (nat_lit 1) q33
   let q42 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q41
   let q43 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q3 (nat_lit 1) q37
   let q44 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q43
   have q45 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q42 q44
   have q46 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q36 q40 q45
   have q47 := Tropic.Op.subRow q5 (Scale.R.val t) (Scale.R.val s)
   have q48 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q49 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q37)
   have q50 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q48 q49
   have q51 := Tropic.X.NF.sub _ _ _ _ _ _ _ q47 (Tropic.X.NF.atom q5 (Scale.R.val t)) (Tropic.X.NF.atom q5 (Scale.R.val s)) q50
   let q52 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q42 q44
   have q53 := Tropic.X.NF.mul q5 q17 q3 q15 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q33) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q37))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) q52 (@Eq.refl (Hy ℝ) q15) q51 (Tropic.X.NF.atom q5 q3) q46
   let q54 := (t - s) * Sector.totalLeak (Sector.image f x) y
   let q55 := Scale.R.val (pot d t a x + pot d s b y) + Scale.R.val q54
   let q56 := Scale.R.val (pot d t a x)
   let q57 := q56 + q9
   let q58 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q56 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   let q59 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q58
   let q60 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   let q61 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q60
   let q62 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q61 q59
   have q63 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) q59 q61
   have q64 := Tropic.X.NF.add q5 q56 q9 q57 q59 q61 q62 (@Eq.refl (Hy ℝ) q57) (Tropic.X.NF.atom q5 q56) (Tropic.X.NF.atom q5 q9) q63
   have q65 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q59 q44
   let q66 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q59 q44
   have q67 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q42 q66
   have q68 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q65 q67
   let q69 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q42 q66
   have q70 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q61 q69
   have q71 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q68 q70
   have q72 := Tropic.X.NF.add q5 q57 q15 q55 q62 q52 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q61 q69) (@Eq.refl (Hy ℝ) q55) q64 q53 q71
   have q73 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q61
   let q74 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q75 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q76 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q75 q73
   have q77 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q42
   let q78 := Scale.R.val (pot d t a (x ⊓ Sector.preimage f y))
   let q79 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q78 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q80 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q81 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q80 q77
   have q82 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q81 q67
   have q83 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q76 q82 q70
   let q84 := q78 + q8
   let q85 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q79
   let q86 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q74
   have q87 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) q85 q86
   have q88 := Tropic.X.NF.add q5 q78 q8 q84 q85 q86 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q86 q85) (@Eq.refl (Hy ℝ) q84) (Tropic.X.NF.atom q5 q78) (Tropic.X.NF.atom q5 q8) q87
   have q89 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q55 q84) q72 q88 q83
   have q90 := @Iff.mp (Scale.R.val (pot d t a x + pot d s b y + q54) ≤ Scale.R.val (pot d t a (x ⊓ Sector.preimage f y) + pot d s b (Sector.image f x ⊔ y))) (Tropic.Good q5 true true (Tropic.Op.sub q5 q55 q84)) (Tropic.Op.leSub q5 q55 q84)
     (@Iff.mp _ _ (@RTrop.le _ _ _) (@cross z qi1 m p d a b t s f h x y))
   have q91 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
   have q92 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q93 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q75 q92 q91
   have q94 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q95 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q41
   have q96 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q42 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q79) q95 q85 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q94 q80 q91
   have q97 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q98 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q99 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q43
   have q100 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q59 q44 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q58) q99 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q97 q98 q91
   have q101 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q96 q100 q91
   have q102 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q93 q101 q91
   have q103 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q15 _ _ _ q89 q90) q102
   let q105 := q78 - q56
   let q106 := max q105 0
   have q107 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q7 q106) (@Iff.refl _) (hx (x ⊓ Sector.preimage f y))
   let q109 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q11) (Tropic.fork q5 1 (fun h => q7) fun h => q3)) (Tropic.fork q5 3 (fun h => q17) (Tropic.fork q5 4 (fun h => q15) fun h => q106)) }
   have q110 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q109 1 q7 13 rfl rfl)
   have q112 := Tropic.Mag.ofUnit q5 q109 q6 (Tropic.Pack.spot (Nat.pow 13 1)) q110
   have q115 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q109 1 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q109 3 q17 13 rfl rfl) (Classical.byContradiction q20) q23 (Tropic.Mag.rootMark q5 q6)
   let q122 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q106 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   let q123 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q122
   have q125 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q122 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q126 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q122
   let q128 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q86 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q60)
   have q129 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q128 q126
   have q130 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q128 q126) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q95 q85)
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q58) q99))
   have q131 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q129 q130
   have q132 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q133 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q85
   have q134 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q5) q85 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q58) q59 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q85 q132 q133
   have q135 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q78 q56) (Tropic.X.NF.atom q5 q78) (Tropic.X.NF.atom q5 q56) q134
   have q136 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q123
   have q137 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q80 q97 q91
   have q138 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q137 q136
   have q139 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q106 q105) (Tropic.X.NF.atom q5 q106) q135 q138
   have q140 := Tropic.X.D.good _ true q15 false _ _ q139 (Tropic.Op.maxX q5 q105 (Tropic.Step.zero q5))
   have q141 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q142 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q86
   have q143 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q5) q86 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q60) q61 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q86 q141 q142
   have q144 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q8 q9) (Tropic.X.NF.atom q5 q8) (Tropic.X.NF.atom q5 q9) q143
   let q145 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   let q146 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q145
   have q147 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q146
   have q148 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q93 q147
   have q149 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q11 q10) (Tropic.X.NF.atom q5 q11) q144 q148
   have q150 := Tropic.X.D.good _ true q15 false _ _ q149 (Tropic.Op.maxX q5 q10 (Tropic.Step.zero q5))
   have q152 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q145 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q154 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q145 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q155 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q74) q61
   have q156 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q155
   have q157 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q154 q156
   have q158 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) q123 q155
   have q159 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q155 q123) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q79) q59)
   have q160 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q158 q159
   have q162 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q122 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q163 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q164 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q86 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q60) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q74) q61 (@Cash.Proof.z (Hy ℝ)
     (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q163 q141 q91
   have q165 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q164 q162 q91
   have q166 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q95 q99
   have q167 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q168 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q95
   have q169 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q5) q95 q85 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q79) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q95 q167 q168
   have q170 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q99
   have q171 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q58) q99 q59 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q99 q132 q170
   have q172 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q169 q171 q166
   have q173 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q95 q99)
   have q174 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q165 q172 q173
   have q176 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q177 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q178 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q95 q99 q42 q44 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q176 q177 q91
   have q186 := fun (q1 : ¬Scale.Tiny feeScale q3) => have q26 := (fun (q25 : ¬Tropic.Cmp q5 q6 q7 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :); have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q23 :);
     have q111 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q109 1 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q109 2 q3 13 rfl rfl) (Classical.byContradiction q26) q23 (Tropic.Mag.rootMark q5 q6) :);
     have q113 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q109 3 q17 13 rfl rfl) _ _ (Tropic.spot_intro q5 q109 2 q3 13 rfl rfl) _ _ (Tropic.spot_intro q5 q109 4 q15 13 rfl rfl) (@Eq.refl (Hy ℝ) q15)
     (Tropic.Step.prod_nz q5 q17 q3 q15 rfl q24 q27) :); have q114 := (Tropic.Mag.negUnit q5 q109 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 4)))) q113 :); have q117 := (Tropic.Mag.ofUnit q5 q109 q6 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 4))))) q114 :); have q121 := (fun (q104 : Tropic.Cmp q5 q14 q15 q106) => have q108 := (Tropic.Step.cmp_link _ _ _ _ q104 (Tropic.Step.prod_nz q5 q17 q3 q15 rfl q24 q27) :); have q116 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q109 4 q15 13 rfl rfl) _ _ (Tropic.spot_intro q5 q109 5 q106 13 rfl rfl) q104 (Tropic.Step.prod_nz q5 q17 q3 q15 rfl q24 q27) (Tropic.Mag.twoMark q5 q6) :); have q118 := (Tropic.Mag.plus _ _ _ _ q115 _ q116 :);
     have q119 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q112 _ q111) _ (Tropic.Mag.plus _ _ _ _ q117 _ q118) :); have q120 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 5 q106 13 rfl rfl) _ _
     (@Tropic.spot_intro q5 _ 1 q7 13 rfl rfl) q107 q108 _ q119 (@Tropic.checked q5 q109 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q120 :) :); have q124 := (Tropic.X.D.small q5 true q15 true q106 q123 (@Tropic.X.NF.atom q5 _) q121 :);
     have q127 := (Tropic.X.D.negate q5 true q15 q123 q126 q124 q125 :); have q181 := (fun (q13 : ¬Tropic.Cmp q5 q14 q15 q11) => have q151 := (Tropic.X.D.small q5 true q15 true q11 q146 (Tropic.X.NF.atom q5 q11) q13 :);
     have q153 := (Tropic.X.D.negate q5 true q15 q146 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q145) q151 q152 :); have q161 := (Tropic.X.D.plus _ _ _ _ _ _ q140 (Tropic.X.D.plus _ _ _ _ _ _ q153 q150 q157) q160 :);
     have q175 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q103 q127 q131) q161 q174 :); have q179 := (Tropic.X.D.doneNeg q5 true q15 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q95 q99) q52 q175 q53 q178 :);
     (Tropic.Step.prod_nz q5 q17 q3 q15 rfl q24 q27 (Tropic.Step.sign_zero _ _ q32 q179) :) :); have q182 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q181) (Tropic.Step.prod_nz q5 q17 q3 q15 rfl q24 q27) :);
     have q183 := (Tropic.Mag.plus _ _ _ _ q117 _ (@Tropic.Mag.plus q5 q109 q6 _ q115 _ (@Tropic.Mag.weak q5 q109 q6 q14 q15 _ (Tropic.spot_intro q5 q109 4 q15 13 rfl rfl) q11 _ (@Tropic.spot_intro q5 q109 0 q11 13 rfl rfl)
     (Classical.byContradiction q181) (Tropic.Step.prod_nz q5 q17 q3 q15 rfl q24 q27) (Tropic.Mag.twoMark q5 q6))) :); have q184 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q112 _ q111) _ q183 :);
     have q185 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) q12 q182 _ q184 (@Tropic.checked q5 q109 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q185 :)
   exact Classical.byContradiction q186)

theorem drop (hx : d.Peak t a x) (hy : d.Peak s a y)
    (st : s < t) (gap : ¬ feeScale.Tiny (t-s).val) :
    feeScale.Tiny (x.totalLeak y).val := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := Input.instLightGMarks z
   let q3 := Scale.R.val (Sector.totalLeak x y)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Scale.v feeScale
   let q7 := Tropic.Step.one q5
   let q8 := Scale.R.val (pot d s a (x ⊔ y))
   let q9 := Scale.R.val (pot d s a y)
   let q10 := q8 - q9
   let q11 := max q10 0
   have q12 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q7 q11) (@Iff.refl _) (hy (x ⊔ y))
   let q14 := Tropic.Step.two q5
   let q15 := Scale.R.val (t - s) * q3
   let q17 := Scale.R.val t - Scale.R.val s
   have q18 := Iff.refl (¬Scale.Tiny feeScale (Scale.R.val (t - s)))
   have q20 := fun (q16 : ¬Tropic.Cmp q5 q6 q7 q17) => @Iff.mp _ (¬¬Grow q6 1 (Scale.R.val (t - s))) q18 gap (@Iff.mpr _ _ (@Iff.refl _) q16)
   have q21 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 10 rfl)
   have q22 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 10) q7) (@Iff.refl _) q21
   have q23 := Tropic.Step.cmp_link q5 q6 (Ej 10) q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q22)
   have q24 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q23
   have q29 := Tropic.Op.ltNot q5 (Scale.R.val s) (Scale.R.val t)
   have q31 := fun (q28 : ¬Tropic.Good q5 true false q17) => Iff.mp q29 (Iff.mp (@RTrop.lt z.G s t) st) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ _) (@Tropic.Step.sign_cover q5 q17 q28))
   have q32 := Tropic.Step.prod_sign q5 q17 q3 q15 rfl false false (Classical.byContradiction q31) (@Iff.mp _ _ (@RTrop.le _ _ _) (@Sector.totalLeak_nonneg _ _ _ _ x y))
   let q33 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val s) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q34 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q5) q33
   have q35 := @Cash.Proof.preR _ (Tropic.X.NF.setup q5) q3 _ _ _ 1 q34
   have q36 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q35 rfl
   let q37 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val t) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q38 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q5) q37
   have q39 := @Cash.Proof.preR _ (Tropic.X.NF.setup q5) q3 _ _ _ 1 q38
   have q40 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
   let q41 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q3 (nat_lit 1) q33
   let q42 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q41
   let q43 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q3 (nat_lit 1) q37
   let q44 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q43
   have q45 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q42 q44
   have q46 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q36 q40 q45
   have q47 := Tropic.Op.subRow q5 (Scale.R.val t) (Scale.R.val s)
   have q48 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q49 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q37)
   have q50 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q48 q49
   have q51 := Tropic.X.NF.sub _ _ _ _ _ _ _ q47 (Tropic.X.NF.atom q5 (Scale.R.val t)) (Tropic.X.NF.atom q5 (Scale.R.val s)) q50
   let q52 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q42 q44
   have q53 := Tropic.X.NF.mul q5 q17 q3 q15 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q33) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q37))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) q52 (@Eq.refl (Hy ℝ) q15) q51 (Tropic.X.NF.atom q5 q3) q46
   let q54 := Scale.R.val (pot d t a x + pot d s a y) + Scale.R.val ((t - s) * Sector.totalLeak x y)
   let q55 := Scale.R.val (pot d t a x)
   let q56 := q55 + q9
   let q57 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q55 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   let q58 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q57
   let q59 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   let q60 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q59
   let q61 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q60 q58
   have q62 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) q58 q60
   have q63 := Tropic.X.NF.add q5 q55 q9 q56 q58 q60 q61 (@Eq.refl (Hy ℝ) q56) (Tropic.X.NF.atom q5 q55) (Tropic.X.NF.atom q5 q9) q62
   have q64 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q58 q44
   let q65 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q58 q44
   have q66 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q42 q65
   have q67 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q64 q66
   let q68 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q42 q65
   have q69 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q60 q68
   have q70 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q67 q69
   have q71 := Tropic.X.NF.add q5 q56 q15 q54 q61 q52 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q60 q68) (@Eq.refl (Hy ℝ) q54) q63 q53 q70
   have q72 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q60
   let q73 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q74 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q73 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q75 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q74 q72
   have q76 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q42
   let q77 := Scale.R.val (pot d t a (x ⊓ y))
   let q78 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q77 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q79 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q80 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q79 q76
   have q81 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q80 q66
   have q82 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q75 q81 q69
   let q83 := q77 + q8
   let q84 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q78
   let q85 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q73
   have q86 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) q84 q85
   have q87 := Tropic.X.NF.add q5 q77 q8 q83 q84 q85 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q85 q84) (@Eq.refl (Hy ℝ) q83) (Tropic.X.NF.atom q5 q77) (Tropic.X.NF.atom q5 q8) q86
   have q88 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q54 q83) q71 q87 q82
   have q89 := @Iff.mp (Scale.R.val (pot d t a x + pot d s a y + (t - s) * Sector.totalLeak x y) ≤ Scale.R.val (pot d t a (x ⊓ y) + pot d s a (x ⊔ y))) (Tropic.Good q5 true true (Tropic.Op.sub q5 q54 q83)) (Tropic.Op.leSub q5 q54 q83)
     (@Iff.mp _ _ (@RTrop.le _ _ _) (@cross_lattice z qi1 m p d a t s x y))
   have q90 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
   have q91 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q92 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q74 q91 q90
   have q93 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q94 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q41
   have q95 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q42 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q78) q94 q84 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q93 q79 q90
   have q96 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q97 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q98 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q43
   have q99 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q58 q44 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q57) q98 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q96 q97 q90
   have q100 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q95 q99 q90
   have q101 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q92 q100 q90
   have q102 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q15 _ _ _ q88 q89) q101
   let q104 := q77 - q55
   let q105 := max q104 0
   have q106 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q7 q105) (@Iff.refl _) (hx (x ⊓ y))
   let q108 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q11) (Tropic.fork q5 1 (fun h => q7) fun h => q3)) (Tropic.fork q5 3 (fun h => q17) (Tropic.fork q5 4 (fun h => q15) fun h => q105)) }
   have q109 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q108 1 q7 13 rfl rfl)
   have q111 := Tropic.Mag.ofUnit q5 q108 q6 (Tropic.Pack.spot (Nat.pow 13 1)) q109
   have q114 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q108 1 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q108 3 q17 13 rfl rfl) (Classical.byContradiction q20) q23 (Tropic.Mag.rootMark q5 q6)
   let q121 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q105 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   let q122 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q121
   have q124 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q121 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q125 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q121
   let q127 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q85 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q59)
   have q128 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q127 q125
   have q129 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q127 q125) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q94 q84)
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q57) q98))
   have q130 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q128 q129
   have q131 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q132 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q84
   have q133 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q5) q84 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q57) q58 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q84 q131 q132
   have q134 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q77 q55) (Tropic.X.NF.atom q5 q77) (Tropic.X.NF.atom q5 q55) q133
   have q135 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q122
   have q136 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q79 q96 q90
   have q137 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q136 q135
   have q138 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q105 q104) (Tropic.X.NF.atom q5 q105) q134 q137
   have q139 := Tropic.X.D.good _ true q15 false _ _ q138 (Tropic.Op.maxX q5 q104 (Tropic.Step.zero q5))
   have q140 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q141 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q85
   have q142 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q5) q85 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q59) q60 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q85 q140 q141
   have q143 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q8 q9) (Tropic.X.NF.atom q5 q8) (Tropic.X.NF.atom q5 q9) q142
   let q144 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   let q145 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q144
   have q146 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q145
   have q147 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q92 q146
   have q148 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q11 q10) (Tropic.X.NF.atom q5 q11) q143 q147
   have q149 := Tropic.X.D.good _ true q15 false _ _ q148 (Tropic.Op.maxX q5 q10 (Tropic.Step.zero q5))
   have q151 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q144 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q153 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q144 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q154 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q73) q60
   have q155 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q154
   have q156 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q153 q155
   have q157 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) q122 q154
   have q158 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q154 q122) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q78) q58)
   have q159 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q157 q158
   have q161 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q121 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q162 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q73 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q163 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q85 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q59) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q73) q60 (@Cash.Proof.z (Hy ℝ)
     (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q162 q140 q90
   have q164 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q163 q161 q90
   have q165 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q94 q98
   have q166 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q167 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q94
   have q168 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q5) q94 q84 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q78) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q94 q166 q167
   have q169 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q98
   have q170 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q57) q98 q58 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q98 q131 q169
   have q171 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q168 q170 q165
   have q172 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q94 q98)
   have q173 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q164 q171 q172
   have q175 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q176 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q177 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q94 q98 q42 q44 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q175 q176 q90
   have q185 := fun (q1 : ¬Scale.Tiny feeScale q3) => have q26 := (fun (q25 : ¬Tropic.Cmp q5 q6 q7 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :); have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q23 :);
     have q110 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q108 1 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q108 2 q3 13 rfl rfl) (Classical.byContradiction q26) q23 (Tropic.Mag.rootMark q5 q6) :);
     have q112 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q108 3 q17 13 rfl rfl) _ _ (Tropic.spot_intro q5 q108 2 q3 13 rfl rfl) _ _ (Tropic.spot_intro q5 q108 4 q15 13 rfl rfl) (@Eq.refl (Hy ℝ) q15)
     (Tropic.Step.prod_nz q5 q17 q3 q15 rfl q24 q27) :); have q113 := (Tropic.Mag.negUnit q5 q108 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 4)))) q112 :); have q116 := (Tropic.Mag.ofUnit q5 q108 q6 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 4))))) q113 :); have q120 := (fun (q103 : Tropic.Cmp q5 q14 q15 q105) => have q107 := (Tropic.Step.cmp_link _ _ _ _ q103 (Tropic.Step.prod_nz q5 q17 q3 q15 rfl q24 q27) :); have q115 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q108 4 q15 13 rfl rfl) _ _ (Tropic.spot_intro q5 q108 5 q105 13 rfl rfl) q103 (Tropic.Step.prod_nz q5 q17 q3 q15 rfl q24 q27) (Tropic.Mag.twoMark q5 q6) :); have q117 := (Tropic.Mag.plus _ _ _ _ q114 _ q115 :);
     have q118 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q111 _ q110) _ (Tropic.Mag.plus _ _ _ _ q116 _ q117) :); have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 5 q105 13 rfl rfl) _ _
     (@Tropic.spot_intro q5 _ 1 q7 13 rfl rfl) q106 q107 _ q118 (@Tropic.checked q5 q108 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q119 :) :); have q123 := (Tropic.X.D.small q5 true q15 true q105 q122 (@Tropic.X.NF.atom q5 _) q120 :);
     have q126 := (Tropic.X.D.negate q5 true q15 q122 q125 q123 q124 :); have q180 := (fun (q13 : ¬Tropic.Cmp q5 q14 q15 q11) => have q150 := (Tropic.X.D.small q5 true q15 true q11 q145 (Tropic.X.NF.atom q5 q11) q13 :);
     have q152 := (Tropic.X.D.negate q5 true q15 q145 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q144) q150 q151 :); have q160 := (Tropic.X.D.plus _ _ _ _ _ _ q139 (Tropic.X.D.plus _ _ _ _ _ _ q152 q149 q156) q159 :);
     have q174 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q102 q126 q130) q160 q173 :); have q178 := (Tropic.X.D.doneNeg q5 true q15 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q94 q98) q52 q174 q53 q177 :);
     (Tropic.Step.prod_nz q5 q17 q3 q15 rfl q24 q27 (Tropic.Step.sign_zero _ _ q32 q178) :) :); have q181 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q180) (Tropic.Step.prod_nz q5 q17 q3 q15 rfl q24 q27) :);
     have q182 := (Tropic.Mag.plus _ _ _ _ q116 _ (@Tropic.Mag.plus q5 q108 q6 _ q114 _ (@Tropic.Mag.weak q5 q108 q6 q14 q15 _ (Tropic.spot_intro q5 q108 4 q15 13 rfl rfl) q11 _ (@Tropic.spot_intro q5 q108 0 q11 13 rfl rfl)
     (Classical.byContradiction q180) (Tropic.Step.prod_nz q5 q17 q3 q15 rfl q24 q27) (Tropic.Mag.twoMark q5 q6))) :); have q183 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q111 _ q110) _ q182 :);
     have q184 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) q12 q181 _ q183 (@Tropic.checked q5 q108 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q184 :)
   exact Classical.byContradiction q185)

end Peak

/-- Safety of contenders at nonnegative tilt. -/
theorem safe_of_pot {t : z.G.R} {x : a.X.Sector} (ha : a.Rated) (ht : 0 ≤ t)
    (h : payScale.Mod (min (d.pot t a x) 0).val) :
    a.Safe x.lo ∧ a.Safe x.hi := by
  rw [d.safe_iff,d.safe_iff]
  rw [d.pot_change t a x 0,pot_zero] at h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := Input.instLightGMarks z
   let q3 := Scale.R.val (B d a x.lo)
   let q4 := Scale.R.val (B d a x.hi)
   have q5 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.one q7
   have q9 := @Iff.mp _ (¬Tropic.Cmp q7 (Ej 0) (Ej 14) q8) (@Iff.refl _) q5
   have q10 := Tropic.Step.cmp_link q7 (Scale.v payScale) (Ej 14) q8 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
   let q11 := B d a x.lo + B d a x.hi
   let q12 := q11 + D d a x.hi
   let q13 := q12 - (Sub.dim x.hi - Sub.dim x.lo)
   let q14 := @min (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (q13 - (t - 0) * Sector.mass x)) (@Scale.R.val z.G 0)
   let q15 := Scale.R.val (D d a x.hi)
   let q16 := @max (NSA.Obj.El (fixed ℝ)) _ q15 (@Scale.R.val z.G 0)
   have q17 := Tropic.spot_intro q7 ({ base := 9, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => Ej 14) fun h => q4)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => q14) fun h => q3) (Tropic.fork q7 5
     (fun h => q16) fun h => q15)) }) 0 q8 9 rfl rfl
   have q18 := Tropic.spot_intro q7 ({ base := 9, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => Ej 14) fun h => q4)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => q14) fun h => q3) (Tropic.fork q7 5
     (fun h => q16) fun h => q15)) }) 1 (Ej 14) 9 rfl rfl
   have q19 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Ej 0) (Scale.v payScale))
   have q20 := Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ q17 (And.right (EjS_cmp 14)) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.rightMark _ _ _ _ q19)
   have q21 := Tropic.checked q7 ({ base := 9, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => Ej 14) fun h => q4)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => q14) fun h => q3) (Tropic.fork q7 5
     (fun h => q16) fun h => q15)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9 1))))) 9 rfl rfl
   have q22 := Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ q18 q9 q10 _ q20 q21
   let q26 := Tropic.Step.two q7
   let q28 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q3 (@Scale.R.val z.G 0)
   let q31 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   have q32 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q33 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q31
   have q34 := Tropic.X.D.good q7 true q3 true q4 q33 (Tropic.X.NF.atom q7 q4) (@Iff.mp _ _ (@RTrop.le _ _ _) (@B_nonpos z qi1 m p d a _))
   have q44 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q45 := Tropic.Step.zero q7
   let q46 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   have q47 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q48 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q49 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q47 q48
   have q50 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q16 q15) (Tropic.X.NF.atom q7 q16) (Tropic.X.NF.atom q7 q15) q49
   have q51 := Tropic.X.D.good _ true q15 false _ _ q50 (Tropic.Op.maxX q7 q15 q45)
   have q52 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q53 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q46)
   have q54 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q52 q53
   let q58 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q46
   have q60 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q61 := Scale.R.val (Sub.dim x.lo)
   let q62 := Scale.R.val (Sub.dim x.hi)
   have q63 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q61 q62)) (Tropic.Op.leSub q7 q61 q62) (@Iff.mp _ _ (@RTrop.le _ _ _) (@Sub.dim_mono _ _ _ _ _ _ (@Sector.le _ _ _ _ x)))
   have q64 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q62 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q65 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q61 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q66 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q64 q65
   have q67 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q61 q62) (Tropic.X.NF.atom q7 q61) (Tropic.X.NF.atom q7 q62) q66
   have q68 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q61 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q69 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
   have q70 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q68 q64 q69
   have q71 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q3 _ _ _ q67 q63) q70
   have q72 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q46) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q61 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q62 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))))
   have q74 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q31) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q61 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q62 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))))
   have q75 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q46) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q61 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q7) q62 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q31))
   have q76 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q74 q75
   let q78 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) (Scale.R.val t) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q79 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q78
   let q80 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val t) (@Scale.R.val z.G 0)
   have q81 := Tropic.X.NF.sub q7 (Scale.R.val t) q45 q80 q78 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q78 (Tropic.Op.subRow q7 (Scale.R.val t) q45) (Tropic.X.NF.atom q7 (Scale.R.val t)) (@Eq.refl (Hy ℝ) q45) q79
   let q82 := Scale.R.val (Sector.mass x)
   let q83 := Scale.R.val (t - 0) * q82
   let q84 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q82 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   let q85 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) (Scale.R.val t) (nat_lit 1) q84)
   have q86 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q84
   have q87 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) (Scale.R.val t) _ _ _ 1 q86
   have q88 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q87 rfl
   have q89 := Tropic.X.NF.mul q7 q80 q82 q83 q78 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q84) q85 (@Eq.refl (Hy ℝ) q83) q81 (Tropic.X.NF.atom q7 q82) q88
   have q90 := Tropic.X.D.good q7 true q80 false (Scale.R.val t) q78 (Tropic.X.NF.atom q7 (Scale.R.val t)) (@Iff.mp _ _ (@RTrop.le _ _ t) ht)
   have q91 := Tropic.Step.prod_sign q7 q80 q82 q83 rfl false false (Tropic.X.D.donePos _ _ _ _ q90 q81) (@Iff.mp _ _ (@RTrop.le _ _ _) (@Sector.mass_nonneg _ _ _ _ x))
   let q92 := Scale.R.val q12 - Scale.R.val (Sub.dim x.hi - Sub.dim x.lo)
   let q93 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   let q94 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q93
   let q95 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q94 q58
   let q96 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q61 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q62 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   let q97 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q95 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q96 q33)
   have q98 := Tropic.Op.subRow q7 (Scale.R.val q11 + q15) (q62 - q61)
   have q99 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q94 q33
   have q100 := Tropic.X.NF.add q7 q3 q4 (q3 + q4) q94 q33 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q94 q33) rfl (Tropic.X.NF.atom q7 q3) (Tropic.X.NF.atom q7 q4) q99
   have q101 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q94 q58
   have q102 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q95 q33
   have q103 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q101 q102
   have q104 := Tropic.X.NF.add q7 (q3 + q4) q15 (Scale.R.val q11 + q15) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q94 q33) q58 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q95 q33) (@Eq.refl (Hy ℝ) (Scale.R.val q11 + q15)) q100
     (Tropic.X.NF.atom q7 q15) q103
   have q105 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q61 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q106 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q62 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q107 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q105 q106
   have q108 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q62 q61) (Tropic.X.NF.atom q7 q62) (Tropic.X.NF.atom q7 q61) q107
   have q109 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q33
   have q110 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q70 q109
   have q111 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q110 q102
   have q112 := Tropic.X.NF.sub q7 (Scale.R.val q11 + q15) (q62 - q61) q92 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q95 q33) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q61 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q62 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))) q97 q98 q104 q108 q111
   have q113 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q96 q33
   have q114 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q33
   have q115 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) (Scale.R.val t) (nat_lit 1) q84) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q116 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q115 q114
   have q117 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q116 q113
   have q118 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q95 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q96 q33)
   have q119 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q117 q118
   have q120 := Tropic.X.NF.sub _ q92 q83 (Scale.R.val q13 - Scale.R.val ((t - 0) * Sector.mass x)) _ _ _ (@Tropic.Op.subRow q7 _ q83) q112 q89 q119
   have q121 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q122 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q121 q114
   have q123 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q33 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) (Scale.R.val t) (nat_lit 1) q84))
   have q124 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q122 q123
   have q125 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q96 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q33 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) (Scale.R.val t)
     (nat_lit 1) q84)))
   have q126 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q124 q125
   have q127 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q95 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q96 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q33 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) (Scale.R.val t) (nat_lit 1) q84))))
   have q128 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q126 q127
   have q129 := Tropic.X.NF.sub _ _ _ _ _ _ _ (@Tropic.Op.subRow q7 _ q14) q120 (Tropic.X.NF.atom q7 q14) q128
   have q130 := Tropic.X.D.good _ true q3 false _ _ q129 (@Tropic.Op.minX q7 _ q45)
   have q131 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q132 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q131 q114
   have q133 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q132 q123
   have q134 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q133 q125
   have q135 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q134 q127
   have q137 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) (Scale.R.val t) (nat_lit 1) q84) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q138 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q137 q114
   have q139 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q138 q113
   have q140 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q139 q118
   have q142 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q94
   have q143 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q47 q142
   have q144 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q145 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q62 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q146 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q105 q145 q69
   have q147 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q146 q144 q69
   have q148 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q143 q147 q142
   have q151 := Tropic.X.NF.sub q7 q3 q45 q28 q94 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q94 (Tropic.Op.subRow q7 q3 q45) (Tropic.X.NF.atom q7 q3) (@Eq.refl (Hy ℝ) q45) q142
   have q152 := Tropic.X.D.good q7 true q28 true q3 q94 (Tropic.X.NF.atom q7 q3) (@Iff.mp _ _ (@RTrop.le _ _ _) (@B_nonpos z qi1 m p d a _))
   have q153 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q93 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q154 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q93 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q155 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q152 q153) q151 q154
   have q164 := fun (q24 : ¬Tropic.Cmp q7 (Scale.v payScale) q3 q8) => have q30 := (fun (q27 : ¬Tropic.Cmp q7 (Scale.v z.G) q8 q28) => @Iff.mp _ (¬¬Grow (Scale.v z.G) 1 q28) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.R.gap _ _ _)
     (@Iff.mpr _ _ (@Iff.refl _) (@Tropic.Step.cmp_z q7 _ q3 q8 q24))) (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q57 := (fun (q35 : Tropic.Promo q7 true q3 q15) => have q37 := (Tropic.Step.cmp_link _ q26 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q35) (Tropic.Step.cmp_z _ _ _ _ q24) :); have q42 := (fun (q36 : Tropic.Cmp q7 q26 q15 q16) => have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 5 q16 9 rfl rfl) _ _ q17
     (@Seat.Rated.D_upper _ qi1 _ _ _ ha d x.hi) (Tropic.Step.cmp_link _ _ _ _ q36 q37) (Tropic.Mag.rightMark _ _ _ _ q19) :); have q39 := (Tropic.Mag.plus _ _ _ _ q38 _ (@Tropic.Mag.plus q7 _ _ _ (@Tropic.Mag.weak q7 _ _ q26 q3 _
     (@Tropic.spot_intro q7 _ 4 q3 9 rfl rfl) q15 _ (@Tropic.spot_intro q7 _ 6 q15 9 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q35) (Tropic.Step.cmp_z _ _ _ _ q24) (@Tropic.Mag.twoMark q7 _)) _ (@Tropic.Mag.weak q7 _ _ q26 q15 _
     (@Tropic.spot_intro q7 _ 6 q15 9 rfl rfl) q16 _ (@Tropic.spot_intro q7 _ 5 q16 9 rfl rfl) q36 q37 (@Tropic.Mag.twoMark q7 _))) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _
     (@Tropic.spot_intro q7 _ 4 q3 9 rfl rfl) q24 q10 _ q39 (@Tropic.checked q7 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q22 q40) :) :); have q43 := (Tropic.X.D.small q7 true q15 true q16 (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (Tropic.X.NF.atom q7 q16) q42 :); have q55 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q43 q44) q51 q54 :); have q56 := (Tropic.X.D.doneNeg _ _ _ _ _ q55 (Tropic.X.NF.atom q7 q15) q47 :); (Tropic.Step.promo_sign _ _ _ _ q35 q56 :) :); have q59 := (Tropic.X.D.lack q7 q3 true q15 q58
     (Tropic.X.NF.atom q7 q15) q57 :); have q73 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q59 q60) q71 q72 :); have q77 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q34 q32) q73 q76 :); have q158 := (fun
     (q25 : ¬Tropic.Cmp q7 q26 q3 q14) => have q136 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.small q7 _ q3 _ q14 _ (@Tropic.X.NF.atom q7 q14) q25) q130 q135 :); have q141 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.good q7 true q3 false q83 q85 q89 q91) q136 q140 :); have q149 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q77 q141 q148) (Tropic.X.NF.atom q7 q3) :); have q150 := (Tropic.X.D.good q7 true q28 false q3 q94
     (Tropic.X.NF.atom q7 q3) q149 :); have q156 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q150 q151) q155 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q10 q156 :) :);
     have q159 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q158) (Tropic.Step.cmp_z _ _ _ _ q24) :); have q160 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 3 q14 9 rfl rfl) _ _ q17 h q159
     (Tropic.Mag.rightMark _ _ _ _ q19) :); have q161 := (Tropic.Mag.plus _ _ _ _ q160 _ (@Tropic.Mag.weak q7 _ _ q26 q3 _ (@Tropic.spot_intro q7 _ 4 q3 9 rfl rfl) q14 _ (@Tropic.spot_intro q7 _ 3 q14 9 rfl rfl)
     (Classical.byContradiction q158) (Tropic.Step.cmp_z _ _ _ _ q24) (@Tropic.Mag.twoMark q7 _)) :); have q162 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ (@Tropic.spot_intro q7 _ 4 q3 9 rfl rfl) q24 q10 _ q161
     (@Tropic.checked q7 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q22 q162) :)
   let q169 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q4 (@Scale.R.val z.G 0)
   have q172 := Tropic.X.D.good q7 true q4 true q3 q94 (Tropic.X.NF.atom q7 q3) (@Iff.mp _ _ (@RTrop.le _ _ _) (@B_nonpos z qi1 m p d a _))
   have q186 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q93) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q46)
   have q187 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q93) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q46))
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q61 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q62 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))))
   have q188 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q186 q187
   have q191 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q154 q47 q69
   have q192 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q146 q109
   have q193 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q191 q192 q109
   have q196 := Tropic.X.NF.sub q7 q4 q45 q169 q33 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q33 (Tropic.Op.subRow q7 q4 q45) (Tropic.X.NF.atom q7 q4) (@Eq.refl (Hy ℝ) q45) q114
   have q197 := Tropic.X.D.good q7 true q169 true q4 q33 (Tropic.X.NF.atom q7 q4) (@Iff.mp _ _ (@RTrop.le _ _ _) (@B_nonpos z qi1 m p d a _))
   have q198 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q197 q32) q196 q144
   have q207 := fun (q1 : ¬(Scale.Mod payScale q3 ∧ Scale.Mod payScale q4)) => have q166 := (fun (q23 : Tropic.Cmp q7 (Scale.v payScale) q4 q8) => have q165 := (@And.intro (Scale.Mod payScale q3) (Scale.Mod payScale q4)
     (Classical.byContradiction q164) q23 :); (q1 q165 :) :); have q171 := (fun (q168 : ¬Tropic.Cmp q7 (Scale.v z.G) q8 q169) => @Iff.mp _ (¬¬Grow (Scale.v z.G) 1 q169) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.R.gap _ _ _) (@Iff.mpr _ _
     (@Iff.refl _) (@Tropic.Step.cmp_z q7 _ q4 q8 q166))) (@Iff.mpr _ _ (@Iff.refl _) q168) :); have q183 := (fun (q173 : Tropic.Promo q7 true q4 q15) => have q176 := (fun (q174 : ¬Tropic.Cmp q7 q26 q15 q16) =>
     have q175 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.plus q7 _ q15 _ _ _ (@Tropic.X.D.negate q7 _ q15 _ _ (@Tropic.X.D.small q7 _ q15 _ q16 _ (Tropic.X.NF.atom q7 q16) q174) q44) q51 q54) (Tropic.X.NF.atom q7 q15) q47 :);
     (Tropic.Step.promo_sign _ _ _ _ q173 q175 :) :); have q177 := (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q173) (Tropic.Step.cmp_z _ _ _ _ q166) :); have q178 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q176) q177 :); have q179 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 5 q16 9 rfl rfl) _ _ q17 (@Seat.Rated.D_upper _ qi1 _ _ _ ha d x.hi) q178 (Tropic.Mag.rightMark _ _ _ _ q19) :);
     have q180 := (Tropic.Mag.plus _ _ _ _ q179 _ (@Tropic.Mag.plus q7 _ _ _ (@Tropic.Mag.weak q7 _ _ q26 q15 _ (@Tropic.spot_intro q7 _ 6 q15 9 rfl rfl) q16 _ (@Tropic.spot_intro q7 _ 5 q16 9 rfl rfl) (Classical.byContradiction q176) q177
     (@Tropic.Mag.twoMark q7 _)) _ (@Tropic.Mag.weak q7 _ _ q26 q4 _ (@Tropic.spot_intro q7 _ 2 q4 9 rfl rfl) q15 _ (@Tropic.spot_intro q7 _ 6 q15 9 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q173) (Tropic.Step.cmp_z _ _ _ _ q166)
     (@Tropic.Mag.twoMark q7 _))) :); have q181 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ (@Tropic.spot_intro q7 _ 2 q4 9 rfl rfl) q166 q10 _ q180 (@Tropic.checked q7 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q22 q181) :) :); have q184 := (Tropic.X.D.lack q7 q4 true q15 q58 (Tropic.X.NF.atom q7 q15) q183 :); have q185 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q184 q60)
     (@Tropic.X.D.negate q7 _ q4 q96 _ (@Tropic.X.D.good q7 _ q4 _ _ q96 q67 q63) q70) q72 :); have q189 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q172 q153) q185 q188 :); have q201 := (fun
     (q167 : ¬Tropic.Cmp q7 q26 q4 q14) => have q190 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good q7 true q4 false q83 q85 q89 q91) (@Tropic.X.D.plus q7 _ q4 _ _ _ (@Tropic.X.D.small q7 _ q4 _ q14 _ (Tropic.X.NF.atom q7 q14) q167)
     (@Tropic.X.D.good q7 _ q4 _ _ _ q129 (@Tropic.Op.minX q7 _ q45)) q135) q140 :); have q194 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q189 q190 q193) (Tropic.X.NF.atom q7 q4) :);
     have q195 := (Tropic.X.D.good q7 true q169 false q4 q33 (Tropic.X.NF.atom q7 q4) q194 :); have q199 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q195 q196) q198 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q171) q10 q199 :) :); have q202 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q201) (Tropic.Step.cmp_z _ _ _ _ q166) :); have q203 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q7 _ 3 q14 9 rfl rfl) _ _ q17 h q202 (Tropic.Mag.rightMark _ _ _ _ q19) :); have q204 := (Tropic.Mag.plus _ _ _ _ q203 _ (@Tropic.Mag.weak q7 _ _ q26 q4 _ (@Tropic.spot_intro q7 _ 2 q4 9 rfl rfl) q14 _
     (@Tropic.spot_intro q7 _ 3 q14 9 rfl rfl) (Classical.byContradiction q201) (Tropic.Step.cmp_z _ _ _ _ q166) (@Tropic.Mag.twoMark q7 _)) :); have q205 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _
     (@Tropic.spot_intro q7 _ 2 q4 9 rfl rfl) q166 q10 _ q204 (@Tropic.checked q7 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q22 q205) :)
   exact Classical.byContradiction q207)

/-- Top is optimal through fee scale at zero (contenders safe,
  so D nearly monotone). -/
theorem peak_zero (ha : a.Rated) : d.Peak 0 a ⊤ := by
  intro x
  rw [pot_zero_top]
  by_cases h : 0 ≤ d.pot 0 a x
  · have s := d.safe_of_pot ha le_rfl (x := x) (t := 0) (by (set_option backward.isDefEq.respectTransparency false in
                                                             rename_i qi1
                                                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                             let q5 := Scale.R.val (pot d 0 a x)
                                                             let q6 := @min (NSA.Obj.El (fixed ℝ)) _ q5 (@Scale.R.val z.G 0)
                                                             let q7 := Tropic.Step.zero q4
                                                             let q8 := Tropic.Op.sub q4 q7 q6
                                                             have q9 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                                                               (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q10 := Tropic.X.NF.sub _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) _ _ (Tropic.Op.subRow q4 q7 q6) (@Eq.refl (Hy ℝ) q7) (Tropic.X.NF.atom q4 q6) q9
                                                             have q20 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1)
                                                               (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                             have q21 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q9 q20
                                                             have q22 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q5 q6) (Tropic.X.NF.atom q4 q5) (Tropic.X.NF.atom q4 q6) q21
                                                             have q23 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
                                                             have q24 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                                                               (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q25 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q24 q9 q23
                                                             have q27 := Tropic.X.D.good q4 true q6 false q5 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1)
                                                               (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (Tropic.X.NF.atom q4 q5) (@Iff.mp _ _ (@RTrop.le _ _ _) h)
                                                             have q28 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 1)
                                                               (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                             have q29 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q24 q28
                                                             have q32 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                                                               (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q35 := fun (q1 : ¬Scale.Mod payScale (Scale.R.val (min (pot d 0 a x) 0))) => have q14 := (fun (q2 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q6 q8) =>
                                                               have q11 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q10 q2) q9 :); have q12 := (Tropic.X.D.donePos _ _ _ _ q11 (Tropic.X.NF.atom q4 q6) :);
                                                               (Tropic.Step.cmp_z q4 (Scale.v payScale) q6 (Tropic.Step.one q4) q1 q12 :) :); have q15 := (Tropic.Step.cmp_z q4 (Scale.v payScale) q6 (Tropic.Step.one q4) q1 :);
                                                               have q18 := (fun (q16 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q5 q6)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) q15
                                                               (Tropic.Op.minComp q4 q5 q7 q16) :); have q19 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q18) :); have q26 := (Tropic.X.D.negate _ _ _ _ _
                                                               (Tropic.X.D.good _ _ q6 _ _ _ q22 q19) q25 :); have q30 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q27 q26 q29) (Tropic.X.NF.atom q4 q6) :);
                                                               have q31 := (Tropic.X.D.good _ _ q8 _ _ (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 1)
                                                               (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (Tropic.X.NF.atom q4 q6) q30 :); have q33 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.minY q4 q5 q7)
                                                               (Tropic.X.D.doneNeg _ _ _ _ _ q31 q10 q32) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) q15 q33 :)
                                                             exact Classical.byContradiction q35))
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := Scale.R.val (pot d 0 a x)
     have q3 := Input.instLightGMarks z
     let q4 := Scale.R.val (D d a ⊤)
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Tropic.Step.two q7
     let q9 := q2 - q4
     let q10 := max q9 0
     let q11 := Scale.R.val (D d a x.hi)
     let q12 := q11 - q4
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
     have q34 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q33)
     have q35 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q32 q34
     have q36 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q2 q4) (Tropic.X.NF.atom q7 q2) (Tropic.X.NF.atom q7 q4) q35
     have q37 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q38 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q39 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q24
     have q40 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q33) q24 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q33) (@Cash.Proof.z (Hy ℝ)
       (Tropic.X.NF.setup q7)) q24 q38 q39
     have q41 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q40 q37 q25
     have q42 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q10 q9) (Tropic.X.NF.atom q7 q10) q36 q41
     have q47 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
     have q48 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q49 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q23
     have q50 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q33) q24 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q33) q49 (@Cash.Proof.z (Hy ℝ)
       (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q38 q48 q47
     have q51 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q50 q37 q47
     let q53 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     have q54 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q55 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q54 q34
     have q56 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q2 q11) (Tropic.X.NF.atom q7 q2) (Tropic.X.NF.atom q7 q11) q55
     have q57 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q2 q11)) (Tropic.Op.leSub q7 q2 q11) (@Iff.mp _ _ (@RTrop.le _ _ _) (@pot_zero_le z qi1 m p d a x))
     have q58 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q59 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q53
     have q60 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q33) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q53) (@Cash.Proof.leaf (Hy ℝ)
       (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q33) q59 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q58 q54 q47
     have q61 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q10 _ _ _ q56 q57) q60
     have q62 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q49
     have q63 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q33) q49 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q33) (@Cash.Proof.z (Hy ℝ)
       (Tropic.X.NF.setup q7)) q49 q58 q62
     let q64 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q31
     have q65 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) q64 q59
     have q66 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q49 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q59 q64)
     have q67 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q63 q65 q66
     have q68 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q59
     have q69 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q7) q59 q64 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q31) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q59 q32 q68
     have q70 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q11 q4) (Tropic.X.NF.atom q7 q11) (Tropic.X.NF.atom q7 q4) q69
     have q71 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q54 q37 q47
     let q72 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     have q73 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q72)
     have q74 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q71 q73
     have q75 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q13 q12) (Tropic.X.NF.atom q7 q13) q70 q74
     have q76 := Tropic.X.D.good _ true q10 false _ _ q75 (Tropic.Op.maxX q7 q12 q15)
     have q77 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q79 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q80 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q53) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7)
       (⟨1, 0, 0⟩) q31))
     have q81 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q79 q80
     have q83 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q49
     have q84 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q85 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q84 q32 q47
     have q86 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q85 q83
     have q88 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q96 : (Tropic.Basis q7) := { base := 7, env := Tropic.fork q7 0 (fun h => q13) (Tropic.fork q7 1 (fun h => q18) fun h => q10) }
     have q97 := @le_top (Obj.Sub a.X) Sub.instPartialOrder.toLE Sub.instBoundedOrder.toOrderTop x.hi
     have q98 := @Seat.Rated.D_mono _ qi1 _ _ _ ha d _ _ (And.right s) (@Seat.safe_top _ qi1 m p a) q97
     have q99 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v feeScale) q18 q13) (@Iff.refl _) q98
     have q102 := Tropic.checked q7 q96 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
     have q104 := fun (q1 : ¬AlmostLE (Scale.v feeScale) q2 q4) => have q19 := (fun (q17 : ¬Tropic.Cmp q7 (Scale.v feeScale) q18 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q17) :); have q29 := (fun (q14 : ¬Tropic.Cmp q7 q8 q10 q16) =>
       have q27 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q26 q14) (Tropic.X.NF.atom q7 q10) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q22 q27 :) :);
       have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q22 :); have q45 := (fun (q43 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q10 q9)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q30
       (Tropic.Op.maxComp q7 q9 q15 q43) :); have q46 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q45) :); have q52 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q10 _ _ _ q42 q46) q51 :); have q94 := (fun
       (q5 : ¬Tropic.Cmp q7 q8 q10 q13) => have q78 := (Tropic.X.D.small _ true _ true _ _ (Tropic.X.NF.atom q7 q13) q5 :); have q82 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q78 q77) q76 q81 :);
       have q87 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q52 q61 q67) q82 q86 :); have q89 := (Tropic.X.D.doneNeg q7 true q10 q49 q24 q87 (Tropic.X.NF.atom q7 q10) q88 :); have q90 := (Tropic.X.D.good _ _ q16 _ _ q24
       (Tropic.X.NF.atom q7 q10) q89 :); have q91 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q90 q48) q26 q88 :); have q92 := (Tropic.Step.sign_zero _ q16 (Tropic.Op.maxY q7 q9 q15) q91 :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q29) q30 q92 :) :); have q95 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q94) q30 :); have q100 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q96 1 q18 7 rfl rfl) _ _
       (Tropic.spot_intro q7 q96 2 q10 7 rfl rfl) (Classical.byContradiction q19) q22 (Tropic.Mag.rootMark q7 (Scale.v feeScale)) :); have q101 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q96 2 q10 7 rfl rfl) _ _
       (Tropic.spot_intro q7 q96 0 q13 7 rfl rfl) (Classical.byContradiction q94) q30 (Tropic.Mag.twoMark q7 (Scale.v feeScale)) :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q96 0 q13 7 rfl rfl) _ _
       (Tropic.spot_intro q7 q96 1 q18 7 rfl rfl) q99 q95 _ (Tropic.Mag.plus _ _ _ _ q100 _ q101) q102 :); (Tropic.Mag.finish _ _ q103 :)
     exact Classical.byContradiction q104)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Scale.R.val (pot d 0 a x)
   have q3 := Input.instLightGMarks z
   let q4 := Scale.R.val (D d a ⊤)
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.two q7
   let q9 := @max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q4) 0
   let q11 := q2 - q4
   let q12 := max q11 0
   let q14 := Tropic.Step.zero q7
   let q15 := Tropic.Op.sub q7 q12 q14
   let q17 := Tropic.Step.one q7
   have q19 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 10 rfl)
   have q20 := @Iff.mp _ (¬Tropic.Cmp q7 (Ej 0) (Ej 10) q17) (@Iff.refl _) q19
   have q21 := Tropic.Step.cmp_link q7 (Scale.v feeScale) (Ej 10) q17 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q20)
   let q22 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q23 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q22
   have q24 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) _ (Tropic.Op.subRow q7 q12 q14) (Tropic.X.NF.atom q7 q12) (@Eq.refl (Hy ℝ) q14) q23
   have q30 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q31 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q37 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q38 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q39 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q37 q38
   have q40 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q2 q4) (Tropic.X.NF.atom q7 q2) (Tropic.X.NF.atom q7 q4) q39
   have q41 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q42 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q22
   have q43 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q44 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q43 q42
   have q45 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q44 q41 q23
   have q46 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q12 q11) (Tropic.X.NF.atom q7 q12) q40 q45
   have q51 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
   have q52 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q43 q30 q51
   have q53 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q52 q41 q51
   have q55 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q30 q38
   have q56 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q57 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q55 q56
   have q58 := Tropic.Op.maxX q7 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q4) q14
   have q59 := Tropic.Op.subRow q7 q9 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q4)
   have q60 := Tropic.X.NF.sub q7 q14 q4 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (Tropic.Op.subRow q7 q14 q4) rfl (Tropic.X.NF.atom q7 q4) q37
   have q61 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q62 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q41 q61
   have q63 := Tropic.X.NF.sub _ _ _ _ _ _ _ q59 (Tropic.X.NF.atom q7 q9) q60 q62
   have q65 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q66 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q67 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q68 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q66 q67
   have q76 := fun (q74 : Tropic.Good q7 false false q2) => have q75 := (@Iff.mpr _ (Tropic.Good q7 true false q2) (@RTrop.le z.G 0 (pot d 0 a x)) (Tropic.Step.of_zero q7 q2 false q74) :); (Iff.mp (Iff.refl (¬0 ≤ pot d 0 a x)) h q75 :)
   have q81 := fun (q79 : Tropic.Good q7 true false q2) => Iff.mp (Iff.refl (¬0 ≤ pot d 0 a x)) h (@Iff.mpr _ _ (@RTrop.le z.G 0 (pot d 0 a x)) q79)
   have q82 := Tropic.X.D.good q7 true q12 true q2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
     (Tropic.X.NF.atom q7 q2) (Tropic.Step.sign_cover _ _ q81)
   have q83 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q85 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q86 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q43 q85
   have q87 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q88 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q86 q87
   have q92 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q93 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q37 q92
   have q100 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q17) fun h => q12) }) 2 q12 7 rfl rfl
   have q101 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q17) fun h => q12) }) 0 q9 7 rfl rfl
   have q104 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q17) fun h => q12) }) 1 q17 7 rfl rfl
   have q105 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v feeScale) q17 q9) (@Iff.refl _) (@Seat.Rated.D_floor _ qi1 _ _ _ ha d)
   have q106 := Tropic.checked q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q17) fun h => q12) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 7 2)))))) 7 rfl rfl
   have q108 := fun (q1 : ¬AlmostLE (Scale.v feeScale) q2 q4) => have q18 := (fun (q16 : ¬Tropic.Cmp q7 (Scale.v feeScale) q17 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q16) :); have q27 := (fun (q13 : ¬Tropic.Cmp q7 q8 q12 q15) =>
     have q25 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q24 q13) (Tropic.X.NF.atom q7 q12) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) q21 q25 :) :); have q28 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q18) q21 :); have q35 := (fun (q10 : ¬Tropic.Good q7 true false q12) => have q29 := (Tropic.X.D.good q7 true q15 true q12 q22 (Tropic.X.NF.atom q7 q12) (Tropic.Step.sign_cover _ _ q10) :);
     have q32 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q29 q30) q24 q31 :); have q33 := (Tropic.Step.sign_zero _ q15 (Tropic.Op.maxY q7 q11 q14) q32 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q27) q28 q33 :) :); have q36 := (Tropic.X.D.good q7 true q2 false q12 q22 (@Tropic.X.NF.atom q7 _) (Classical.byContradiction q35) :); have q49 := (fun (q47 : ¬Tropic.Good q7 false false
     (Tropic.Op.sub q7 q12 q11)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) q28 (Tropic.Op.maxComp q7 q11 q14 q47) :); have q50 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q49) :);
     have q54 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q46 q50) q53 :); have q73 := (fun (q5 : ¬Tropic.Cmp q7 q8 q2 q9) => have q64 := (Tropic.X.D.small q7 true q2 true q9 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7)
     (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (Tropic.X.NF.atom q7 q9) q5 :); have q69 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q64 q65)
     (Tropic.X.D.good _ true q2 false _ _ q63 q58) q68 :); have q70 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q36 q54 q57) q69 q39 :); have q71 := (Tropic.X.D.donePos _ _ _ _ q70 (Tropic.X.NF.atom q7 q2) :);
     have q72 := (@Iff.mpr _ (Tropic.Good q7 true false q2) (@RTrop.le z.G 0 (pot d 0 a x)) q71 :); (Iff.mp (Iff.refl (¬0 ≤ pot d 0 a x)) h q72 :) :); have q77 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q73) q76 :);
     have q84 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q7 _ q12 _ _ _ q46 q50) q53 :); have q89 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q82 q83) q84 q88 :); have q99 := (fun (q78 : ¬Tropic.Cmp q7 q8 q12 q9) =>
     have q90 := (Tropic.X.D.small q7 true q12 true q9 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
     (Tropic.X.NF.atom q7 q9) q78 :); have q91 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q90 q65) (Tropic.X.D.good _ true q12 false _ _ q63 q58) q68 :); have q94 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q89 q91 q93) (Tropic.X.NF.atom q7 q12) q31 :); have q95 := (Tropic.X.D.good _ _ q15 _ _ q22 (Tropic.X.NF.atom q7 q12) q94 :); have q96 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q95 q30) q24 q31 :); have q97 := (Tropic.Step.sign_zero _ q15 (Tropic.Op.maxY q7 q11 q14) q96 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) q28 q97 :) :);
     have q102 := (Tropic.Mag.weak _ _ _ _ _ _ q100 _ _ q101 (Classical.byContradiction q99) q28 (Tropic.Mag.twoMark q7 (Scale.v feeScale)) :); have q103 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ _ _ q17 _
     (@Tropic.spot_intro q7 _ 1 q17 7 rfl rfl) q12 _ (@Tropic.spot_intro q7 _ 2 q12 7 rfl rfl) (Classical.byContradiction q18) q21 (@Tropic.Mag.rootMark q7 _)) _ q102 :);
     have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ q101 _ _ q104 q105 q77 _ q103 q106 :); (Tropic.Mag.finish _ _ q107 :)
   exact Classical.byContradiction q108)

namespace Peak
variable {d} {t : z.G.R} {x y : a.X.Sector}

theorem mass_tilt (hx : d.Peak t a x) (ha : a.Rated) :
    (t*x.mass).val ≤ₐ[feeScale.v] (a.X.dim/1000).val := by
  have h := d.peak_zero ha x
  rw [pot_zero_top] at h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := Input.instLightGMarks z
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
   let q4 := dim a.X / 1000
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.two q7
   let q9 := Scale.R.val (t * Sector.mass x) - Scale.R.val q4
   let q10 := max q9 0
   let q11 := Scale.R.val (pot d t a x)
   let q12 := 0 - q11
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
   let q31 := Scale.R.val (Sector.mass x)
   let q32 := Scale.R.val t * q31
   let q33 := Scale.R.val (dim a.X)
   let q34 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q33 (@Scale.R.val z.G 1000)
   let q35 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   have q36 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q35
   have q37 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) (Scale.R.val t) _ _ _ 1 q36
   have q38 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
   let q39 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) (Scale.R.val t) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   let q40 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) (Scale.R.val t) (nat_lit 1) q35
   let q41 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q40
   have q42 := Tropic.X.NF.mul q7 (Scale.R.val t) q31 q32 q39 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q35) q41 (@Eq.refl (Hy ℝ) q32) (Tropic.X.NF.atom q7 (Scale.R.val t)) (Tropic.X.NF.atom q7 q31) q38
   have q43 := Tropic.Op.flipMul q7 q33 (Tropic.Op.inv q7 1000) q34 (Tropic.Op.divRow q7 q33 1000)
   have q44 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 1000)
   let q45 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q33 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   have q46 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q45
   have q47 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) q46 rfl
   let q48 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 999⟩) q45
   have q49 := Tropic.X.NF.scale q7 q33 q34 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q45) q48 999 1 0 999 rfl (Tropic.Op.scaleMul _ _ _ _ _ _ q43 q44) (Tropic.X.NF.atom q7 q33) q47
   have q50 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q45 (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
   have q51 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q41
   have q52 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q50 q51
   let q53 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 999⟩) q45
   have q54 := Tropic.X.NF.sub q7 q32 q34 q9 q41 q48 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q53 q41) (Tropic.Op.subRow q7 q32 q34) q42 q49 q52
   have q55 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q45 (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) rfl
   have q56 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q24
   have q57 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q58 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q40
   have q59 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q7) q58 q24 q41 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q24 q57 q56
   have q60 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q55 q59 q56
   have q61 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q10 q9) (Tropic.X.NF.atom q7 q10) q54 q60
   have q66 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
   have q67 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q68 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q23
   have q69 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) q58 q24 q41 q68 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q57 q67 q66
   have q70 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q55 q69 q66
   let q73 := Scale.R.val (pot d 0 a x)
   let q74 := Scale.R.val (D d a ⊤)
   let q75 := q73 - q74
   let q76 := max q75 0
   let q77 : (Tropic.Basis q7) := { base := 7, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q18) (Tropic.fork q7 2 (fun h => q10) fun h => q76) }
   have q78 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v feeScale) q18 q76) (@Iff.refl _) h
   have q81 := Tropic.checked q7 q77 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   let q84 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q76 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   let q85 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q84
   have q87 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q89 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q74 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   have q90 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q89 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q91 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q73 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   let q92 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q91
   have q93 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q92
   have q94 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q90 q93
   have q95 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q73 q74) (Tropic.X.NF.atom q7 q73) (Tropic.X.NF.atom q7 q74) q94
   have q96 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q85
   have q97 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q91 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q98 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q99 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q89
   let q100 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q89
   have q101 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q91) q99 q92 q100 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q97 q98 q66
   have q102 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q101 q96
   have q103 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q76 q75) (Tropic.X.NF.atom q7 q76) q95 q102
   have q104 := Tropic.X.D.good _ true q10 false _ _ q103 (Tropic.Op.maxX q7 q75 q15)
   have q105 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q106 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q91) q99
   have q107 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q106
   have q108 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q105 q107
   let q109 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q41 q68
   have q110 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) q109 q106
   have q111 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q53 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q106 q109)
   have q112 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q110 q111
   let q114 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   have q115 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q114 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q116 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q114
   let q117 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q114
   have q118 := Tropic.X.NF.sub q7 q15 q11 q12 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q116 q117 (Tropic.Op.subRow q7 q15 q11) rfl (Tropic.X.NF.atom q7 q11) q115
   have q119 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q120 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   have q121 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q120)
   have q122 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q119 q121
   have q123 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q13 q12) (Tropic.X.NF.atom q7 q13) q118 q122
   have q124 := Tropic.X.D.good _ true q10 false _ _ q123 (Tropic.Op.maxX q7 q12 q15)
   have q125 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q120 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q127 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q120 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q128 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q116
   have q129 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q120) q116 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q120) (@Cash.Proof.z (Hy ℝ)
     (Tropic.X.NF.setup q7)) q116 q127 q128
   have q131 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q57 q93
   let q132 := t - 0
   let q133 := q73 - Scale.R.val (q132 * Sector.mass x)
   have q134 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q39
   have q135 := Tropic.X.NF.sub q7 (Scale.R.val t) q15 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val t) (@Scale.R.val z.G 0)) q39 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q39
     (Tropic.Op.subRow q7 (Scale.R.val t) q15) (Tropic.X.NF.atom q7 (Scale.R.val t)) (@Eq.refl (Hy ℝ) q15) q134
   have q136 := Tropic.X.NF.mul q7 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val t) (@Scale.R.val z.G 0)) q31 (Scale.R.val q132 * q31) q39 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7)
     (⟨1, 0, 0⟩) q35) q41 rfl q135 (Tropic.X.NF.atom q7 q31) q38
   have q137 := Tropic.X.NF.sub q7 q73 (Scale.R.val q132 * q31) q133 q92 q41 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q92 q58) (Tropic.Op.subRow q7 q73 (Scale.R.val q132 * q31)) (Tropic.X.NF.atom q7 q73) q136 q131
   have q138 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q139 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q116
   have q140 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q7) q116 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q91) q92 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q116 q97 q139
   have q141 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q140 q138 q139
   have q142 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q11 q133) (Tropic.X.NF.atom q7 q11) q137 q141
   have q143 := @Iff.mp (q11 = Scale.R.val (pot d 0 a x - q132 * Sector.mass x)) (Tropic.Good q7 false false (Tropic.Op.sub q7 q11 q133)) (Tropic.Op.eqSub q7 q11 q133) (@Iff.mp _ _ (@RTrop.eq _ _ _) (@pot_change z qi1 m p d t a x _))
   have q144 := Tropic.X.D.good _ _ q10 _ _ _ q142 (Tropic.Step.of_zero _ _ true q143)
   have q145 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q119 q97 q66
   have q146 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q145 q138 q66
   have q147 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q99
   have q148 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q7) q53 q99 q48 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q99 q50 q147
   have q149 := Tropic.X.NF.sub q7 q74 q34 (Tropic.Op.sub q7 q74 q34) q99 q48 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q53 q99) (Tropic.Op.subRow q7 q74 q34) (Tropic.X.NF.atom q7 q74) q49 q148
   have q150 := @Iff.mp (q74 ≤ Scale.R.val q4) (Tropic.Good q7 true true (Tropic.Op.sub q7 q74 q34)) (Tropic.Op.leSub q7 q74 q34) (@Iff.mp _ _ (@RTrop.le _ _ q4) (@Seat.Rated.D_cap z qi1 m p a ha d))
   have q151 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q50 q98 q66
   have q152 := Tropic.X.D.negate q7 true q10 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q53 q99) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q48 q100) (Tropic.X.D.good _ _ q10 _ _ _ q149 q150) q151
   have q153 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q92 q100
   let q154 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q92 q100
   have q155 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q117 q154
   have q156 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q153 q155
   let q157 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q117 q154
   have q158 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q157 q58
   have q159 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q156 q158
   have q160 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q48 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q157 q58)
   have q161 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q159 q160
   have q162 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q144 q146) q152 q161
   have q163 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q154
   have q164 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q7) q117 q154 q116 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q154 q119 q163
   have q165 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q154 q58
   have q166 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q7) q157 q58 q116 q154 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q154 q58) q164 q165
   have q167 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q48 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q154 q58)
   have q168 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q166 q167
   have q169 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q68
   have q170 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q7) q41 q68 q58 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q68 q138 q169
   have q171 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) q106 q109 q154 q58 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q68 q68 q101 q170 q169
   have q172 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) q53 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q106 q109) q48 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q154 q58) (@Cash.Proof.z (Hy ℝ)
     (Tropic.X.NF.setup q7)) q68 q68 q50 q171 q169
   have q174 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q182 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v feeScale) q18 q13) (@Iff.refl _) (@nonneg _ qi1 _ _ _ _ _ _ hx)
   have q184 := Tropic.checked q7 q77 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have q186 := fun (q1 : ¬AlmostLE (Scale.v feeScale) (Scale.R.val (t * Sector.mass x)) (Scale.R.val q4)) => have q19 := (fun (q17 : ¬Tropic.Cmp q7 (Scale.v feeScale) q18 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q17) :); have q29 := (fun
     (q14 : ¬Tropic.Cmp q7 q8 q10 q16) => have q27 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q26 q14) (Tropic.X.NF.atom q7 q10) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q22 q27 :) :);
     have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q22 :); have q64 := (fun (q62 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q10 q9)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q30
     (Tropic.Op.maxComp q7 q9 q15 q62) :); have q65 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q64) :); have q71 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q10 _ _ _ q61 q65) q70 :);
     have q79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q77 1 q18 7 rfl rfl) _ _ (Tropic.spot_intro q7 q77 2 q10 7 rfl rfl) (Classical.byContradiction q19) q22 (Tropic.Mag.rootMark q7 (Scale.v feeScale)) :); have q83 := (fun
     (q72 : Tropic.Cmp q7 q8 q10 q76) => have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q77 2 q10 7 rfl rfl) _ _ (Tropic.spot_intro q7 q77 3 q76 7 rfl rfl) q72 q30 (Tropic.Mag.twoMark q7 (Scale.v feeScale)) :);
     have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q77 3 q76 7 rfl rfl) _ _ (Tropic.spot_intro q7 q77 1 q18 7 rfl rfl) q78 (Tropic.Step.cmp_link _ _ _ _ q72 q30) _ (Tropic.Mag.plus _ _ _ _ q79 _ q80) q81 :);
     (Tropic.Mag.finish _ _ q82 :) :); have q86 := (Tropic.X.D.small q7 true q10 true q76 q85 (@Tropic.X.NF.atom q7 _) q83 :); have q88 := (Tropic.X.D.negate q7 true q10 q85 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7)
     (⟨0, 1, 0⟩) q84) q86 q87 :); have q113 := (Tropic.X.D.plus _ _ _ _ _ _ q71 (Tropic.X.D.plus _ _ _ _ _ _ q88 q104 q108) q112 :); have q180 := (fun (q5 : ¬Tropic.Cmp q7 q8 q10 q13) => have q126 := (Tropic.X.D.small _ true _ true _ _
     (Tropic.X.NF.atom q7 q13) q5 :); have q130 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q126 q125) q124 q129 :); have q173 := (Tropic.X.D.plus _ _ _ _ _ _ q113 (Tropic.X.D.plus _ _ _ _ _ _ q130 q162 q168) q172 :);
     have q175 := (Tropic.X.D.doneNeg q7 true q10 q68 q24 q173 (Tropic.X.NF.atom q7 q10) q174 :); have q176 := (Tropic.X.D.good _ _ q16 _ _ q24 (Tropic.X.NF.atom q7 q10) q175 :); have q177 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q176 q67) q26 q174 :); have q178 := (Tropic.Step.sign_zero _ q16 (Tropic.Op.maxY q7 q9 q15) q177 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q30 q178 :) :);
     have q181 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q180) q30 :); have q183 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q77 2 q10 7 rfl rfl) _ _ (Tropic.spot_intro q7 q77 0 q13 7 rfl rfl)
     (Classical.byContradiction q180) q30 (Tropic.Mag.twoMark q7 (Scale.v feeScale)) :); have q185 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q77 0 q13 7 rfl rfl) _ _ (Tropic.spot_intro q7 q77 1 q18 7 rfl rfl) q182 q181 _
     (Tropic.Mag.plus _ _ _ _ q79 _ q183) q184 :); (Tropic.Mag.finish _ _ q185 :)
   exact Classical.byContradiction q186)

/-- Monotonicity of the left score at peaks via the ordered-pair comparison. -/
theorem left_mono (hy : d.Peak t a y) (le : x ≤ y) :
    (d.left t a x.lo).val ≤ₐ[feeScale.v] (d.left t a y.lo).val := by
  have h := hy ⟨_,_,le.1.trans y.le⟩
  simp only [pot] at h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := Input.instLightGMarks z
   let q3 := Scale.R.val (left d t a x.lo)
   let q4 := Scale.R.val (left d t a y.lo)
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.two q7
   let q9 := q3 - q4
   let q10 := max q9 0
   let q11 := right d t a y.hi
   let q12 := Scale.R.val (left d t a x.lo + q11) - Scale.R.val (left d t a y.lo + q11)
   let q14 := Tropic.Op.sub q7 q10 (Tropic.Step.zero q7)
   let q16 := Tropic.Step.one q7
   have q18 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 10 rfl)
   have q19 := @Iff.mp _ (¬Tropic.Cmp q7 (Ej 0) (Ej 10) q16) (@Iff.refl _) q18
   have q20 := Tropic.Step.cmp_link q7 (Scale.v feeScale) (Ej 10) q16 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q19)
   have q21 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q22 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) _ (Tropic.Op.subRow q7 q10 (Tropic.Step.zero q7)) (Tropic.X.NF.atom q7 q10) (@Eq.refl (Hy ℝ) (Tropic.Step.zero q7)) q21
   have q27 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q28 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q29 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q28
   have q30 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q27 q29
   have q31 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q3 q4) (Tropic.X.NF.atom q7 q3) (Tropic.X.NF.atom q7 q4) q30
   have q32 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q33 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q34 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q32 q33
   have q35 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q36 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q34 q35 q21
   have q37 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q10 q9) (Tropic.X.NF.atom q7 q10) q31 q36
   have q43 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
   have q44 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q45 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q32 q44 q43
   have q46 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q45 q35 q43
   let q48 := Scale.R.val q11
   let q49 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q48 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q50 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q28 q49
   have q51 := Tropic.X.NF.add q7 q3 q48 (q3 + q48) q28 q49 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q28 q49) rfl (Tropic.X.NF.atom q7 q3) (Tropic.X.NF.atom q7 q48) q50
   have q52 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) q49
   have q53 := Tropic.X.NF.add q7 q4 q48 (q4 + q48) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) q49
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q49 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))) (@Eq.refl
     (Hy ℝ) (q4 + q48)) (Tropic.X.NF.atom q7 q4) (Tropic.X.NF.atom q7 q48) q52
   have q54 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q49
   have q55 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q27 q54
   have q56 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q55 q50
   have q57 := Tropic.X.NF.sub q7 (q3 + q48) (q4 + q48) q12 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q28 q49) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q49 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q28 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))) (Tropic.Op.subRow q7 (q3 + q48) (q4 + q48)) q51 q53 q56
   have q58 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) (max q12 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q7))))
   have q59 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q35 q58
   have q60 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) (max q12 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q7))))
   have q61 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q32 q59 q60
   have q62 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 (max q12 0) q12) (Tropic.X.NF.atom q7 (max q12 0)) q57 q61
   have q63 := Tropic.X.D.good _ true q10 false _ _ q62 (Tropic.Op.maxX q7 q12 (Tropic.Step.zero q7))
   have q65 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) (max q12 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q66 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) (max q12 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q67 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q68 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q66 q67
   have q69 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q70 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q68 q69
   have q72 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q73 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q74 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q72 q73
   have q75 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q76 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q74 q27 q75
   have q77 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q85 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => max q12 0) (Tropic.fork q7 1 (fun h => q16) fun h => q10) }) 0 (max q12 0) 7 rfl rfl
   have q86 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => max q12 0) (Tropic.fork q7 1 (fun h => q16) fun h => q10) }) 1 q16 7 rfl rfl
   have q87 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v feeScale) q16 (max q12 0)) (@Iff.refl _) h
   have q89 := Tropic.checked q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => max q12 0) (Tropic.fork q7 1 (fun h => q16) fun h => q10) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have q91 := fun (q1 : ¬AlmostLE (Scale.v feeScale) q3 q4) => have q17 := (fun (q15 : ¬Tropic.Cmp q7 (Scale.v feeScale) q16 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q15) :); have q25 := (fun (q13 : ¬Tropic.Cmp q7 q8 q10 q14) =>
     have q23 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q22 q13) (Tropic.X.NF.atom q7 q10) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q17) q20 q23 :) :); have q26 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q17) q20 :); have q41 := (fun (q38 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q10 q9)) => have q39 := (Tropic.Op.maxComp q7 q9 (Tropic.Step.zero q7) q38 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q25) q26 q39 :) :); have q42 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q41) :); have q47 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q10 _ _ _ q37 q42) q46 :); have q83 := (fun
     (q5 : ¬Tropic.Cmp q7 q8 q10 (max q12 0)) => have q64 := (Tropic.X.D.small _ true _ true _ _ (Tropic.X.NF.atom q7 (max q12 0)) q5 :); have q71 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q64 q65) q63 q70 :);
     have q78 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q47 q71 q76) (Tropic.X.NF.atom q7 q10) q77 :); have q79 := (Tropic.X.D.good _ _ q14 _ _ (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q7) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (Tropic.X.NF.atom q7 q10) q78 :); have q80 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q79 q44) q22 q77 :);
     have q81 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxY q7 q9 (Tropic.Step.zero q7)) q80 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) q26 q81 :) :); have q84 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q83) q26 :); have q88 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ _ _ q16 _ q86 q10 _ (@Tropic.spot_intro q7 _ 2 q10 7 rfl rfl) (Classical.byContradiction q17) q20 (@Tropic.Mag.rootMark q7 _)) _
     (@Tropic.Mag.weak q7 _ _ q8 q10 _ (@Tropic.spot_intro q7 _ 2 q10 7 rfl rfl) _ _ q85 (Classical.byContradiction q83) q26 (@Tropic.Mag.twoMark q7 _)) :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ q85 _ _ q86 q87 q84 _ q88 q89 :);
     (Tropic.Mag.finish _ _ q90 :)
   exact Classical.byContradiction q91)
