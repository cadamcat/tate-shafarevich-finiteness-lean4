-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Execute.Proceeds
public import OAI.NumberTheory.EllipticRank.Inv.Price.Discrepancy

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

variable {α : Shape P.g}

/-- Frozen reference discrepancy for charging resets. -/
def charge (s : Seal W B) (a b : Bundle P.C.tokens α) :=
  s.base.w.delta (s.mask.portfolio a) (s.mask.portfolio b)

/-- Per-job charge (zero for splits). -/
def jobFee (s : Seal W B) {fast} : B.Job fast → ℝ
  | .reset a b _ => s.charge a b
  | .split .. => 0

/-- Total charge (before L factor) on slow pool. -/
def resets (s : Seal W B) (r : B.Play) := (r.job false).total s.jobFee

variable {a b : Bundle P.C.tokens α} {ha : P.GoodLot a.l} {hb : P.GoodLot b.l}

theorem value_diff (s : Seal W B) (x : State W) (a b : Bundle P.C.tokens α) :
    x.value s.mask (a.diff b) = x.w.q.diff (s.mask.portfolio a) (s.mask.portfolio b) :=
  x.sound.cold_same (s.mask.map_diff ..)

/-- Charge tracks reference discrepancy since reset difference is a calm atom. -/
theorem Near.charge (n : s.Near x) (h : Trade.reset a b ha hb ∈ B.trades) :
    |x.w.delta (s.mask.portfolio a) (s.mask.portfolio b) - s.charge a b| ≤
      1 / (P.s.T : ℝ)^400 := by
  have atom : (a.diff b) ∈ B.atoms none := B.trade_atom h none
  unfold Seal.charge delta
  simp only [← value_diff]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := wr (Mask.portfolio s.mask a)
   let q3 := wr (Mask.portfolio s.mask b)
   let q4 := we (Mask.portfolio s.mask a)
   let q5 := we (Mask.portfolio s.mask b)
   let q6 := 10 * (q4 + q5)
   let q7 := 2 * State.value x s.mask (Bundle.diff a b) - q2 - q3 + q6 - (2 * State.value s.base s.mask (Bundle.diff a b) - q2 - q3 + q6)
   let q8 := |q7|
   let q9 : ℝ := Nat.cast (Scale.T P.s)
   let q10 := q9 ^ 400
   let q12 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q13 := |q7|
   have q14 := @RankCircuits.Cash.Proof.normAtom ℝ q12 (State.value x s.mask (Bundle.diff a b))
   let q15 := RankCircuits.Cash.Proof.pre (State.value x s.mask (Bundle.diff a b)) 1 RankCircuits.Cash.Proof.eps
   have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q15) (@Eq.refl Bool true)
   have q17 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q12 2) q14 q16
   let q18 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q20 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q19
   let q21 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q15
   let q22 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q18
   have q23 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q17 q20 (@RankCircuits.Cash.Proof.ajs ℝ q12 q21 q22)
   let q24 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q26 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q3) q25
   let q27 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q24
   have q28 := @RankCircuits.Cash.Proof.aj ℝ q12 q22 (RankCircuits.Cash.Proof.node q27 q21)
   have q29 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q12 q21 q27) q28
   have q30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q23 q26 q29
   have q31 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q12 q5) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q32 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
   have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q32) (@Eq.refl Bool true)
   let q34 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
   have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q34) (@Eq.refl Bool true)
   have q36 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q32) (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q34)
   have q37 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q33 q35 q36
   have q38 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q12 10) q31 q37
   have q39 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q30 q38 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q40 := @RankCircuits.Cash.Proof.normAtom ℝ q12 (State.value s.base s.mask (Bundle.diff a b))
   let q41 := RankCircuits.Cash.Proof.pre (State.value s.base s.mask (Bundle.diff a b)) 1 RankCircuits.Cash.Proof.eps
   have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q41) (@Eq.refl Bool true)
   have q43 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q12 2) q40 q42
   let q44 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q41
   have q45 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q43 q20 (@RankCircuits.Cash.Proof.ajs ℝ q12 q44 q22)
   have q46 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q45 q26 (@RankCircuits.Cash.Proof.left0 ℝ _ q22 q44 q27 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q22 q27) (@RankCircuits.Cash.Proof.aj ℝ _ _ q44))
   have q47 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q46 q38 (@RankCircuits.Cash.Proof.left1 ℝ _ _ q44 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q44 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q48 := @RankCircuits.Cash.Proof.azl ℝ q12 RankCircuits.Cash.Proof.z
   have q49 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q50 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q51 := @RankCircuits.Cash.Proof.both ℝ _ q22 q27 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q18) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q49 q50 q48
   have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q41 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q53 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q32 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q54 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q34 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q55 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q32) (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q34) (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q32) (RankCircuits.Cash.Proof.leaf
     ⟨0, 10, 0⟩ q34) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q53 q54 q48
   have q56 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q55 q52 q48
   have q57 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q51 q56 q48
   have q58 := @RankCircuits.Cash.Proof.left0 ℝ _ q27 q21 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24) RankCircuits.Cash.Proof.z q21 q50 (@RankCircuits.Cash.Proof.azl ℝ q12 q21)
   have q59 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q49 q58 (@RankCircuits.Cash.Proof.azl ℝ q12 q21)
   let q60 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q41
   have q61 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q55 (@RankCircuits.Cash.Proof.azl ℝ q12 q60)
   have q62 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q59 q61 (@RankCircuits.Cash.Proof.aj ℝ q12 q21 q60)
   have q63 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q39 (RankCircuits.Cash.Proof.normNeg _ _ _ q47 q57) q62
   let q64 := RankCircuits.Cash.Proof.pre q8 1 RankCircuits.Cash.Proof.eps
   have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q66 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q8) q65
   let q67 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q64
   let q68 := RankCircuits.Cash.Proof.node q67 q60
   have q69 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q12 q60 q67) (@RankCircuits.Cash.Proof.aj ℝ q12 q21 q68)
   have q70 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q63 q66 q69
   have q72 := fun (q11 : q13 = q7) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q70 q11
   have q74 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q15 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q75 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q41 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q76 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q74 q75 q48
   let q77 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q15
   let q78 := RankCircuits.Cash.Proof.node q67 q44
   have q79 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q12 q44 q67) (@RankCircuits.Cash.Proof.aj ℝ q12 q77 q78)
   have q80 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q63 q76) q66 q79
   have q82 := fun (q73 : q13 = -q7) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q80 q73
   have q83 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q12 q7)
   let q85 := RankCircuits.Cash.Proof.pre q10⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q85) (@Eq.refl Bool true)
   have q87 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q12) (@RankCircuits.Cash.Proof.normAtom ℝ q12 (q10⁻¹)) q86
   have q88 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q12 1 q10) q87
   have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q90 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q10) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q85) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q85) q88 q89
   have q91 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q8) q90 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q93 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q94 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q93
   have q95 := Grains.Proof.lower _ _ _ q94 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q96 := Grains.Proof.lower _ _ _ q95 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q97 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q98 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q99 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q96 q97) (Grains.Proof.head _ _ _ _ q98)
   have q100 := Grains.Proof.lower _ _ _ q99 (@Grains.Proof.head _ q9 1000000 _ (@Grains.Proof.tail _ _ 64 _ q98))
   have q101 := Grains.Proof.pre_pos _ 400 _ q100 Grains.Proof.eps_pos
   have q102 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q85 RankCircuits.Cash.Proof.eps q85 400 (@RankCircuits.Cash.Proof.epsR ℝ q12 q85)
   have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q102 (@Eq.refl Bool true)
   have q104 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q64 RankCircuits.Cash.Proof.eps q64 400 (@RankCircuits.Cash.Proof.epsR ℝ q12 q64)
   have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 (@Eq.refl Bool true)
   let q106 := RankCircuits.Cash.Proof.pre q9 400 q85
   have q107 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q106) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q9 400 q64))
   have q108 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q103 q105 q107
   have q110 := @RankCircuits.Cash.Proof.epsL ℝ q12 RankCircuits.Cash.Proof.eps
   have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 1 1 q110) rfl
   have q112 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q9 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q9)) q111
   have q113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 2 1 q110) rfl
   have q114 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q112 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q9) q113
   have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 3 3 q110) rfl
   have q116 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q114 q115
   have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 6 6 q110) rfl
   have q118 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q116 q117
   have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 12 12 q110) rfl
   have q120 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q118 q119
   have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 24 1 q110) rfl
   have q122 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q120 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q9) q121
   have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 25 25 q110) rfl
   have q124 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q122 q123
   have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 50 50 q110) rfl
   have q126 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q124 q125
   have q127 := RankCircuits.Cash.Proof.preB q9 _ _ _ 100 100 q110
   have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q127 rfl
   have q129 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q126 q128
   have q130 := RankCircuits.Cash.Proof.preB q9 _ _ _ 200 200 q110
   have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q130 rfl
   have q132 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q129 q131
   have q133 := RankCircuits.Cash.Proof.preL q9 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q12 q85)
   have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q133 rfl
   let q135 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q106
   have q136 := @RankCircuits.Cash.Proof.ajs ℝ q12 q135 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q137 := Grains.Proof.invert _ _ _ _ _ q132 (@RankCircuits.Cash.Proof.normAtom ℝ q12 (q10⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q101 rfl) q134 q136
   have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q110 rfl
   have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q106) (@Eq.refl Bool true)
   have q140 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q135
   have q141 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q135 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q135 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q135) q138 q139 q140
   have q143 := Grains.Proof.lower _ _ _ q100 (@Grains.Proof.head q9 _ 1000000 _ (@Grains.Proof.tail _ q9 1000000 _ (@Grains.Proof.tail _ _ 64 _ q98)))
   have q144 := Grains.Proof.pre_pos _ 1 _ q143 Grains.Proof.eps_pos
   let q145 : ℝ := Nat.cast (Scale.F P.s)
   let q146 := RankCircuits.Cash.Proof.pre q145 1 RankCircuits.Cash.Proof.eps
   have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q146) rfl
   have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q9 q64 q146 _ 400 (@RankCircuits.Cash.Proof.preR ℝ _ q145 q64 _ q64 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q64))) rfl
   let q149 := RankCircuits.Cash.Proof.pre q145 1 q64
   let q150 := RankCircuits.Cash.Proof.pre q9 400 q149
   have q151 := @RankCircuits.Cash.Proof.ajs ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q146) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q150)
   have q152 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q147 q148 q151
   have q154 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q40 (@RankCircuits.Cash.Proof.normAtom ℝ q12 (q145⁻¹)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q155 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q156 := RankCircuits.Cash.Proof.pre q145⁻¹ 1 RankCircuits.Cash.Proof.eps
   let q157 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q156
   let q158 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q15
   have q159 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node q157 q158) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q41)
   have q160 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q12 q157 q158) q159
   have q161 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q154 (RankCircuits.Cash.Proof.normNeg _ _ _ q14 q155) q160
   have q162 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q161 (value_le n atom (@near_base P E W B s))
   have q163 := RankCircuits.Cash.Proof.preR q145 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q156)
   have q164 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q163 rfl
   have q165 := RankCircuits.Cash.Proof.preR q145 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q15)
   have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q165 rfl
   let q167 := RankCircuits.Cash.Proof.pre q145 1 q156
   let q168 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q167
   let q169 := RankCircuits.Cash.Proof.pre q145 1 q15
   let q170 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q169
   have q171 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q164 q166 (@RankCircuits.Cash.Proof.aj ℝ q12 q168 q170)
   have q172 := RankCircuits.Cash.Proof.preR q145 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q41)
   have q173 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q172 rfl
   let q174 := RankCircuits.Cash.Proof.pre q145 1 q41
   have q175 := @RankCircuits.Cash.Proof.ajs ℝ q12 (RankCircuits.Cash.Proof.node q168 q170) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q174)
   have q176 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q171 q173 q175
   have q177 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q162 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q144 rfl) q176
   have q178 := RankCircuits.Cash.Proof.preL q145 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q156)
   have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q178 rfl
   have q180 := @RankCircuits.Cash.Proof.ajs ℝ q12 q168 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   let q181 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q146
   have q182 := Grains.Proof.invert q145 q181 q157 q168 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q168) (@RankCircuits.Cash.Proof.normAtom ℝ q12 q145)
     (@RankCircuits.Cash.Proof.normAtom ℝ q12 (q145⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q144 rfl) q179 q180
   have q183 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q110 rfl
   have q184 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q167) (@Eq.refl Bool true)
   have q185 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q167)
   have q186 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q183 q184 q185
   have q187 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q177 (RankCircuits.Cash.Proof.heqMul _ _ _ q182 q186) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ q170 _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     (@RankCircuits.Cash.Proof.left0 ℝ _ q168 q170 _ _ q170 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q167 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q170)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q170))
   have q188 := Grains.Proof.pos (⟨2, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q169) (@Eq.refl Bool true)
   have q190 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q110 rfl
   have q191 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q174) (@Eq.refl Bool true)
   let q192 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q174
   have q193 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q192
   have q194 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q190 q191 q193
   let q195 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q169
   have q196 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q192) q195
   have q197 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q194 q189 q196
   have q198 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q187 q188 q197
   have q199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q165 rfl
   have q200 := RankCircuits.Cash.Proof.preR q145 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q64)
   have q201 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q200 rfl
   have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q172 rfl
   let q203 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q149
   let q204 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q174
   have q205 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q201 q202 (@RankCircuits.Cash.Proof.aj ℝ q12 q203 q204)
   let q206 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q169
   have q207 := @RankCircuits.Cash.Proof.ajs ℝ q12 q206 (RankCircuits.Cash.Proof.node q203 q204)
   have q208 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q199 q205 q207
   let q210 := RankCircuits.Cash.Proof.pre q9 400 RankCircuits.Cash.Proof.eps
   have q211 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q210) rfl
   have q212 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q149 RankCircuits.Cash.Proof.eps q149 400 (@RankCircuits.Cash.Proof.epsR ℝ q12 q149)
   have q213 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q212 (@Eq.refl Bool true)
   have q214 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q210) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q150)
   have q215 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q211 q213 q214
   have q218 := Grains.Proof.step _ _ _ q100 (@Grains.Proof.head q9 q145 1000000 _ (@Grains.Proof.tail _ q9 1000000 _ (@Grains.Proof.tail _ _ 64 _ q98))) 0 1 _ 1 _ _ (Grains.Proof.nil q145) rfl
   have q219 := Grains.Proof.step _ _ _ q99 (@Grains.Proof.head _ q9 1000000 _ (@Grains.Proof.tail _ _ 64 _ q98)) 400 0 _ 999600 RankCircuits.Cash.Proof.eps q146 q218 rfl
   have q220 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q96 q97) (Grains.Proof.head _ _ _ _ q98) 0 0 _ 999600000000 q210 q146 q219 rfl
   have q221 := Grains.Proof.step _ _ _ q96 q97 0 0 _ 63974400000000 q210 q146 q220 rfl
   have q222 := Grains.Proof.step _ _ _ q95 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2047180800000000 q210 q146 q221 rfl
   have q223 := Grains.Proof.step _ _ _ q94 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65509785600000000 q210 q146 q222 rfl
   have q224 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q93 0 0 _ 65509785600000000 q210 q146 q223 rfl
   have q225 := Grains.Proof.repay 1000000 65509785600000000 13 q210 q146 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q210) q181)
     (Grains.Proof.b_one 1000000 rfl) q224 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q181)
   have q226 := @RankCircuits.Cash.Proof.hpos ℝ q12 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q210) rfl
   have q228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q146) rfl
   let q229 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q210
   have q230 := @RankCircuits.Cash.Proof.aj ℝ q12 q229 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q146)
   have q231 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q227 q228 q230
   have q232 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q225 q226 q231
   have q233 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q144 rfl
   have q234 := @RankCircuits.Cash.Proof.aLeaf ℝ q12 q146 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q235 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q234 (@RankCircuits.Cash.Proof.aj ℝ q12 q229 q181)
   have q236 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q232 q233 q235
   have q240 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q14 (@RankCircuits.Cash.Proof.normAtom ℝ q12 (q145⁻¹)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q157)
   have q241 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q242 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node q157 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q41)
   have q243 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q240 (RankCircuits.Cash.Proof.normNeg _ _ _ q40 q241) q242
   have q244 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q243 (value_le (@near_base P E W B s) atom n)
   have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q172 rfl
   have q246 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q165 rfl
   let q247 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q169
   have q248 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q164 q246 (@RankCircuits.Cash.Proof.aj ℝ q12 q168 q247)
   have q249 := @RankCircuits.Cash.Proof.ajs ℝ q12 (RankCircuits.Cash.Proof.node q168 q247) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q174)
   have q250 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q248 q245 q249
   have q251 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q244 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q144 rfl) q250
   have q252 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q251 (RankCircuits.Cash.Proof.heqMul _ _ _ q182 q186) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ q247 _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     (@RankCircuits.Cash.Proof.left0 ℝ _ q168 q247 _ _ q247 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q167 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q247)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q247))
   have q253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q169) rfl
   have q254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q174) rfl
   have q255 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q204
   have q256 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q174) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q204 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q204) q190 q254 q255
   have q257 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q204) q206
   have q258 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q256 q253 q257
   have q259 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q252 q188 q258
   have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q15) rfl
   have q261 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q64) rfl
   have q262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q41) rfl
   let q263 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q64
   have q264 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q261 q262 (@RankCircuits.Cash.Proof.aj ℝ q12 q263 q60)
   have q265 := @RankCircuits.Cash.Proof.aj ℝ q12 q21 (RankCircuits.Cash.Proof.node q263 q60)
   have q266 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q260 q264 q265
   have q267 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q165 rfl
   have q268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q200 rfl
   have q269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q172 rfl
   have q270 := @RankCircuits.Cash.Proof.mulL ℝ _ q263 q60 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q146) q203 q192 (RankCircuits.Cash.Proof.node q203 q192) q268 q269 (@RankCircuits.Cash.Proof.aj ℝ q12 q203 q192)
   have q271 := @RankCircuits.Cash.Proof.ajs ℝ q12 q195 (RankCircuits.Cash.Proof.node q203 q192)
   have q272 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q267 q270 q271
   have q280 := fun (q1 : ¬q8 ≤ 1 / q10) => have q92 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q91 (@RankCircuits.Cash.Proof.negLE ℝ _ q8 _ q1) :); have q109 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q92
     (Grains.Proof.pos (⟨1, 0, 0⟩) _ q101 rfl) q108 :); have q142 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q109 (RankCircuits.Cash.Proof.heqMul _ _ _ q137 q141) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.right1 ℝ _ _ q135 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q106 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q153 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q142 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q144 rfl) q152 :); have q238 := (fun (q84 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq
     (RankCircuits.Cash.Proof.node q21 q68)) => have q209 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q198 (RankCircuits.Cash.Proof.heqMul _ _ _ q84 q208) (@RankCircuits.Cash.Proof.both ℝ _ _ q195 _ q206 _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ _ q192 q203 q204 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q203) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q174 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q169 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q216 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q209 (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ q101 rfl) q215 :); have q217 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q153 q216 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q150 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q237 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q217 q236 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q229 q181 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q210 _ _
     (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q146 _ _ (@Eq.refl Bool true)) q48) :); (RankCircuits.Cash.Proof.hfalse q237 :) :); have q278 := (fun (q239 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq
     (RankCircuits.Cash.Proof.node q77 q78)) => have q273 := (RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q239 q266) q272 :);
     have q274 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q259 q273 (@RankCircuits.Cash.Proof.both ℝ _ _ q206 _ q195 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ q204 q203 q192 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q203) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q174 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q169 _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q275 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q274 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q101 rfl) q215 :);
     have q276 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q153 q275 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q150 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q277 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q276 q236 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q229 q181 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q210 _ _
     (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q146 _ _ (@Eq.refl Bool true)) q48) :); (RankCircuits.Cash.Proof.hfalse q277 :) :); (Or.elim (Or.imp q72 q82 (And.right (And.right q83))) q238 q278 :)
   exact Classical.byContradiction q280)

theorem charge_nn (s : Seal W B) (h : B.Small (a.slots.prod b.slots)) :
    0 ≤ s.charge a b := by
  apply s.base.sound.delta_nn
  exact (s.near_base.ready.has h.fits (by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 : ℝ := Nat.cast (Scale.T P.s)
                                           let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                           have q4 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                           have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q4) rfl
                                           have q6 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q5
                                           have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q4) rfl
                                           have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 4 q4) rfl
                                           have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q6 q7) q8
                                           have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 8 1 q4) rfl
                                           have q11 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q9 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q10
                                           have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 9 9 q4) rfl
                                           have q13 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q11 q12
                                           have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 18 18 q4) rfl
                                           have q15 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q13 q14
                                           have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 36 1 q4) rfl
                                           have q17 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q15 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q16
                                           have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 37 37 q4) rfl
                                           have q19 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q17 q18
                                           have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 74 1 q4) rfl
                                           have q21 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q19 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q20
                                           have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 75 75 q4) rfl
                                           have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q21 q22
                                           have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 150 150 q4) rfl
                                           have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
                                           let q26 := RankCircuits.Cash.Proof.pre q2 300 RankCircuits.Cash.Proof.eps
                                           have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q28 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (SlotList.size (SlotList.prod (Bundle.slots a) (Bundle.slots b))))
                                           have q29 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (SlotList.prod (Bundle.slots a)
                                             (Bundle.slots b)))) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q26)
                                           have q30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q28 (RankCircuits.Cash.Proof.normNeg _ _ _ q25 q27) q29
                                           let q32 : ℝ := Nat.cast P.s.M
                                           have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q32 _ _ _ 2 2 q4) rfl
                                           have q34 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ _ 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _))
                                             (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ _ _ _ _ 1 1 q4) rfl)) q33
                                           have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q32 _ _ _ 4 1 q4) rfl
                                           have q36 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q34 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q32) q35
                                           have q37 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q3 P.s.M 5) q36
                                           have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (SlotList.prod (Bundle.slots a) (Bundle.slots b)))) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                                             (⟨0, 1, 0⟩) rfl
                                           let q39 := RankCircuits.Cash.Proof.pre q32 5 RankCircuits.Cash.Proof.eps
                                           have q40 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q39) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size
                                             (SlotList.prod (Bundle.slots a) (Bundle.slots b)))) 1 RankCircuits.Cash.Proof.eps))
                                           have q41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q37 (RankCircuits.Cash.Proof.normNeg _ _ _ q28 q38) q40
                                           have q42 := @RankCircuits.Cash.Proof.sendCmp ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size (SlotList.prod (Bundle.slots a) (Bundle.slots b)))
                                             (P.s.M ^ 5 :) (Cabinet.Small.size h)
                                           have q44 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                           have q45 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q44
                                           have q46 := Grains.Proof.lower _ _ _ q45 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                           have q47 := Grains.Proof.lower _ _ _ q46 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                           have q48 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                           have q49 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                           have q50 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q47 q48) (Grains.Proof.head _ _ _ _ q49)
                                           have q51 := Grains.Proof.step _ _ _ q50 (@Grains.Proof.head q32 q2 1000000 _ (@Grains.Proof.tail _ q32 64 _ q49)) 0 300 _ 300 _ _ (Grains.Proof.nil q2) rfl
                                           have q52 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q47 q48) (Grains.Proof.head _ _ _ _ q49) 5 0 _ 299999995 RankCircuits.Cash.Proof.eps q26 q51 rfl
                                           have q53 := Grains.Proof.step _ _ _ q47 q48 0 0 _ 19199999680 q39 q26 q52 rfl
                                           have q54 := Grains.Proof.step _ _ _ q46 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                             (Scale.grain P.s))))) 0 0 _ 614399989760 q39 q26 q53 rfl
                                           have q55 := Grains.Proof.step _ _ _ q45 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 19660799672320 q39 q26 q54 rfl
                                           have q56 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 19660799672320 q39 q26 q55 rfl
                                           have q57 := Grains.Proof.repay 1000000 19660799672320 13 q39 q26 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (RankCircuits.Cash.Proof.leaf
                                             ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q39)) (Grains.Proof.b_one 1000000 rfl) q56 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                           have q58 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                           have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                             (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q26) rfl
                                           have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                             (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q39) rfl
                                           have q61 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q26) (RankCircuits.Cash.Proof.leaf
                                             ⟨0, 1, 0⟩ q39)
                                           have q62 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q59 q60 q61
                                           have q63 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q57 q58 q62
                                           have q64 := Grains.Proof.lower _ _ _ q50 (@Grains.Proof.head q32 q2 1000000 _ (@Grains.Proof.tail _ q32 64 _ q49))
                                           have q65 := Grains.Proof.pre_pos _ 300 _ q64 Grains.Proof.eps_pos
                                           have q66 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q65 rfl
                                           have q67 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q26 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                             (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                           have q68 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q39)
                                           have q69 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q63 q66 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q67 q68)
                                           have q71 := fun (q1 : (¬Nat.cast (SlotList.size (SlotList.prod (Bundle.slots a) (Bundle.slots b))) ≤ q2 ^ 300 :)) =>
                                             have q31 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q30 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q43 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q31
                                             (RankCircuits.Cash.Proof.certify _ _ _ _ q41 q42) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q38 (@RankCircuits.Cash.Proof.azr ℝ _ _))
                                             (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q70 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q43 q69
                                             (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q26 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q39 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                                             (RankCircuits.Cash.Proof.hfalse q70 :)
                                           exact Classical.byContradiction q71))).of_bag (by simp only [_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.port_seed, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Inv.Coupon.slots_saw, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Stamp.l_one, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusI, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.l_portfolio, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusK, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_diff, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_copies, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_key, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_tap, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_fuse, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_aux, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi])

theorem jobFee_nn (s : Seal W B) {fast} (j : B.Job fast) : 0 ≤ s.jobFee j := by
  cases j with
  | reset _ _ h => exact s.charge_nn (B.small_reset h)
  | split => exact le_refl _

@[simp] theorem jobFee_fast (s : Seal W B) (j : B.Job true) : s.jobFee j = 0 := by cases j; rfl

theorem resets_nn (s : Seal W B) (r : B.Play) : 0 ≤ s.resets r :=
  Finset.sum_nonneg fun _ _ => s.jobFee_nn _

variable {p : P.Table}

theorem Aligned.slow (e : s.Aligned x p) (n : s.Near x) (j : B.Job false) :
    j.trade.payoff p ≤ -P.s.L * s.jobFee j + 1 / (P.s.T : ℝ)^300 := by
  cases j with
  | reset a b h =>
    have g := B.small_reset h
    have ga := g.sub (m := a.slots) (by rw [SlotList.bag_prod]; exact le_self_add)
    have gb := g.sub (m := b.slots) (by rw [SlotList.bag_prod]; exact le_add_self)
    change -P.s.L * (2 * p.diff a b - a.l.total p.rkey - b.l.total p.rkey) ≤
      -P.s.L * s.charge a b + _
    rw [e.diff a b g]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3
     let q2 := P.s.L
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 := Mask.portfolio s.mask a
     let q5 := Mask.portfolio s.mask b
     let q6 := Db.diff x.w.q q4 q5
     let q7 := SlotList.total a.l (Db.rkey p)
     let q8 := SlotList.total b.l (Db.rkey p)
     let q9 : ℝ := Nat.cast (Scale.T P.s)
     let q10 := q9 ^ 300
     have q11 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have q12 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q11
     have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have q14 := Grains.Proof.lower _ _ _ q13 (@Grains.Proof.head _ q2 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q15 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ q2 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q16 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ q2 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q17 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q14 q15) (Grains.Proof.head _ _ _ _ q16)
     have q18 := Grains.Proof.lower _ _ _ q17 (@Grains.Proof.head _ q9 1000000 _ (@Grains.Proof.tail _ _ 64 _ q16))
     have q19 := Grains.Proof.pre_pos _ 400 _ q18 Grains.Proof.eps_pos
     let q20 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q21 := wr q4
     let q22 := RankCircuits.Cash.Proof.pre q21 1 RankCircuits.Cash.Proof.eps
     have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q24 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q21) q23
     let q25 := RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps
     let q26 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q22
     have q27 := @RankCircuits.Cash.Proof.ajs ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q25) q26
     have q28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q7) q24 q27
     have q29 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q30 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q31 := @RankCircuits.Cash.Proof.azl ℝ q20 RankCircuits.Cash.Proof.z
     let q32 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q22
     let q33 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q25
     have q34 := @RankCircuits.Cash.Proof.both ℝ _ q26 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q25) q32 q33 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q29 q30 q31
     have q35 := @RankCircuits.Cash.Proof.normNeg _ q20 _ _ _ q28 q34
     let q36 := q7 - q21
     let q37 := |q36|
     let q38 := RankCircuits.Cash.Proof.pre q37 1 RankCircuits.Cash.Proof.eps
     let q39 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q38
     have q40 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.node q39 q32) q33
     have q41 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q20 q39 q32) q40
     have q42 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q37) q35 q41
     have q43 := @And.right (0 ≤ |q36|) (q36 ≤ |q36| ∧ -q36 ≤ |q36| ∧ (|q36| = q36 ∨ |q36| = -q36)) (@RankCircuits.Cash.Rules.abs_rule ℝ q20 q36)
     have q44 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q42 (And.left q43)
     have q45 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q38 RankCircuits.Cash.Proof.eps q38 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q38)
     let q46 := RankCircuits.Cash.Proof.pre q9 400 RankCircuits.Cash.Proof.eps
     let q47 := RankCircuits.Cash.Proof.pre q9 400 q38
     have q48 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q38 q46 q47 1 q45
     have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 (@Eq.refl Bool true)
     have q50 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q22 RankCircuits.Cash.Proof.eps q22 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q22)
     let q51 := RankCircuits.Cash.Proof.pre q9 400 q22
     have q52 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q22 q46 q51 1 q50
     have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 (@Eq.refl Bool true)
     have q54 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q49 q53 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q55 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q25 RankCircuits.Cash.Proof.eps q25 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q25)
     have q56 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q25 q46 (RankCircuits.Cash.Proof.pre q9 400 q25) 1 q55
     have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q56 (@Eq.refl Bool true)
     have q58 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q54 q57 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q59 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q44 (@Grains.Proof.pos _ _ (@Grains.Proof.pre_pos q2 1 _ q14 q19) rfl) q58
     have q60 := Grains.Proof.pre_pos _ 300 _ q18 Grains.Proof.eps_pos
     let q61 := RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps
     have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q20 q61) (@Eq.refl Bool true)
     have q63 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q20 2) (@RankCircuits.Cash.Proof.normAtom ℝ q20 q6) q62
     have q64 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q7) q30
     let q65 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q61
     have q66 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q63 q64 (@RankCircuits.Cash.Proof.aj ℝ q20 q65 q33)
     let q67 := RankCircuits.Cash.Proof.pre q8 1 RankCircuits.Cash.Proof.eps
     have q68 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q69 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q8) q68
     let q70 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q67
     have q71 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.node q70 q65) q33
     have q72 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q20 q65 q70) q71
     have q73 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q66 q69 q72
     have q74 := @RankCircuits.Cash.Proof.preL ℝ _ q2 RankCircuits.Cash.Proof.eps q67 q67 1 (@RankCircuits.Cash.Proof.epsL ℝ q20 q67)
     have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q74 (@Eq.refl Bool true)
     have q76 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q20 q61)
     have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q76 (@Eq.refl Bool true)
     let q78 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q67)
     let q79 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q61)
     have q80 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q75 q77 (@RankCircuits.Cash.Proof.aj ℝ q20 q78 q79)
     have q81 := @RankCircuits.Cash.Proof.preL ℝ _ q2 RankCircuits.Cash.Proof.eps q25 q25 1 (@RankCircuits.Cash.Proof.epsL ℝ q20 q25)
     have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q81 (@Eq.refl Bool true)
     have q83 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.node q78 q79) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q25))
     have q84 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q80 q82 q83
     let q85 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
     have q86 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q87 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q2) q86
     have q88 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q87 q73 q84
     have q89 := @RankCircuits.Cash.Proof.normAtom ℝ q20 (charge s a b)
     let q90 := RankCircuits.Cash.Proof.pre (charge s a b) 1 RankCircuits.Cash.Proof.eps
     have q91 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q20 q90)
     have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q91 rfl
     have q93 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q87 q89 q92
     let q94 := RankCircuits.Cash.Proof.pre q10⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q20 q94) (@Eq.refl Bool true)
     have q96 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q20) (@RankCircuits.Cash.Proof.normAtom ℝ q20 (q10⁻¹)) q95
     have q97 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q20 1 q10) q96
     have q98 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q93 q97 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q99 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q94 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q100 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 (RankCircuits.Cash.Proof.pre q2 1 q90) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q101 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q100 q99 q31
     have q102 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q88 (RankCircuits.Cash.Proof.normNeg _ _ _ q98 q101) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q104 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q67 RankCircuits.Cash.Proof.eps q67 300 (@RankCircuits.Cash.Proof.epsR ℝ q20 q67)
     have q105 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q67 (RankCircuits.Cash.Proof.pre q9 300 RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.pre q9 300 q67) 1 q104
     have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 (@Eq.refl Bool true)
     have q107 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q61 RankCircuits.Cash.Proof.eps q61 300 (@RankCircuits.Cash.Proof.epsR ℝ q20 q61)
     have q108 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q61 (RankCircuits.Cash.Proof.pre q9 300 RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.pre q9 300 q61) 1 q107
     have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q108 (@Eq.refl Bool true)
     have q110 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q106 q109 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q111 := RankCircuits.Cash.Proof.preR q9 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q20 q90)
     have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q111) (@Eq.refl Bool true)
     have q113 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q110 q112 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q114 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q94 RankCircuits.Cash.Proof.eps q94 300 (@RankCircuits.Cash.Proof.epsR ℝ q20 q94)
     have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q114 (@Eq.refl Bool true)
     have q116 := RankCircuits.Cash.Proof.preR q9 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q20 q25)
     have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q116) (@Eq.refl Bool true)
     let q118 := RankCircuits.Cash.Proof.pre q9 300 q94
     have q119 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q118) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q9 300 q25)))
     have q120 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q115 q117 q119
     have q121 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q113 q120 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q123 := @RankCircuits.Cash.Proof.epsL ℝ q20 RankCircuits.Cash.Proof.eps
     have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 1 1 q123) rfl
     have q125 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q9 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q9)) q124
     have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 2 2 q123) rfl
     have q127 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q125 q126
     have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 4 4 q123) rfl
     have q129 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q127 q128
     have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 8 1 q123) rfl
     have q131 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q129 (@RankCircuits.Cash.Proof.normAtom ℝ q20 q9) q130
     have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 9 9 q123) rfl
     have q133 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q131 q132
     have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 18 18 q123) rfl
     have q135 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q133 q134
     have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 36 1 q123) rfl
     have q137 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q135 (@RankCircuits.Cash.Proof.normAtom ℝ q20 q9) q136
     have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 37 37 q123) rfl
     have q139 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q137 q138
     have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 74 1 q123) rfl
     have q141 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q139 (@RankCircuits.Cash.Proof.normAtom ℝ q20 q9) q140
     have q142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 75 75 q123) rfl
     have q143 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q141 q142
     have q144 := RankCircuits.Cash.Proof.preB q9 _ _ _ 150 150 q123
     have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q144 rfl
     have q146 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q143 q145
     have q147 := RankCircuits.Cash.Proof.preL q9 _ _ _ 300 (@RankCircuits.Cash.Proof.epsL ℝ q20 q94)
     have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q147 rfl
     let q149 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q118
     have q150 := @RankCircuits.Cash.Proof.ajs ℝ q20 q149 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q151 := Grains.Proof.invert _ _ _ _ _ q146 (@RankCircuits.Cash.Proof.normAtom ℝ q20 (q10⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q60 rfl) q148 q150
     have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q123 rfl
     have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q20 q118) (@Eq.refl Bool true)
     have q154 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q149
     have q155 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q149 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q149 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q149) q152 q153 q154
     have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q20 q46) rfl
     have q158 := RankCircuits.Cash.Proof.preB q9 _ _ _ 300 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q67)
     have q159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q158) (@Eq.refl Bool true)
     have q160 := RankCircuits.Cash.Proof.preB q9 _ _ _ 300 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q61)
     have q161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q160) (@Eq.refl Bool true)
     let q162 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q9 700 q67))
     let q163 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q9 700 q61)
     let q164 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q163
     have q165 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q159 q161 (@RankCircuits.Cash.Proof.aj ℝ q20 q162 q164)
     have q166 := RankCircuits.Cash.Proof.preB q9 _ _ _ 300 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q90)
     have q167 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q166) (@Eq.refl Bool true)
     let q168 := RankCircuits.Cash.Proof.node q162 q164
     let q169 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q9 700 q90)
     let q170 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q169
     have q171 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q165 q167 (@RankCircuits.Cash.Proof.aj ℝ q20 q168 q170)
     have q172 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q157 q171 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q173 := RankCircuits.Cash.Proof.preB q9 _ _ _ 300 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q25)
     have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q173) (@Eq.refl Bool true)
     let q175 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q46
     let q176 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q9 700 q25))
     have q177 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.node q175 (RankCircuits.Cash.Proof.node q168 q170)) q176
     have q178 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q172 q174 q177
     have q180 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 (we q4)) (@RankCircuits.Cash.Proof.normAtom ℝ q20 (we q5)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     let q181 := RankCircuits.Cash.Proof.pre (we q5) 1 RankCircuits.Cash.Proof.eps
     have q182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q20 q181) (@Eq.refl Bool true)
     let q183 := RankCircuits.Cash.Proof.pre (we q4) 1 RankCircuits.Cash.Proof.eps
     have q184 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q20 q183) (@Eq.refl Bool true)
     let q185 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q181
     let q186 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q183
     have q187 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q182 q184 (@RankCircuits.Cash.Proof.aj ℝ q20 q185 q186)
     have q188 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q20 10) q180 q187
     let q189 := wr q5
     let q190 := RankCircuits.Cash.Proof.pre q189 1 RankCircuits.Cash.Proof.eps
     let q191 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q190
     let q192 := RankCircuits.Cash.Proof.node q185 q65
     have q193 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q20 q65 q185) (@RankCircuits.Cash.Proof.aj ℝ q20 q191 q192)
     let q194 := RankCircuits.Cash.Proof.node q191 q192
     have q195 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q193 (@RankCircuits.Cash.Proof.aj ℝ q20 q26 q194)
     have q196 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.node q26 q194) q186
     have q197 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q195 q196
     have q198 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normMul ℝ _ _ q6 _ _ q65 (@RankCircuits.Cash.Proof.normNat ℝ q20 2) (@RankCircuits.Cash.Proof.normAtom ℝ q20 q6) q62) q24
       (@RankCircuits.Cash.Proof.ajs ℝ q20 q65 q26)
     have q199 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q190 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q200 := @RankCircuits.Cash.Proof.normNeg ℝ _ q189 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q190) q191 (@RankCircuits.Cash.Proof.normAtom ℝ q20 q189) q199
     have q201 := @RankCircuits.Cash.Proof.aj ℝ q20 q26 (RankCircuits.Cash.Proof.node q191 q65)
     have q202 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q20 q65 q191) q201
     have q203 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q198 q200 q202
     have q204 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q203 q188 q197
     have q205 := @RankCircuits.Cash.Proof.ajs ℝ q20 q191 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q90)
     let q206 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q90) q191
     have q207 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q205 (@RankCircuits.Cash.Proof.aj ℝ q20 q206 q192)
     let q208 := RankCircuits.Cash.Proof.node q206 q192
     have q209 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q207 (@RankCircuits.Cash.Proof.aj ℝ q20 q26 q208)
     have q210 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.node q26 q208) q186
     have q211 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q209 q210
     have q212 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q213 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q204 (RankCircuits.Cash.Proof.normNeg _ _ _ q89 q212) q211
     have q214 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q215 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q190 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q216 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q90) q191 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q90) (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 0⟩ q190) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q214 q215 q31
     have q217 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q181 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
     have q218 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q61 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q219 := @RankCircuits.Cash.Proof.both ℝ _ q185 q65 (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q181) (RankCircuits.Cash.Proof.leaf
       ⟨0, 2, 0⟩ q61) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q217 q218 q31
     have q220 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q216 q219 q31
     have q221 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q29 q220 q31
     have q222 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q183 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
     have q223 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q26 q208) q186 (RankCircuits.Cash.Proof.node q32 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q90)
       (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q190)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q181) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q61)))) (RankCircuits.Cash.Proof.leaf
       ⟨0, 10, 0⟩ q183) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q221 q222 q31
     let q224 := delta x.w q4 q5 - charge s a b
     have q225 := RankCircuits.Cash.Proof.normNeg q224 _ _ q213 q223
     have q226 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q212 q199 q31
     have q227 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q181 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
     have q228 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q61 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q229 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q181) (RankCircuits.Cash.Proof.leaf
       ⟨0, 2, 0⟩ q61) q185 q65 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q227 q228 q31
     have q230 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q226 q229 q31
     have q231 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q23 q230 q31
     have q232 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q183 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
     have q233 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q32 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q90) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q190))
       (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q181) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q61)))) (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q183)
       (RankCircuits.Cash.Proof.node q26 q208) q186 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q231 q232 q31
     let q234 := |q224|
     let q235 := RankCircuits.Cash.Proof.pre q234 1 RankCircuits.Cash.Proof.eps
     let q236 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q235
     let q237 := RankCircuits.Cash.Proof.node q26 q236
     have q238 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q20 q236 q26) (@RankCircuits.Cash.Proof.aj ℝ q20 q237 q208)
     have q239 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.node q237 q208) q186
     have q240 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q238 q239
     have q241 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q234) (RankCircuits.Cash.Proof.normNeg _ _ _ q225 q233) q240
     have q242 := @And.right (0 ≤ |q224|) (q224 ≤ |q224| ∧ -q224 ≤ |q224| ∧ (|q224| = q224 ∨ |q224| = -q224)) (@RankCircuits.Cash.Rules.abs_rule ℝ q20 q224)
     have q243 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q241 (And.left (And.right q242))
     have q244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q50 rfl
     have q245 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q235 RankCircuits.Cash.Proof.eps q235 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q235)
     have q246 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q245 (@Eq.refl Bool true)
     let q247 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q51
     let q248 := RankCircuits.Cash.Proof.pre q9 400 q235
     let q249 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q248
     have q250 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q244 q246 (@RankCircuits.Cash.Proof.aj ℝ q20 q247 q249)
     have q251 := RankCircuits.Cash.Proof.preR q9 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q90)
     have q252 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q251 rfl
     have q253 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q190 RankCircuits.Cash.Proof.eps q190 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q190)
     have q254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q253 (@Eq.refl Bool true)
     let q255 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q9 400 q90)
     let q256 := RankCircuits.Cash.Proof.pre q9 400 q190
     let q257 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q256
     have q258 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q252 q254 (@RankCircuits.Cash.Proof.aj ℝ q20 q255 q257)
     have q259 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q181 RankCircuits.Cash.Proof.eps q181 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q181)
     have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q259 (@Eq.refl Bool true)
     have q261 := RankCircuits.Cash.Proof.preR q9 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q61)
     have q262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q261 rfl
     let q263 := RankCircuits.Cash.Proof.pre q9 400 q181
     let q264 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q263
     let q265 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q9 400 q61)
     have q266 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q260 q262 (@RankCircuits.Cash.Proof.aj ℝ q20 q264 q265)
     have q267 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q258 q266 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q268 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q250 q267 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q269 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q183 RankCircuits.Cash.Proof.eps q183 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q183)
     have q270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q269 (@Eq.refl Bool true)
     let q271 := RankCircuits.Cash.Proof.pre q9 400 q183
     have q272 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q247 q249) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q255 q257) (RankCircuits.Cash.Proof.node q264 q265)))
       (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q271)
     have q273 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q268 q270 q272
     have q274 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q243 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q19 rfl) q273
     let q275 := q9 ^ 400
     let q276 := RankCircuits.Cash.Proof.pre q275⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q277 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q20 q276) (@Eq.refl Bool true)
     have q278 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q20) (@RankCircuits.Cash.Proof.normAtom ℝ q20 (q275⁻¹)) q277
     have q279 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q20 1 q275) q278
     have q280 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q183 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q281 := @RankCircuits.Cash.Proof.normNeg ℝ _ (we q4) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q183) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q183) (@RankCircuits.Cash.Proof.normAtom ℝ q20 (we q4)) q280
     let q282 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q276
     have q283 := @RankCircuits.Cash.Proof.aj ℝ q20 q282 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q183)
     have q284 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q279 q281 q283
     have q285 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q284 (Near.we_small n _ ga)
     have q286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q269 rfl
     have q287 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q276 RankCircuits.Cash.Proof.eps q276 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q276)
     have q288 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q287 (@Eq.refl Bool true)
     let q289 := RankCircuits.Cash.Proof.pre q9 400 q276
     let q290 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q289
     have q291 := @RankCircuits.Cash.Proof.aj ℝ q20 q290 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q271)
     have q292 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q288 q286 q291
     have q293 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q285 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q19 rfl) q292
     have q294 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 3 3 q123) rfl
     have q295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 2 1 q123) rfl
     have q296 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q125 (@RankCircuits.Cash.Proof.normAtom ℝ q20 q9) q295
     have q297 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q296 q294
     have q298 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 6 6 q123) rfl
     have q299 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q297 q298
     have q300 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 12 12 q123) rfl
     have q301 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q299 q300
     have q302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 24 1 q123) rfl
     have q303 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q301 (@RankCircuits.Cash.Proof.normAtom ℝ q20 q9) q302
     have q304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 25 25 q123) rfl
     have q305 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q303 q304
     have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 50 50 q123) rfl
     have q307 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q305 q306
     have q308 := RankCircuits.Cash.Proof.preB q9 _ _ _ 100 100 q123
     have q309 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q308 rfl
     have q310 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q307 q309
     have q311 := RankCircuits.Cash.Proof.preB q9 _ _ _ 200 200 q123
     have q312 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q311 rfl
     have q313 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q310 q312
     have q314 := RankCircuits.Cash.Proof.preL q9 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q20 q276)
     have q315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q314 rfl
     have q316 := @RankCircuits.Cash.Proof.ajs ℝ q20 q290 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q317 := Grains.Proof.invert q275 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q46) q282 q290 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q290) q313
       (@RankCircuits.Cash.Proof.normAtom ℝ q20 (q275⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q19 rfl) q315 q316
     have q318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q123 rfl
     have q319 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q20 q289) (@Eq.refl Bool true)
     have q320 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q289)
     have q321 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q318 q319 q320
     have q322 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q293 (RankCircuits.Cash.Proof.heqMul _ _ _ q317 q321) (@RankCircuits.Cash.Proof.left0 ℝ _ q290 _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q290 _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q289 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q323 := Grains.Proof.pos (⟨10, 0, 0⟩) _ Grains.Proof.eps_pos rfl
     have q324 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) q123 rfl
     have q325 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q20 q271) (@Eq.refl Bool true)
     have q326 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q271)
     have q327 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q324 q325 q326
     have q328 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q322 q323 q327
     have q329 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q274 q328 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q271 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
     have q330 := RankCircuits.Cash.Proof.preB q9 _ _ _ 400 300 (@RankCircuits.Cash.Proof.epsR ℝ q20 q22)
     have q331 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q330) (@Eq.refl Bool true)
     have q332 := RankCircuits.Cash.Proof.preB q9 _ _ _ 400 300 (@RankCircuits.Cash.Proof.epsR ℝ q20 q235)
     have q333 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q332) (@Eq.refl Bool true)
     let q334 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q9 700 q22))
     let q335 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q9 700 q235))
     have q336 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q331 q333 (@RankCircuits.Cash.Proof.ajs ℝ q20 q334 q335)
     let q337 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q9 300 RankCircuits.Cash.Proof.eps)
     have q338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q20 q337) (@Eq.refl Bool true)
     let q339 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q337
     let q340 := RankCircuits.Cash.Proof.node q335 q334
     have q341 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q338 q336 (@RankCircuits.Cash.Proof.ajs ℝ q20 q339 q340)
     have q342 := RankCircuits.Cash.Proof.preB q9 _ _ _ 400 300 (@RankCircuits.Cash.Proof.epsR ℝ q20 q90)
     have q343 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q342) (@Eq.refl Bool true)
     have q344 := RankCircuits.Cash.Proof.preB q9 _ _ _ 400 300 (@RankCircuits.Cash.Proof.epsR ℝ q20 q190)
     have q345 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q344) (@Eq.refl Bool true)
     let q346 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q9 700 q190))
     have q347 := @RankCircuits.Cash.Proof.ajs ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q169) q346
     have q348 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q343 q345 q347
     have q349 := RankCircuits.Cash.Proof.preB q9 _ _ _ 400 300 (@RankCircuits.Cash.Proof.epsR ℝ q20 q181)
     have q350 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q349) (@Eq.refl Bool true)
     have q351 := RankCircuits.Cash.Proof.preB q9 _ _ _ 400 300 (@RankCircuits.Cash.Proof.epsR ℝ q20 q61)
     have q352 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q351) (@Eq.refl Bool true)
     let q353 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q9 700 q181))
     have q354 := @RankCircuits.Cash.Proof.aj ℝ q20 q353 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q163)
     have q355 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q350 q352 q354
     have q356 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q348 q355 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q357 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q341 q356 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q358 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ q14 q60) rfl
     have q359 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q329 q358 q357
     let q360 := RankCircuits.Cash.Proof.node q175 q340
     have q361 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q20 q175 q340) (@RankCircuits.Cash.Proof.aj ℝ q20 q360 q339)
     have q362 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q163 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q363 := RankCircuits.Cash.Proof.node q353 q162
     have q364 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q20 q162 q353) q362 (@RankCircuits.Cash.Proof.azr ℝ q20 q363)
     have q365 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q169 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q366 := @RankCircuits.Cash.Proof.right1 ℝ _ q346 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q169) q170 RankCircuits.Cash.Proof.z q346 q365 (@RankCircuits.Cash.Proof.azr ℝ q20 q346)
     have q367 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q364 q366 (@RankCircuits.Cash.Proof.aj ℝ q20 q363 q346)
     let q368 := RankCircuits.Cash.Proof.node q360 q339
     let q369 := RankCircuits.Cash.Proof.node q363 q346
     have q370 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q361 q367 (@RankCircuits.Cash.Proof.aj ℝ q20 q368 q369)
     have q371 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.node q368 q369) q176
     have q372 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q370 q371
     have q374 := RankCircuits.Cash.Proof.preB q9 _ _ _ 300 100 q123
     have q375 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q374 rfl
     have q376 := @RankCircuits.Cash.Proof.preB ℝ _ q9 RankCircuits.Cash.Proof.eps q22 q22 300 400 (@RankCircuits.Cash.Proof.epsL ℝ q20 q22)
     have q377 := @RankCircuits.Cash.Proof.preR ℝ _ q2 (RankCircuits.Cash.Proof.pre q9 300 RankCircuits.Cash.Proof.eps) q51 (RankCircuits.Cash.Proof.pre q9 700 q22) 1 q376
     have q378 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q377 (@Eq.refl Bool true)
     have q379 := @RankCircuits.Cash.Proof.preB ℝ _ q9 RankCircuits.Cash.Proof.eps q235 q235 300 400 (@RankCircuits.Cash.Proof.epsL ℝ q20 q235)
     have q380 := @RankCircuits.Cash.Proof.preR ℝ _ q2 (RankCircuits.Cash.Proof.pre q9 300 RankCircuits.Cash.Proof.eps) q248 (RankCircuits.Cash.Proof.pre q9 700 q235) 1 q379
     have q381 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q380 (@Eq.refl Bool true)
     have q382 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q378 q381 (@RankCircuits.Cash.Proof.ajs ℝ q20 q334 q335)
     have q383 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q375 q382 (@RankCircuits.Cash.Proof.aj ℝ q20 q175 q340)
     have q384 := @RankCircuits.Cash.Proof.epsR ℝ q20 (RankCircuits.Cash.Proof.pre q9 300 RankCircuits.Cash.Proof.eps)
     have q385 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q384) rfl
     let q386 := RankCircuits.Cash.Proof.pre q9 100 RankCircuits.Cash.Proof.eps
     let q387 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q386
     let q388 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q248)
     have q389 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.node q387 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q51)) q388)) (RankCircuits.Cash.Proof.leaf
       ⟨10, 0, 0⟩ q85) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q9 300 RankCircuits.Cash.Proof.eps)) q360 q339 q368 q383 q385 (@RankCircuits.Cash.Proof.aj ℝ q20 q360 q339)
     have q390 := RankCircuits.Cash.Proof.preB q9 _ _ _ 300 400 (@RankCircuits.Cash.Proof.epsL ℝ q20 q181)
     have q391 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q390) (@Eq.refl Bool true)
     have q392 := RankCircuits.Cash.Proof.preB q9 _ _ _ 300 400 (@RankCircuits.Cash.Proof.epsL ℝ q20 q67)
     have q393 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q392) (@Eq.refl Bool true)
     have q394 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q391 q393 (@RankCircuits.Cash.Proof.aj ℝ q20 q353 q162)
     have q395 := @RankCircuits.Cash.Proof.preB ℝ _ q9 RankCircuits.Cash.Proof.eps q190 q190 300 400 (@RankCircuits.Cash.Proof.epsL ℝ q20 q190)
     have q396 := @RankCircuits.Cash.Proof.preR ℝ _ q2 (RankCircuits.Cash.Proof.pre q9 300 RankCircuits.Cash.Proof.eps) q256 (RankCircuits.Cash.Proof.pre q9 700 q190) 1 q395
     have q397 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q396 (@Eq.refl Bool true)
     have q398 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q394 q397 (@RankCircuits.Cash.Proof.aj ℝ q20 q363 q346)
     have q399 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q389 q398 (@RankCircuits.Cash.Proof.aj ℝ q20 q368 q369)
     have q400 := RankCircuits.Cash.Proof.preB q9 _ _ _ 300 400 (@RankCircuits.Cash.Proof.epsL ℝ q20 q25)
     have q401 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q400) (@Eq.refl Bool true)
     have q402 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q399 q401 q371
     have q404 := RankCircuits.Cash.Proof.preB q9 _ _ _ 100 400 q123
     have q405 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q404 rfl
     have q406 := RankCircuits.Cash.Proof.preB q9 _ _ _ 400 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q22)
     have q407 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q406) (@Eq.refl Bool true)
     have q408 := RankCircuits.Cash.Proof.preB q9 _ _ _ 400 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q235)
     have q409 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q408) (@Eq.refl Bool true)
     let q410 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q9 800 q22))
     let q411 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q9 800 q235)
     let q412 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q411
     have q413 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q407 q409 (@RankCircuits.Cash.Proof.aj ℝ q20 q410 q412)
     have q414 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q405 q413 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q415 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q20 q46)
     have q416 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q415 rfl
     let q417 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q9 500 RankCircuits.Cash.Proof.eps)
     let q418 := RankCircuits.Cash.Proof.node q417 (RankCircuits.Cash.Proof.node q410 q412)
     let q419 := RankCircuits.Cash.Proof.pre q2 1 q46
     let q420 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q419
     have q421 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q414 q416 (@RankCircuits.Cash.Proof.aj ℝ q20 q418 q420)
     have q422 := RankCircuits.Cash.Proof.preB q9 _ _ _ 400 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q181)
     have q423 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q422) (@Eq.refl Bool true)
     have q424 := RankCircuits.Cash.Proof.preB q9 _ _ _ 400 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q67)
     have q425 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q424) (@Eq.refl Bool true)
     let q426 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q9 800 q181)
     let q427 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q426
     let q428 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q9 800 q67))
     have q429 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q423 q425 (@RankCircuits.Cash.Proof.aj ℝ q20 q427 q428)
     have q430 := RankCircuits.Cash.Proof.preB q9 _ _ _ 400 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q190)
     have q431 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q430) (@Eq.refl Bool true)
     let q432 := RankCircuits.Cash.Proof.node q427 q428
     let q433 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q9 800 q190))
     have q434 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q429 q431 (@RankCircuits.Cash.Proof.aj ℝ q20 q432 q433)
     have q435 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q421 q434 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q436 := RankCircuits.Cash.Proof.preB q9 _ _ _ 400 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q25)
     have q437 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q436) (@Eq.refl Bool true)
     let q438 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q9 800 q25))
     have q439 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q418 q420) (RankCircuits.Cash.Proof.node q432 q433)) q438
     have q440 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q435 q437 q439
     have q442 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q181 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q443 := @RankCircuits.Cash.Proof.normNeg ℝ _ (we q5) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q181) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q181) (@RankCircuits.Cash.Proof.normAtom ℝ q20 (we q5)) q442
     have q444 := @RankCircuits.Cash.Proof.aj ℝ q20 q282 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q181)
     have q445 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q279 q443 q444
     have q446 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q445 (Near.we_small n _ gb)
     have q447 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q259 rfl
     have q448 := @RankCircuits.Cash.Proof.aj ℝ q20 q290 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q263)
     have q449 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q288 q447 q448
     have q450 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q446 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q19 rfl) q449
     have q451 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q450 (RankCircuits.Cash.Proof.heqMul _ _ _ q317 q321) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q290 _ _ _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q289 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q452 := Grains.Proof.pos (⟨10, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ q14 q19) rfl
     have q453 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q20 q419) (@Eq.refl Bool true)
     have q454 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q422) (@Eq.refl Bool true)
     have q455 := @RankCircuits.Cash.Proof.aj ℝ q20 q420 (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q426)
     have q456 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q453 q454 q455
     have q457 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q451 q452 q456
     have q458 := @RankCircuits.Cash.Proof.aLeaf ℝ q20 q419 (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
     let q459 := RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ q419
     have q460 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q458 (@RankCircuits.Cash.Proof.aj ℝ q20 q418 q459)
     have q461 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q426 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
     have q462 := @RankCircuits.Cash.Proof.left0 ℝ _ q427 q428 (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q426) RankCircuits.Cash.Proof.z q428 q461 (@RankCircuits.Cash.Proof.azl ℝ q20 q428)
     have q463 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q462 (@RankCircuits.Cash.Proof.aj ℝ q20 q428 q433)
     let q464 := RankCircuits.Cash.Proof.node q418 q459
     let q465 := RankCircuits.Cash.Proof.node q428 q433
     have q466 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q460 q463 (@RankCircuits.Cash.Proof.aj ℝ q20 q464 q465)
     have q467 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.node q464 q465) q438
     have q468 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q466 q467
     have q470 := RankCircuits.Cash.Proof.preB q9 _ _ _ 400 100 q123
     have q471 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q470 rfl
     have q472 := RankCircuits.Cash.Proof.preB q9 _ _ _ 400 400 (@RankCircuits.Cash.Proof.epsL ℝ q20 q22)
     have q473 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q472) (@Eq.refl Bool true)
     have q474 := RankCircuits.Cash.Proof.preB q9 _ _ _ 400 400 (@RankCircuits.Cash.Proof.epsL ℝ q20 q235)
     have q475 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q474) (@Eq.refl Bool true)
     have q476 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q473 q475 (@RankCircuits.Cash.Proof.aj ℝ q20 q410 q412)
     have q477 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q471 q476 (@RankCircuits.Cash.Proof.aj ℝ _ q417 _)
     have q478 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q20 q46)
     have q479 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) q478 rfl
     have q480 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.node q387 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q51)) q388)) (RankCircuits.Cash.Proof.leaf
       ⟨20, 0, 0⟩ q85) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q46) q418 q459 q464 q477 q479 (@RankCircuits.Cash.Proof.aj ℝ q20 q418 q459)
     have q481 := RankCircuits.Cash.Proof.preB q9 _ _ _ 400 400 (@RankCircuits.Cash.Proof.epsL ℝ q20 q67)
     have q482 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q481) (@Eq.refl Bool true)
     have q483 := RankCircuits.Cash.Proof.preB q9 _ _ _ 400 400 (@RankCircuits.Cash.Proof.epsL ℝ q20 q190)
     have q484 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q483) (@Eq.refl Bool true)
     have q485 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q482 q484 (@RankCircuits.Cash.Proof.aj ℝ q20 q428 q433)
     have q486 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q480 q485 (@RankCircuits.Cash.Proof.aj ℝ q20 q464 q465)
     have q487 := RankCircuits.Cash.Proof.preB q9 _ _ _ 400 400 (@RankCircuits.Cash.Proof.epsL ℝ q20 q25)
     have q488 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q487) (@Eq.refl Bool true)
     have q489 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q486 q488 q467
     have q491 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 (RankCircuits.Cash.Proof.pre q2 1 q51) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q492 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q491 (@RankCircuits.Cash.Proof.azl ℝ q20 q388)
     have q493 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q492 (@RankCircuits.Cash.Proof.aj ℝ q20 q387 q388)
     let q494 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q47)
     let q495 := RankCircuits.Cash.Proof.node q387 q388
     have q496 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q493 (@RankCircuits.Cash.Proof.aj ℝ q20 q494 q495)
     let q497 := RankCircuits.Cash.Proof.node q494 q495
     have q498 := @RankCircuits.Cash.Proof.aj ℝ q20 q497 (RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ q85)
     have q499 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q496 q498
     let q500 := RankCircuits.Cash.Proof.node q497 (RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ q85)
     let q501 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q9 400 q67)
     let q502 := RankCircuits.Cash.Proof.pre q2 1 q256
     let q503 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q501) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q502)
     have q504 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q499 (@RankCircuits.Cash.Proof.aj ℝ q20 q500 q503)
     have q505 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q9 400 q25)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q506 := @RankCircuits.Cash.Proof.azr ℝ q20 (RankCircuits.Cash.Proof.node q500 q503)
     have q507 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q504 q505 q506
     let q509 := q8 - q189
     let q510 := |q509|
     have q511 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q8 q189 _ q191 _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q8) q200 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q191))
       (@RankCircuits.Cash.Proof.both ℝ _ q191 _ _ q70 _ _ _ q215 q68 q31)
     let q512 := RankCircuits.Cash.Proof.pre q510 1 RankCircuits.Cash.Proof.eps
     have q513 := @RankCircuits.Cash.Proof.ajs ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q512) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q190) q70)
     have q514 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q510) q511 q513
     have q515 := @And.right (0 ≤ |q509|) (q509 ≤ |q509| ∧ -q509 ≤ |q509| ∧ (|q509| = q509 ∨ |q509| = -q509)) (@RankCircuits.Cash.Rules.abs_rule ℝ q20 q509)
     have q516 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q514 (And.left q515)
     have q517 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ q14 q19) rfl
     have q518 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q253) (@Eq.refl Bool true)
     have q519 := RankCircuits.Cash.Proof.preR q9 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q67)
     have q520 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q519) (@Eq.refl Bool true)
     have q521 := @RankCircuits.Cash.Proof.ajs ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q502) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q501)
     have q522 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q518 q520 q521
     have q523 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q512 RankCircuits.Cash.Proof.eps q512 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q512)
     let q524 := RankCircuits.Cash.Proof.pre q9 400 q512
     have q525 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q512 q46 q524 1 q523
     have q526 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q525 (@Eq.refl Bool true)
     have q527 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q522 q526 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q528 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q419
     have q529 := @RankCircuits.Cash.Proof.hmul ℝ _ RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q190) q70)
       (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q512)) q528 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q501) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q502))
       (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q524))) q516 q517 q527
     have q530 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q501 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q531 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q502 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q532 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q501) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q502) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q501) (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 0⟩ q502) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q530 q531 q31
     have q533 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q532 (@RankCircuits.Cash.Proof.azr ℝ q20 q500)
     have q534 := @RankCircuits.Cash.Proof.aj ℝ q20 q500 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q524))
     have q535 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q533 q534
     have q537 := RankCircuits.Cash.Proof.preB q9 _ _ _ 400 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q38)
     have q538 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q537) (@Eq.refl Bool true)
     have q539 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q405 q409 (@RankCircuits.Cash.Proof.aj ℝ q20 q417 q412)
     let q540 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q9 800 q38)
     let q541 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q540
     let q542 := RankCircuits.Cash.Proof.node q417 q412
     have q543 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q538 q539 (@RankCircuits.Cash.Proof.aj ℝ q20 q541 q542)
     have q544 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) q415 rfl
     let q545 := RankCircuits.Cash.Proof.node q541 q542
     have q546 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q543 q544 (@RankCircuits.Cash.Proof.aj ℝ q20 q545 q459)
     have q547 := RankCircuits.Cash.Proof.preB q9 _ _ _ 400 400 (@RankCircuits.Cash.Proof.epsR ℝ q20 q512)
     have q548 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q547) (@Eq.refl Bool true)
     let q549 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q9 800 q512)
     let q550 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q549
     have q551 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.node q545 q459) q550
     have q552 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q546 q548 q551
     have q554 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q555 := @RankCircuits.Cash.Proof.normNeg ℝ _ q37 q39 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q38) (@RankCircuits.Cash.Proof.normAtom ℝ q20 q37) q554
     have q556 := @RankCircuits.Cash.Proof.ajs ℝ q20 q282 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q38)
     have q557 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q279 q555 q556
     have q558 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q557 (wr_err e n _ ga)
     have q559 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q45 rfl
     have q560 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q47) q290
     have q561 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q559 q288 q560
     have q562 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q558 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q19 rfl) q561
     have q563 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q562 (RankCircuits.Cash.Proof.heqMul _ _ _ q317 q321) (@RankCircuits.Cash.Proof.both ℝ _ _ q290 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q289 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
     have q564 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q20 q419) rfl
     have q565 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q537) (@Eq.refl Bool true)
     have q566 := @RankCircuits.Cash.Proof.ajs ℝ q20 q528 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q540)
     have q567 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q564 q565 q566
     have q568 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q563 q517 q567
     have q569 := @RankCircuits.Cash.Proof.aLeaf ℝ q20 q419 (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨21, 0, 0⟩) rfl
     have q570 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q540 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q571 := @RankCircuits.Cash.Proof.left0 ℝ _ q541 q542 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q540) RankCircuits.Cash.Proof.z q542 q570 (@RankCircuits.Cash.Proof.azl ℝ q20 q542)
     let q572 := RankCircuits.Cash.Proof.leaf ⟨21, 0, 0⟩ q419
     have q573 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q571 q569 (@RankCircuits.Cash.Proof.aj ℝ q20 q542 q572)
     have q574 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.node q542 q572) q550
     have q575 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q573 q574
     have q577 := @RankCircuits.Cash.Proof.preB ℝ _ q9 RankCircuits.Cash.Proof.eps q512 q512 400 400 (@RankCircuits.Cash.Proof.epsL ℝ q20 q512)
     have q578 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q46 q524 (RankCircuits.Cash.Proof.pre q9 800 q512) 1 q577
     have q579 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q578 (@Eq.refl Bool true)
     have q580 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨21, 0, 0⟩) (⟨21, 0, 0⟩) q478 rfl
     have q581 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q471 q475 (@RankCircuits.Cash.Proof.aj ℝ q20 q417 q412)
     have q582 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q581 q580 (@RankCircuits.Cash.Proof.aj ℝ q20 q542 q572)
     have q583 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q582 q579 q574
     have q585 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨21, 0, 0⟩) (⟨1, 0, 0⟩) (⟨21, 0, 0⟩) q415 rfl
     have q586 := @RankCircuits.Cash.Proof.mulL ℝ _ q495 (RankCircuits.Cash.Proof.leaf ⟨21, 0, 0⟩ q85) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q46) q542 q572 (RankCircuits.Cash.Proof.node q542 q572) q539 q585
       (@RankCircuits.Cash.Proof.aj ℝ q20 q542 q572)
     have q587 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q586 q548 q574
     have q589 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q512 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q590 := @RankCircuits.Cash.Proof.normNeg ℝ _ q510 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q512) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q512) (@RankCircuits.Cash.Proof.normAtom ℝ q20 q510) q589
     have q591 := @RankCircuits.Cash.Proof.aj ℝ q20 q282 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q512)
     have q592 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q279 q590 q591
     have q593 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q592 (wr_err e n _ gb)
     have q594 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q523 rfl
     have q595 := @RankCircuits.Cash.Proof.aj ℝ q20 q290 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q524)
     have q596 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q288 q594 q595
     have q597 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q593 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q19 rfl) q596
     have q598 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q597 (RankCircuits.Cash.Proof.heqMul _ _ _ q317 q321) (@RankCircuits.Cash.Proof.left0 ℝ _ q290 _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q290 _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q289 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q599 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q547) (@Eq.refl Bool true)
     have q600 := @RankCircuits.Cash.Proof.aj ℝ q20 q528 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q549)
     have q601 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q564 q599 q600
     have q602 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q598 q517 q601
     have q603 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q549 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q604 := @RankCircuits.Cash.Proof.aLeaf ℝ q20 q419 (⟨21, 0, 0⟩) (⟨1, 0, 0⟩) (⟨22, 0, 0⟩) rfl
     let q605 := RankCircuits.Cash.Proof.leaf ⟨22, 0, 0⟩ q419
     have q606 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q604 (@RankCircuits.Cash.Proof.aj ℝ q20 q542 q605)
     have q607 := @RankCircuits.Cash.Proof.azr ℝ q20 (RankCircuits.Cash.Proof.node q542 q605)
     have q608 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q606 q603 q607
     have q610 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨22, 0, 0⟩) (⟨22, 0, 0⟩) q478 rfl
     have q611 := @RankCircuits.Cash.Proof.mulR ℝ _ q495 (RankCircuits.Cash.Proof.leaf ⟨22, 0, 0⟩ q85) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q46) q542 q605 (RankCircuits.Cash.Proof.node q542 q605) q581 q610
       (@RankCircuits.Cash.Proof.aj ℝ q20 q542 q605)
     have q613 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨22, 0, 0⟩) (⟨1, 0, 0⟩) (⟨22, 0, 0⟩) q415 rfl
     have q614 := @RankCircuits.Cash.Proof.mulL ℝ _ q495 (RankCircuits.Cash.Proof.leaf ⟨22, 0, 0⟩ q85) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q46) q542 q605 (RankCircuits.Cash.Proof.node q542 q605) q539 q613
       (@RankCircuits.Cash.Proof.aj ℝ q20 q542 q605)
     have q616 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q235 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q617 := @RankCircuits.Cash.Proof.normNeg ℝ _ q234 q236 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q235) (@RankCircuits.Cash.Proof.normAtom ℝ q20 q234) q616
     have q618 := @RankCircuits.Cash.Proof.ajs ℝ q20 q282 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q235)
     have q619 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q279 q617 q618
     have q620 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q619 (@Near.charge _ _ _ _ _ _ _ _ _ qi2 qi3 n h)
     have q621 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q245 rfl
     have q622 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q248) q290
     have q623 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q621 q288 q622
     have q624 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q620 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q19 rfl) q623
     have q625 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q624 (RankCircuits.Cash.Proof.heqMul _ _ _ q317 q321) (@RankCircuits.Cash.Proof.both ℝ _ _ q290 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q289 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
     have q626 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q408) (@Eq.refl Bool true)
     have q627 := @RankCircuits.Cash.Proof.ajs ℝ q20 q528 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q411)
     have q628 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q564 q626 q627
     have q629 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q625 q517 q628
     have q630 := @RankCircuits.Cash.Proof.aLeaf ℝ q20 q419 (⟨22, 0, 0⟩) (⟨1, 0, 0⟩) (⟨23, 0, 0⟩) rfl
     have q631 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q411 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q632 := @RankCircuits.Cash.Proof.left1 ℝ _ q417 q412 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q411) RankCircuits.Cash.Proof.z q417 q631 (@RankCircuits.Cash.Proof.azr ℝ q20 q417)
     have q633 := @RankCircuits.Cash.Proof.aj ℝ q20 q417 (RankCircuits.Cash.Proof.leaf ⟨23, 0, 0⟩ q419)
     have q634 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q632 q630 q633
     have q636 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨23, 0, 0⟩) (⟨23, 0, 0⟩) q478 rfl
     have q637 := @RankCircuits.Cash.Proof.mulR ℝ _ q387 (RankCircuits.Cash.Proof.leaf ⟨23, 0, 0⟩ q85) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q46) q417 (RankCircuits.Cash.Proof.leaf ⟨23, 0, 0⟩ q419) (RankCircuits.Cash.Proof.node q417
       (RankCircuits.Cash.Proof.leaf ⟨23, 0, 0⟩ q419)) q471 q636 q633
     have q639 := Grains.Proof.step _ _ _ q17 (@Grains.Proof.head _ q9 1000000 _ (@Grains.Proof.tail _ _ 64 _ q16)) 0 100 _ 100 _ _ (Grains.Proof.nil q9) rfl
     have q640 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q14 q15) (Grains.Proof.head _ _ _ _ q16) 0 0 _ 100000000 RankCircuits.Cash.Proof.eps q386 q639 rfl
     have q641 := Grains.Proof.step _ _ _ q14 q15 0 0 _ 6400000000 RankCircuits.Cash.Proof.eps q386 q640 rfl
     have q642 := Grains.Proof.step _ _ _ q13 (@Grains.Proof.head _ q2 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 1 0 _ 204799999999 RankCircuits.Cash.Proof.eps q386 q641 rfl
     have q643 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 6553599999968 q85 q386 q642 rfl
     have q644 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q11 0 0 _ 6553599999968 q85 q386 q643 rfl
     let q645 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q386
     have q646 := Grains.Proof.repay 1000000 6553599999968 13 q85 q386 (RankCircuits.Cash.Proof.node q645 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q85))
       (Grains.Proof.b_one 1000000 rfl) q644 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q647 := @RankCircuits.Cash.Proof.hpos ℝ q20 (⟨23, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     have q648 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨23, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨23, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q20 q386) rfl
     have q649 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨23, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 23, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q20 q85) rfl
     have q650 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨23, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q386) (RankCircuits.Cash.Proof.leaf ⟨0, 23, 0⟩ q85)
     have q651 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q648 q649 q650
     have q652 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q646 q647 q651
     have q653 := Grains.Proof.pre_pos _ 100 _ q18 Grains.Proof.eps_pos
     have q654 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999977, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q653 rfl
     have q655 := @RankCircuits.Cash.Proof.aLeaf ℝ q20 q386 (⟨23, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨999999999999999999999999999999999999999999999999999999999999999999999999999977, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
     have q656 := @RankCircuits.Cash.Proof.aj ℝ q20 q645 (RankCircuits.Cash.Proof.leaf ⟨0, 23, 0⟩ q85)
     have q657 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q655 q656
     have q658 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q652 q654 q657
     have q660 := fun (q1 : ¬-q2 * (2 * q6 - q7 - q8) ≤ -q2 * charge s a b + 1 / q10) => have q103 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q102 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q122 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q103 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q60 rfl) q121 :); have q156 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q122
       (RankCircuits.Cash.Proof.heqMul _ _ _ q151 q155) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q149 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q149 _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q118 _ _
       (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q179 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q156 (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q19 rfl) q178 :); have q373 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q179 q359 q372 :);
       have q403 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q60 rfl) q373 q402 :); have q441 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q403 (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q19 rfl) q440 :); have q469 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q441 q457 q468 :);
       have q490 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q19 rfl) q469 q489 :); have q508 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q59 q490 q507 :);
       have q536 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q508 q529 q535 :); have q553 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q536
       (Grains.Proof.pos (⟨1, 0, 0⟩) _ q19 rfl) q552 :); have q576 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q553 q568 q575 :);
       have q584 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q19 rfl) q576 q583 :); have q588 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q584 (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q19 rfl) q587 :); have q609 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q588 q602 q608 :);
       have q612 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q19 rfl) q609 q611 :); have q615 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q612 (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q19 rfl) q614 :); have q635 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q615 q629 q634 :);
       have q638 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q19 rfl) q635 q637 :); have q659 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q638 q658
       (@RankCircuits.Cash.Proof.both ℝ _ q387 _ q645 _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q386 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q85 _ _ (@Eq.refl Bool true)) q31) :);
       (RankCircuits.Cash.Proof.hfalse q659 :)
     exact Classical.byContradiction q660)
  | split =>
    change 0 ≤ -P.s.L * 0 + _
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : ℝ := Nat.cast (Scale.T P.s)
     let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q4 := @RankCircuits.Cash.Rules.div_rule ℝ q3 1 (q2 ^ 300 :)
     have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q3 ((q2 ^ 300)⁻¹ :)
     have q6 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (q2 ^ 300)⁻¹ 1 RankCircuits.Cash.Proof.eps :)
     have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 (@Eq.refl Bool true)
     have q8 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q5 q7
     have q9 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre P.s.L 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q10 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 P.s.L) q9
     have q11 := @RankCircuits.Cash.Proof.mzr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre P.s.L 1 RankCircuits.Cash.Proof.eps))
     have q12 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q10 (@RankCircuits.Cash.Proof.normZero ℝ q3) q11
     have q13 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (q2 ^ 300)⁻¹ 1 RankCircuits.Cash.Proof.eps) :)
     have q14 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q12 (Eq.trans q4 q8) q13
     have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (q2 ^ 300)⁻¹ 1 RankCircuits.Cash.Proof.eps :) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q16 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q14 q15) (@RankCircuits.Cash.Proof.azl ℝ _ _)
     have q18 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have q19 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q18
     have q20 := Grains.Proof.lower _ _ _ q19 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have q21 := Grains.Proof.lower _ _ _ q20 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q22 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q23 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q24 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q21 q22) (Grains.Proof.head _ _ _ _ q23)
     have q25 := Grains.Proof.lower _ _ _ q24 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q23))
     have q26 := Grains.Proof.pre_pos _ 300 _ q25 Grains.Proof.eps_pos
     have q27 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (q2 ^ 300)⁻¹ 1 RankCircuits.Cash.Proof.eps :)
     have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 300 q27) (@Eq.refl Bool true)
     have q30 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
     have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q30) rfl
     have q32 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q31
     have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q30) rfl
     have q34 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q32 q33
     have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 4 q30) rfl
     have q36 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q34 q35
     have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 8 1 q30) rfl
     have q38 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q36 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q37
     have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 9 9 q30) rfl
     have q40 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q38 q39
     have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 18 18 q30) rfl
     have q42 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q40 q41
     have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 36 1 q30) rfl
     have q44 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q42 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q43
     have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 37 37 q30) rfl
     have q46 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q44 q45
     have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 74 1 q30) rfl
     have q48 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q46 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q47
     have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 75 75 q30) rfl
     have q50 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q48 q49
     have q51 := RankCircuits.Cash.Proof.preB q2 _ _ _ 150 150 q30
     have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
     have q53 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q50 q52
     have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q2 _ _ _ 300 q6) rfl
     have q55 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 300 (RankCircuits.Cash.Proof.pre (q2 ^ 300)⁻¹ 1 RankCircuits.Cash.Proof.eps)) :) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q56 := Grains.Proof.invert _ _ _ _ _ q53 q5 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q26 rfl) q54 q55
     have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q30 rfl
     have q58 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre q2 300 (RankCircuits.Cash.Proof.pre (q2 ^ 300)⁻¹ 1 RankCircuits.Cash.Proof.eps) :)
     have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 (@Eq.refl Bool true)
     have q60 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 300 (RankCircuits.Cash.Proof.pre
       (q2 ^ 300)⁻¹ 1 RankCircuits.Cash.Proof.eps)) :)
     have q61 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q57 q59 q60
     have q63 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
     have q64 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q66 := fun (q1 : (¬0 ≤ -P.s.L * 0 + 1 / q2 ^ 300 :)) => have q17 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q16 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q29 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q17 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q26 rfl) q28 :); have q62 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q29
       (RankCircuits.Cash.Proof.heqMul _ _ _ q56 q61) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
       have q65 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q62 q63 q64 :); (RankCircuits.Cash.Proof.hfalse q65 :)
     exact Classical.byContradiction q66)

/-- Thus slow-job payoff bounded above by negative charges times L, up to tiny error. -/
theorem Aligned.resets (e : s.Aligned x p) (n : s.Near x) (r : B.Play) :
    (r.job false).total (fun j => j.trade.payoff p) ≤
      -P.s.L * s.resets r + 1 / (P.s.T : ℝ)^200 := by
  unfold Seal.resets SlotList.total
  rw [Finset.mul_sum]
  exact (sum_add_err (fun i => e.slow n ((r.job false).slot i))).trans
    (add_le_add le_rfl (by change ((r.job false).size : ℝ) * _ ≤ _; (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 : ℝ := Nat.cast (SlotList.size (r.job false))
                                                                     let q3 : ℝ := Nat.cast (Scale.T P.s)
                                                                     let q4 := q3 ^ 300
                                                                     let q5 := q3 ^ 200
                                                                     have q6 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                     have q7 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q6
                                                                     have q8 := Grains.Proof.lower _ _ _ q7 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                     have q9 := Grains.Proof.lower _ _ _ q8 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                     have q10 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                     have q11 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                     have q12 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q9 q10) (Grains.Proof.head _ _ _ _ q11)
                                                                     have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ q3 1000000 _ (@Grains.Proof.tail _ _ 64 _ q11))
                                                                     have q14 := Grains.Proof.pre_pos _ 1 _ q13 Grains.Proof.eps_pos
                                                                     have q15 := Grains.Proof.pre_pos _ 200 _ q13 Grains.Proof.eps_pos
                                                                     let q16 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                     let q17 := RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                                     have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q17) (@Eq.refl Bool true)
                                                                     have q19 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q16) (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q4⁻¹)) q18
                                                                     have q20 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q16 1 q4) q19
                                                                     have q21 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q16 q17)
                                                                     have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 (@Eq.refl Bool true)
                                                                     have q23 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q2) q20 q22
                                                                     let q24 := RankCircuits.Cash.Proof.pre q5⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                                     have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q24) (@Eq.refl Bool true)
                                                                     have q26 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q16) (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q5⁻¹)) q25
                                                                     have q27 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q16 1 q5) q26
                                                                     have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q29 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q5) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q24) q27 q28
                                                                     have q30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q23 q29 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                     have q32 := Grains.Proof.pre_pos _ 300 _ q13 Grains.Proof.eps_pos
                                                                     have q33 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q24 RankCircuits.Cash.Proof.eps q24 300 (@RankCircuits.Cash.Proof.epsR ℝ q16 q24)
                                                                     have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q33 (@Eq.refl Bool true)
                                                                     let q35 := RankCircuits.Cash.Proof.pre q2 1 q17
                                                                     have q36 := RankCircuits.Cash.Proof.preR q3 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q16 q35)
                                                                     have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 (@Eq.refl Bool true)
                                                                     let q38 := RankCircuits.Cash.Proof.pre q3 300 q35
                                                                     have q39 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 300 q24)) (RankCircuits.Cash.Proof.leaf
                                                                       ⟨1, 0, 0⟩ q38)
                                                                     have q40 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q34 q37 q39
                                                                     have q42 := @RankCircuits.Cash.Proof.epsL ℝ q16 RankCircuits.Cash.Proof.eps
                                                                     have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q42) rfl
                                                                     have q44 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q43
                                                                     have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q42) rfl
                                                                     have q46 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q44 q45
                                                                     have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 4 q42) rfl
                                                                     have q48 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q46 q47
                                                                     have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 8 1 q42) rfl
                                                                     have q50 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q48 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q3) q49
                                                                     have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 9 9 q42) rfl
                                                                     have q52 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q50 q51
                                                                     have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 18 18 q42) rfl
                                                                     have q54 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q52 q53
                                                                     have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 36 1 q42) rfl
                                                                     have q56 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q54 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q3) q55
                                                                     have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 37 37 q42) rfl
                                                                     have q58 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q56 q57
                                                                     have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 74 1 q42) rfl
                                                                     have q60 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q58 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q3) q59
                                                                     have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 75 75 q42) rfl
                                                                     have q62 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q60 q61
                                                                     have q63 := RankCircuits.Cash.Proof.preB q3 _ _ _ 150 150 q42
                                                                     have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 rfl
                                                                     have q65 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q62 q64
                                                                     have q66 := RankCircuits.Cash.Proof.preL q3 _ _ _ 300 (@RankCircuits.Cash.Proof.epsL ℝ q16 q17)
                                                                     have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
                                                                     have q68 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 300 q17)) (RankCircuits.Cash.Proof.leaf
                                                                       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                     have q69 := Grains.Proof.invert _ _ _ _ _ q65 (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q4⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q32 rfl) q67 q68
                                                                     have q70 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q17 RankCircuits.Cash.Proof.eps q17 1 (@RankCircuits.Cash.Proof.epsR ℝ q16 q17)
                                                                     let q71 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                                                     have q72 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q17 q71 q35 300 q70
                                                                     have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q72 (@Eq.refl Bool true)
                                                                     have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q71) (@Eq.refl Bool true)
                                                                     have q75 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q71) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q38)
                                                                     have q76 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q74 q73 q75
                                                                     have q78 := RankCircuits.Cash.Proof.preB q3 _ _ _ 300 200 (@RankCircuits.Cash.Proof.epsR ℝ q16 q24)
                                                                     have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q78 rfl
                                                                     have q80 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q71 RankCircuits.Cash.Proof.eps q71 200 (@RankCircuits.Cash.Proof.epsR ℝ q16 q71)
                                                                     have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q80 (@Eq.refl Bool true)
                                                                     let q82 := RankCircuits.Cash.Proof.pre q3 500 q24
                                                                     let q83 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 200 q71)
                                                                     have q84 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q82) q83
                                                                     have q85 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q79 q81 q84
                                                                     have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 3 q42) rfl
                                                                     have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q42) rfl
                                                                     have q89 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q44 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q3) q88
                                                                     have q90 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q89 q87
                                                                     have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 6 q42) rfl
                                                                     have q92 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q90 q91
                                                                     have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 12 12 q42) rfl
                                                                     have q94 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q92 q93
                                                                     have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 24 1 q42) rfl
                                                                     have q96 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q94 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q3) q95
                                                                     have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 25 25 q42) rfl
                                                                     have q98 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q96 q97
                                                                     have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 50 50 q42) rfl
                                                                     have q100 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q98 q99
                                                                     have q101 := RankCircuits.Cash.Proof.preB q3 _ _ _ 100 100 q42
                                                                     have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q101 rfl
                                                                     have q103 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q100 q102
                                                                     have q104 := RankCircuits.Cash.Proof.preL q3 _ _ _ 200 (@RankCircuits.Cash.Proof.epsL ℝ q16 q24)
                                                                     have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 rfl
                                                                     have q106 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 200 q24)) (RankCircuits.Cash.Proof.leaf
                                                                       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                     have q107 := Grains.Proof.invert _ _ _ _ _ q103 (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q5⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q105 q106
                                                                     have q108 := @RankCircuits.Cash.Proof.epsL ℝ q16 (RankCircuits.Cash.Proof.pre q3 300 RankCircuits.Cash.Proof.eps)
                                                                     have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q108 rfl
                                                                     have q110 := RankCircuits.Cash.Proof.preB q3 _ _ _ 200 300 (@RankCircuits.Cash.Proof.epsR ℝ q16 q24)
                                                                     have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q110 rfl
                                                                     let q112 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 300 RankCircuits.Cash.Proof.eps)
                                                                     have q113 := @RankCircuits.Cash.Proof.aj ℝ q16 q112 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q82)
                                                                     have q114 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q109 q111 q113
                                                                     have q116 := RankCircuits.Cash.Proof.preB q3 _ _ _ 200 100 q42
                                                                     have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q116 rfl
                                                                     have q118 := RankCircuits.Cash.Proof.preL q3 _ _ _ 200 (@RankCircuits.Cash.Proof.epsL ℝ q16 q71)
                                                                     have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q118 rfl
                                                                     have q120 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q117 q119 (@RankCircuits.Cash.Proof.aj ℝ q16 q112 q83)
                                                                     have q122 := @RankCircuits.Cash.Rules.castNatMul ℝ q16 2 (Scale.T P.s)
                                                                     let q123 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                                                                     have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q123) rfl
                                                                     have q125 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q16 2) (@RankCircuits.Cash.Proof.normAtom ℝ q16 q3) q124
                                                                     have q126 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q127 := @RankCircuits.Cash.Proof.normNeg ℝ _ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q71) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q71)
                                                                       (@RankCircuits.Cash.Proof.normAtom ℝ q16 q2) q126
                                                                     have q128 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q123) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q71)
                                                                     have q129 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q122 q125) q127 q128
                                                                     have q130 := @RankCircuits.Cash.Proof.sendCmp ℝ q16 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size (r.job false)) (2 * Scale.T P.s)
                                                                       (@Book.Play.job_size P B r false)
                                                                     have q131 := RankCircuits.Cash.Proof.certify _ _ _ _ q129 q130
                                                                     have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q123) rfl
                                                                     have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 99 q42) rfl
                                                                     have q135 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q133 q134 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                     have q137 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ q3 1000000 _ (@Grains.Proof.tail _ _ 64 _ q11)) 0 99 _ 99 _ _ (Grains.Proof.nil q3) rfl
                                                                     let q138 := RankCircuits.Cash.Proof.pre q3 99 RankCircuits.Cash.Proof.eps
                                                                     have q139 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q9 q10) (Grains.Proof.head _ _ _ _ q11) 0 0 _ 99000000 RankCircuits.Cash.Proof.eps q138 q137 rfl
                                                                     have q140 := Grains.Proof.step _ _ _ q9 q10 0 0 _ 6336000000 RankCircuits.Cash.Proof.eps q138 q139 rfl
                                                                     have q141 := Grains.Proof.step _ _ _ q8 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                       (Scale.grain P.s))))) 0 0 _ 202752000000 RankCircuits.Cash.Proof.eps q138 q140 rfl
                                                                     have q142 := Grains.Proof.step _ _ _ q7 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                       (Scale.grain P.s)))) 0 0 _ 6488064000000 RankCircuits.Cash.Proof.eps q138 q141 rfl
                                                                     have q143 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q6 0 0 _ 6488064000000 RankCircuits.Cash.Proof.eps q138 q142 rfl
                                                                     let q144 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q138
                                                                     have q145 := Grains.Proof.repay 1000000 6488064000000 13 RankCircuits.Cash.Proof.eps q138 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                       ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q144) (Grains.Proof.b_one 1000000 rfl) q143 rfl
                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                     have q146 := @RankCircuits.Cash.Proof.hpos ℝ q16 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                                     have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                       (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 2, 0⟩) q42 rfl
                                                                     have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                       (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q138) rfl
                                                                     have q149 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                                       ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q138)
                                                                     have q150 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q147 q148 q149
                                                                     have q151 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q145 q146 q150
                                                                     have q152 := Grains.Proof.pre_pos _ 99 _ q13 Grains.Proof.eps_pos
                                                                     have q153 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q152 rfl
                                                                     have q154 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q144
                                                                     have q155 := @RankCircuits.Cash.Proof.aLeaf ℝ q16 q138 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                       (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                       (⟨1, 0, 0⟩) rfl
                                                                     have q156 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q155 q154
                                                                     have q157 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q151 q153 q156
                                                                     have q159 := fun (q1 : ¬q2 * (1 / q4) ≤ 1 / q5) => have q31 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q30
                                                                       (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q41 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q31 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q32 rfl) q40 :);
                                                                       have q77 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q41 (RankCircuits.Cash.Proof.heqMul _ _ _ q69 q76)
                                                                       (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q38 _ _ (@Eq.refl Bool true))
                                                                       (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q86 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q77
                                                                       (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q85 :); have q115 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q86
                                                                       (RankCircuits.Cash.Proof.heqMul _ _ _ q107 q114) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q83 _ q112 _ (@RankCircuits.Cash.Proof.right1 ℝ _ q112 _ _ _ q112
                                                                       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q82 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q112)) (@RankCircuits.Cash.Proof.aj ℝ _ q112 q83)) :);
                                                                       have q121 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q115 q120 :);
                                                                       have q132 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q121 q131 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) q126
                                                                       (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q136 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q14 rfl) q132 q135 :);
                                                                       have q158 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q136 q157 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q144 _ _ _
                                                                       (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q138 _ _ (@Eq.refl Bool true))
                                                                       (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q158 :)
                                                                     exact Classical.byContradiction q159)))

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
