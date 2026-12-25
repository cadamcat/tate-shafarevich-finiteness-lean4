-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Gate.Dial
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Rect
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Cert

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Gate Housing

namespace Huge

variable (e : Dial)

abbrev I := Axis e.d

def U : ℝ := e.s⁻¹ ^ 20

lemma U_pos : 0 < U e := pow_pos (inv_pos.mpr e.s_pos) _

/-- Broad source sector: slope box of half-width U. -/
def source : Sector (I e) :=
  Sector.ofRect 0 (fun _ => 2 * U e) (fun _ => mul_pos zero_lt_two (U_pos _))

def l : ℕ := ⌈e.eps⁻¹ ^ 4000⌉₊
def m (Z : Sector (I e)) : ℕ := ⌈l e / Z.mass⌉₊
def q : ℝ := e.s ^ 20
def δ : ℝ := e.eps ^ 6

/-- Matrix-vector problem. `l` source entries; `m` outputs with total
angular mass almost `l`. All multiplier entries in a common sector `Y`. -/
def problem (Y Z : Sector (I e)) : Problem (I e) where
  X := Fin (l e)
  Y := Fin (m e Z) × Fin (l e)
  Z := Fin (m e Z)
  sx _ := source e
  sy _ := Y
  sz _ := Z
  edge x y z := y = (z,x)

/-- Any specified rectangle far out. -/
structure Target (Z : Sector (I e)) where
  c : I e → ℝ
  w : I e → ℝ
  eq : (Z : Set (Slope (I e))) = rect c w
  far : ∃ i, e.s⁻¹ ^ 500 ≤ c i
  bounded (i) : |c i| ≤ e.eps⁻¹
  range (i) : w i ∈ Set.Icc e.eps 1

/-- Activation supply. -/
structure Good (Y Z : Sector (I e)) : Prop where
  range : (problem e Y Z).Range ((1 - q e)*δ e) ((1 + q e)*δ e)
  act : ACT.Activates (problem e Y Z) (e.eps⁻¹ ^ 100)
    ((1 - e.s^10) * l e * (source e).mass * Real.log 2)

theorem l_lower : e.eps⁻¹ ^ 4000 ≤ (l e : ℝ) := Nat.le_ceil _

theorem m_lower (Z) : (l e : ℝ) ≤ m e Z * Z.mass :=
  (div_le_iff₀ Z.mass_pos).mp (Nat.le_ceil _)

instance : NeZero (l e) := ⟨by
  have : (0:ℝ) < l e := (pow_pos (inv_pos.mpr e.eps_pos) _).trans_le (l_lower e)
  exact_mod_cast this.ne'⟩

instance (Z) : NeZero (m e Z) := ⟨by
  intro h
  have := m_lower e Z
  rw [h, Nat.cast_zero, zero_mul] at this
  exact this.not_gt (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (l e)))⟩

theorem eps_small : e.eps ≤ e.s ^ 1000000 ∧ 0 < e.eps ∧ e.eps ≤ 1/1000000 ∧
    e.s ≤ 1/1000000 ∧ 0 < e.s :=
  ⟨e.eps_s,e.eps_pos, by (set_option backward.isDefEq.respectTransparency false in
                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                          let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                          let q5 := RankCircuits.Cash.Proof.pre e.eps 1 RankCircuits.Cash.Proof.eps
                          let q6 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                          let q7 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q6) 1 RankCircuits.Cash.Proof.eps
                          let q8 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                            (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q7))
                          have q9 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q6
                          have q10 := @RankCircuits.Cash.L.linkOne ℝ q4 RankCircuits.Cash.L.Rules.realLaw
                          have q11 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                          have q12 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl
                          have q13 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
                          have q14 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                          have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q14 rfl
                          have q16 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩)
                            (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                          have q17 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.L.linkAtom ℝ _ _ _)
                            (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.epsL ℝ _ _) rfl)
                            (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q11 q12 q13 q15 q16
                          have q18 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨8, 0, 0⟩) rfl
                          have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q14 rfl
                          have q20 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩)
                            (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                          have q21 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q17 q17 q18 q18 q19 q20
                          have q22 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                          have q23 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨64, 0, 0⟩) rfl
                          have q24 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨15625, 0, 0⟩) rfl
                          have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q14 rfl
                          have q26 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q21 q22 q23 q24 q25 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q27 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999⟩) rfl
                          have q28 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1000000, 0, 0⟩) rfl
                          have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                          have q30 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩)
                            (⟨6, 0, 0⟩) rfl
                          have q31 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                          have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q33 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q30 q32 q31
                          have q34 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q10 q26 q27 q28 q29 q33
                          have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                          have q36 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q35 (@RankCircuits.Cash.Proof.azl ℝ q4 q6)
                          have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q14 rfl
                          have q38 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
                          have q39 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q27 q37 (RankCircuits.Cash.L.packD _ _ q38)
                          have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q14 rfl
                          have q41 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 1000000) q40
                          have q42 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q41 q37
                          have q43 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 1 1000000) q42
                          have q44 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) rfl
                          have q45 := @RankCircuits.Cash.Proof.ajs ℝ q4 q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps)
                          have q46 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.eps) (RankCircuits.Cash.Proof.normNeg _ _ _ q43 q44) q45
                          have q48 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q49 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q35 q48 q31
                          have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q5) rfl
                          have q52 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q29 q51 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q54 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                          have q56 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q54 q55 q31
                          have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q14 rfl
                          have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q5) rfl
                          have q59 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q6
                          have q60 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q57 q58 q59
                          have q62 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨6, 0, 0⟩) rfl
                          have q63 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                          have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q63 rfl
                          have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q7) rfl
                          have q66 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                          have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) q66 (@Eq.refl Bool true)
                          let q68 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                          have q69 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q68
                          have q70 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q67 q65 q69
                          have q71 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                            (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q68)
                          have q72 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q64 q70 q71
                          let q77 := e.s
                          let q78 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q77 61 RankCircuits.Cash.Proof.eps)
                          let q79 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q78) 1 RankCircuits.Cash.Proof.eps
                          let q80 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q79
                          let q81 := RankCircuits.Cash.Proof.pre q77 1 RankCircuits.Cash.Proof.eps
                          let q82 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81
                          let q83 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q82) 1 RankCircuits.Cash.Proof.eps
                          let q84 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q83
                          let q85 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q77 60 RankCircuits.Cash.Proof.eps)
                          let q86 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q85) 1 RankCircuits.Cash.Proof.eps
                          let q87 := RankCircuits.Cash.Proof.node q80 (RankCircuits.Cash.Proof.node q84 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q86))
                          have q88 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q85
                          have q89 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q82
                          have q90 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q78
                          have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q77 _ _ _ 60 1 q14) rfl
                          let q92 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q86
                          let q93 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q83
                          have q94 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q83 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q95 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q96 := @RankCircuits.Cash.Proof.both ℝ _ q84 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q86) q93 q92 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q94 q95 q31
                          have q97 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q96 (@RankCircuits.Cash.Proof.azr ℝ q4 q80)
                          have q98 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q88 q89 q90 q91 (@RankCircuits.Cash.Proof.ajs ℝ q4 q92 q93) q97
                          have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q77 _ _ _ 30 30 q14) rfl
                          let q103 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q77 30 RankCircuits.Cash.Proof.eps)
                          have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q77 _ _ _ 15 15 q14) rfl
                          let q106 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q77 15 RankCircuits.Cash.Proof.eps)
                          have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q77 _ _ _ 14 1 q14) rfl
                          let q109 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q77 14 RankCircuits.Cash.Proof.eps)
                          have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q77 _ _ _ 7 7 q14) rfl
                          let q112 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q77 7 RankCircuits.Cash.Proof.eps)
                          have q113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q77 _ _ _ 6 1 q14) rfl
                          let q115 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q77 6 RankCircuits.Cash.Proof.eps)
                          have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q77 _ _ _ 3 3 q14) rfl
                          let q118 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q77 3 RankCircuits.Cash.Proof.eps)
                          have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q77 _ _ _ 2 1 q14) rfl
                          let q121 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q77 2 RankCircuits.Cash.Proof.eps)
                          have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q77 _ _ _ 1 1 q14) rfl
                          have q123 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q31
                          have q124 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q77) q123 (@RankCircuits.Cash.Proof.azr ℝ q4 q82)
                          have q125 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q124 (Dial.s_pos e)
                          have q127 := fun (q120 : RankCircuits.Cash.L.D q121 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q122 1 1 _ (RankCircuits.Cash.L.packD _ _ q125) (RankCircuits.Cash.L.packD _ _ q125) q120 rfl
                          have q129 := fun (q117 : RankCircuits.Cash.L.D q118 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q119 _ 1 _ (RankCircuits.Cash.L.refute _ _ q127) (RankCircuits.Cash.L.packD _ _ q125) q117 rfl
                          have q131 := fun (q114 : RankCircuits.Cash.L.D q115 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q116 _ _ _ (RankCircuits.Cash.L.refute _ _ q129) (RankCircuits.Cash.L.refute _ _ q129) q114 rfl
                          have q133 := fun (q111 : RankCircuits.Cash.L.D q112 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q113 _ 1 _ (RankCircuits.Cash.L.refute _ _ q131) (RankCircuits.Cash.L.packD _ _ q125) q111 rfl
                          have q135 := fun (q108 : RankCircuits.Cash.L.D q109 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q110 _ _ _ (RankCircuits.Cash.L.refute _ _ q133) (RankCircuits.Cash.L.refute _ _ q133) q108 rfl
                          have q137 := fun (q105 : RankCircuits.Cash.L.D q106 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q107 _ 1 _ (RankCircuits.Cash.L.refute _ _ q135) (RankCircuits.Cash.L.packD _ _ q125) q105 rfl
                          have q139 := fun (q102 : RankCircuits.Cash.L.D q103 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q104 _ _ _ (RankCircuits.Cash.L.refute _ _ q137) (RankCircuits.Cash.L.refute _ _ q137) q102 rfl
                          have q141 := fun (q100 : RankCircuits.Cash.L.D q85 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q101 _ _ _ (RankCircuits.Cash.L.refute _ _ q139) (RankCircuits.Cash.L.refute _ _ q139) q100 rfl
                          have q143 := fun (q99 : RankCircuits.Cash.L.D q78 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q91 _ 1 _ (RankCircuits.Cash.L.refute _ _ q141) (RankCircuits.Cash.L.packD _ _ q125) q99 rfl
                          have q144 := @RankCircuits.Cash.L.weaken ℝ _ q78 1 3 rfl (RankCircuits.Cash.L.refute _ _ q143)
                          have q145 := fun (q76 : RankCircuits.Cash.L.D q87 3) => RankCircuits.Cash.L.orClash _ _ _ _ q98 q144 q76
                          have q146 := @RankCircuits.Cash.L.unpackD ℝ q4 q87 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q145)
                          have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8192, 2⟩) (⟨0, 8192, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q79) (@Eq.refl Bool true)
                          have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8192, 2⟩) (⟨8192, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q83) rfl
                          have q149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8192, 2⟩) (⟨8192, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q86) (@Eq.refl Bool true)
                          let q150 := RankCircuits.Cash.Proof.leaf ⟨8192, 0, 2⟩ q83
                          let q151 := RankCircuits.Cash.Proof.leaf ⟨8192, 0, 2⟩ q86
                          have q152 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q148 q149 (@RankCircuits.Cash.Proof.aj ℝ q4 q150 q151)
                          let q153 := RankCircuits.Cash.Proof.leaf ⟨0, 8192, 2⟩ q79
                          have q154 := @RankCircuits.Cash.Proof.aj ℝ q4 q153 (RankCircuits.Cash.Proof.node q150 q151)
                          have q155 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q147 q152 q154
                          have q156 := RankCircuits.Cash.Proof.preB q77 _ _ _ 31250 31250 q14
                          have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q156 rfl
                          have q158 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q77 31250 RankCircuits.Cash.Proof.eps))
                          have q159 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q77 62500 RankCircuits.Cash.Proof.eps))
                          let q160 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q77 31250 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                          have q161 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q160 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q162 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q160 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q163 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q77 62500 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                          let q164 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q163
                          have q165 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q162 (@RankCircuits.Cash.Proof.azr ℝ q4 q164)
                          have q166 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q158 q159 q157 q161 q165
                          have q167 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q166)
                          have q168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 2⟩) (⟨0, 8, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q163) (@Eq.refl Bool true)
                          have q169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8, 2⟩) (⟨16, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q160) (@Eq.refl Bool true)
                          let q170 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 2⟩ q163
                          let q171 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 2⟩ q160
                          have q172 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q168 q169 (@RankCircuits.Cash.Proof.aj ℝ q4 q170 q171)
                          have q173 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q146 q155) (RankCircuits.Cash.Proof.heqMul _ _ _ q167 q172) (@RankCircuits.Cash.Proof.both ℝ _ q153 _ q170 q171 _ _ _
                            (@RankCircuits.Cash.Proof.aj ℝ _ q153 q170) (@RankCircuits.Cash.Proof.left1 ℝ _ q150 q151 q171 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q151 q171) (@RankCircuits.Cash.Proof.aj ℝ _ q150 _))
                            (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                          have q174 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                          have q175 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                          have q176 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                          have q177 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q175 q176
                          have q178 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q11 q177)
                          have q179 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                            (⟨0, 1, 0⟩) rfl
                          have q180 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q175 q179 q31
                          have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q14 rfl
                          have q182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q63 rfl
                          have q183 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q181 q182 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q184 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q174 q183 (RankCircuits.Cash.L.negD _ _ 1 q180 q178)
                          have q185 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                          have q186 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q54 q185 q31
                          have q187 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                            (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                            (RankCircuits.Cash.L.negD _ _ _ q186 q184)
                          have q188 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨20357346071025594752691141, 0, 127549999999⟩) rfl
                          have q189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20357346071025594752691141, 0, 127549999999⟩) (⟨0, 20357346071025594752691141, 127549999999⟩) q14 rfl
                          have q190 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨20357346071025594752691141, 0, 127549999999⟩) (⟨587388844921091499, 0, 2550⟩) q63 rfl
                          have q191 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q189 q190 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q192 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q187 q188 q191
                          let q194 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q77 1953 RankCircuits.Cash.Proof.eps)
                          let q195 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q194) 1 RankCircuits.Cash.Proof.eps
                          let q196 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q195
                          let q197 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q77 1952 RankCircuits.Cash.Proof.eps)
                          let q198 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q197) 1 RankCircuits.Cash.Proof.eps
                          let q199 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q196 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q198)) q84
                          have q200 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q197
                          have q201 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q194
                          have q202 := RankCircuits.Cash.Proof.preB q77 _ _ _ 1952 1 q14
                          have q203 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q202 rfl
                          let q204 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q198
                          have q205 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q198 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q206 := @RankCircuits.Cash.Proof.left1 ℝ _ q196 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q198) q204 RankCircuits.Cash.Proof.z q196 q205 (@RankCircuits.Cash.Proof.azr ℝ q4 q196)
                          have q207 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q206 q94 (@RankCircuits.Cash.Proof.azr ℝ q4 q196)
                          have q208 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q200 q89 q201 q203 (@RankCircuits.Cash.Proof.aj ℝ q4 q204 q93) q207
                          have q211 := RankCircuits.Cash.Proof.preB q77 _ _ _ 976 976 q14
                          have q212 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q211 rfl
                          let q214 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q77 976 RankCircuits.Cash.Proof.eps)
                          have q215 := RankCircuits.Cash.Proof.preB q77 _ _ _ 488 488 q14
                          have q216 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q215 rfl
                          let q218 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q77 488 RankCircuits.Cash.Proof.eps)
                          have q219 := RankCircuits.Cash.Proof.preB q77 _ _ _ 244 244 q14
                          have q220 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q219 rfl
                          let q222 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q77 244 RankCircuits.Cash.Proof.eps)
                          have q223 := RankCircuits.Cash.Proof.preB q77 _ _ _ 122 122 q14
                          have q224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q223 rfl
                          let q226 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q77 122 RankCircuits.Cash.Proof.eps)
                          have q227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q77 _ _ _ 61 61 q14) rfl
                          have q229 := fun (q225 : RankCircuits.Cash.L.D q226 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q227 _ _ _ (RankCircuits.Cash.L.refute _ _ q143) (RankCircuits.Cash.L.refute _ _ q143) q225 rfl
                          have q231 := fun (q221 : RankCircuits.Cash.L.D q222 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q224 _ _ _ (RankCircuits.Cash.L.refute _ _ q229) (RankCircuits.Cash.L.refute _ _ q229) q221 rfl
                          have q233 := fun (q217 : RankCircuits.Cash.L.D q218 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q220 _ _ _ (RankCircuits.Cash.L.refute _ _ q231) (RankCircuits.Cash.L.refute _ _ q231) q217 rfl
                          have q235 := fun (q213 : RankCircuits.Cash.L.D q214 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q216 _ _ _ (RankCircuits.Cash.L.refute _ _ q233) (RankCircuits.Cash.L.refute _ _ q233) q213 rfl
                          have q237 := fun (q210 : RankCircuits.Cash.L.D q197 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q212 _ _ _ (RankCircuits.Cash.L.refute _ _ q235) (RankCircuits.Cash.L.refute _ _ q235) q210 rfl
                          have q239 := fun (q209 : RankCircuits.Cash.L.D q194 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q203 _ 1 _ (RankCircuits.Cash.L.refute _ _ q237) (RankCircuits.Cash.L.packD _ _ q125) q209 rfl
                          have q240 := @RankCircuits.Cash.L.weaken ℝ _ q194 1 3 rfl (RankCircuits.Cash.L.refute _ _ q239)
                          have q242 := fun (q193 : RankCircuits.Cash.L.D q199 3) => RankCircuits.Cash.L.orClash _ _ _ _ q208 q240 q193
                          have q243 := @RankCircuits.Cash.L.unpackD ℝ q4 q199 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q242)
                          have q244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 256, 2⟩) (⟨256, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q83) rfl
                          have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 2⟩) (⟨0, 256, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q195) (@Eq.refl Bool true)
                          have q246 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 256, 2⟩) (⟨256, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q198) (@Eq.refl Bool true)
                          let q247 := RankCircuits.Cash.Proof.leaf ⟨0, 256, 2⟩ q195
                          let q248 := RankCircuits.Cash.Proof.leaf ⟨256, 0, 2⟩ q198
                          have q249 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q245 q246 (@RankCircuits.Cash.Proof.aj ℝ q4 q247 q248)
                          have q250 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q247 q248) (RankCircuits.Cash.Proof.leaf ⟨256, 0, 2⟩ q83)
                          have q251 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q249 q244 q250
                          have q252 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q214
                          let q253 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q214) 1 RankCircuits.Cash.Proof.eps
                          have q254 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q253 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q255 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q253 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q256 := @RankCircuits.Cash.Proof.left1 ℝ _ q204 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q253) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q253) RankCircuits.Cash.Proof.z q204 q255
                            (@RankCircuits.Cash.Proof.azr ℝ q4 q204)
                          have q257 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q252 q200 q212 q254 q256
                          have q258 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q257)
                          have q259 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 2⟩) (⟨0, 256, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q198) rfl
                          have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 256, 2⟩) (⟨512, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q253) (@Eq.refl Bool true)
                          let q261 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 2⟩ q253
                          have q262 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 256, 2⟩ q198) q261
                          have q263 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q259 q260 q262
                          have q264 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q243 q251) (RankCircuits.Cash.Proof.heqMul _ _ _ q258 q263) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q261 q247 _ _
                            (@RankCircuits.Cash.Proof.left1 ℝ _ q247 q248 _ _ q247 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q198 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q247)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q261)
                            (@RankCircuits.Cash.Proof.aj ℝ _ q247 _))
                          have q265 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q192 q264 (@RankCircuits.Cash.Proof.right0 ℝ _ q247 _ _ _ _
                            (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q247 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q247) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                          let q266 := RankCircuits.Cash.Proof.node q153 q170
                          let q267 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨587388844921091499, 0, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q247
                          let q268 := RankCircuits.Cash.Proof.node q266 q267
                          have q269 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 20357346071025594752691141, 127549999999⟩ RankCircuits.Cash.Proof.eps) q268
                          have q270 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q266 q267) q269
                          have q271 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q83 (⟨8192, 0, 2⟩) (⟨256, 0, 2⟩) (⟨2816, 0, 0⟩) rfl
                          let q272 := RankCircuits.Cash.Proof.node q261 q151
                          have q273 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q151 q261) (@RankCircuits.Cash.Proof.aj ℝ q4 q171 q272)
                          let q274 := RankCircuits.Cash.Proof.leaf ⟨2816, 0, 0⟩ q83
                          let q275 := RankCircuits.Cash.Proof.node q171 q272
                          have q276 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q271 q273 (@RankCircuits.Cash.Proof.aj ℝ q4 q274 q275)
                          have q277 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 20357346071025594752691141, 127549999999⟩ RankCircuits.Cash.Proof.eps) q268)
                            (RankCircuits.Cash.Proof.node q274 q275)
                          have q278 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q270 q276 q277
                          have q279 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q173 q265 q278
                          have q280 := RankCircuits.Cash.Proof.preB q77 _ _ _ 250000 250000 q14
                          have q281 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q280 rfl
                          let q282 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q77 250000 RankCircuits.Cash.Proof.eps)
                          have q283 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q282
                          let q284 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q77 500000 RankCircuits.Cash.Proof.eps)
                          have q285 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q284
                          let q286 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q282) 1 RankCircuits.Cash.Proof.eps
                          have q287 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q286 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q288 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q286 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q289 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q284) 1 RankCircuits.Cash.Proof.eps
                          let q290 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q289
                          have q291 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q288 (@RankCircuits.Cash.Proof.azr ℝ q4 q290)
                          have q292 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q283 q285 q281 q287 q291
                          have q293 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q292)
                          have q294 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 2⟩) (⟨0, 1, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q289) (@Eq.refl Bool true)
                          have q295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 2⟩) (⟨2, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q286) (@Eq.refl Bool true)
                          let q296 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 2⟩ q289
                          let q297 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 2⟩ q286
                          have q298 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q294 q295 (@RankCircuits.Cash.Proof.aj ℝ q4 q296 q297)
                          let q300 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q112) 1 RankCircuits.Cash.Proof.eps
                          let q301 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q300
                          let q302 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q115) 1 RankCircuits.Cash.Proof.eps
                          let q303 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q301 q84) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q302)
                          have q304 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q115
                          have q305 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q112
                          let q306 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q302
                          have q307 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q94 (@RankCircuits.Cash.Proof.azr ℝ q4 q301)
                          have q308 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q302 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q309 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q307 q308 (@RankCircuits.Cash.Proof.azr ℝ q4 q301)
                          have q310 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q304 q89 q305 q113 (@RankCircuits.Cash.Proof.ajs ℝ q4 q306 q93) q309
                          have q311 := @RankCircuits.Cash.L.weaken ℝ _ q112 1 3 rfl (RankCircuits.Cash.L.refute _ _ q133)
                          have q313 := fun (q299 : RankCircuits.Cash.L.D q303 3) => RankCircuits.Cash.L.orClash _ _ _ _ q310 q311 q299
                          have q314 := @RankCircuits.Cash.L.unpackD ℝ q4 q303 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q313)
                          have q315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 65536, 2⟩) (⟨65536, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q302) rfl
                          have q316 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 65536, 2⟩) (⟨0, 65536, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q300) (@Eq.refl Bool true)
                          have q317 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 65536, 2⟩) (⟨65536, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q83) rfl
                          let q318 := RankCircuits.Cash.Proof.leaf ⟨0, 65536, 2⟩ q300
                          let q319 := RankCircuits.Cash.Proof.leaf ⟨65536, 0, 2⟩ q83
                          have q320 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q316 q317 (@RankCircuits.Cash.Proof.aj ℝ q4 q318 q319)
                          let q321 := RankCircuits.Cash.Proof.leaf ⟨65536, 0, 2⟩ q302
                          have q322 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q318 q319) q321
                          have q323 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q320 q315 q322
                          have q324 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q293 q298) (RankCircuits.Cash.Proof.heqMul _ _ _ q314 q323) (@RankCircuits.Cash.Proof.both ℝ _ q296 q297 _ q321 _ _ _
                            (@RankCircuits.Cash.Proof.right0 ℝ _ q318 q319 q296 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q296 q318) (@RankCircuits.Cash.Proof.aj ℝ _ _ q319)) (@RankCircuits.Cash.Proof.ajs ℝ _ q297 q321)
                            (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                          have q325 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl
                          have q326 := RankCircuits.Cash.Proof.preB q77 _ _ _ 62500 62500 q14
                          have q327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q326 rfl
                          have q328 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q163 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q329 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q77 125000 RankCircuits.Cash.Proof.eps)
                          have q330 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q329
                          have q331 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q163 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q332 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q329) 1 RankCircuits.Cash.Proof.eps
                          let q333 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q332
                          have q334 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q331 (@RankCircuits.Cash.Proof.azl ℝ q4 q333)
                          have q335 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q159 q330 q327 q328 q334
                          have q336 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q332 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q337 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q331 q336 q31
                          have q338 := RankCircuits.Cash.L.negD _ _ 4 q337 (RankCircuits.Cash.L.packD _ _ q335)
                          have q339 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q163) rfl
                          have q340 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q332) rfl
                          let q341 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q332
                          have q342 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q339 q340 (@RankCircuits.Cash.Proof.aj ℝ q4 q164 q341)
                          have q343 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q325 q342 q338
                          have q344 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q164 q341) RankCircuits.Cash.Proof.Kind.eq q343
                          have q345 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 2⟩) (⟨8, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q163) rfl
                          have q346 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 2⟩) (⟨0, 4, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q332) rfl
                          let q347 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 2⟩ q163
                          let q348 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 2⟩ q332
                          have q349 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q345 q346 (@RankCircuits.Cash.Proof.aj ℝ q4 q347 q348)
                          let q351 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q77 15625 RankCircuits.Cash.Proof.eps)
                          let q352 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q351) 1 RankCircuits.Cash.Proof.eps
                          let q353 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q352
                          let q354 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q77 15624 RankCircuits.Cash.Proof.eps)
                          let q355 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q354) 1 RankCircuits.Cash.Proof.eps
                          let q356 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q353 q84) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q355)
                          have q357 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q354
                          have q358 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q351
                          have q359 := RankCircuits.Cash.Proof.preB q77 _ _ _ 15624 1 q14
                          have q360 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q359 rfl
                          let q361 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q355
                          have q362 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q94 (@RankCircuits.Cash.Proof.azr ℝ q4 q353)
                          have q363 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q355 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q364 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q362 q363 (@RankCircuits.Cash.Proof.azr ℝ q4 q353)
                          have q365 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q357 q89 q358 q360 (@RankCircuits.Cash.Proof.ajs ℝ q4 q361 q93) q364
                          have q368 := RankCircuits.Cash.Proof.preB q77 _ _ _ 7812 7812 q14
                          have q369 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q368 rfl
                          let q371 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q77 7812 RankCircuits.Cash.Proof.eps)
                          have q372 := RankCircuits.Cash.Proof.preB q77 _ _ _ 3906 3906 q14
                          have q373 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q372 rfl
                          let q375 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q77 3906 RankCircuits.Cash.Proof.eps)
                          have q376 := RankCircuits.Cash.Proof.preB q77 _ _ _ 1953 1953 q14
                          have q377 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q376 rfl
                          have q379 := fun (q374 : RankCircuits.Cash.L.D q375 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q377 _ _ _ (RankCircuits.Cash.L.refute _ _ q239) (RankCircuits.Cash.L.refute _ _ q239) q374 rfl
                          have q381 := fun (q370 : RankCircuits.Cash.L.D q371 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q373 _ _ _ (RankCircuits.Cash.L.refute _ _ q379) (RankCircuits.Cash.L.refute _ _ q379) q370 rfl
                          have q383 := fun (q367 : RankCircuits.Cash.L.D q354 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q369 _ _ _ (RankCircuits.Cash.L.refute _ _ q381) (RankCircuits.Cash.L.refute _ _ q381) q367 rfl
                          have q385 := fun (q366 : RankCircuits.Cash.L.D q351 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q360 _ 1 _ (RankCircuits.Cash.L.refute _ _ q383) (RankCircuits.Cash.L.packD _ _ q125) q366 rfl
                          have q386 := @RankCircuits.Cash.L.weaken ℝ _ q351 1 3 rfl (RankCircuits.Cash.L.refute _ _ q385)
                          have q388 := fun (q350 : RankCircuits.Cash.L.D q356 3) => RankCircuits.Cash.L.orClash _ _ _ _ q365 q386 q350
                          have q389 := @RankCircuits.Cash.L.unpackD ℝ q4 q356 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q388)
                          have q390 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32, 2⟩) (⟨32, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q355) rfl
                          have q391 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 2⟩) (⟨0, 32, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q352) (@Eq.refl Bool true)
                          have q392 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32, 2⟩) (⟨32, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q83) rfl
                          let q393 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 2⟩ q352
                          let q394 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 2⟩ q83
                          have q395 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q391 q392 (@RankCircuits.Cash.Proof.aj ℝ q4 q393 q394)
                          let q396 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 2⟩ q355
                          have q397 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q393 q394) q396
                          have q398 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q395 q390 q397
                          let q399 := RankCircuits.Cash.Proof.node q348 q393
                          have q400 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q348 q393) (@RankCircuits.Cash.Proof.aj ℝ q4 q399 q394)
                          let q401 := RankCircuits.Cash.Proof.node q399 q394
                          have q402 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q400 (@RankCircuits.Cash.Proof.aj ℝ q4 q347 q401)
                          have q403 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q347 q401) q396
                          have q404 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q402 q403
                          have q405 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q344 q349) (RankCircuits.Cash.Proof.heqMul _ _ _ q389 q398) q404
                          have q407 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q82 (RankCircuits.Cash.Proof.leaf
                            ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q82 q35 (@RankCircuits.Cash.Proof.azl ℝ q4 q82)
                          have q408 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                          have q409 := RankCircuits.Cash.L.posScaleD _ _ _ _ q27 q37 q408
                          have q410 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q81 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q411 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q77) q410
                          have q412 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q81)
                          have q413 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q43 q411 q412
                          have q414 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q413 (Dial.s_small e)
                          have q415 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q81) rfl
                          have q416 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q29 q415 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q417 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q28 q416 (RankCircuits.Cash.L.packD _ _ q414)
                          have q418 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q81 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                          have q419 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q54 q418 q31
                          have q420 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q81) rfl
                          have q421 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q82
                          have q422 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q57 q420 q421
                          have q423 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q27 q422 (RankCircuits.Cash.L.negD _ _ _ q419 q417)
                          have q424 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q83) rfl
                          have q425 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q64 q424 (@RankCircuits.Cash.Proof.aj ℝ _ _ q93)
                          have q426 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q93) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                          have q427 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q425 q67 q426
                          have q429 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨6, 0, 0⟩)
                            (⟨0, 6, 0⟩) rfl
                          have q430 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q429 (@RankCircuits.Cash.Proof.azl ℝ q4 q93)
                          have q431 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q432 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q430 q431 (@RankCircuits.Cash.Proof.azr ℝ q4 q93)
                          have q434 := fun (q406 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                            (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q83)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩
                            (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) 1) =>
                            have q428 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q62 q427 q406 :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q89 q34 q407 q432 1 _ _ _ (RankCircuits.Cash.L.packD _ _ q125) q409 q423 q428
                                                                                                     (@Eq.refl Bool true) :)
                          have q435 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q83 (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
                          have q436 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q179 q435 q31
                          have q437 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
                          have q438 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q436 q437 q31
                          have q439 := RankCircuits.Cash.L.negD _ _ _ q438 (RankCircuits.Cash.L.refute _ _ q434)
                          have q440 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                            (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ q83)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩
                            (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.ge q439
                          have q441 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) q63 rfl
                          have q442 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨1000000, 0, 0⟩) (⟨0, 500000, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q83) rfl
                          have q443 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q441 q442 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q444 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨1000000, 0, 0⟩) (⟨0, 500000, 2⟩) q66 rfl
                          have q445 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 500000, 2⟩ q83)) (RankCircuits.Cash.Proof.leaf ⟨0, 500000, 2⟩ (RankCircuits.Cash.Proof.pre
                            (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                          have q446 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q443 q444 q445
                          have q447 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q440 q28 q446
                          have q448 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q375
                          have q449 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q195 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q450 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q195 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q451 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q375) 1 RankCircuits.Cash.Proof.eps
                          let q452 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q451
                          have q453 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q450 (@RankCircuits.Cash.Proof.azl ℝ q4 q452)
                          have q454 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q201 q448 q377 q449 q453
                          have q455 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q451 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q456 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q450 q455 q31
                          have q457 := RankCircuits.Cash.L.negD _ _ 4 q456 (RankCircuits.Cash.L.packD _ _ q454)
                          have q458 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q195) rfl
                          have q459 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q451) rfl
                          let q460 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q451
                          have q461 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q458 q459 (@RankCircuits.Cash.Proof.aj ℝ q4 q196 q460)
                          have q462 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q325 q461 q457
                          have q463 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q196 q460) RankCircuits.Cash.Proof.Kind.eq q462
                          have q464 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 2⟩) (⟨256, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q195) rfl
                          have q465 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨256, 0, 2⟩) (⟨0, 128, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q451) rfl
                          let q466 := RankCircuits.Cash.Proof.leaf ⟨256, 0, 2⟩ q195
                          let q467 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 2⟩ q451
                          have q468 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q464 q465 (@RankCircuits.Cash.Proof.aj ℝ q4 q466 q467)
                          have q469 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q447 (RankCircuits.Cash.Proof.heqMul _ _ _ q463 q468) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                            (@RankCircuits.Cash.Proof.both ℝ _ _ _ q466 q467 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q466) (@RankCircuits.Cash.Proof.aj ℝ _ _ q467) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                            (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                          let q470 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q466
                          have q471 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q83 (⟨32, 0, 2⟩) (⟨0, 500000, 2⟩) (⟨0, 166656, 0⟩) rfl
                          let q472 := RankCircuits.Cash.Proof.leaf ⟨0, 166656, 0⟩ q83
                          have q473 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q471 (@RankCircuits.Cash.Proof.aj ℝ q4 q472 q467)
                          let q474 := RankCircuits.Cash.Proof.node q472 q467
                          have q475 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q473 (@RankCircuits.Cash.Proof.aj ℝ q4 q399 q474)
                          let q476 := RankCircuits.Cash.Proof.node q347 q470
                          let q477 := RankCircuits.Cash.Proof.node q399 q474
                          have q478 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q347 q470) q475 (@RankCircuits.Cash.Proof.aj ℝ q4 q476 q477)
                          have q479 := @RankCircuits.Cash.Proof.aj ℝ q4 q396 (RankCircuits.Cash.Proof.leaf ⟨0, 500000, 2⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                          have q480 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q476 q477) (RankCircuits.Cash.Proof.node q396 (RankCircuits.Cash.Proof.leaf ⟨0, 500000, 2⟩ (RankCircuits.Cash.Proof.pre
                            (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                          have q481 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q478 q479 q480
                          have q482 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q405 q469 q481
                          have q483 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q83 (⟨65536, 0, 2⟩) (⟨0, 166656, 0⟩) (⟨0, 434432, 2⟩) rfl
                          let q484 := RankCircuits.Cash.Proof.leaf ⟨0, 434432, 2⟩ q83
                          have q485 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q483 (@RankCircuits.Cash.Proof.aj ℝ q4 q484 q467)
                          let q486 := RankCircuits.Cash.Proof.node q484 q467
                          have q487 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q485 (@RankCircuits.Cash.Proof.aj ℝ q4 q399 q486)
                          let q488 := RankCircuits.Cash.Proof.node q296 q318
                          let q489 := RankCircuits.Cash.Proof.node q399 q486
                          have q490 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q487 (@RankCircuits.Cash.Proof.aj ℝ q4 q488 q489)
                          let q491 := RankCircuits.Cash.Proof.node q488 q489
                          have q492 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q490 (@RankCircuits.Cash.Proof.aj ℝ q4 q476 q491)
                          have q493 := @RankCircuits.Cash.Proof.ajs ℝ q4 q297 (RankCircuits.Cash.Proof.leaf ⟨0, 500000, 2⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                          let q494 := RankCircuits.Cash.Proof.node q396 q321
                          let q495 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 500000, 2⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q297
                          have q496 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q321 q396) q493 (@RankCircuits.Cash.Proof.aj ℝ q4 q494 q495)
                          have q497 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q476 q491) (RankCircuits.Cash.Proof.node q494 q495)
                          have q498 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q492 q496 q497
                          have q499 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q324 q482 q498
                          have q500 := RankCircuits.Cash.Proof.preB q77 _ _ _ 15625 15625 q14
                          have q501 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q500 rfl
                          have q502 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q352 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q503 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q352 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q504 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q160)
                          have q505 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q503 q504
                          have q506 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q358 q158 q501 q502 q505
                          have q507 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q160 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q508 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q352) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q160) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q352) (RankCircuits.Cash.Proof.leaf
                            ⟨0, 1, 0⟩ q160) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q503 q507 q31
                          have q509 := RankCircuits.Cash.L.negD _ _ 4 q508 (RankCircuits.Cash.L.packD _ _ q506)
                          have q510 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q352) rfl
                          have q511 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q160) rfl
                          let q512 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q160
                          have q513 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q510 q511 (@RankCircuits.Cash.Proof.aj ℝ q4 q353 q512)
                          have q514 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q325 q513 q509
                          have q515 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q353 q512) RankCircuits.Cash.Proof.Kind.eq q514
                          have q516 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 2⟩) (⟨32, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q352) rfl
                          have q517 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨32, 0, 2⟩) (⟨0, 16, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q160) rfl
                          let q518 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 2⟩ q352
                          let q519 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 2⟩ q160
                          have q520 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q516 q517 (@RankCircuits.Cash.Proof.aj ℝ q4 q518 q519)
                          have q521 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q226
                          have q522 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q79 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q523 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q79 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q524 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q226) 1 RankCircuits.Cash.Proof.eps
                          let q525 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q524
                          have q526 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q523 (@RankCircuits.Cash.Proof.azl ℝ q4 q525)
                          have q527 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q90 q521 q227 q522 q526
                          have q528 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q524 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q529 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q523 q528 q31
                          have q530 := RankCircuits.Cash.L.negD _ _ 4 q529 (RankCircuits.Cash.L.packD _ _ q527)
                          have q531 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q79) rfl
                          have q532 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q524) rfl
                          let q533 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q524
                          have q534 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q531 q532 (@RankCircuits.Cash.Proof.aj ℝ q4 q80 q533)
                          have q535 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q325 q534 q530
                          have q536 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q80 q533) RankCircuits.Cash.Proof.Kind.eq q535
                          have q537 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8192, 0, 2⟩) (⟨8192, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q79) rfl
                          have q538 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8192, 0, 2⟩) (⟨0, 4096, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q524) rfl
                          let q539 := RankCircuits.Cash.Proof.leaf ⟨8192, 0, 2⟩ q79
                          let q540 := RankCircuits.Cash.Proof.leaf ⟨0, 4096, 2⟩ q524
                          have q541 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q537 q538 (@RankCircuits.Cash.Proof.aj ℝ q4 q539 q540)
                          have q542 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q515 q520) (RankCircuits.Cash.Proof.heqMul _ _ _ q536 q541) (@RankCircuits.Cash.Proof.right1 ℝ _ q539 q540 _ _ _
                            (@RankCircuits.Cash.Proof.left1 ℝ _ q518 q519 q540 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q519 q540) (@RankCircuits.Cash.Proof.aj ℝ _ q518 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q539 _))
                          have q543 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                          have q544 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩)
                            (⟨1, 0, 0⟩) rfl
                          have q545 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                          have q546 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q544 q545
                          have q547 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q11 q546)
                          have q548 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q14 rfl
                          have q549 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q63 rfl
                          have q550 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q548 q549 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q551 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q543 q550 q547
                          have q552 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                            (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q551
                          have q553 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20357346071025594752691141, 0, 127549999999⟩) (⟨20357346071025594752691141, 0, 127549999999⟩) q14 rfl
                          have q554 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨20357346071025594752691141, 0, 127549999999⟩) (⟨0, 587388836446861878, 2550⟩) q63 rfl
                          have q555 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q553 q554 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q556 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q552 q188 q555
                          have q557 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q542 q556 (@RankCircuits.Cash.Proof.left0 ℝ _ q539 _ _ _ _
                            (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q539 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q539 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                          have q558 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q218
                          let q559 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q218) 1 RankCircuits.Cash.Proof.eps
                          have q560 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q559 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q561 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q559 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q562 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q253)
                          have q563 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q561 q562
                          have q564 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q558 q252 q216 q560 q563
                          have q565 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q564)
                          have q566 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 2⟩) (⟨0, 512, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q253) rfl
                          have q567 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 512, 2⟩) (⟨1024, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q559) (@Eq.refl Bool true)
                          let q568 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 2⟩ q253
                          let q569 := RankCircuits.Cash.Proof.leaf ⟨1024, 0, 2⟩ q559
                          have q570 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q566 q567 (@RankCircuits.Cash.Proof.aj ℝ q4 q568 q569)
                          have q571 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q103
                          let q572 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q103) 1 RankCircuits.Cash.Proof.eps
                          have q573 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q572 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q574 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q572 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q575 := @RankCircuits.Cash.Proof.left1 ℝ _ q92 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q572) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q572) RankCircuits.Cash.Proof.z q92 q574
                            (@RankCircuits.Cash.Proof.azr ℝ q4 q92)
                          have q576 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q571 q88 q101 q573 q575
                          have q577 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q576)
                          have q578 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8192, 2⟩) (⟨0, 8192, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q86) rfl
                          have q579 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8192, 2⟩) (⟨16384, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q572) (@Eq.refl Bool true)
                          let q580 := RankCircuits.Cash.Proof.leaf ⟨0, 8192, 2⟩ q86
                          let q581 := RankCircuits.Cash.Proof.leaf ⟨16384, 0, 2⟩ q572
                          have q582 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q578 q579 (@RankCircuits.Cash.Proof.aj ℝ q4 q580 q581)
                          have q583 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q565 q570) (RankCircuits.Cash.Proof.heqMul _ _ _ q577 q582) (@RankCircuits.Cash.Proof.both ℝ _ q568 q569 q580 q581 _ _ _
                            (@RankCircuits.Cash.Proof.aj ℝ _ q568 q580) (@RankCircuits.Cash.Proof.aj ℝ _ q569 q581) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                          let q585 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q106) 1 RankCircuits.Cash.Proof.eps
                          let q586 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q109) 1 RankCircuits.Cash.Proof.eps
                          let q587 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q586
                          let q588 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q93 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q585)) q587
                          have q589 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q109
                          have q590 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q106
                          have q591 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q586 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q592 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q585
                          have q593 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q94 (@RankCircuits.Cash.Proof.azl ℝ q4 q592)
                          have q594 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q593 q591 (@RankCircuits.Cash.Proof.azr ℝ q4 q592)
                          have q595 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q589 q89 q590 q107 (@RankCircuits.Cash.Proof.ajs ℝ q4 q587 q93) q594
                          have q596 := @RankCircuits.Cash.L.weaken ℝ _ q106 1 3 rfl (RankCircuits.Cash.L.refute _ _ q137)
                          have q597 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q586 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q598 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q599 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q585 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q600 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q598 q599 q31
                          have q601 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q600 q597 q31
                          have q603 := fun (q584 : RankCircuits.Cash.L.D q588 3) => RankCircuits.Cash.L.orClash _ _ _ _ q595 q596 (RankCircuits.Cash.L.negD _ _ _ q601 q584)
                          have q604 := @RankCircuits.Cash.L.unpackD ℝ q4 q588 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q603)
                          have q605 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32768, 0, 2⟩) (⟨32768, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q586) rfl
                          have q606 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32768, 0, 2⟩) (⟨32768, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q83) rfl
                          have q607 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32768, 0, 2⟩) (⟨0, 32768, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q585) rfl
                          have q608 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q606 q607 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          let q609 := RankCircuits.Cash.Proof.leaf ⟨32768, 0, 2⟩ q83
                          let q610 := RankCircuits.Cash.Proof.leaf ⟨0, 32768, 2⟩ q585
                          let q611 := RankCircuits.Cash.Proof.leaf ⟨32768, 0, 2⟩ q586
                          have q612 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q609 q610) q611
                          have q613 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q608 q605 q612
                          have q614 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q583 (RankCircuits.Cash.Proof.heqMul _ _ _ q604 q613) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q611 _ _ _
                            (@RankCircuits.Cash.Proof.right1 ℝ _ q609 q610 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q610) (@RankCircuits.Cash.Proof.aj ℝ _ q609 _)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q611)
                            (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                          let q615 := RankCircuits.Cash.Proof.node q519 q540
                          let q616 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q568 q580) q610
                          let q617 := RankCircuits.Cash.Proof.node q518 q609
                          let q618 := RankCircuits.Cash.Proof.node q615 q616
                          have q619 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q518 q609) (@RankCircuits.Cash.Proof.aj ℝ q4 q615 q616) (@RankCircuits.Cash.Proof.aj ℝ q4 q617 q618)
                          let q620 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨20357346071025594752691141, 0, 127549999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q539 (RankCircuits.Cash.Proof.leaf
                            ⟨0, 587388836446861878, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                          let q621 := RankCircuits.Cash.Proof.node q617 q618
                          have q622 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q619 (@RankCircuits.Cash.Proof.aj ℝ q4 q620 q621)
                          have q623 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q620 q621) (RankCircuits.Cash.Proof.node q611 (RankCircuits.Cash.Proof.node q569 q581))
                          have q624 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q622 q623
                          have q625 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q557 q614 q624
                          have q626 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            (⟨0, 1000000, 0⟩) (⟨0, 587388836446861878, 2550⟩) (⟨0, 587388838997861878, 2550⟩) rfl
                          have q627 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 587388838997861878, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q466
                          have q628 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q626 q627
                          let q629 := RankCircuits.Cash.Proof.node q539 q347
                          let q630 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 587388838997861878, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q466
                          have q631 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q347 q539) q628 (@RankCircuits.Cash.Proof.aj ℝ q4 q629 q630)
                          have q632 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨20357346071025594752691141, 0, 127549999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q629 q630)
                          have q633 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q631 q632
                          have q634 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q352 (⟨0, 32, 2⟩) (⟨32, 0, 2⟩) rfl
                          have q635 := @RankCircuits.Cash.Proof.left1 ℝ _ q348 q393 q518 RankCircuits.Cash.Proof.z q348 q634 (@RankCircuits.Cash.Proof.azr ℝ q4 q348)
                          have q636 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q83 (⟨0, 434432, 2⟩) (⟨32768, 0, 2⟩) (⟨0, 133888, 0⟩) rfl
                          let q637 := RankCircuits.Cash.Proof.leaf ⟨0, 133888, 0⟩ q83
                          have q638 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q636 (@RankCircuits.Cash.Proof.aj ℝ q4 q637 q467)
                          let q639 := RankCircuits.Cash.Proof.node q637 q467
                          have q640 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q635 q638 (@RankCircuits.Cash.Proof.aj ℝ q4 q348 q639)
                          let q641 := RankCircuits.Cash.Proof.node q348 q639
                          have q642 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q640 (@RankCircuits.Cash.Proof.aj ℝ q4 q488 q641)
                          have q643 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q488 q641) q618
                          have q644 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q642 q643
                          have q645 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q633 q644 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          let q646 := RankCircuits.Cash.Proof.node q297 q581
                          have q647 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 500000, 2⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q646
                          have q648 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q297 q581) q647
                          let q649 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 500000, 2⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q646
                          have q650 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q648 (@RankCircuits.Cash.Proof.aj ℝ q4 q569 q649)
                          let q651 := RankCircuits.Cash.Proof.node q611 q494
                          let q652 := RankCircuits.Cash.Proof.node q569 q649
                          have q653 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q494 q611) q650 (@RankCircuits.Cash.Proof.aj ℝ q4 q651 q652)
                          have q654 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q645 q653 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q655 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q499 q625 q654
                          have q656 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 20357346071025594752691141, 127549999999⟩) (⟨20357346071025594752691141, 0, 127549999999⟩) rfl
                          have q657 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q79 (⟨0, 8192, 2⟩) (⟨8192, 0, 2⟩) rfl
                          have q658 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q163 (⟨0, 8, 2⟩) (⟨8, 0, 2⟩) rfl
                          have q659 := @RankCircuits.Cash.Proof.both ℝ _ q153 q170 q539 q347 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q657 q658 q31
                          have q660 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            (⟨587388844921091499, 0, 2550⟩) (⟨0, 587388838997861878, 2550⟩) (⟨5923229621, 0, 2550⟩) rfl
                          have q661 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q195 (⟨0, 256, 2⟩) (⟨256, 0, 2⟩) rfl
                          have q662 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨5923229621, 0, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                          have q663 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q660 q661 q662
                          have q664 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨5923229621, 0, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                          have q665 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q659 q663 q664
                          have q666 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q656 q665 q664
                          have q667 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q83 (⟨2816, 0, 0⟩) (⟨0, 133888, 0⟩) (⟨0, 131072, 0⟩) rfl
                          let q668 := RankCircuits.Cash.Proof.leaf ⟨0, 131072, 0⟩ q83
                          have q669 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q667 (@RankCircuits.Cash.Proof.aj ℝ q4 q668 q467)
                          let q670 := RankCircuits.Cash.Proof.node q668 q467
                          have q671 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q669 (@RankCircuits.Cash.Proof.aj ℝ q4 q348 q670)
                          let q672 := RankCircuits.Cash.Proof.node q348 q670
                          have q673 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q671 (@RankCircuits.Cash.Proof.aj ℝ q4 q488 q672)
                          have q674 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q160 (⟨16, 0, 2⟩) (⟨0, 16, 2⟩) rfl
                          have q675 := @RankCircuits.Cash.Proof.right0 ℝ _ q519 q540 q171 RankCircuits.Cash.Proof.z q540 q674 (@RankCircuits.Cash.Proof.azl ℝ q4 q540)
                          have q676 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q253 (⟨512, 0, 2⟩) (⟨0, 512, 2⟩) rfl
                          have q677 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q86 (⟨8192, 0, 2⟩) (⟨0, 8192, 2⟩) rfl
                          have q678 := @RankCircuits.Cash.Proof.both ℝ _ q261 q151 q568 q580 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q676 q677 q31
                          have q679 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.node q568 q580) q610 q272 RankCircuits.Cash.Proof.z q610 q678 (@RankCircuits.Cash.Proof.azl ℝ q4 q610)
                          have q680 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q675 q679 (@RankCircuits.Cash.Proof.aj ℝ q4 q540 q610)
                          have q681 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q673 q680 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q682 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q666 q681 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q683 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨5923229621, 0, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q488 q672) (RankCircuits.Cash.Proof.node q540 q610)))
                            (RankCircuits.Cash.Proof.node q651 q652)
                          have q684 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q682 q683
                          have q685 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q279 q655 q684
                          have q686 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q300 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q687 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q300 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q688 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q300) q587 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q300) RankCircuits.Cash.Proof.z q587 q687
                            (@RankCircuits.Cash.Proof.azl ℝ q4 q587)
                          have q689 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q305 q589 q110 q686 q688
                          have q690 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q687 q597 q31
                          have q691 := RankCircuits.Cash.L.negD _ _ 4 q690 (RankCircuits.Cash.L.packD _ _ q689)
                          have q692 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q300) rfl
                          have q693 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q586) rfl
                          let q694 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q586
                          have q695 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q692 q693 (@RankCircuits.Cash.Proof.aj ℝ q4 q301 q694)
                          have q696 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q325 q695 q691
                          have q697 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q301 q694) RankCircuits.Cash.Proof.Kind.eq q696
                          have q698 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨65536, 0, 2⟩) (⟨65536, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q300) rfl
                          have q699 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨65536, 0, 2⟩) (⟨0, 32768, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q586) rfl
                          let q700 := RankCircuits.Cash.Proof.leaf ⟨65536, 0, 2⟩ q300
                          let q701 := RankCircuits.Cash.Proof.leaf ⟨0, 32768, 2⟩ q586
                          have q702 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q698 q699 (@RankCircuits.Cash.Proof.aj ℝ q4 q700 q701)
                          have q703 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q371
                          have q704 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q451 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q705 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q451 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q706 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q371) 1 RankCircuits.Cash.Proof.eps
                          let q707 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q706
                          have q708 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q705 (@RankCircuits.Cash.Proof.azl ℝ q4 q707)
                          have q709 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q448 q703 q373 q704 q708
                          have q710 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q706 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q711 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q705 q710 q31
                          have q712 := RankCircuits.Cash.L.negD _ _ 4 q711 (RankCircuits.Cash.L.packD _ _ q709)
                          have q713 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q451) rfl
                          have q714 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q706) rfl
                          have q715 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q713 q714 (@RankCircuits.Cash.Proof.aj ℝ _ q452 _)
                          have q716 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q325 q715 q712
                          have q717 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q452 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q706)) RankCircuits.Cash.Proof.Kind.eq q716
                          have q718 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 2⟩) (⟨128, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q451) rfl
                          have q719 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨128, 0, 2⟩) (⟨0, 64, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q706) rfl
                          have q720 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q718 q719 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q721 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q697 q702) (RankCircuits.Cash.Proof.heqMul _ _ _ q717 q720) (@RankCircuits.Cash.Proof.both ℝ _ q700 q701 _ _ _ _ _
                            (@RankCircuits.Cash.Proof.aj ℝ _ q700 _) (@RankCircuits.Cash.Proof.aj ℝ _ q701 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                          have q722 := RankCircuits.Cash.Proof.preB q77 _ _ _ 500000 500000 q14
                          have q723 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q722 rfl
                          have q724 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q289 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q725 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q77 1000000 RankCircuits.Cash.Proof.eps)
                          have q726 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q725
                          have q727 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q289 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q728 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q725) 1 RankCircuits.Cash.Proof.eps
                          let q729 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q728
                          have q730 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q727 (@RankCircuits.Cash.Proof.azl ℝ q4 q729)
                          have q731 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q285 q726 q723 q724 q730
                          have q732 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q728 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q733 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q727 q732 q31
                          have q734 := RankCircuits.Cash.L.negD _ _ 4 q733 (RankCircuits.Cash.L.packD _ _ q731)
                          have q735 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q289) rfl
                          have q736 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q728) rfl
                          let q737 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q728
                          have q738 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q735 q736 (@RankCircuits.Cash.Proof.aj ℝ q4 q290 q737)
                          have q739 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q325 q738 q734
                          have q740 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q290 q737) RankCircuits.Cash.Proof.Kind.eq q739
                          have q741 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q289) rfl
                          have q742 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 2⟩) (⟨0, 1, 5⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q728) rfl
                          let q743 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 2⟩ q289
                          let q744 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ q728
                          have q745 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q741 q742 (@RankCircuits.Cash.Proof.aj ℝ q4 q743 q744)
                          have q746 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q721 (RankCircuits.Cash.Proof.heqMul _ _ _ q740 q745) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q743 q744 _ _ _
                            (@RankCircuits.Cash.Proof.left0 ℝ _ q700 _ q743 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q700 q743) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q744)
                            (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                          have q747 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q706 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q748 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q706 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q749 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q706) q361 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q706) RankCircuits.Cash.Proof.z q361 q748
                            (@RankCircuits.Cash.Proof.azl ℝ q4 q361)
                          have q750 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q703 q357 q369 q747 q749
                          have q751 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q355 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q752 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q748 q751 q31
                          have q753 := RankCircuits.Cash.L.negD _ _ 4 q752 (RankCircuits.Cash.L.packD _ _ q750)
                          have q754 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q706) rfl
                          have q755 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q355) rfl
                          have q756 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q754 q755 (@RankCircuits.Cash.Proof.aj ℝ _ q707 _)
                          have q757 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q325 q756 q753
                          have q758 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q707 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q355)) RankCircuits.Cash.Proof.Kind.eq q757
                          have q759 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 2⟩) (⟨64, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q706) rfl
                          have q760 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨64, 0, 2⟩) (⟨0, 32, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q355) rfl
                          have q761 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q759 q760 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          let q763 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q118) 1 RankCircuits.Cash.Proof.eps
                          let q764 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q121) 1 RankCircuits.Cash.Proof.eps
                          let q765 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q764
                          let q766 := RankCircuits.Cash.Proof.node q93 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q763) q765)
                          have q767 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q121
                          have q768 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q118
                          have q769 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q764 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q770 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q763
                          have q771 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q769 (@RankCircuits.Cash.Proof.azr ℝ q4 q770)
                          have q772 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q94 q771 (@RankCircuits.Cash.Proof.azl ℝ q4 q770)
                          have q773 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q767 q89 q768 q119 (@RankCircuits.Cash.Proof.ajs ℝ q4 q765 q93) q772
                          have q774 := @RankCircuits.Cash.L.weaken ℝ _ q118 1 3 rfl (RankCircuits.Cash.L.refute _ _ q129)
                          have q775 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q763 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q776 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q764 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q777 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q775 q776 q31
                          have q778 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q598 q777 q31
                          have q780 := fun (q762 : RankCircuits.Cash.L.D q766 3) => RankCircuits.Cash.L.orClash _ _ _ _ q773 q774 (RankCircuits.Cash.L.negD _ _ _ q778 q762)
                          have q781 := @RankCircuits.Cash.L.unpackD ℝ q4 q766 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q780)
                          have q782 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨131072, 0, 2⟩) (⟨131072, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q83) rfl
                          have q783 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨131072, 0, 2⟩) (⟨0, 131072, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q763) rfl
                          have q784 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨131072, 0, 2⟩) (⟨131072, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q764) rfl
                          have q785 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q783 q784 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          let q786 := RankCircuits.Cash.Proof.leaf ⟨131072, 0, 2⟩ q83
                          let q787 := RankCircuits.Cash.Proof.leaf ⟨0, 131072, 2⟩ q763
                          let q788 := RankCircuits.Cash.Proof.leaf ⟨131072, 0, 2⟩ q764
                          have q789 := @RankCircuits.Cash.Proof.aj ℝ q4 q786 (RankCircuits.Cash.Proof.node q787 q788)
                          have q790 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q782 q785 q789
                          let q791 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 2⟩ q355
                          let q792 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 2⟩ q706
                          let q793 := RankCircuits.Cash.Proof.node q791 q787
                          have q794 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q791 q787) (@RankCircuits.Cash.Proof.aj ℝ q4 q792 q793)
                          let q795 := RankCircuits.Cash.Proof.node q792 q793
                          have q796 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q794 (@RankCircuits.Cash.Proof.aj ℝ q4 q795 q788)
                          have q797 := @RankCircuits.Cash.Proof.aj ℝ q4 q786 (RankCircuits.Cash.Proof.node q795 q788)
                          have q798 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q796 q797
                          have q799 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q758 q761) (RankCircuits.Cash.Proof.heqMul _ _ _ q781 q790) q798
                          have q800 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q763 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q801 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q763 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q802 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q763) q306 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q763) RankCircuits.Cash.Proof.z q306 q801
                            (@RankCircuits.Cash.Proof.azl ℝ q4 q306)
                          have q803 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q768 q304 q116 q800 q802
                          have q804 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q302 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q805 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q801 q804 q31
                          have q806 := RankCircuits.Cash.L.negD _ _ 4 q805 (RankCircuits.Cash.L.packD _ _ q803)
                          have q807 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q763) rfl
                          have q808 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q302) rfl
                          have q809 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q807 q808 (@RankCircuits.Cash.Proof.aj ℝ _ q770 _)
                          have q810 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q325 q809 q806
                          have q811 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q770 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q302)) RankCircuits.Cash.Proof.Kind.eq q810
                          have q812 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨131072, 0, 2⟩) (⟨131072, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q763) rfl
                          have q813 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨131072, 0, 2⟩) (⟨0, 65536, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q302) rfl
                          have q814 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q812 q813 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q815 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q763 (⟨0, 131072, 2⟩) (⟨131072, 0, 2⟩) rfl
                          have q816 := @RankCircuits.Cash.Proof.left1 ℝ _ q791 q787 (RankCircuits.Cash.Proof.leaf ⟨131072, 0, 2⟩ q763) RankCircuits.Cash.Proof.z q791 q815 (@RankCircuits.Cash.Proof.azr ℝ q4 q791)
                          let q817 := RankCircuits.Cash.Proof.leaf ⟨0, 65536, 2⟩ q302
                          have q818 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q816 (@RankCircuits.Cash.Proof.aj ℝ q4 q791 q817)
                          let q819 := RankCircuits.Cash.Proof.node q791 q817
                          have q820 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q818 (@RankCircuits.Cash.Proof.aj ℝ q4 q792 q819)
                          let q821 := RankCircuits.Cash.Proof.node q792 q819
                          have q822 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q820 (@RankCircuits.Cash.Proof.aj ℝ q4 q821 q788)
                          have q823 := @RankCircuits.Cash.Proof.aj ℝ q4 q786 (RankCircuits.Cash.Proof.node q821 q788)
                          have q824 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q822 q823
                          have q825 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q799 (RankCircuits.Cash.Proof.heqMul _ _ _ q811 q814) q824
                          have q826 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q706 (⟨0, 64, 2⟩) (⟨64, 0, 2⟩) rfl
                          have q827 := @RankCircuits.Cash.Proof.left1 ℝ _ q701 (RankCircuits.Cash.Proof.leaf ⟨0, 64, 2⟩ q706) q792 RankCircuits.Cash.Proof.z q701 q826 (@RankCircuits.Cash.Proof.azr ℝ q4 q701)
                          have q828 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q827 (@RankCircuits.Cash.Proof.aj ℝ q4 q701 q744)
                          let q829 := RankCircuits.Cash.Proof.node q701 q744
                          have q830 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q828 (@RankCircuits.Cash.Proof.aj ℝ q4 q829 q819)
                          let q831 := RankCircuits.Cash.Proof.node q829 q819
                          have q832 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q830 (@RankCircuits.Cash.Proof.aj ℝ q4 q831 q788)
                          let q833 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 2⟩ q451
                          let q834 := RankCircuits.Cash.Proof.node q743 q700
                          let q835 := RankCircuits.Cash.Proof.node q786 q833
                          have q836 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q833 q786) (@RankCircuits.Cash.Proof.aj ℝ q4 q834 q835)
                          have q837 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q834 q835) (RankCircuits.Cash.Proof.node q831 q788)
                          have q838 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q836 q832 q837
                          have q839 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q746 q825 q838
                          have q840 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q222
                          have q841 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q524 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q842 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q524 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q843 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q222) 1 RankCircuits.Cash.Proof.eps
                          let q844 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q843
                          have q845 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q842 (@RankCircuits.Cash.Proof.azl ℝ q4 q844)
                          have q846 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q521 q840 q224 q841 q845
                          have q847 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q843 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q848 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q842 q847 q31
                          have q849 := RankCircuits.Cash.L.negD _ _ 4 q848 (RankCircuits.Cash.L.packD _ _ q846)
                          have q850 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q524) rfl
                          have q851 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q843) rfl
                          have q852 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q850 q851 (@RankCircuits.Cash.Proof.aj ℝ _ q525 _)
                          have q853 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q325 q852 q849
                          have q854 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q525 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q843)) RankCircuits.Cash.Proof.Kind.eq q853
                          have q855 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4096, 0, 2⟩) (⟨4096, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q524) rfl
                          have q856 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4096, 0, 2⟩) (⟨0, 2048, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q843) rfl
                          have q857 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q855 q856 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q858 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q843 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q859 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q843 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q860 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q559)
                          have q861 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q859 q860
                          have q862 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q840 q558 q220 q858 q861
                          have q863 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q559 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q864 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q843) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q559) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q843) (RankCircuits.Cash.Proof.leaf
                            ⟨0, 1, 0⟩ q559) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q859 q863 q31
                          have q865 := RankCircuits.Cash.L.negD _ _ 4 q864 (RankCircuits.Cash.L.packD _ _ q862)
                          have q866 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q843) rfl
                          have q867 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q559) rfl
                          let q868 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q559
                          have q869 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q866 q867 (@RankCircuits.Cash.Proof.aj ℝ q4 q844 q868)
                          have q870 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q325 q869 q865
                          have q871 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q844 q868) RankCircuits.Cash.Proof.Kind.eq q870
                          have q872 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2048, 0, 2⟩) (⟨2048, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q843) rfl
                          have q873 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2048, 0, 2⟩) (⟨0, 1024, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q559) rfl
                          let q874 := RankCircuits.Cash.Proof.leaf ⟨0, 1024, 2⟩ q559
                          have q875 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨2048, 0, 2⟩ q843) q874
                          have q876 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q872 q873 q875
                          have q877 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q854 q857) (RankCircuits.Cash.Proof.heqMul _ _ _ q871 q876) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ q874 _
                            (@RankCircuits.Cash.Proof.right0 ℝ _ _ q874 _ _ q874 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q843 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q874)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q874))
                          have q878 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q83 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q879 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q83 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q880 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q83) q765 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q83) RankCircuits.Cash.Proof.z q765 q879
                            (@RankCircuits.Cash.Proof.azl ℝ q4 q765)
                          have q881 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q89 q767 q122 q878 q880
                          have q882 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q879 q776 q31
                          have q883 := RankCircuits.Cash.L.negD _ _ 4 q882 (RankCircuits.Cash.L.packD _ _ q881)
                          have q884 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q83) rfl
                          have q885 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q764) rfl
                          have q886 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q884 q885 (@RankCircuits.Cash.Proof.aj ℝ _ q93 _)
                          have q887 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q325 q886 q883
                          have q888 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q93 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q764)) RankCircuits.Cash.Proof.Kind.eq q887
                          have q889 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨262144, 0, 2⟩) (⟨262144, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q83) rfl
                          have q890 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨262144, 0, 2⟩) (⟨0, 131072, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q764) rfl
                          have q891 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q889 q890 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q892 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q877 (RankCircuits.Cash.Proof.heqMul _ _ _ q888 q891) (@RankCircuits.Cash.Proof.both ℝ _ _ q874 _ _ _ _ _
                            (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q874 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                          have q893 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 248775⟩) rfl
                          have q894 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                          have q895 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q894 rfl
                          have q896 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                          have q897 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q896 (@Eq.refl Bool true)
                          have q898 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                          have q899 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                          have q900 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q898 q899
                          have q901 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q11 q22 q13 q24 q895 q897 q900 (@Eq.refl Bool true)
                          have q902 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            (⟨17857, 0, 0⟩) (⟨0, 17857, 0⟩) rfl
                          have q903 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q898 q902 q31
                          have q904 := RankCircuits.Cash.L.negD _ _ 1 q903 (RankCircuits.Cash.L.packD _ _ q901)
                          have q905 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 248775⟩) (⟨1, 0, 0⟩) q63 rfl
                          have q906 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 17857, 0⟩) (⟨1, 0, 248775⟩) (⟨0, 17857, 248775⟩) q66 rfl
                          have q907 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 17857, 248775⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                          have q908 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q905 q906 q907
                          have q909 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q893 q908 q904
                          have q910 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            (⟨0, 17857, 248775⟩) (⟨17857, 0, 248775⟩) rfl
                          have q911 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q179 q910 q31
                          have q912 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 248775⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q911 q909)
                          have q913 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨5923232172, 0, 2550⟩) rfl
                          have q914 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5923232172, 0, 2550⟩) (⟨0, 5923232172, 2550⟩) q63 rfl
                          have q915 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 248775⟩) (⟨5923232172, 0, 2550⟩) (⟨333333, 0, 1⟩) q66 rfl
                          have q916 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 5923232172, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨333333, 0, 1⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                          have q917 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q914 q915 q916
                          have q918 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q912 q913 q917
                          let q920 := RankCircuits.Cash.Proof.node q729 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                          have q924 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q77)
                          have q925 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q924 q122
                          have q926 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q925 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q77) q119
                          have q927 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q926 q116
                          have q928 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q927 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q77) q113
                          have q929 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q928 q110
                          have q930 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q929 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q77) q107
                          have q931 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q930 q104
                          have q932 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q931 q101
                          have q933 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q932 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q77) q91
                          have q934 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q933 q227
                          have q935 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q934 q224
                          have q936 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q935 q220
                          have q937 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q936 q216
                          have q938 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q937 q212
                          have q939 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q938 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q77) q203
                          have q940 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q939 q377
                          have q941 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q940 q373
                          have q942 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q941 q369
                          have q943 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q942 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q77) q360
                          have q944 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q943 q501
                          have q945 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q944 q157
                          have q946 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q945 q327
                          have q947 := RankCircuits.Cash.Proof.preB q77 _ _ _ 125000 125000 q14
                          have q948 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q947 rfl
                          have q949 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q946 q948
                          have q950 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q949 q281
                          have q951 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q950 q723
                          have q952 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q951 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q6 _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.eps) q48) (@RankCircuits.Cash.Proof.aj ℝ _ q725 _)
                          have q953 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q952 (Dial.eps_s e)
                          have q954 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q955 := @RankCircuits.Cash.Proof.left1 ℝ _ q725 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5) q6 RankCircuits.Cash.Proof.z q725 q954 (@RankCircuits.Cash.Proof.azr ℝ q4 q725)
                          have q956 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q957 := @RankCircuits.Cash.Proof.left1 ℝ _ q729 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7) q68 RankCircuits.Cash.Proof.z q729 q956 (@RankCircuits.Cash.Proof.azr ℝ q4 q729)
                          have q961 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 5⟩) rfl
                          have q962 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 5⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q728) rfl
                          have q963 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q7) rfl
                          have q964 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q962 q963 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q967 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q332 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q968 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q332 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q969 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q286)
                          have q970 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q968 q969
                          have q971 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q330 q283 q948 q967 q970
                          have q972 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q286 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q973 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q332) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q286) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q332) (RankCircuits.Cash.Proof.leaf
                            ⟨0, 1, 0⟩ q286) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q968 q972 q31
                          have q974 := RankCircuits.Cash.L.negD _ _ 4 q973 (RankCircuits.Cash.L.packD _ _ q971)
                          have q975 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q332) rfl
                          have q976 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q286) rfl
                          let q977 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q286
                          have q978 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q975 q976 (@RankCircuits.Cash.Proof.aj ℝ q4 q333 q977)
                          have q979 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q325 q978 q974
                          have q980 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q333 q977) RankCircuits.Cash.Proof.Kind.eq q979
                          have q981 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 2⟩) (⟨4, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q332) rfl
                          have q982 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 2⟩) (⟨0, 2, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q286) rfl
                          let q983 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 2⟩ q332
                          let q984 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 2⟩ q286
                          have q985 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q981 q982 (@RankCircuits.Cash.Proof.aj ℝ q4 q983 q984)
                          have q986 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q585 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q987 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q585 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q988 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q572)
                          have q989 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q987 q988
                          have q990 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q590 q571 q104 q986 q989
                          have q991 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q572 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q992 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q585) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q572) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q585) (RankCircuits.Cash.Proof.leaf
                            ⟨0, 1, 0⟩ q572) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q987 q991 q31
                          have q993 := RankCircuits.Cash.L.negD _ _ 4 q992 (RankCircuits.Cash.L.packD _ _ q990)
                          have q994 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q585) rfl
                          have q995 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q572) rfl
                          let q996 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q572
                          have q997 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q994 q995 (@RankCircuits.Cash.Proof.aj ℝ q4 q592 q996)
                          have q998 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q325 q997 q993
                          have q999 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q592 q996) RankCircuits.Cash.Proof.Kind.eq q998
                          have q1000 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32768, 0, 2⟩) (⟨32768, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q585) rfl
                          have q1001 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨32768, 0, 2⟩) (⟨0, 16384, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q572) rfl
                          let q1002 := RankCircuits.Cash.Proof.leaf ⟨32768, 0, 2⟩ q585
                          let q1003 := RankCircuits.Cash.Proof.leaf ⟨0, 16384, 2⟩ q572
                          have q1004 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1000 q1001 (@RankCircuits.Cash.Proof.aj ℝ q4 q1002 q1003)
                          have q1005 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q980 q985) (RankCircuits.Cash.Proof.heqMul _ _ _ q999 q1004) (@RankCircuits.Cash.Proof.both ℝ _ q983 q984 q1002 q1003 _ _ _
                            (@RankCircuits.Cash.Proof.aj ℝ _ q983 q1002) (@RankCircuits.Cash.Proof.aj ℝ _ q984 q1003) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                          let q1007 := RankCircuits.Cash.Proof.leaf ⟨262144, 0, 2⟩ q83
                          let q1008 := RankCircuits.Cash.Proof.leaf ⟨4096, 0, 2⟩ q524
                          let q1009 := RankCircuits.Cash.Proof.node q983 q1007
                          let q1010 := RankCircuits.Cash.Proof.node q1008 q1002
                          have q1011 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1007 q983) (@RankCircuits.Cash.Proof.aj ℝ q4 q1008 q1002) (@RankCircuits.Cash.Proof.aj ℝ q4 q1009 q1010)
                          let q1012 := RankCircuits.Cash.Proof.node q1009 q1010
                          have q1013 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 5923232172, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1012
                          have q1014 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1011 q1013
                          let q1015 := RankCircuits.Cash.Proof.node q874 (RankCircuits.Cash.Proof.leaf ⟨0, 131072, 2⟩ q764)
                          let q1016 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ q7
                          let q1017 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨333333, 0, 1⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1016) (RankCircuits.Cash.Proof.node q984 q1003)
                          let q1018 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q728
                          let q1019 := RankCircuits.Cash.Proof.node q1015 q1017
                          have q1020 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1015 q1017) (@RankCircuits.Cash.Proof.aj ℝ q4 q1018 q1019)
                          have q1021 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 5923232172, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1012) (RankCircuits.Cash.Proof.node q1018 q1019)
                          have q1022 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1014 q1020 q1021
                          have q1024 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q83 (⟨131072, 0, 2⟩) (⟨262144, 0, 2⟩) (⟨131072, 0, 0⟩) rfl
                          let q1025 := RankCircuits.Cash.Proof.leaf ⟨131072, 0, 0⟩ q83
                          have q1026 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1024 (@RankCircuits.Cash.Proof.aj ℝ q4 q1025 q833)
                          let q1027 := RankCircuits.Cash.Proof.node q1025 q833
                          have q1028 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1026 (@RankCircuits.Cash.Proof.aj ℝ q4 q983 q1027)
                          let q1029 := RankCircuits.Cash.Proof.node q983 q1027
                          have q1030 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1028 (@RankCircuits.Cash.Proof.aj ℝ q4 q834 q1029)
                          let q1031 := RankCircuits.Cash.Proof.node q834 q1029
                          have q1032 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1030 (@RankCircuits.Cash.Proof.aj ℝ q4 q1031 q1010)
                          have q1033 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 5923232172, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q1031 q1010)
                          have q1034 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1032 q1033
                          have q1035 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q728 (⟨0, 1, 5⟩) (⟨1, 0, 5⟩) rfl
                          have q1036 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1035 (@RankCircuits.Cash.Proof.azr ℝ q4 q701)
                          have q1037 := @RankCircuits.Cash.Proof.left0 ℝ _ q829 q819 q1018 q701 (RankCircuits.Cash.Proof.node q701 q819) q1036 (@RankCircuits.Cash.Proof.aj ℝ q4 q701 q819)
                          have q1038 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q764 (⟨131072, 0, 2⟩) (⟨0, 131072, 2⟩) rfl
                          have q1039 := @RankCircuits.Cash.Proof.right1 ℝ _ q874 (RankCircuits.Cash.Proof.leaf ⟨0, 131072, 2⟩ q764) q788 RankCircuits.Cash.Proof.z q874 q1038 (@RankCircuits.Cash.Proof.azr ℝ q4 q874)
                          have q1040 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1039 (@RankCircuits.Cash.Proof.aj ℝ q4 q874 q1017)
                          have q1041 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q701 q819) (RankCircuits.Cash.Proof.node q874 q1017)
                          have q1042 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1037 q1040 q1041
                          have q1043 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1034 q1042 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q1045 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            (⟨5923229621, 0, 2550⟩) (⟨0, 5923232172, 2550⟩) (⟨0, 1, 0⟩) rfl
                          have q1046 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q289 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
                          have q1047 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q300 (⟨0, 65536, 2⟩) (⟨65536, 0, 2⟩) rfl
                          have q1048 := @RankCircuits.Cash.Proof.both ℝ _ q296 q318 q743 q700 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1046 q1047 q31
                          have q1049 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q332 (⟨0, 4, 2⟩) (⟨4, 0, 2⟩) rfl
                          have q1050 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q83 (⟨0, 131072, 0⟩) (⟨131072, 0, 0⟩) rfl
                          have q1051 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q451 (⟨0, 128, 2⟩) (⟨128, 0, 2⟩) rfl
                          have q1052 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1050 q1051 q31
                          have q1053 := @RankCircuits.Cash.Proof.both ℝ _ q348 q670 q983 q1027 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1049 q1052 q31
                          have q1054 := @RankCircuits.Cash.Proof.both ℝ _ q488 q672 q834 q1029 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1048 q1053 q31
                          have q1055 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q524 (⟨0, 4096, 2⟩) (⟨4096, 0, 2⟩) rfl
                          have q1056 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q585 (⟨0, 32768, 2⟩) (⟨32768, 0, 2⟩) rfl
                          have q1057 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1055 q1056 q31
                          have q1058 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q488 q672)
                            (RankCircuits.Cash.Proof.node q540 q610) q1031 q1010 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1054 q1057 q31
                          have q1059 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1045 q1058 (@RankCircuits.Cash.Proof.azr ℝ _ _)
                          have q1060 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q586 (⟨32768, 0, 2⟩) (⟨0, 32768, 2⟩) rfl
                          have q1061 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q355 (⟨32, 0, 2⟩) (⟨0, 32, 2⟩) rfl
                          have q1062 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q302 (⟨65536, 0, 2⟩) (⟨0, 65536, 2⟩) rfl
                          have q1063 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1061 q1062 q31
                          have q1064 := @RankCircuits.Cash.Proof.both ℝ _ q611 q494 q701 q819 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1060 q1063 q31
                          have q1065 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q559 (⟨1024, 0, 2⟩) (⟨0, 1024, 2⟩) rfl
                          have q1066 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q286 (⟨2, 0, 2⟩) (⟨0, 2, 2⟩) rfl
                          have q1067 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q572 (⟨16384, 0, 2⟩) (⟨0, 16384, 2⟩) rfl
                          have q1068 := @RankCircuits.Cash.Proof.both ℝ _ q297 q581 q984 q1003 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1066 q1067 q31
                          have q1069 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            (⟨0, 500000, 2⟩) (⟨333333, 0, 1⟩) (⟨0, 1, 5⟩) rfl
                          have q1070 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1016
                          have q1071 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1069 q1070
                          let q1072 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1016
                          have q1073 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1071 q1068 (@RankCircuits.Cash.Proof.azr ℝ q4 q1072)
                          have q1074 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1065 q1073 (@RankCircuits.Cash.Proof.azl ℝ q4 q1072)
                          have q1075 := @RankCircuits.Cash.Proof.both ℝ _ q651 q652 (RankCircuits.Cash.Proof.node q701 q819) (RankCircuits.Cash.Proof.node q874 q1017) RankCircuits.Cash.Proof.z q1072 q1072 q1064 q1074
                            (@RankCircuits.Cash.Proof.azl ℝ q4 q1072)
                          have q1076 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1059 q1075 (@RankCircuits.Cash.Proof.aj ℝ _ _ q1072)
                          have q1079 := fun (q1 : ¬e.eps ≤ 1 / 1000000) => have q47 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q46 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                            have q50 := (RankCircuits.Cash.L.negD _ _ 1 q49 (RankCircuits.Cash.L.packD _ _ q47) :); have q53 := (RankCircuits.Cash.L.posScaleD _ _ _ 2 q28 q52 q50 :);
                            have q61 := (RankCircuits.Cash.L.posScaleD _ _ _ 1 q27 q60 (RankCircuits.Cash.L.negD _ _ _ q56 q53) :); have q74 := (fun (q3 : RankCircuits.Cash.L.D q8 6) =>
                            RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q9 q34 q36 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                            (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) _ _ _ _ (@RankCircuits.Cash.L.topD ℝ q4 q6) q39 q61
                            (RankCircuits.Cash.L.posScaleD _ _ _ _ q62 q72 q3) rfl :); have q75 := (@RankCircuits.Cash.L.unpackD ℝ q4 q8 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q74) :); have q923 := (fun
                            (q921 : RankCircuits.Cash.L.D q6 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q9 q34 q36 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ q68 q68 q429 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q68 _ _ q68 q431
                            (@RankCircuits.Cash.Proof.azl ℝ _ q68)) (@RankCircuits.Cash.Proof.azl ℝ _ q68)) _ _ _ _ q921 q39 q61 (@RankCircuits.Cash.L.posScaleD ℝ _ q8 _ _ 7 q62 q72 (@RankCircuits.Cash.L.topD ℝ _ q8)) rfl :);
                            have q959 := (fun (q919 : RankCircuits.Cash.L.D q920 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q726 q9 q955 q957 _ _ 5 _ (@RankCircuits.Cash.L.topD ℝ q4 q725) (RankCircuits.Cash.L.refute _ _ q923)
                            (RankCircuits.Cash.L.packD _ _ q953) q919 (@Eq.refl Bool true) :); have q960 := (@RankCircuits.Cash.L.unpackD ℝ q4 q920 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q959) :);
                            have q965 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q960 q961 q964 :); have q966 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q918 q965
                            (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                            have q1006 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q966 q1005 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                            have q1023 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q892 q1006 q1022 :);
                            have q1044 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q839 q1023 q1043 :);
                            have q1077 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q685 q1044 q1076 :);
                            have q1078 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q75 q1077 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q1072 _ _ _ q179 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q1016 _ _ _ q437
                            (@RankCircuits.Cash.Proof.cLeaf ℝ _ q7 _ _ (@Eq.refl Bool true)) q31) q31) :); (RankCircuits.Cash.Proof.hfalse q1078 :)
                          exact Classical.byContradiction q1079),e.s_small,e.s_pos⟩

set_option maxHeartbeats 4000000 in
theorem l_upper : (l e : ℝ) ≤ 2 * e.eps⁻¹ ^ 4000 := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := e.eps
   let q4 := q3⁻¹
   let q5 := q4 ^ 4000
   let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q7 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
   have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q7) rfl
   have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q4 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q4)) q8
   have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 1 q7) rfl
   have q11 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q9 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q10
   have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 3 3 q7) rfl
   have q13 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q11 q12
   have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 6 1 q7) rfl
   have q15 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q13 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q14
   have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 7 7 q7) rfl
   have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q15 q16
   have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 14 1 q7) rfl
   have q19 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q17 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q18
   have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 15 15 q7) rfl
   have q21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q19 q20
   have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 30 1 q7) rfl
   have q23 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q21 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q22
   have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 31 31 q7) rfl
   have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
   have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 62 62 q7) rfl
   have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q25 q26
   have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 124 1 q7) rfl
   have q29 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q27 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q28
   have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 125 125 q7) rfl
   have q31 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q29 q30
   have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 250 250 q7) rfl
   have q33 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q31 q32
   have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 500 500 q7) rfl
   have q35 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q33 q34
   have q36 := RankCircuits.Cash.Proof.preB q4 _ _ _ 1000 1000 q7
   have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
   have q38 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q35 q37
   have q39 := RankCircuits.Cash.Proof.preB q4 _ _ _ 2000 2000 q7
   have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
   have q41 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q38 q40
   have q42 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q41 (@RankCircuits.Cash.Proof.normOne ℝ q6) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   let q43 : ℝ := Int.cast ⌈q5⌉
   let q44 := RankCircuits.Cash.Proof.pre q43 1 RankCircuits.Cash.Proof.eps
   have q45 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q46 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q43) q45
   let q47 := RankCircuits.Cash.Proof.pre q4 4000 RankCircuits.Cash.Proof.eps
   let q48 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47
   let q49 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q44
   have q50 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q48) q49
   have q51 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q42 q46 q50
   have q52 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q51 (And.right (RankCircuits.Cash.Rules.realCeil q5))
   have q53 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q52)
   have q54 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl
   have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q47 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q56 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normMul ℝ _ _ q5 _ q48 _ (@RankCircuits.Cash.Proof.normNat ℝ _ 2) q41 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ q47 q47 _ _ _
     (@RankCircuits.Cash.Proof.epsL ℝ _ q47) rfl)) q55
   have q57 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.realNCeil q5) (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castIntToNat ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _))) q56
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q59 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q47 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q60 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
   let q61 := max q43 0
   let q62 := RankCircuits.Cash.Proof.pre q61 1 RankCircuits.Cash.Proof.eps
   have q63 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q64 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q59 q63 q60
   have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q47) rfl
   have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q62) rfl
   have q68 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q66 q67 (@RankCircuits.Cash.Proof.aj ℝ _ q48 _)
   have q70 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q71 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q62 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q72 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q70 q71 q60
   let q73 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q47
   have q75 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl
   have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q47) rfl
   have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q62) rfl
   have q78 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q76 q77 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q80 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q81 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q82 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q80 q81 q60
   have q84 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q48
   have q85 := @RankCircuits.Cash.L.linkOne ℝ q6 RankCircuits.Cash.L.Rules.realLaw
   have q86 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q87 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q86 (@RankCircuits.Cash.Proof.azl ℝ q6 q48)
   let q90 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 2000 RankCircuits.Cash.Proof.eps)
   let q92 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1000 RankCircuits.Cash.Proof.eps)
   let q94 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 500 RankCircuits.Cash.Proof.eps)
   let q96 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 250 RankCircuits.Cash.Proof.eps)
   let q98 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 125 RankCircuits.Cash.Proof.eps)
   let q100 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 124 RankCircuits.Cash.Proof.eps)
   let q102 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 62 RankCircuits.Cash.Proof.eps)
   let q104 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 31 RankCircuits.Cash.Proof.eps)
   let q106 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 30 RankCircuits.Cash.Proof.eps)
   let q108 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 15 RankCircuits.Cash.Proof.eps)
   let q110 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 14 RankCircuits.Cash.Proof.eps)
   let q112 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 7 RankCircuits.Cash.Proof.eps)
   let q114 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 6 RankCircuits.Cash.Proof.eps)
   let q116 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 3 RankCircuits.Cash.Proof.eps)
   let q118 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 2 RankCircuits.Cash.Proof.eps)
   have q120 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q6 q3)
   let q126 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   have q127 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q126 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q128 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q127
   have q129 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q126)
   have q130 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q128 q129
   have q132 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ q6) q60) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (And.right (eps_small e)))
   have q133 := RankCircuits.Cash.L.negD _ _ 1 q127 (RankCircuits.Cash.L.packD _ _ q132)
   have q135 := fun (q125 : q3 ≤ 0) => have q131 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q130 q125 :); have q134 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q131) q133 :);
     (RankCircuits.Cash.L.botD _ q134 :)
   have q136 := fun (q119 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps)) 6) => have q124 := (fun (q121 : 0 < q3⁻¹) =>
     have q122 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q3 q3 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)
     (@RankCircuits.Cash.Proof.normAtom ℝ _ q3) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) q60) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q121 :);
     have q123 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q122) q119 :); (RankCircuits.Cash.L.botD _ q123 :) :); (Or.elim (And.left (And.right q120)) q124 q135 :)
   have q138 := fun (q117 : RankCircuits.Cash.L.D q118 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q8 _ _ _ (RankCircuits.Cash.L.refute _ _ q136) (RankCircuits.Cash.L.refute _ _ q136) q117 rfl
   have q140 := fun (q115 : RankCircuits.Cash.L.D q116 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q10 _ _ _ (RankCircuits.Cash.L.refute _ _ q138) (RankCircuits.Cash.L.refute _ _ q136) q115 rfl
   have q142 := fun (q113 : RankCircuits.Cash.L.D q114 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q12 _ _ _ (RankCircuits.Cash.L.refute _ _ q140) (RankCircuits.Cash.L.refute _ _ q140) q113 rfl
   have q144 := fun (q111 : RankCircuits.Cash.L.D q112 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q14 _ _ _ (RankCircuits.Cash.L.refute _ _ q142) (RankCircuits.Cash.L.refute _ _ q136) q111 rfl
   have q146 := fun (q109 : RankCircuits.Cash.L.D q110 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q16 _ _ _ (RankCircuits.Cash.L.refute _ _ q144) (RankCircuits.Cash.L.refute _ _ q144) q109 rfl
   have q148 := fun (q107 : RankCircuits.Cash.L.D q108 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q18 _ _ _ (RankCircuits.Cash.L.refute _ _ q146) (RankCircuits.Cash.L.refute _ _ q136) q107 rfl
   have q150 := fun (q105 : RankCircuits.Cash.L.D q106 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q20 _ _ _ (RankCircuits.Cash.L.refute _ _ q148) (RankCircuits.Cash.L.refute _ _ q148) q105 rfl
   have q152 := fun (q103 : RankCircuits.Cash.L.D q104 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q22 _ _ _ (RankCircuits.Cash.L.refute _ _ q150) (RankCircuits.Cash.L.refute _ _ q136) q103 rfl
   have q154 := fun (q101 : RankCircuits.Cash.L.D q102 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q24 _ _ _ (RankCircuits.Cash.L.refute _ _ q152) (RankCircuits.Cash.L.refute _ _ q152) q101 rfl
   have q156 := fun (q99 : RankCircuits.Cash.L.D q100 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ _ _ (RankCircuits.Cash.L.refute _ _ q154) (RankCircuits.Cash.L.refute _ _ q154) q99 rfl
   have q158 := fun (q97 : RankCircuits.Cash.L.D q98 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ _ _ (RankCircuits.Cash.L.refute _ _ q156) (RankCircuits.Cash.L.refute _ _ q136) q97 rfl
   have q160 := fun (q95 : RankCircuits.Cash.L.D q96 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q30 _ _ _ (RankCircuits.Cash.L.refute _ _ q158) (RankCircuits.Cash.L.refute _ _ q158) q95 rfl
   have q162 := fun (q93 : RankCircuits.Cash.L.D q94 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q32 _ _ _ (RankCircuits.Cash.L.refute _ _ q160) (RankCircuits.Cash.L.refute _ _ q160) q93 rfl
   have q164 := fun (q91 : RankCircuits.Cash.L.D q92 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q34 _ _ _ (RankCircuits.Cash.L.refute _ _ q162) (RankCircuits.Cash.L.refute _ _ q162) q91 rfl
   have q166 := fun (q89 : RankCircuits.Cash.L.D q90 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q37 _ _ _ (RankCircuits.Cash.L.refute _ _ q164) (RankCircuits.Cash.L.refute _ _ q164) q89 rfl
   have q168 := fun (q88 : RankCircuits.Cash.L.D q48 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q40 _ _ _ (RankCircuits.Cash.L.refute _ _ q166) (RankCircuits.Cash.L.refute _ _ q166) q88 rfl
   have q169 := @RankCircuits.Cash.L.topD ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q170 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
   have q171 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q172 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q173 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
   have q174 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q172 q173
   have q175 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q171 q174)
   have q176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q7 rfl
   have q177 := @RankCircuits.Cash.Proof.epsR ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q177 rfl
   have q179 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q176 q178 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q180 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q170 q179 q175
   have q181 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q180
   have q182 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨68400751199397197766240, 0, 17856⟩) rfl
   have q183 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨68400751199397197766240, 0, 17856⟩) (⟨68400751199397197766240, 0, 17856⟩) q7 rfl
   have q184 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨68400751199397197766240, 0, 17856⟩) (⟨0, 98681423204496000000000, 17856⟩) q177 rfl
   have q185 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q183 q184 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q186 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q181 q182 q185
   let q187 := e.s
   have q188 := RankCircuits.Cash.Proof.preB q187 _ _ _ 488 488 q7
   have q189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q188 rfl
   let q190 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q187 488 RankCircuits.Cash.Proof.eps)
   have q191 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q190
   let q192 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q187 976 RankCircuits.Cash.Proof.eps)
   have q193 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q192
   let q194 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q190) 1 RankCircuits.Cash.Proof.eps
   have q195 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q194 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q196 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q194 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q197 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q192) 1 RankCircuits.Cash.Proof.eps
   let q198 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q197
   have q199 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q196 (@RankCircuits.Cash.Proof.azr ℝ q6 q198)
   have q200 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q191 q193 q189 q195 q199
   have q201 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q200)
   have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4096000, 0⟩) (⟨0, 4096000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q197) (@Eq.refl Bool true)
   have q203 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4096000, 0⟩) (⟨8192000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q194) (@Eq.refl Bool true)
   let q204 := RankCircuits.Cash.Proof.leaf ⟨0, 4096000, 0⟩ q197
   let q205 := RankCircuits.Cash.Proof.leaf ⟨8192000, 0, 0⟩ q194
   have q206 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q202 q203 (@RankCircuits.Cash.Proof.aj ℝ q6 q204 q205)
   have q207 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q186 (RankCircuits.Cash.Proof.heqMul _ _ _ q201 q206) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q204 q205 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q204) (@RankCircuits.Cash.Proof.aj ℝ _ _ q205)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q208 := RankCircuits.Cash.Proof.preB q187 _ _ _ 62500 62500 q7
   have q209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q208 rfl
   have q210 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q187 62500 RankCircuits.Cash.Proof.eps))
   let q211 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q187 125000 RankCircuits.Cash.Proof.eps)
   have q212 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q211
   let q213 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q187 62500 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
   have q214 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q213 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q215 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q213 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q216 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q211) 1 RankCircuits.Cash.Proof.eps
   let q217 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q216
   have q218 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q215 (@RankCircuits.Cash.Proof.azr ℝ q6 q217)
   have q219 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q210 q212 q209 q214 q218
   have q220 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q219)
   have q221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32000, 0⟩) (⟨0, 32000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q216) (@Eq.refl Bool true)
   have q222 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 32000, 0⟩) (⟨64000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q213) (@Eq.refl Bool true)
   let q223 := RankCircuits.Cash.Proof.leaf ⟨0, 32000, 0⟩ q216
   let q224 := RankCircuits.Cash.Proof.leaf ⟨64000, 0, 0⟩ q213
   have q225 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q221 q222 (@RankCircuits.Cash.Proof.aj ℝ q6 q223 q224)
   let q226 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨68400751199397197766240, 0, 17856⟩ RankCircuits.Cash.Proof.eps) q204
   let q227 := RankCircuits.Cash.Proof.node q226 q223
   have q228 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q226 q223) (@RankCircuits.Cash.Proof.aj ℝ q6 q227 q224)
   let q229 := RankCircuits.Cash.Proof.node q227 q224
   have q230 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q228 (@RankCircuits.Cash.Proof.aj ℝ q6 q229 q205)
   have q231 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q229 q205) (RankCircuits.Cash.Proof.leaf ⟨0, 98681423204496000000000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q232 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q230 q231
   have q233 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q207 (RankCircuits.Cash.Proof.heqMul _ _ _ q220 q225) q232
   have q234 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q187 _ _ _ 15 15 q7) rfl
   let q235 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q187 15 RankCircuits.Cash.Proof.eps)
   have q236 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q235
   let q237 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q187 30 RankCircuits.Cash.Proof.eps)
   have q238 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q237
   let q239 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q235) 1 RankCircuits.Cash.Proof.eps
   have q240 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q239 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q241 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q239 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q242 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q237) 1 RankCircuits.Cash.Proof.eps
   let q243 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q242
   have q244 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q241 (@RankCircuits.Cash.Proof.azr ℝ q6 q243)
   have q245 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q236 q238 q234 q240 q244
   have q246 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q245)
   have q247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 131072000, 0⟩) (⟨0, 131072000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q242) (@Eq.refl Bool true)
   have q248 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 131072000, 0⟩) (⟨262144000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q239) (@Eq.refl Bool true)
   let q249 := RankCircuits.Cash.Proof.leaf ⟨0, 131072000, 0⟩ q242
   let q250 := RankCircuits.Cash.Proof.leaf ⟨262144000, 0, 0⟩ q239
   have q251 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q247 q248 (@RankCircuits.Cash.Proof.aj ℝ q6 q249 q250)
   have q252 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q108
   have q253 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q106
   let q254 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q108) 1 RankCircuits.Cash.Proof.eps
   have q255 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q254 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q256 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q254 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q257 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q106) 1 RankCircuits.Cash.Proof.eps
   let q258 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q257
   have q259 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q256 (@RankCircuits.Cash.Proof.azl ℝ q6 q258)
   have q260 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q252 q253 q20 q255 q259
   have q261 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q257 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q262 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q256 q261 q60
   have q263 := RankCircuits.Cash.L.negD _ _ 4 q262 (RankCircuits.Cash.L.packD _ _ q260)
   have q264 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q254) (@Eq.refl Bool true)
   have q265 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q257) rfl
   let q266 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q254
   let q267 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q257
   have q268 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q264 q265 (@RankCircuits.Cash.Proof.aj ℝ q6 q266 q267)
   have q269 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q54 q268 q263
   have q270 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q266 q267) RankCircuits.Cash.Proof.Kind.eq q269
   have q271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q254) rfl
   have q272 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 256, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q257) rfl
   let q273 := RankCircuits.Cash.Proof.leaf ⟨0, 256, 0⟩ q254
   let q274 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q257
   have q275 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q271 q272 (@RankCircuits.Cash.Proof.aj ℝ q6 q273 q274)
   have q276 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q246 q251) (RankCircuits.Cash.Proof.heqMul _ _ _ q270 q275) (@RankCircuits.Cash.Proof.left0 ℝ _ q249 q250 _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ q273 q274 q249 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q249 q273) (@RankCircuits.Cash.Proof.aj ℝ _ _ q274)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q250))
   have q277 := RankCircuits.Cash.Proof.preB q187 _ _ _ 31250 31250 q7
   have q278 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q277 rfl
   have q279 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q187 31250 RankCircuits.Cash.Proof.eps))
   let q280 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q187 31250 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
   have q281 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q280 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q282 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q280 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q283 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q213)
   have q284 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q282 q283
   have q285 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q279 q210 q278 q281 q284
   have q286 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q285)
   have q287 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64000, 0⟩) (⟨0, 64000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q213) rfl
   have q288 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 64000, 0⟩) (⟨128000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q280) (@Eq.refl Bool true)
   let q289 := RankCircuits.Cash.Proof.leaf ⟨0, 64000, 0⟩ q213
   have q290 := @RankCircuits.Cash.Proof.aj ℝ q6 q289 (RankCircuits.Cash.Proof.leaf ⟨128000, 0, 0⟩ q280)
   have q291 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q287 q288 q290
   have q292 := RankCircuits.Cash.Proof.preB q187 _ _ _ 500000 500000 q7
   have q293 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q292 rfl
   let q294 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q187 500000 RankCircuits.Cash.Proof.eps)
   have q295 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q294
   let q296 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q187 1000000 RankCircuits.Cash.Proof.eps)
   have q297 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q296
   let q298 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q294) 1 RankCircuits.Cash.Proof.eps
   have q299 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q298 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q300 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q298 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q301 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q296) 1 RankCircuits.Cash.Proof.eps
   let q302 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q301
   have q303 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q300 (@RankCircuits.Cash.Proof.azr ℝ q6 q302)
   have q304 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q295 q297 q293 q299 q303
   have q305 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q304)
   have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4000, 0⟩) (⟨0, 4000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q301) (@Eq.refl Bool true)
   have q307 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4000, 0⟩) (⟨8000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q298) (@Eq.refl Bool true)
   let q308 := RankCircuits.Cash.Proof.leaf ⟨0, 4000, 0⟩ q301
   let q309 := RankCircuits.Cash.Proof.leaf ⟨8000, 0, 0⟩ q298
   have q310 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q306 q307 (@RankCircuits.Cash.Proof.aj ℝ q6 q308 q309)
   have q311 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q286 q291) (RankCircuits.Cash.Proof.heqMul _ _ _ q305 q310) (@RankCircuits.Cash.Proof.right0 ℝ _ q308 q309 _ _ _
     (@RankCircuits.Cash.Proof.left0 ℝ _ q289 _ q308 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q289 q308) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q309))
   have q312 := RankCircuits.Cash.Proof.preB q187 _ _ _ 15625 15625 q7
   have q313 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q312 rfl
   let q314 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q187 15625 RankCircuits.Cash.Proof.eps)
   have q315 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q314
   let q316 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q314) 1 RankCircuits.Cash.Proof.eps
   have q317 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q316 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q318 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q316 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q319 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q280)
   have q320 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q318 q319
   have q321 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q315 q279 q313 q317 q320
   have q322 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q321)
   have q323 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128000, 0⟩) (⟨0, 128000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q280) rfl
   have q324 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 128000, 0⟩) (⟨256000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q316) (@Eq.refl Bool true)
   let q325 := RankCircuits.Cash.Proof.leaf ⟨256000, 0, 0⟩ q316
   have q326 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 128000, 0⟩ q280) q325
   have q327 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q323 q324 q326
   have q328 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q280 (⟨128000, 0, 0⟩) (⟨0, 128000, 0⟩) rfl
   let q329 := RankCircuits.Cash.Proof.node q289 q308
   have q330 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q328 (@RankCircuits.Cash.Proof.azr ℝ q6 q329)
   have q331 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q330 (@RankCircuits.Cash.Proof.aj ℝ q6 q329 q309)
   have q332 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q329 q309) q325
   have q333 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q331 q332
   have q334 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q311 (RankCircuits.Cash.Proof.heqMul _ _ _ q322 q327) q333
   let q335 := RankCircuits.Cash.Proof.node q249 q273
   let q336 := RankCircuits.Cash.Proof.node q335 q329
   have q337 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q335 q329) (@RankCircuits.Cash.Proof.aj ℝ q6 q336 q309)
   let q338 := RankCircuits.Cash.Proof.node q336 q309
   let q339 := RankCircuits.Cash.Proof.node q274 q325
   have q340 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q337 (@RankCircuits.Cash.Proof.aj ℝ q6 q274 q325) (@RankCircuits.Cash.Proof.aj ℝ q6 q338 q339)
   have q341 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q338 q339) q250
   have q342 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q340 q341
   have q343 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q276 q334 q342
   have q344 := RankCircuits.Cash.Proof.preB q187 _ _ _ 122 122 q7
   have q345 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q344 rfl
   let q346 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q187 122 RankCircuits.Cash.Proof.eps)
   have q347 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q346
   let q348 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q187 244 RankCircuits.Cash.Proof.eps)
   have q349 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q348
   let q350 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q346) 1 RankCircuits.Cash.Proof.eps
   have q351 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q350 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q352 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q350 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q353 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q348) 1 RankCircuits.Cash.Proof.eps
   let q354 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q353
   have q355 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q352 (@RankCircuits.Cash.Proof.azr ℝ q6 q354)
   have q356 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q347 q349 q345 q351 q355
   have q357 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q356)
   have q358 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16384000, 0⟩) (⟨0, 16384000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q353) (@Eq.refl Bool true)
   have q359 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 16384000, 0⟩) (⟨32768000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q350) (@Eq.refl Bool true)
   let q360 := RankCircuits.Cash.Proof.leaf ⟨0, 16384000, 0⟩ q353
   let q361 := RankCircuits.Cash.Proof.leaf ⟨32768000, 0, 0⟩ q350
   have q362 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q358 q359 (@RankCircuits.Cash.Proof.aj ℝ q6 q360 q361)
   have q363 := RankCircuits.Cash.Proof.preB q187 _ _ _ 250000 250000 q7
   have q364 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q363 rfl
   let q365 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q187 250000 RankCircuits.Cash.Proof.eps)
   have q366 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q365
   let q367 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q365) 1 RankCircuits.Cash.Proof.eps
   have q368 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q367 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q369 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q367 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q370 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q298)
   have q371 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q369 q370
   have q372 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q366 q295 q364 q368 q371
   have q373 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q372)
   have q374 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8000, 0⟩) (⟨0, 8000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q298) rfl
   have q375 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8000, 0⟩) (⟨16000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q367) (@Eq.refl Bool true)
   let q376 := RankCircuits.Cash.Proof.leaf ⟨0, 8000, 0⟩ q298
   let q377 := RankCircuits.Cash.Proof.leaf ⟨16000, 0, 0⟩ q367
   have q378 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q374 q375 (@RankCircuits.Cash.Proof.aj ℝ q6 q376 q377)
   have q379 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q96
   have q380 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q94
   let q381 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q96) 1 RankCircuits.Cash.Proof.eps
   have q382 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q381 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q383 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q381 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q384 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q94) 1 RankCircuits.Cash.Proof.eps
   let q385 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q384
   have q386 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q383 (@RankCircuits.Cash.Proof.azl ℝ q6 q385)
   have q387 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q379 q380 q32 q382 q386
   have q388 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q384 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q389 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q383 q388 q60
   have q390 := RankCircuits.Cash.L.negD _ _ 4 q389 (RankCircuits.Cash.L.packD _ _ q387)
   have q391 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q381) (@Eq.refl Bool true)
   have q392 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q384) rfl
   let q393 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q381
   let q394 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q384
   have q395 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q391 q392 (@RankCircuits.Cash.Proof.aj ℝ q6 q393 q394)
   have q396 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q54 q395 q390
   have q397 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q393 q394) RankCircuits.Cash.Proof.Kind.eq q396
   have q398 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q381) rfl
   have q399 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q384) rfl
   let q400 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q384
   have q401 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q381) q400
   have q402 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q398 q399 q401
   have q403 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q373 q378) (RankCircuits.Cash.Proof.heqMul _ _ _ q397 q402) (@RankCircuits.Cash.Proof.left0 ℝ _ q376 q377 _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ _ q400 q376 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q376 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q400)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q377))
   have q404 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q98
   let q405 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q98) 1 RankCircuits.Cash.Proof.eps
   have q406 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q405 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q407 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q405 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q408 := @RankCircuits.Cash.Proof.left1 ℝ _ q393 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q405) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q405) RankCircuits.Cash.Proof.z q393 q407 (@RankCircuits.Cash.Proof.azr ℝ q6 q393)
   have q409 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q404 q379 q30 q406 q408
   have q410 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q409)
   have q411 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q381) rfl
   have q412 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q405) (@Eq.refl Bool true)
   let q413 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q405
   have q414 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q381) q413
   have q415 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q411 q412 q414
   have q416 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q381 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
   have q417 := @RankCircuits.Cash.Proof.left1 ℝ _ q376 (RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q381) (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q381) RankCircuits.Cash.Proof.z q376 q416 (@RankCircuits.Cash.Proof.azr ℝ q6 q376)
   have q418 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q417 (@RankCircuits.Cash.Proof.aj ℝ q6 q376 q413)
   let q419 := RankCircuits.Cash.Proof.node q376 q413
   have q420 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q418 (@RankCircuits.Cash.Proof.aj ℝ q6 q419 q400)
   have q421 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q419 q400) q377
   have q422 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q420 q421
   have q423 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q403 (RankCircuits.Cash.Proof.heqMul _ _ _ q410 q415) q422
   let q425 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q187 1953 RankCircuits.Cash.Proof.eps)
   let q426 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q425) 1 RankCircuits.Cash.Proof.eps
   let q427 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q426
   let q428 := RankCircuits.Cash.Proof.pre q187 1 RankCircuits.Cash.Proof.eps
   let q429 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q428
   let q430 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q429) 1 RankCircuits.Cash.Proof.eps
   let q431 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q430
   let q432 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q187 1952 RankCircuits.Cash.Proof.eps)
   let q433 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q432) 1 RankCircuits.Cash.Proof.eps
   let q434 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q427 q431) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q433)
   have q435 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q432
   have q436 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q429
   have q437 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q425
   have q438 := RankCircuits.Cash.Proof.preB q187 _ _ _ 1952 1 q7
   have q439 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q438 rfl
   let q440 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q433
   let q441 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q430
   have q442 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q430 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q443 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q442 (@RankCircuits.Cash.Proof.azr ℝ q6 q427)
   have q444 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q433 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q445 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q443 q444 (@RankCircuits.Cash.Proof.azr ℝ q6 q427)
   have q446 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q435 q436 q437 q439 (@RankCircuits.Cash.Proof.ajs ℝ q6 q440 q441) q445
   have q449 := RankCircuits.Cash.Proof.preB q187 _ _ _ 976 976 q7
   have q450 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q449 rfl
   have q453 := RankCircuits.Cash.Proof.preB q187 _ _ _ 244 244 q7
   have q454 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q453 rfl
   have q457 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q187 _ _ _ 61 61 q7) rfl
   let q459 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q187 61 RankCircuits.Cash.Proof.eps)
   have q460 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q187 _ _ _ 60 1 q7) rfl
   let q462 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q187 60 RankCircuits.Cash.Proof.eps)
   have q463 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q187 _ _ _ 30 30 q7) rfl
   have q466 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q187 _ _ _ 14 1 q7) rfl
   let q468 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q187 14 RankCircuits.Cash.Proof.eps)
   have q469 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q187 _ _ _ 7 7 q7) rfl
   let q471 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q187 7 RankCircuits.Cash.Proof.eps)
   have q472 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q187 _ _ _ 6 1 q7) rfl
   let q474 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q187 6 RankCircuits.Cash.Proof.eps)
   have q475 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q187 _ _ _ 3 3 q7) rfl
   let q477 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q187 3 RankCircuits.Cash.Proof.eps)
   have q478 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q187 _ _ _ 2 1 q7) rfl
   let q480 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q187 2 RankCircuits.Cash.Proof.eps)
   have q481 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q187 _ _ _ 1 1 q7) rfl
   have q482 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q60
   have q483 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q187) q482 (@RankCircuits.Cash.Proof.azr ℝ q6 q429)
   have q484 := And.right (And.right (And.right (And.right (eps_small e))))
   have q485 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q483 q484
   have q487 := fun (q479 : RankCircuits.Cash.L.D q480 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q481 1 1 _ (RankCircuits.Cash.L.packD _ _ q485) (RankCircuits.Cash.L.packD _ _ q485) q479 rfl
   have q489 := fun (q476 : RankCircuits.Cash.L.D q477 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q478 _ 1 _ (RankCircuits.Cash.L.refute _ _ q487) (RankCircuits.Cash.L.packD _ _ q485) q476 rfl
   have q491 := fun (q473 : RankCircuits.Cash.L.D q474 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q475 _ _ _ (RankCircuits.Cash.L.refute _ _ q489) (RankCircuits.Cash.L.refute _ _ q489) q473 rfl
   have q493 := fun (q470 : RankCircuits.Cash.L.D q471 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q472 _ 1 _ (RankCircuits.Cash.L.refute _ _ q491) (RankCircuits.Cash.L.packD _ _ q485) q470 rfl
   have q495 := fun (q467 : RankCircuits.Cash.L.D q468 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q469 _ _ _ (RankCircuits.Cash.L.refute _ _ q493) (RankCircuits.Cash.L.refute _ _ q493) q467 rfl
   have q497 := fun (q465 : RankCircuits.Cash.L.D q235 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q466 _ 1 _ (RankCircuits.Cash.L.refute _ _ q495) (RankCircuits.Cash.L.packD _ _ q485) q465 rfl
   have q499 := fun (q464 : RankCircuits.Cash.L.D q237 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q234 _ _ _ (RankCircuits.Cash.L.refute _ _ q497) (RankCircuits.Cash.L.refute _ _ q497) q464 rfl
   have q501 := fun (q461 : RankCircuits.Cash.L.D q462 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q463 _ _ _ (RankCircuits.Cash.L.refute _ _ q499) (RankCircuits.Cash.L.refute _ _ q499) q461 rfl
   have q503 := fun (q458 : RankCircuits.Cash.L.D q459 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q460 _ 1 _ (RankCircuits.Cash.L.refute _ _ q501) (RankCircuits.Cash.L.packD _ _ q485) q458 rfl
   have q505 := fun (q456 : RankCircuits.Cash.L.D q346 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q457 _ _ _ (RankCircuits.Cash.L.refute _ _ q503) (RankCircuits.Cash.L.refute _ _ q503) q456 rfl
   have q507 := fun (q455 : RankCircuits.Cash.L.D q348 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q345 _ _ _ (RankCircuits.Cash.L.refute _ _ q505) (RankCircuits.Cash.L.refute _ _ q505) q455 rfl
   have q509 := fun (q452 : RankCircuits.Cash.L.D q190 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q454 _ _ _ (RankCircuits.Cash.L.refute _ _ q507) (RankCircuits.Cash.L.refute _ _ q507) q452 rfl
   have q511 := fun (q451 : RankCircuits.Cash.L.D q192 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q189 _ _ _ (RankCircuits.Cash.L.refute _ _ q509) (RankCircuits.Cash.L.refute _ _ q509) q451 rfl
   have q513 := fun (q448 : RankCircuits.Cash.L.D q432 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q450 _ _ _ (RankCircuits.Cash.L.refute _ _ q511) (RankCircuits.Cash.L.refute _ _ q511) q448 rfl
   have q515 := fun (q447 : RankCircuits.Cash.L.D q425 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q439 _ 1 _ (RankCircuits.Cash.L.refute _ _ q513) (RankCircuits.Cash.L.packD _ _ q485) q447 rfl
   have q516 := @RankCircuits.Cash.L.weaken ℝ _ q425 1 3 rfl (RankCircuits.Cash.L.refute _ _ q515)
   have q518 := fun (q424 : RankCircuits.Cash.L.D q434 3) => RankCircuits.Cash.L.orClash _ _ _ _ q446 q516 q424
   have q519 := @RankCircuits.Cash.L.unpackD ℝ q6 q434 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q518)
   have q520 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2048000, 0⟩) (⟨2048000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q433) rfl
   have q521 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048000, 0⟩) (⟨0, 2048000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q426) (@Eq.refl Bool true)
   have q522 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2048000, 0⟩) (⟨2048000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q430) rfl
   let q523 := RankCircuits.Cash.Proof.leaf ⟨0, 2048000, 0⟩ q426
   let q524 := RankCircuits.Cash.Proof.leaf ⟨2048000, 0, 0⟩ q430
   have q525 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q521 q522 (@RankCircuits.Cash.Proof.aj ℝ q6 q523 q524)
   let q526 := RankCircuits.Cash.Proof.leaf ⟨2048000, 0, 0⟩ q433
   have q527 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q523 q524) q526
   have q528 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q525 q520 q527
   have q529 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q423 (RankCircuits.Cash.Proof.heqMul _ _ _ q519 q528) (@RankCircuits.Cash.Proof.both ℝ _ _ q377 _ q526 _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ q419 q400 q523 q524 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q419 q523) (@RankCircuits.Cash.Proof.ajs ℝ _ q400 q524) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q377 q526)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q530 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q357 q362) q529 (@RankCircuits.Cash.Proof.both ℝ _ q360 q361 _ _ _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ q360 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q360 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.right1 ℝ _ q377 q526 q361 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q361 q526)
     (@RankCircuits.Cash.Proof.aj ℝ _ q377 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q531 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q298 (⟨8000, 0, 0⟩) (⟨0, 8000, 0⟩) rfl
   have q532 := @RankCircuits.Cash.Proof.right0 ℝ _ q376 q413 q309 RankCircuits.Cash.Proof.z q413 q531 (@RankCircuits.Cash.Proof.azl ℝ q6 q413)
   let q533 := RankCircuits.Cash.Proof.node q413 q523
   have q534 := @RankCircuits.Cash.Proof.right0 ℝ _ q419 q523 q309 q413 q533 q532 (@RankCircuits.Cash.Proof.aj ℝ q6 q413 q523)
   have q535 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q534 (@RankCircuits.Cash.Proof.aj ℝ q6 q360 q533)
   let q536 := RankCircuits.Cash.Proof.node q360 q533
   have q537 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q535 (@RankCircuits.Cash.Proof.aj ℝ q6 q336 q536)
   let q538 := RankCircuits.Cash.Proof.node q524 q400
   let q539 := RankCircuits.Cash.Proof.node q336 q536
   let q540 := RankCircuits.Cash.Proof.node q538 q339
   have q541 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q537 (@RankCircuits.Cash.Proof.ajs ℝ q6 q339 q538) (@RankCircuits.Cash.Proof.aj ℝ q6 q539 q540)
   let q542 := RankCircuits.Cash.Proof.node q377 q250
   let q543 := RankCircuits.Cash.Proof.node q526 q361
   have q544 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q250 q377) (@RankCircuits.Cash.Proof.aj ℝ q6 q542 q543)
   have q545 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q539 q540) (RankCircuits.Cash.Proof.node q542 q543)
   have q546 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q541 q544 q545
   have q547 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q343 q530 q546
   have q548 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q213 (⟨64000, 0, 0⟩) (⟨0, 64000, 0⟩) rfl
   have q549 := @RankCircuits.Cash.Proof.right0 ℝ _ q289 q308 q224 RankCircuits.Cash.Proof.z q308 q548 (@RankCircuits.Cash.Proof.azl ℝ q6 q308)
   let q550 := RankCircuits.Cash.Proof.node q335 q308
   have q551 := @RankCircuits.Cash.Proof.right1 ℝ _ q335 q329 q224 q308 q550 q549 (@RankCircuits.Cash.Proof.aj ℝ q6 q335 q308)
   have q552 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q551 (@RankCircuits.Cash.Proof.aj ℝ q6 q550 q536)
   let q553 := RankCircuits.Cash.Proof.node q550 q536
   have q554 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q552 (@RankCircuits.Cash.Proof.aj ℝ q6 q227 q553)
   let q555 := RankCircuits.Cash.Proof.node q400 q205
   have q556 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q205 q400) (@RankCircuits.Cash.Proof.aj ℝ q6 q524 q555)
   let q557 := RankCircuits.Cash.Proof.node q524 q555
   have q558 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q556 (@RankCircuits.Cash.Proof.aj ℝ q6 q557 q339)
   let q559 := RankCircuits.Cash.Proof.node q227 q553
   let q560 := RankCircuits.Cash.Proof.node q557 q339
   have q561 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q554 q558 (@RankCircuits.Cash.Proof.aj ℝ q6 q559 q560)
   have q562 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 98681423204496000000000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q542
   let q563 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 98681423204496000000000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q542
   have q564 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q562 (@RankCircuits.Cash.Proof.aj ℝ q6 q563 q543)
   have q565 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q559 q560) (RankCircuits.Cash.Proof.node q563 q543)
   have q566 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q561 q564 q565
   have q567 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q233 q547 q566
   let q569 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q477) 1 RankCircuits.Cash.Proof.eps
   let q570 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q569
   let q571 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q480) 1 RankCircuits.Cash.Proof.eps
   let q572 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q570 q431) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q571)
   have q573 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q480
   have q574 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q477
   let q575 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q571
   have q576 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q442 (@RankCircuits.Cash.Proof.azr ℝ q6 q570)
   have q577 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q571 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q578 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q576 q577 (@RankCircuits.Cash.Proof.azr ℝ q6 q570)
   have q579 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q573 q436 q574 q478 (@RankCircuits.Cash.Proof.ajs ℝ q6 q575 q441) q578
   have q580 := @RankCircuits.Cash.L.weaken ℝ _ q477 1 3 rfl (RankCircuits.Cash.L.refute _ _ q489)
   have q582 := fun (q568 : RankCircuits.Cash.L.D q572 3) => RankCircuits.Cash.L.orClash _ _ _ _ q579 q580 q568
   have q583 := @RankCircuits.Cash.L.unpackD ℝ q6 q572 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q582)
   have q584 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1048576000, 0⟩) (⟨1048576000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q571) rfl
   have q585 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1048576000, 0⟩) (⟨0, 1048576000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q569) (@Eq.refl Bool true)
   have q586 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1048576000, 0⟩) (⟨1048576000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q430) rfl
   let q587 := RankCircuits.Cash.Proof.leaf ⟨0, 1048576000, 0⟩ q569
   let q588 := RankCircuits.Cash.Proof.leaf ⟨1048576000, 0, 0⟩ q430
   have q589 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q585 q586 (@RankCircuits.Cash.Proof.aj ℝ q6 q587 q588)
   let q590 := RankCircuits.Cash.Proof.leaf ⟨1048576000, 0, 0⟩ q571
   have q591 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q587 q588) q590
   have q592 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q589 q584 q591
   let q594 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q118) 1 RankCircuits.Cash.Proof.eps
   let q595 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q594
   let q596 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q116) 1 RankCircuits.Cash.Proof.eps
   let q597 := RankCircuits.Cash.Proof.pre (Real.log q4) 1 RankCircuits.Cash.Proof.eps
   let q598 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q597
   let q599 := RankCircuits.Cash.Proof.node q595 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q596) q598)
   have q600 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q118
   have q601 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q116
   have q602 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Real.log q4)
   have q603 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q602
   have q604 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q594 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q605 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q597 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q606 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q596
   have q607 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q605 (@RankCircuits.Cash.Proof.azr ℝ q6 q606)
   have q608 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q604 q607 (@RankCircuits.Cash.Proof.azl ℝ q6 q606)
   have q609 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q600 q603 q601 q10 (@RankCircuits.Cash.Proof.aj ℝ q6 q595 q598) q608
   have q610 := @RankCircuits.Cash.L.weaken ℝ _ q116 1 3 rfl (RankCircuits.Cash.L.refute _ _ q140)
   have q611 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q594 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q612 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q596 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q613 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q597 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q614 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q597
   have q615 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q596) q598 q606 q614 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q612 q613 q60
   have q616 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q611 q615 q60
   have q618 := fun (q593 : RankCircuits.Cash.L.D q599 3) => RankCircuits.Cash.L.orClash _ _ _ _ q609 q610 (RankCircuits.Cash.L.negD _ _ _ q616 q593)
   have q619 := @RankCircuits.Cash.L.unpackD ℝ q6 q599 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q618)
   have q620 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q594) (@Eq.refl Bool true)
   have q621 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q596) (@Eq.refl Bool true)
   have q622 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q597) (@Eq.refl Bool true)
   let q623 := RankCircuits.Cash.Proof.leaf ⟨1024, 0, 0⟩ q596
   let q624 := RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ q597
   have q625 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q621 q622 (@RankCircuits.Cash.Proof.aj ℝ q6 q623 q624)
   let q626 := RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ q594
   have q627 := @RankCircuits.Cash.Proof.aj ℝ q6 q626 (RankCircuits.Cash.Proof.node q623 q624)
   have q628 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q620 q625 q627
   have q629 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q583 q592) (RankCircuits.Cash.Proof.heqMul _ _ _ q619 q628) (@RankCircuits.Cash.Proof.both ℝ _ _ q590 q626 _ _ _ _
     (@RankCircuits.Cash.Proof.left0 ℝ _ q587 q588 q626 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q587 q626) (@RankCircuits.Cash.Proof.aj ℝ _ _ q588)) (@RankCircuits.Cash.Proof.right1 ℝ _ q623 q624 q590 _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q590 q624) (@RankCircuits.Cash.Proof.aj ℝ _ q623 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q631 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨8, 0, 0⟩) rfl
   have q632 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q7 rfl
   have q633 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩)
     (⟨6, 0, 0⟩) rfl
   have q634 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl
   have q635 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q7 rfl
   have q636 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨3, 0, 0⟩) rfl
   have q637 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q7 rfl
   have q638 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨2, 0, 0⟩) rfl
   have q639 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q171 q171 q75 q75 q637 q638
   have q640 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q639 q171 q634 q75 q635 q636
   have q641 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q640 q640 q631 q631 q632 q633
   have q642 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q643 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨64, 0, 0⟩) rfl
   have q644 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨15625, 0, 0⟩) rfl
   have q645 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q7 rfl
   have q646 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q641 q642 q643 q644 q645 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q647 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 999999⟩) rfl
   have q648 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1000000, 0, 0⟩) rfl
   have q649 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
   have q650 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
   have q651 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q652 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q650 q651 q60
   have q653 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q85 q646 q647 q648 q649 q652
   have q654 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
   have q655 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q429 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q429 q654
     (@RankCircuits.Cash.Proof.azl ℝ q6 q429)
   have q656 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q7 rfl
   have q657 := RankCircuits.Cash.L.posScaleD _ _ _ _ q647 q656 q169
   have q658 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
   have q659 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q7 rfl
   have q660 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 1000000) q659
   have q661 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q660 q656
   have q662 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 1 1000000) q661
   have q663 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q428 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q664 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q187) q663
   have q665 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q428)
   have q666 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q662 q664 q665
   have q667 := And.left (And.right (And.right (And.right (eps_small e))))
   have q668 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q666 q667
   have q669 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q428) rfl
   have q670 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q649 q669 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q671 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q648 q670 (RankCircuits.Cash.L.packD _ _ q668)
   have q672 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q428 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
   have q673 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q80 q672 q60
   have q674 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q7 rfl
   have q675 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q428) rfl
   have q676 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q429
   have q677 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q674 q675 q676
   have q678 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q647 q677 (RankCircuits.Cash.L.negD _ _ _ q673 q671)
   have q679 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
   have q680 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q681 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q679 q680 q60
   have q682 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q681 (@RankCircuits.Cash.Proof.azr ℝ q6 q441)
   have q684 := fun (q630 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q441 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q436 q653 q655 q682 1 _ _ _ (RankCircuits.Cash.L.packD _ _ q485) q657 q678 q630 (@Eq.refl Bool true)
   have q685 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q430 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q686 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q685 q681 q60
   have q687 := RankCircuits.Cash.L.negD _ _ _ q686 (RankCircuits.Cash.L.refute _ _ q684)
   have q688 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q431 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) RankCircuits.Cash.Proof.Kind.ge q687
   have q689 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨4000000000, 0, 0⟩) rfl
   have q690 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4000000000, 0, 0⟩) (⟨0, 4000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q430) rfl
   have q691 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨4000000000, 0, 0⟩) (⟨0, 24000000000, 0⟩) q177 rfl
   have q692 := @RankCircuits.Cash.Proof.epsR ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q693 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4000000000, 0, 0⟩) (⟨0, 4000000000, 0⟩) q692 (@Eq.refl Bool true)
   have q694 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 24000000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 4000000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q695 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q691 q693 q694
   let q696 := RankCircuits.Cash.Proof.leaf ⟨0, 4000000000, 0⟩ q430
   have q697 := @RankCircuits.Cash.Proof.aj ℝ q6 q696 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 24000000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 4000000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have q698 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q690 q695 q697
   have q699 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q688 q689 q698
   have q700 := RankCircuits.Cash.Proof.preB q187 _ _ _ 7812 7812 q7
   have q701 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q700 rfl
   let q702 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q187 7812 RankCircuits.Cash.Proof.eps)
   have q703 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q702
   let q704 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q187 15624 RankCircuits.Cash.Proof.eps)
   have q705 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q704
   let q706 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q702) 1 RankCircuits.Cash.Proof.eps
   have q707 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q706 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q708 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q706 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q709 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q704) 1 RankCircuits.Cash.Proof.eps
   let q710 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q709
   have q711 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q708 (@RankCircuits.Cash.Proof.azr ℝ q6 q710)
   have q712 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q703 q705 q701 q707 q711
   have q713 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q712)
   have q714 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256000, 0⟩) (⟨0, 256000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q709) (@Eq.refl Bool true)
   have q715 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 256000, 0⟩) (⟨512000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q706) (@Eq.refl Bool true)
   let q716 := RankCircuits.Cash.Proof.leaf ⟨0, 256000, 0⟩ q709
   let q717 := RankCircuits.Cash.Proof.leaf ⟨512000, 0, 0⟩ q706
   have q718 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q714 q715 (@RankCircuits.Cash.Proof.aj ℝ q6 q716 q717)
   have q719 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q699 (RankCircuits.Cash.Proof.heqMul _ _ _ q713 q718) (@RankCircuits.Cash.Proof.left0 ℝ _ q696 _ _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ q716 q717 q696 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q696 q716) (@RankCircuits.Cash.Proof.aj ℝ _ _ q717)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q720 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q3))
   have q721 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Real.log q3)
   let q722 := RankCircuits.Cash.Proof.pre (Real.log q3) 1 RankCircuits.Cash.Proof.eps
   have q723 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q722 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q724 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q722
   have q725 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q721 q723) (RankCircuits.Cash.Proof.normNeg _ _ _ q602 q613) (@RankCircuits.Cash.Proof.aj ℝ q6 q724 q614)
   have q726 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q725 q720
   have q727 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q722 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q728 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q727 q605 q60
   have q729 := RankCircuits.Cash.L.negD _ _ 4 q728 (RankCircuits.Cash.L.packD _ _ q726)
   have q730 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q722) q598) RankCircuits.Cash.Proof.Kind.eq q729
   have q731 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4000, 0, 0⟩) (⟨4000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q722) rfl
   have q732 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4000, 0, 0⟩) (⟨4000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q597) rfl
   let q733 := RankCircuits.Cash.Proof.leaf ⟨4000, 0, 0⟩ q722
   let q734 := RankCircuits.Cash.Proof.leaf ⟨4000, 0, 0⟩ q597
   have q735 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q731 q732 (@RankCircuits.Cash.Proof.aj ℝ q6 q733 q734)
   have q736 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q92
   have q737 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q384 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q738 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q384 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q739 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q92) 1 RankCircuits.Cash.Proof.eps
   let q740 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q739
   have q741 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q738 (@RankCircuits.Cash.Proof.azl ℝ q6 q740)
   have q742 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q380 q736 q34 q737 q741
   have q743 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q739 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q744 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q738 q743 q60
   have q745 := RankCircuits.Cash.L.negD _ _ 4 q744 (RankCircuits.Cash.L.packD _ _ q742)
   have q746 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q384) rfl
   have q747 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q739) rfl
   have q748 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q746 q747 (@RankCircuits.Cash.Proof.aj ℝ _ q385 _)
   have q749 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q54 q748 q745
   have q750 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q385 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q739)) RankCircuits.Cash.Proof.Kind.eq q749
   have q751 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q384) rfl
   have q752 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q739) rfl
   have q753 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q751 q752 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q754 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q730 q735) (RankCircuits.Cash.Proof.heqMul _ _ _ q750 q753) (@RankCircuits.Cash.Proof.both ℝ _ q733 q734 _ _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q733 _) (@RankCircuits.Cash.Proof.ajs ℝ _ q734 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q755 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q353 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q756 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q353 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q757 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q194)
   have q758 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q756 q757
   have q759 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q349 q191 q454 q755 q758
   have q760 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q194 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q761 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q353) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q194) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q353) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q194) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q756 q760 q60
   have q762 := RankCircuits.Cash.L.negD _ _ 4 q761 (RankCircuits.Cash.L.packD _ _ q759)
   have q763 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q353) rfl
   have q764 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q194) rfl
   let q765 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q194
   have q766 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q763 q764 (@RankCircuits.Cash.Proof.aj ℝ q6 q354 q765)
   have q767 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q54 q766 q762
   have q768 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q354 q765) RankCircuits.Cash.Proof.Kind.eq q767
   have q769 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16384000, 0, 0⟩) (⟨16384000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q353) rfl
   have q770 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨16384000, 0, 0⟩) (⟨0, 8192000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q194) rfl
   let q771 := RankCircuits.Cash.Proof.leaf ⟨16384000, 0, 0⟩ q353
   let q772 := RankCircuits.Cash.Proof.leaf ⟨0, 8192000, 0⟩ q194
   have q773 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q769 q770 (@RankCircuits.Cash.Proof.aj ℝ q6 q771 q772)
   have q774 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q754 (RankCircuits.Cash.Proof.heqMul _ _ _ q768 q773) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q771 q772 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q772) (@RankCircuits.Cash.Proof.aj ℝ _ q771 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q775 := RankCircuits.Cash.Proof.node q696 q716
   let q776 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q384
   let q777 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q733 q776) q772
   let q778 := RankCircuits.Cash.Proof.node q775 q777
   have q779 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q775 q777) (@RankCircuits.Cash.Proof.aj ℝ q6 q778 q717)
   let q780 := RankCircuits.Cash.Proof.node q778 q717
   have q781 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q779 (@RankCircuits.Cash.Proof.aj ℝ q6 q771 q780)
   let q782 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q739
   have q783 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 24000000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 4000000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q782
   let q784 := RankCircuits.Cash.Proof.node q782 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 24000000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 4000000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have q785 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q783 (@RankCircuits.Cash.Proof.aj ℝ q6 q784 q734)
   have q786 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q771 q780) (RankCircuits.Cash.Proof.node q784 q734)
   have q787 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q781 q785 q786
   have q788 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q719 q774 q787
   have q789 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q430 (⟨1048576000, 0, 0⟩) (⟨0, 4000000000, 0⟩) (⟨0, 2951424000, 0⟩) rfl
   let q790 := RankCircuits.Cash.Proof.leaf ⟨0, 2951424000, 0⟩ q430
   have q791 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q789 (@RankCircuits.Cash.Proof.aj ℝ q6 q790 q716)
   let q792 := RankCircuits.Cash.Proof.node q790 q716
   have q793 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q791 (@RankCircuits.Cash.Proof.aj ℝ q6 q792 q777)
   let q794 := RankCircuits.Cash.Proof.node q587 q626
   let q795 := RankCircuits.Cash.Proof.node q792 q777
   have q796 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q793 (@RankCircuits.Cash.Proof.aj ℝ q6 q794 q795)
   let q797 := RankCircuits.Cash.Proof.node q794 q795
   have q798 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q796 (@RankCircuits.Cash.Proof.aj ℝ q6 q797 q717)
   let q799 := RankCircuits.Cash.Proof.node q797 q717
   have q800 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q798 (@RankCircuits.Cash.Proof.aj ℝ q6 q771 q799)
   let q801 := RankCircuits.Cash.Proof.node q623 q782
   have q802 := @RankCircuits.Cash.Proof.aj ℝ q6 q801 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 24000000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 4000000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have q803 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q623 q782) q802
   have q804 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q597 (⟨0, 1024, 0⟩) (⟨4000, 0, 0⟩) (⟨2976, 0, 0⟩) rfl
   let q805 := RankCircuits.Cash.Proof.leaf ⟨2976, 0, 0⟩ q597
   have q806 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q804 (@RankCircuits.Cash.Proof.aj ℝ q6 q805 q590)
   let q807 := RankCircuits.Cash.Proof.node q801 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 24000000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 4000000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   let q808 := RankCircuits.Cash.Proof.node q805 q590
   have q809 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q803 q806 (@RankCircuits.Cash.Proof.aj ℝ q6 q807 q808)
   let q810 := RankCircuits.Cash.Proof.node q807 q808
   have q811 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q771 q799) q810
   have q812 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q800 q809 q811
   have q813 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q629 q788 q812
   have q814 := RankCircuits.Cash.Proof.preB q187 _ _ _ 1953 1953 q7
   have q815 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q814 rfl
   have q816 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q426 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q817 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q187 3906 RankCircuits.Cash.Proof.eps)
   have q818 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q817
   have q819 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q426 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q820 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q817) 1 RankCircuits.Cash.Proof.eps
   let q821 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q820
   have q822 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q819 (@RankCircuits.Cash.Proof.azl ℝ q6 q821)
   have q823 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q437 q818 q815 q816 q822
   have q824 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q820 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q825 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q819 q824 q60
   have q826 := RankCircuits.Cash.L.negD _ _ 4 q825 (RankCircuits.Cash.L.packD _ _ q823)
   have q827 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q426) rfl
   have q828 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q820) rfl
   let q829 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q820
   have q830 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q827 q828 (@RankCircuits.Cash.Proof.aj ℝ q6 q427 q829)
   have q831 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q54 q830 q826
   have q832 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q427 q829) RankCircuits.Cash.Proof.Kind.eq q831
   have q833 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2048000, 0, 0⟩) (⟨2048000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q426) rfl
   have q834 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2048000, 0, 0⟩) (⟨0, 1024000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q820) rfl
   let q835 := RankCircuits.Cash.Proof.leaf ⟨2048000, 0, 0⟩ q426
   let q836 := RankCircuits.Cash.Proof.leaf ⟨0, 1024000, 0⟩ q820
   have q837 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q833 q834 (@RankCircuits.Cash.Proof.aj ℝ q6 q835 q836)
   let q838 := RankCircuits.Cash.Proof.node q797 q836
   have q839 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q797 q836) (@RankCircuits.Cash.Proof.aj ℝ q6 q838 q717)
   let q840 := RankCircuits.Cash.Proof.node q771 q835
   let q841 := RankCircuits.Cash.Proof.node q838 q717
   have q842 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q771 q835) q839 (@RankCircuits.Cash.Proof.aj ℝ q6 q840 q841)
   have q843 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q840 q841) q810
   have q844 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q842 q843
   have q845 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q813 (RankCircuits.Cash.Proof.heqMul _ _ _ q832 q837) q844
   let q847 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q471) 1 RankCircuits.Cash.Proof.eps
   let q848 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q474) 1 RankCircuits.Cash.Proof.eps
   let q849 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q848
   let q850 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q441 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q847)) q849
   have q851 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q474
   have q852 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q471
   have q853 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q848 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q854 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q847
   have q855 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q442 (@RankCircuits.Cash.Proof.azl ℝ q6 q854)
   have q856 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q855 q853 (@RankCircuits.Cash.Proof.azr ℝ q6 q854)
   have q857 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q851 q436 q852 q472 (@RankCircuits.Cash.Proof.ajs ℝ q6 q849 q441) q856
   have q858 := @RankCircuits.Cash.L.weaken ℝ _ q471 1 3 rfl (RankCircuits.Cash.L.refute _ _ q493)
   have q859 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q848 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q860 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q847 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q861 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q685 q860 q60
   have q862 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q861 q859 q60
   have q864 := fun (q846 : RankCircuits.Cash.L.D q850 3) => RankCircuits.Cash.L.orClash _ _ _ _ q857 q858 (RankCircuits.Cash.L.negD _ _ _ q862 q846)
   have q865 := @RankCircuits.Cash.L.unpackD ℝ q6 q850 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q864)
   have q866 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨524288000, 0, 0⟩) (⟨524288000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q848) rfl
   have q867 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨524288000, 0, 0⟩) (⟨524288000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q430) rfl
   have q868 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨524288000, 0, 0⟩) (⟨0, 524288000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q847) rfl
   have q869 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q867 q868 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q870 := RankCircuits.Cash.Proof.leaf ⟨524288000, 0, 0⟩ q430
   let q871 := RankCircuits.Cash.Proof.leaf ⟨0, 524288000, 0⟩ q847
   let q872 := RankCircuits.Cash.Proof.leaf ⟨524288000, 0, 0⟩ q848
   have q873 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q870 q871) q872
   have q874 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q869 q866 q873
   let q876 := RankCircuits.Cash.Proof.node q302 q724
   have q877 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q187)
   have q878 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q877 q481
   have q879 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q878 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q187) q478
   have q880 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q879 q475
   have q881 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q880 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q187) q472
   have q882 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q881 q469
   have q883 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q882 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q187) q466
   have q884 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q883 q234
   have q885 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q884 q463
   have q886 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q885 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q187) q460
   have q887 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q886 q457
   have q888 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q887 q345
   have q889 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q888 q454
   have q890 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q889 q189
   have q891 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q890 q450
   have q892 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q891 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q187) q439
   have q893 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q892 q815
   have q894 := RankCircuits.Cash.Proof.preB q187 _ _ _ 3906 3906 q7
   have q895 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q894 rfl
   have q896 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q893 q895
   have q897 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q896 q701
   have q898 := RankCircuits.Cash.Proof.preB q187 _ _ _ 15624 1 q7
   have q899 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q898 rfl
   have q900 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q897 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q187) q899
   have q901 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q900 q313
   have q902 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q901 q278
   have q903 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q902 q209
   have q904 := RankCircuits.Cash.Proof.preB q187 _ _ _ 125000 125000 q7
   have q905 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q904 rfl
   have q906 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q903 q905
   have q907 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q906 q364
   have q908 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q907 q293
   have q909 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q908 q128 (@RankCircuits.Cash.Proof.aj ℝ _ q296 _)
   have q910 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q909 (And.left (eps_small e))
   have q911 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q721
   have q912 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q126 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q913 := @RankCircuits.Cash.Proof.left1 ℝ _ q296 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q126) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q126) RankCircuits.Cash.Proof.z q296 q912 (@RankCircuits.Cash.Proof.azr ℝ q6 q296)
   have q914 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q727 (@RankCircuits.Cash.Proof.azr ℝ q6 q302)
   have q916 := fun (q875 : RankCircuits.Cash.L.D q876 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q297 q911 q913 q914 _ 1 5 _ (@RankCircuits.Cash.L.topD ℝ q6 q296) (RankCircuits.Cash.L.packD _ _ q132)
     (RankCircuits.Cash.L.packD _ _ q910) q875 (@Eq.refl Bool true)
   have q917 := @RankCircuits.Cash.L.unpackD ℝ q6 q876 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q916)
   have q918 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨4000, 0, 0⟩) rfl
   have q919 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4000, 0, 0⟩) (⟨4000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q301) rfl
   have q920 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4000, 0, 0⟩) (⟨0, 4000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q722) rfl
   let q921 := RankCircuits.Cash.Proof.leaf ⟨4000, 0, 0⟩ q301
   let q922 := RankCircuits.Cash.Proof.leaf ⟨0, 4000, 0⟩ q722
   have q923 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q919 q920 (@RankCircuits.Cash.Proof.aj ℝ q6 q921 q922)
   have q924 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q917 q918 q923
   let q926 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q104) 1 RankCircuits.Cash.Proof.eps
   let q927 := RankCircuits.Cash.Proof.node q258 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q926) q598)
   have q928 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q104
   have q929 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q257 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q930 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q926
   have q931 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q605 (@RankCircuits.Cash.Proof.azr ℝ q6 q930)
   have q932 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q929 q931 (@RankCircuits.Cash.Proof.azl ℝ q6 q930)
   have q933 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q253 q603 q928 q22 (@RankCircuits.Cash.Proof.aj ℝ q6 q258 q598) q932
   have q934 := @RankCircuits.Cash.L.weaken ℝ _ q104 1 3 rfl (RankCircuits.Cash.L.refute _ _ q152)
   have q935 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q926 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q936 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q935 q613 q60
   have q937 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q261 q936 q60
   have q939 := fun (q925 : RankCircuits.Cash.L.D q927 3) => RankCircuits.Cash.L.orClash _ _ _ _ q933 q934 (RankCircuits.Cash.L.negD _ _ _ q937 q925)
   have q940 := @RankCircuits.Cash.L.unpackD ℝ q6 q927 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q939)
   have q941 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q257) rfl
   have q942 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q926) rfl
   have q943 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q597) rfl
   let q944 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q926
   let q945 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q597
   have q946 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q942 q943 (@RankCircuits.Cash.Proof.aj ℝ q6 q944 q945)
   let q947 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q257
   let q948 := RankCircuits.Cash.Proof.node q944 q945
   have q949 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q941 q946 (@RankCircuits.Cash.Proof.aj ℝ q6 q947 q948)
   have q950 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q924 (RankCircuits.Cash.Proof.heqMul _ _ _ q940 q949) (@RankCircuits.Cash.Proof.right0 ℝ _ q947 q948 _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ q921 q922 q947 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q922 q947) (@RankCircuits.Cash.Proof.aj ℝ _ q921 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q948))
   have q951 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q820 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q952 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q820 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q953 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q706)
   have q954 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q952 q953
   have q955 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q818 q703 q895 q951 q954
   have q956 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q706 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q957 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q820) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q706) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q820) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q706) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q952 q956 q60
   have q958 := RankCircuits.Cash.L.negD _ _ 4 q957 (RankCircuits.Cash.L.packD _ _ q955)
   have q959 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q820) rfl
   have q960 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q706) rfl
   let q961 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q706
   have q962 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q959 q960 (@RankCircuits.Cash.Proof.aj ℝ q6 q821 q961)
   have q963 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q54 q962 q958
   have q964 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q821 q961) RankCircuits.Cash.Proof.Kind.eq q963
   have q965 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024000, 0, 0⟩) (⟨1024000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q820) rfl
   have q966 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1024000, 0, 0⟩) (⟨0, 512000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q706) rfl
   let q967 := RankCircuits.Cash.Proof.leaf ⟨1024000, 0, 0⟩ q820
   let q968 := RankCircuits.Cash.Proof.leaf ⟨0, 512000, 0⟩ q706
   have q969 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q965 q966 (@RankCircuits.Cash.Proof.aj ℝ q6 q967 q968)
   let q970 := RankCircuits.Cash.Proof.node q922 q967
   let q971 := RankCircuits.Cash.Proof.node q947 q968
   have q972 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q922 q967) (@RankCircuits.Cash.Proof.aj ℝ q6 q947 q968) (@RankCircuits.Cash.Proof.aj ℝ q6 q970 q971)
   let q973 := RankCircuits.Cash.Proof.node q970 q971
   have q974 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q972 (@RankCircuits.Cash.Proof.aj ℝ q6 q921 q973)
   have q975 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q921 q973) q948
   have q976 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q974 q975
   have q977 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q950 (RankCircuits.Cash.Proof.heqMul _ _ _ q964 q969) q976
   let q978 := RankCircuits.Cash.Proof.node q870 q922
   have q979 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q870 q922) (@RankCircuits.Cash.Proof.aj ℝ q6 q978 q967)
   let q980 := RankCircuits.Cash.Proof.node q978 q967
   let q981 := RankCircuits.Cash.Proof.node q871 q971
   have q982 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q979 (@RankCircuits.Cash.Proof.aj ℝ q6 q871 q971) (@RankCircuits.Cash.Proof.aj ℝ q6 q980 q981)
   let q983 := RankCircuits.Cash.Proof.node q980 q981
   have q984 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q982 (@RankCircuits.Cash.Proof.aj ℝ q6 q921 q983)
   have q985 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q921 q983) (RankCircuits.Cash.Proof.node q872 q948)
   have q986 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q984 (@RankCircuits.Cash.Proof.aj ℝ q6 q872 q948) q985
   have q987 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q865 q874) q977 q986
   let q989 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q441 q710) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q316)
   have q990 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q709 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q991 := @RankCircuits.Cash.Proof.both ℝ _ q431 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q709) q441 q710 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q442 q990 q60
   have q992 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q316)
   have q993 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q991 q992
   have q994 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q705 q436 q315 q899 (@RankCircuits.Cash.Proof.ajs ℝ q6 q710 q441) q993
   have q1000 := fun (q998 : RankCircuits.Cash.L.D q817 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q815 _ _ _ (RankCircuits.Cash.L.refute _ _ q515) (RankCircuits.Cash.L.refute _ _ q515) q998 rfl
   have q1002 := fun (q997 : RankCircuits.Cash.L.D q702 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q895 _ _ _ (RankCircuits.Cash.L.refute _ _ q1000) (RankCircuits.Cash.L.refute _ _ q1000) q997 rfl
   have q1004 := fun (q996 : RankCircuits.Cash.L.D q704 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q701 _ _ _ (RankCircuits.Cash.L.refute _ _ q1002) (RankCircuits.Cash.L.refute _ _ q1002) q996 rfl
   have q1006 := fun (q995 : RankCircuits.Cash.L.D q314 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q899 _ 1 _ (RankCircuits.Cash.L.refute _ _ q1004) (RankCircuits.Cash.L.packD _ _ q485) q995 rfl
   have q1007 := @RankCircuits.Cash.L.weaken ℝ _ q314 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1006)
   have q1008 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q316 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1009 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q709 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1010 := @RankCircuits.Cash.Proof.both ℝ _ q441 q710 q431 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q709) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q685 q1009 q60
   have q1011 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1010 q1008 q60
   have q1013 := fun (q988 : RankCircuits.Cash.L.D q989 3) => RankCircuits.Cash.L.orClash _ _ _ _ q994 q1007 (RankCircuits.Cash.L.negD _ _ _ q1011 q988)
   have q1014 := @RankCircuits.Cash.L.unpackD ℝ q6 q989 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1013)
   have q1015 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨256000, 0, 0⟩) (⟨0, 256000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q316) rfl
   have q1016 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256000, 0, 0⟩) (⟨256000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q430) rfl
   have q1017 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256000, 0, 0⟩) (⟨256000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q709) rfl
   let q1018 := RankCircuits.Cash.Proof.leaf ⟨256000, 0, 0⟩ q430
   let q1019 := RankCircuits.Cash.Proof.leaf ⟨256000, 0, 0⟩ q709
   have q1020 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1016 q1017 (@RankCircuits.Cash.Proof.aj ℝ q6 q1018 q1019)
   let q1021 := RankCircuits.Cash.Proof.node q1018 q1019
   let q1022 := RankCircuits.Cash.Proof.leaf ⟨0, 256000, 0⟩ q316
   have q1023 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1020 q1015 (@RankCircuits.Cash.Proof.aj ℝ q6 q1021 q1022)
   let q1025 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q405
   let q1026 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q100) 1 RankCircuits.Cash.Proof.eps
   let q1027 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1025 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1026)) q614
   have q1028 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q100
   let q1029 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1026
   have q1030 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1026 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1031 := @RankCircuits.Cash.Proof.left1 ℝ _ q1025 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1026) q1029 RankCircuits.Cash.Proof.z q1025 q1030 (@RankCircuits.Cash.Proof.azr ℝ q6 q1025)
   have q1032 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1031 q605 (@RankCircuits.Cash.Proof.azr ℝ q6 q1025)
   have q1033 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1028 q603 q404 q28 (@RankCircuits.Cash.Proof.aj ℝ q6 q1029 q598) q1032
   have q1034 := @RankCircuits.Cash.L.weaken ℝ _ q98 1 3 rfl (RankCircuits.Cash.L.refute _ _ q158)
   have q1036 := fun (q1024 : RankCircuits.Cash.L.D q1027 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1033 q1034 q1024
   have q1037 := @RankCircuits.Cash.L.unpackD ℝ q6 q1027 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1036)
   have q1038 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q597) rfl
   have q1039 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q405) rfl
   have q1040 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1026) (@Eq.refl Bool true)
   let q1041 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q405
   let q1042 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q1026
   have q1043 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1039 q1040 (@RankCircuits.Cash.Proof.aj ℝ q6 q1041 q1042)
   let q1044 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q597
   have q1045 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1041 q1042) q1044
   have q1046 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1043 q1038 q1045
   let q1047 := RankCircuits.Cash.Proof.node q1022 q1042
   have q1048 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1022 q1042) (@RankCircuits.Cash.Proof.aj ℝ q6 q1021 q1047)
   let q1049 := RankCircuits.Cash.Proof.node q1021 q1047
   have q1050 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1048 (@RankCircuits.Cash.Proof.aj ℝ q6 q1041 q1049)
   have q1051 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1041 q1049) q1044
   have q1052 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1050 q1051
   have q1053 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1014 q1023) (RankCircuits.Cash.Proof.heqMul _ _ _ q1037 q1046) q1052
   let q1055 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q110) 1 RankCircuits.Cash.Proof.eps
   let q1056 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q266 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1055)) q614
   have q1057 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q110
   let q1058 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1055
   have q1059 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1055 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1060 := @RankCircuits.Cash.Proof.left1 ℝ _ q266 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1055) q1058 RankCircuits.Cash.Proof.z q266 q1059 (@RankCircuits.Cash.Proof.azr ℝ q6 q266)
   have q1061 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1060 q605 (@RankCircuits.Cash.Proof.azr ℝ q6 q266)
   have q1062 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1057 q603 q252 q18 (@RankCircuits.Cash.Proof.aj ℝ q6 q1058 q598) q1061
   have q1063 := @RankCircuits.Cash.L.weaken ℝ _ q108 1 3 rfl (RankCircuits.Cash.L.refute _ _ q148)
   have q1065 := fun (q1054 : RankCircuits.Cash.L.D q1056 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1062 q1063 q1054
   have q1066 := @RankCircuits.Cash.L.unpackD ℝ q6 q1056 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1065)
   have q1067 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q597) rfl
   have q1068 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (⟨256, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q254) rfl
   have q1069 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1055) (@Eq.refl Bool true)
   let q1070 := RankCircuits.Cash.Proof.leaf ⟨256, 0, 0⟩ q254
   let q1071 := RankCircuits.Cash.Proof.leaf ⟨0, 256, 0⟩ q1055
   have q1072 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1068 q1069 (@RankCircuits.Cash.Proof.aj ℝ q6 q1070 q1071)
   have q1073 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1070 q1071) (RankCircuits.Cash.Proof.leaf ⟨0, 256, 0⟩ q597)
   have q1074 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1072 q1067 q1073
   have q1075 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q597 (⟨0, 32, 0⟩) (⟨0, 256, 0⟩) (⟨0, 288, 0⟩) rfl
   let q1076 := RankCircuits.Cash.Proof.node q1047 q1071
   have q1077 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1047 q1071) (@RankCircuits.Cash.Proof.aj ℝ q6 q1021 q1076)
   let q1078 := RankCircuits.Cash.Proof.node q1070 q1041
   let q1079 := RankCircuits.Cash.Proof.node q1021 q1076
   have q1080 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q1041 q1070) q1077 (@RankCircuits.Cash.Proof.aj ℝ q6 q1078 q1079)
   have q1081 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1078 q1079) (RankCircuits.Cash.Proof.leaf ⟨0, 288, 0⟩ q597)
   have q1082 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1080 q1075 q1081
   have q1083 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1053 (RankCircuits.Cash.Proof.heqMul _ _ _ q1066 q1074) q1082
   let q1085 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q114) 1 RankCircuits.Cash.Proof.eps
   let q1086 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1085
   let q1087 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q112) 1 RankCircuits.Cash.Proof.eps
   let q1088 := RankCircuits.Cash.Proof.node q1086 (RankCircuits.Cash.Proof.node q598 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1087))
   have q1089 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q114
   have q1090 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q112
   have q1091 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1085 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1092 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1087)
   have q1093 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q605 q1092
   have q1094 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1091 q1093 q1092
   have q1095 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1089 q603 q1090 q14 (@RankCircuits.Cash.Proof.aj ℝ q6 q1086 q598) q1094
   have q1096 := @RankCircuits.Cash.L.weaken ℝ _ q112 1 3 rfl (RankCircuits.Cash.L.refute _ _ q144)
   have q1097 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1085 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1098 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1087 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1099 := @RankCircuits.Cash.Proof.both ℝ _ q598 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1087) q614 (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ q1087) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q613 q1098 q60
   have q1100 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1097 q1099 q60
   have q1102 := fun (q1084 : RankCircuits.Cash.L.D q1088 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1095 q1096 (RankCircuits.Cash.L.negD _ _ _ q1100 q1084)
   have q1103 := @RankCircuits.Cash.L.unpackD ℝ q6 q1088 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1102)
   have q1104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1085) (@Eq.refl Bool true)
   have q1105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q597) rfl
   have q1106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1087) (@Eq.refl Bool true)
   let q1107 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 0⟩ q597
   let q1108 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 0⟩ q1087
   have q1109 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1105 q1106 (@RankCircuits.Cash.Proof.aj ℝ q6 q1107 q1108)
   let q1110 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 0⟩ q1085
   have q1111 := @RankCircuits.Cash.Proof.aj ℝ q6 q1110 (RankCircuits.Cash.Proof.node q1107 q1108)
   have q1112 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1104 q1109 q1111
   let q1113 := RankCircuits.Cash.Proof.node q1076 q1110
   have q1114 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1076 q1110) (@RankCircuits.Cash.Proof.aj ℝ q6 q1021 q1113)
   let q1115 := RankCircuits.Cash.Proof.node q1021 q1113
   have q1116 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1114 (@RankCircuits.Cash.Proof.aj ℝ q6 q1078 q1115)
   have q1117 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q597 (⟨0, 288, 0⟩) (⟨0, 512, 0⟩) (⟨0, 800, 0⟩) rfl
   let q1118 := RankCircuits.Cash.Proof.leaf ⟨0, 800, 0⟩ q597
   have q1119 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1117 (@RankCircuits.Cash.Proof.aj ℝ q6 q1118 q1108)
   have q1120 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1078 q1115) (RankCircuits.Cash.Proof.node q1118 q1108)
   have q1121 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1116 q1119 q1120
   have q1122 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1083 (RankCircuits.Cash.Proof.heqMul _ _ _ q1103 q1112) q1121
   have q1123 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q430 (⟨524288000, 0, 0⟩) (⟨256000, 0, 0⟩) (⟨524544000, 0, 0⟩) rfl
   let q1124 := RankCircuits.Cash.Proof.leaf ⟨524544000, 0, 0⟩ q430
   have q1125 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1123 (@RankCircuits.Cash.Proof.aj ℝ q6 q1124 q1019)
   let q1126 := RankCircuits.Cash.Proof.node q1124 q1019
   have q1127 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1125 (@RankCircuits.Cash.Proof.aj ℝ q6 q1126 q922)
   let q1128 := RankCircuits.Cash.Proof.node q1126 q922
   have q1129 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1127 (@RankCircuits.Cash.Proof.aj ℝ q6 q1128 q967)
   let q1130 := RankCircuits.Cash.Proof.node q1128 q967
   let q1131 := RankCircuits.Cash.Proof.node q981 q1113
   have q1132 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1129 (@RankCircuits.Cash.Proof.aj ℝ q6 q981 q1113) (@RankCircuits.Cash.Proof.aj ℝ q6 q1130 q1131)
   let q1133 := RankCircuits.Cash.Proof.node q1070 q921
   have q1134 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q921 q1070) (@RankCircuits.Cash.Proof.aj ℝ q6 q1133 q1041)
   have q1135 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1133 q1041) (RankCircuits.Cash.Proof.node q1130 q1131)
   have q1136 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1134 q1132 q1135
   have q1137 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q597 (⟨0, 128, 0⟩) (⟨0, 800, 0⟩) (⟨0, 928, 0⟩) rfl
   let q1138 := RankCircuits.Cash.Proof.leaf ⟨0, 928, 0⟩ q597
   have q1139 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1137 (@RankCircuits.Cash.Proof.aj ℝ q6 q1138 q1108)
   let q1140 := RankCircuits.Cash.Proof.node q1138 q1108
   have q1141 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1139 (@RankCircuits.Cash.Proof.aj ℝ q6 q944 q1140)
   have q1142 := @RankCircuits.Cash.Proof.aj ℝ q6 q872 (RankCircuits.Cash.Proof.node q944 q1140)
   have q1143 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1141 q1142
   have q1144 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1136 q1143 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1145 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q987 q1122 q1144
   have q1146 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q430 (⟨0, 2951424000, 0⟩) (⟨524544000, 0, 0⟩) (⟨0, 2426880000, 0⟩) rfl
   have q1147 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q709 (⟨0, 256000, 0⟩) (⟨256000, 0, 0⟩) rfl
   let q1148 := RankCircuits.Cash.Proof.leaf ⟨0, 2426880000, 0⟩ q430
   have q1149 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1146 q1147 (@RankCircuits.Cash.Proof.azr ℝ q6 q1148)
   have q1150 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q722 (⟨4000, 0, 0⟩) (⟨0, 4000, 0⟩) rfl
   have q1151 := @RankCircuits.Cash.Proof.left0 ℝ _ q733 q776 q922 RankCircuits.Cash.Proof.z q776 q1150 (@RankCircuits.Cash.Proof.azl ℝ q6 q776)
   let q1152 := RankCircuits.Cash.Proof.node q776 q772
   have q1153 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.node q733 q776) q772 q922 q776 q1152 q1151 (@RankCircuits.Cash.Proof.aj ℝ q6 q776 q772)
   have q1154 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1149 q1153 (@RankCircuits.Cash.Proof.aj ℝ q6 q1148 q1152)
   let q1155 := RankCircuits.Cash.Proof.node q1148 q1152
   have q1156 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1154 (@RankCircuits.Cash.Proof.aj ℝ q6 q794 q1155)
   have q1157 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q820 (⟨0, 1024000, 0⟩) (⟨1024000, 0, 0⟩) rfl
   have q1158 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1156 q1157 (@RankCircuits.Cash.Proof.azr ℝ _ _)
   have q1159 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q706 (⟨512000, 0, 0⟩) (⟨0, 512000, 0⟩) rfl
   have q1160 := @RankCircuits.Cash.Proof.right1 ℝ _ q947 q968 q717 RankCircuits.Cash.Proof.z q947 q1159 (@RankCircuits.Cash.Proof.azr ℝ q6 q947)
   let q1161 := RankCircuits.Cash.Proof.node q871 q947
   have q1162 := @RankCircuits.Cash.Proof.right1 ℝ _ q871 q971 q717 q947 q1161 q1160 (@RankCircuits.Cash.Proof.aj ℝ q6 q871 q947)
   have q1163 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1162 (@RankCircuits.Cash.Proof.aj ℝ q6 q1161 q1113)
   have q1164 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1158 q1163 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q1165 := RankCircuits.Cash.Proof.node q1041 q835
   have q1166 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q835 q1041) (@RankCircuits.Cash.Proof.aj ℝ q6 q771 q1165)
   let q1167 := RankCircuits.Cash.Proof.node q771 q1165
   have q1168 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1166 (@RankCircuits.Cash.Proof.aj ℝ q6 q1133 q1167)
   have q1169 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1133 q1167) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q794 q1155) (RankCircuits.Cash.Proof.node q1161 q1113))
   have q1170 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1168 q1164 q1169
   let q1171 := RankCircuits.Cash.Proof.node q801 q872
   have q1172 := @RankCircuits.Cash.Proof.aj ℝ q6 q1171 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 24000000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 4000000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have q1173 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q801 q872) q1172
   have q1174 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q597 (⟨2976, 0, 0⟩) (⟨0, 928, 0⟩) (⟨2048, 0, 0⟩) rfl
   let q1175 := RankCircuits.Cash.Proof.leaf ⟨2048, 0, 0⟩ q597
   let q1176 := RankCircuits.Cash.Proof.node q590 q1108
   have q1177 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1174 (@RankCircuits.Cash.Proof.aj ℝ q6 q590 q1108) (@RankCircuits.Cash.Proof.aj ℝ q6 q1175 q1176)
   let q1178 := RankCircuits.Cash.Proof.node q1175 q1176
   have q1179 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1177 (@RankCircuits.Cash.Proof.aj ℝ q6 q944 q1178)
   have q1180 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1171 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 24000000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 4000000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) (RankCircuits.Cash.Proof.node q944 q1178)
   have q1181 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1173 q1179 q1180
   have q1182 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1170 q1181 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1183 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q845 q1145 q1182
   have q1184 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q254 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
   have q1185 := @RankCircuits.Cash.Proof.left1 ℝ _ q249 q273 q1070 RankCircuits.Cash.Proof.z q249 q1184 (@RankCircuits.Cash.Proof.azr ℝ q6 q249)
   have q1186 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q301 (⟨0, 4000, 0⟩) (⟨4000, 0, 0⟩) rfl
   have q1187 := @RankCircuits.Cash.Proof.both ℝ _ q335 q308 q1070 q921 q249 RankCircuits.Cash.Proof.z q249 q1185 q1186 (@RankCircuits.Cash.Proof.azr ℝ q6 q249)
   have q1188 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q353 (⟨0, 16384000, 0⟩) (⟨16384000, 0, 0⟩) rfl
   have q1189 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q405 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q1190 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q426 (⟨0, 2048000, 0⟩) (⟨2048000, 0, 0⟩) rfl
   have q1191 := @RankCircuits.Cash.Proof.both ℝ _ q413 q523 q1041 q835 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1189 q1190 q60
   have q1192 := @RankCircuits.Cash.Proof.both ℝ _ q360 q533 q771 q1165 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1188 q1191 q60
   have q1193 := @RankCircuits.Cash.Proof.both ℝ _ q550 q536 q1133 q1167 q249 RankCircuits.Cash.Proof.z q249 q1187 q1192 (@RankCircuits.Cash.Proof.azr ℝ q6 q249)
   have q1194 := @RankCircuits.Cash.Proof.left1 ℝ _ q227 q553 (RankCircuits.Cash.Proof.node q1133 q1167) q249 (RankCircuits.Cash.Proof.node q227 q249) q1193 (@RankCircuits.Cash.Proof.aj ℝ q6 q227 q249)
   have q1195 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q430 (⟨2048000, 0, 0⟩) (⟨0, 2426880000, 0⟩) (⟨0, 2424832000, 0⟩) rfl
   have q1196 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q384 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q1197 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q194 (⟨8192000, 0, 0⟩) (⟨0, 8192000, 0⟩) rfl
   have q1198 := @RankCircuits.Cash.Proof.both ℝ _ q400 q205 q776 q772 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1196 q1197 q60
   let q1199 := RankCircuits.Cash.Proof.leaf ⟨0, 2424832000, 0⟩ q430
   have q1200 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1195 q1198 (@RankCircuits.Cash.Proof.azr ℝ q6 q1199)
   have q1201 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1200 (@RankCircuits.Cash.Proof.aj ℝ q6 q794 q1199)
   have q1202 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q257 (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) rfl
   have q1203 := @RankCircuits.Cash.Proof.right1 ℝ _ q871 q947 q274 RankCircuits.Cash.Proof.z q871 q1202 (@RankCircuits.Cash.Proof.azr ℝ q6 q871)
   have q1204 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q316 (⟨256000, 0, 0⟩) (⟨0, 256000, 0⟩) rfl
   have q1205 := @RankCircuits.Cash.Proof.right0 ℝ _ q1022 q1042 q325 RankCircuits.Cash.Proof.z q1042 q1204 (@RankCircuits.Cash.Proof.azl ℝ q6 q1042)
   let q1206 := RankCircuits.Cash.Proof.node q1042 q1071
   have q1207 := @RankCircuits.Cash.Proof.right0 ℝ _ q1047 q1071 q325 q1042 q1206 q1205 (@RankCircuits.Cash.Proof.aj ℝ q6 q1042 q1071)
   have q1208 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1207 (@RankCircuits.Cash.Proof.aj ℝ q6 q1206 q1110)
   have q1209 := @RankCircuits.Cash.Proof.aj ℝ q6 q871 (RankCircuits.Cash.Proof.node q1206 q1110)
   have q1210 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1203 q1208 q1209
   have q1211 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1201 q1210 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1212 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1194 q1211 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1213 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     (⟨0, 98681423204496000000000, 17856⟩) (⟨0, 24000000000, 0⟩) (⟨0, 98681423633064000000000, 17856⟩) rfl
   have q1214 := @RankCircuits.Cash.Proof.aj ℝ q6 q250 (RankCircuits.Cash.Proof.leaf ⟨0, 4000000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   let q1215 := RankCircuits.Cash.Proof.node q250 (RankCircuits.Cash.Proof.leaf ⟨0, 4000000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1216 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1214 (@RankCircuits.Cash.Proof.aj ℝ q6 q377 q1215)
   let q1217 := RankCircuits.Cash.Proof.node q377 q1215
   have q1218 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 98681423633064000000000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1217
   have q1219 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1213 q1216 q1218
   let q1220 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 98681423633064000000000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1217
   have q1221 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1219 (@RankCircuits.Cash.Proof.aj ℝ q6 q1171 q1220)
   let q1222 := RankCircuits.Cash.Proof.node q1178 q543
   have q1223 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q543 q1178) (@RankCircuits.Cash.Proof.aj ℝ q6 q944 q1222)
   have q1224 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1171 q1220) (RankCircuits.Cash.Proof.node q944 q1222)
   have q1225 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1221 q1223 q1224
   have q1226 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1212 q1225 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1227 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q567 q1183 q1226
   have q1228 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q596 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1229 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q596 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1230 := @RankCircuits.Cash.Proof.left1 ℝ _ q1086 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q596) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q596) RankCircuits.Cash.Proof.z q1086 q1229 (@RankCircuits.Cash.Proof.azr ℝ q6 q1086)
   have q1231 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q601 q1089 q12 q1228 q1230
   have q1232 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1231)
   have q1233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1085) rfl
   have q1234 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨512, 0, 0⟩) (⟨0, 1024, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q596) rfl
   let q1235 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 0⟩ q1085
   let q1236 := RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ q596
   have q1237 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1233 q1234 (@RankCircuits.Cash.Proof.aj ℝ q6 q1235 q1236)
   have q1238 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q90
   have q1239 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q739 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1240 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q739 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1241 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q90) 1 RankCircuits.Cash.Proof.eps
   have q1242 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1241)
   have q1243 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1240 q1242
   have q1244 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q736 q1238 q37 q1239 q1243
   have q1245 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1241 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1246 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q739) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1241) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q739) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q1241) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1240 q1245 q60
   have q1247 := RankCircuits.Cash.L.negD _ _ 4 q1246 (RankCircuits.Cash.L.packD _ _ q1244)
   have q1248 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q739) rfl
   have q1249 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1241) (@Eq.refl Bool true)
   let q1250 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1241
   have q1251 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1248 q1249 (@RankCircuits.Cash.Proof.aj ℝ q6 q740 q1250)
   have q1252 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q54 q1251 q1247
   have q1253 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q740 q1250) RankCircuits.Cash.Proof.Kind.eq q1252
   have q1254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q739) rfl
   have q1255 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1241) rfl
   let q1256 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q739
   have q1257 := @RankCircuits.Cash.Proof.aj ℝ q6 q1256 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1241)
   have q1258 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1254 q1255 q1257
   have q1259 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1232 q1237) (RankCircuits.Cash.Proof.heqMul _ _ _ q1253 q1258) (@RankCircuits.Cash.Proof.left1 ℝ _ q1235 q1236 _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ q1256 _ q1236 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1236 q1256) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q1235 _))
   have q1260 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q569 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1261 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q569 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1262 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q569) q849 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q569) RankCircuits.Cash.Proof.z q849 q1261 (@RankCircuits.Cash.Proof.azl ℝ q6 q849)
   have q1263 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q574 q851 q475 q1260 q1262
   have q1264 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1261 q859 q60
   have q1265 := RankCircuits.Cash.L.negD _ _ 4 q1264 (RankCircuits.Cash.L.packD _ _ q1263)
   have q1266 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q569) rfl
   have q1267 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q848) rfl
   let q1268 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q848
   have q1269 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1266 q1267 (@RankCircuits.Cash.Proof.aj ℝ q6 q570 q1268)
   have q1270 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q54 q1269 q1265
   have q1271 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q570 q1268) RankCircuits.Cash.Proof.Kind.eq q1270
   have q1272 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1048576000, 0, 0⟩) (⟨1048576000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q569) rfl
   have q1273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1048576000, 0, 0⟩) (⟨0, 524288000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q848) rfl
   let q1274 := RankCircuits.Cash.Proof.leaf ⟨1048576000, 0, 0⟩ q569
   let q1275 := RankCircuits.Cash.Proof.leaf ⟨0, 524288000, 0⟩ q848
   have q1276 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1272 q1273 (@RankCircuits.Cash.Proof.aj ℝ q6 q1274 q1275)
   have q1277 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1259 (RankCircuits.Cash.Proof.heqMul _ _ _ q1271 q1276) (@RankCircuits.Cash.Proof.both ℝ _ q1235 _ q1274 q1275 _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q1235 q1274) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q1275 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q1275) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q1278 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1241 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1279 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1241 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1280 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q48) 1 RankCircuits.Cash.Proof.eps)
   have q1281 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1279 (@RankCircuits.Cash.Proof.azr ℝ q6 q1280)
   have q1282 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1238 q84 q40 q1278 q1281
   have q1283 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1282)
   have q1284 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
   have q1285 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q1286 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1287 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1285 q1286
   have q1288 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q171 q1287)
   have q1289 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1290 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1285 q1289 q60
   have q1291 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q7 rfl
   have q1292 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q177 rfl
   have q1293 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1291 q1292 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1294 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q1284 q1293 (RankCircuits.Cash.L.negD _ _ 1 q1290 q1288)
   have q1295 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
     (⟨50000000, 0, 34657358⟩) rfl
   have q1296 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q80 q1295 q60
   have q1297 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q1296 q1294)
   have q1298 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨68400751199397197766240, 0, 17856⟩) (⟨0, 68400751199397197766240, 17856⟩) q7 rfl
   have q1299 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨68400751199397197766240, 0, 17856⟩) (⟨98681424628168000000000, 0, 17856⟩) q177 rfl
   have q1300 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1298 q1299 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1301 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1297 q182 q1300
   let q1303 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q459) 1 RankCircuits.Cash.Proof.eps
   let q1304 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q462) 1 RankCircuits.Cash.Proof.eps
   let q1305 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1304
   let q1306 := RankCircuits.Cash.Proof.node q441 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1303) q1305)
   have q1307 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q462
   have q1308 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q459
   have q1309 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1304 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q1310 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1303
   have q1311 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1309 (@RankCircuits.Cash.Proof.azr ℝ q6 q1310)
   have q1312 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q442 q1311 (@RankCircuits.Cash.Proof.azl ℝ q6 q1310)
   have q1313 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1307 q436 q1308 q460 (@RankCircuits.Cash.Proof.ajs ℝ q6 q1305 q441) q1312
   have q1314 := @RankCircuits.Cash.L.weaken ℝ _ q459 1 3 rfl (RankCircuits.Cash.L.refute _ _ q503)
   have q1315 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1303 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1316 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1304 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1317 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1315 q1316 q60
   have q1318 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q685 q1317 q60
   have q1320 := fun (q1302 : RankCircuits.Cash.L.D q1306 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1313 q1314 (RankCircuits.Cash.L.negD _ _ _ q1318 q1302)
   have q1321 := @RankCircuits.Cash.L.unpackD ℝ q6 q1306 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1320)
   have q1322 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨65536000, 0, 0⟩) (⟨65536000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q430) rfl
   have q1323 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨65536000, 0, 0⟩) (⟨0, 65536000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1303) rfl
   have q1324 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨65536000, 0, 0⟩) (⟨65536000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1304) rfl
   have q1325 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1323 q1324 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q1326 := RankCircuits.Cash.Proof.leaf ⟨0, 65536000, 0⟩ q1303
   let q1327 := RankCircuits.Cash.Proof.leaf ⟨65536000, 0, 0⟩ q1304
   have q1328 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨65536000, 0, 0⟩ q430) (RankCircuits.Cash.Proof.node q1326 q1327)
   have q1329 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1322 q1325 q1328
   have q1330 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q1301 (RankCircuits.Cash.Proof.heqMul _ _ _ q1321 q1329) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     (@RankCircuits.Cash.Proof.right0 ℝ _ q1326 q1327 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q1326) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1327)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q1331 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q1283 q1330 (@RankCircuits.Cash.Proof.both ℝ _ q1280 _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q1280 _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q1280 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.right0 ℝ _ _ q1327 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1327))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q1332 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q216 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1333 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q216 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1334 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q367)
   have q1335 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1333 q1334
   have q1336 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q212 q366 q905 q1332 q1335
   have q1337 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q367 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1338 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q216) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q367) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q216) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q367) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1333 q1337 q60
   have q1339 := RankCircuits.Cash.L.negD _ _ 4 q1338 (RankCircuits.Cash.L.packD _ _ q1336)
   have q1340 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q216) rfl
   have q1341 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q367) rfl
   let q1342 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q367
   have q1343 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1340 q1341 (@RankCircuits.Cash.Proof.aj ℝ q6 q217 q1342)
   have q1344 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q54 q1343 q1339
   have q1345 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q217 q1342) RankCircuits.Cash.Proof.Kind.eq q1344
   have q1346 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32000, 0, 0⟩) (⟨32000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q216) rfl
   have q1347 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨32000, 0, 0⟩) (⟨0, 16000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q367) rfl
   let q1348 := RankCircuits.Cash.Proof.leaf ⟨32000, 0, 0⟩ q216
   let q1349 := RankCircuits.Cash.Proof.leaf ⟨0, 16000, 0⟩ q367
   have q1350 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1346 q1347 (@RankCircuits.Cash.Proof.aj ℝ q6 q1348 q1349)
   let q1352 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q468) 1 RankCircuits.Cash.Proof.eps
   let q1353 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1352
   let q1354 := RankCircuits.Cash.Proof.node q441 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q239) q1353)
   have q1355 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q468
   have q1356 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1352 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q1357 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q239
   have q1358 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1356 (@RankCircuits.Cash.Proof.azr ℝ q6 q1357)
   have q1359 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q442 q1358 (@RankCircuits.Cash.Proof.azl ℝ q6 q1357)
   have q1360 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1355 q436 q236 q466 (@RankCircuits.Cash.Proof.ajs ℝ q6 q1353 q441) q1359
   have q1361 := @RankCircuits.Cash.L.weaken ℝ _ q235 1 3 rfl (RankCircuits.Cash.L.refute _ _ q497)
   have q1362 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q239 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1363 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1352 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1364 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q239) q1353 q1357 (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q1352) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1362 q1363 q60
   have q1365 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q685 q1364 q60
   have q1367 := fun (q1351 : RankCircuits.Cash.L.D q1354 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1360 q1361 (RankCircuits.Cash.L.negD _ _ _ q1365 q1351)
   have q1368 := @RankCircuits.Cash.L.unpackD ℝ q6 q1354 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1367)
   have q1369 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨262144000, 0, 0⟩) (⟨262144000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q430) rfl
   have q1370 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨262144000, 0, 0⟩) (⟨0, 262144000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q239) rfl
   have q1371 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨262144000, 0, 0⟩) (⟨262144000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1352) rfl
   let q1372 := RankCircuits.Cash.Proof.leaf ⟨0, 262144000, 0⟩ q239
   let q1373 := RankCircuits.Cash.Proof.leaf ⟨262144000, 0, 0⟩ q1352
   have q1374 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1370 q1371 (@RankCircuits.Cash.Proof.aj ℝ q6 q1372 q1373)
   let q1375 := RankCircuits.Cash.Proof.leaf ⟨262144000, 0, 0⟩ q430
   have q1376 := @RankCircuits.Cash.Proof.aj ℝ q6 q1375 (RankCircuits.Cash.Proof.node q1372 q1373)
   have q1377 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1369 q1374 q1376
   have q1378 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 248775⟩) rfl
   have q1379 := @RankCircuits.Cash.Proof.epsL ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q1380 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q1379 rfl
   have q1381 := @RankCircuits.Cash.Proof.epsL ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q1382 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q1381 (@Eq.refl Bool true)
   have q1383 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 248776, 0⟩)
     (⟨248776, 0, 0⟩) rfl
   have q1384 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1385 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1383 q1384
   have q1386 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q171 q642 q75 q644 q1380 q1382 q1385 (@Eq.refl Bool true)
   have q1387 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨17857, 0, 0⟩)
     (⟨0, 17857, 0⟩) rfl
   have q1388 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1383 q1387 q60
   have q1389 := RankCircuits.Cash.L.negD _ _ 1 q1388 (RankCircuits.Cash.L.packD _ _ q1386)
   have q1390 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 248775⟩) (⟨1, 0, 0⟩) q177 rfl
   have q1391 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 17857, 0⟩) (⟨1, 0, 248775⟩) (⟨0, 17857, 248775⟩) q692 rfl
   have q1392 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 17857, 248775⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1393 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1390 q1391 q1392
   have q1394 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q1378 q1393 q1389
   have q1395 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 17857, 248775⟩)
     (⟨17857, 0, 248775⟩) rfl
   have q1396 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1289 q1395 q60
   have q1397 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 248775⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q1396 q1394)
   have q1398 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨995104000000000, 0, 17856⟩) rfl
   have q1399 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨995104000000000, 0, 17856⟩) (⟨0, 995104000000000, 17856⟩) q177 rfl
   have q1400 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 248775⟩) (⟨995104000000000, 0, 17856⟩) (⟨4000000000, 0, 0⟩) q692 rfl
   have q1401 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 995104000000000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨4000000000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1402 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1399 q1400 q1401
   have q1403 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1397 q1398 q1402
   have q1404 := @RankCircuits.Cash.Proof.aj ℝ q6 q1372 (RankCircuits.Cash.Proof.leaf ⟨4000000000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   let q1405 := RankCircuits.Cash.Proof.node q1372 (RankCircuits.Cash.Proof.leaf ⟨4000000000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1406 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 995104000000000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1405
   have q1407 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1404 q1406
   let q1408 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 995104000000000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1405
   have q1409 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1407 (@RankCircuits.Cash.Proof.aj ℝ q6 q1408 q1373)
   have q1410 := @RankCircuits.Cash.Proof.aj ℝ q6 q1375 (RankCircuits.Cash.Proof.node q1408 q1373)
   have q1411 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1409 q1410
   have q1412 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1368 q1377) q1403 q1411
   let q1413 := RankCircuits.Cash.Proof.node q1349 q1405
   have q1414 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 995104000000000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1413
   have q1415 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1349 q1405) q1414
   let q1416 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 995104000000000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1413
   have q1417 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1415 (@RankCircuits.Cash.Proof.aj ℝ q6 q1416 q1373)
   have q1418 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1348 q1375) (RankCircuits.Cash.Proof.node q1416 q1373)
   have q1419 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1348 q1375) q1417 q1418
   have q1420 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1345 q1350) q1412 q1419
   have q1421 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     (⟨98681424628168000000000, 0, 17856⟩) (⟨0, 995104000000000, 17856⟩) (⟨98681423633064000000000, 0, 17856⟩) rfl
   have q1422 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨98681423633064000000000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1326
   have q1423 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1421 q1422
   let q1424 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1241
   let q1425 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨98681423633064000000000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1326
   have q1426 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1423 (@RankCircuits.Cash.Proof.aj ℝ q6 q1424 q1425)
   let q1427 := RankCircuits.Cash.Proof.node q1424 q1425
   have q1428 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1426 (@RankCircuits.Cash.Proof.aj ℝ q6 q1427 q1413)
   let q1429 := RankCircuits.Cash.Proof.node q1427 q1413
   let q1430 := RankCircuits.Cash.Proof.node q1327 q1373
   have q1431 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1428 (@RankCircuits.Cash.Proof.aj ℝ q6 q1327 q1373) (@RankCircuits.Cash.Proof.aj ℝ q6 q1429 q1430)
   have q1432 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 68400751199397197766240, 17856⟩ RankCircuits.Cash.Proof.eps) q1348
   have q1433 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q430 (⟨65536000, 0, 0⟩) (⟨262144000, 0, 0⟩) (⟨327680000, 0, 0⟩) rfl
   let q1434 := RankCircuits.Cash.Proof.leaf ⟨327680000, 0, 0⟩ q430
   have q1435 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1433 (@RankCircuits.Cash.Proof.aj ℝ q6 q1434 q1280)
   let q1436 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 68400751199397197766240, 17856⟩ RankCircuits.Cash.Proof.eps) q1348
   let q1437 := RankCircuits.Cash.Proof.node q1434 q1280
   have q1438 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1432 q1435 (@RankCircuits.Cash.Proof.aj ℝ q6 q1436 q1437)
   have q1439 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1436 q1437) (RankCircuits.Cash.Proof.node q1429 q1430)
   have q1440 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1438 q1431 q1439
   have q1441 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q1331 q1420 q1440
   have q1442 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1241 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q1443 := @RankCircuits.Cash.Proof.right0 ℝ _ q1424 q1425 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1241) RankCircuits.Cash.Proof.z q1425 q1442 (@RankCircuits.Cash.Proof.azl ℝ q6 q1425)
   have q1444 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1443 (@RankCircuits.Cash.Proof.aj ℝ q6 q1425 q1413)
   let q1445 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1236 q1256) q1275
   let q1446 := RankCircuits.Cash.Proof.node q1425 q1413
   have q1447 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1444 (@RankCircuits.Cash.Proof.aj ℝ q6 q1445 q1446)
   let q1448 := RankCircuits.Cash.Proof.node q1445 q1446
   have q1449 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1447 (@RankCircuits.Cash.Proof.aj ℝ q6 q1448 q1430)
   let q1450 := RankCircuits.Cash.Proof.node q1274 q1437
   have q1451 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1274 q1437) (@RankCircuits.Cash.Proof.aj ℝ q6 q1450 q1235)
   let q1452 := RankCircuits.Cash.Proof.node q1450 q1235
   have q1453 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1451 (@RankCircuits.Cash.Proof.aj ℝ q6 q1436 q1452)
   have q1454 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1436 q1452) (RankCircuits.Cash.Proof.node q1448 q1430)
   have q1455 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1453 q1449 q1454
   have q1456 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q1277 q1441 q1455
   have q1457 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q242 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1458 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q242 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1459 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q242) q1305 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q242) RankCircuits.Cash.Proof.z q1305 q1458 (@RankCircuits.Cash.Proof.azl ℝ q6 q1305)
   have q1460 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q238 q1307 q463 q1457 q1459
   have q1461 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1458 q1316 q60
   have q1462 := RankCircuits.Cash.L.negD _ _ 4 q1461 (RankCircuits.Cash.L.packD _ _ q1460)
   have q1463 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q242) rfl
   have q1464 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1304) rfl
   let q1465 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1304
   have q1466 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1463 q1464 (@RankCircuits.Cash.Proof.aj ℝ q6 q243 q1465)
   have q1467 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q54 q1466 q1462
   have q1468 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q243 q1465) RankCircuits.Cash.Proof.Kind.eq q1467
   have q1469 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨131072000, 0, 0⟩) (⟨131072000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q242) rfl
   have q1470 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨131072000, 0, 0⟩) (⟨0, 65536000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1304) rfl
   let q1471 := RankCircuits.Cash.Proof.leaf ⟨131072000, 0, 0⟩ q242
   let q1472 := RankCircuits.Cash.Proof.leaf ⟨0, 65536000, 0⟩ q1304
   have q1473 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1469 q1470 (@RankCircuits.Cash.Proof.aj ℝ q6 q1471 q1472)
   have q1474 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q102
   have q1475 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q926 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1476 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q926 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1477 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q102) 1 RankCircuits.Cash.Proof.eps
   have q1478 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1477)
   have q1479 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1476 q1478
   have q1480 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q928 q1474 q24 q1475 q1479
   have q1481 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1477 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1482 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q926) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1477) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q926) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q1477) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1476 q1481 q60
   have q1483 := RankCircuits.Cash.L.negD _ _ 4 q1482 (RankCircuits.Cash.L.packD _ _ q1480)
   have q1484 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q926) rfl
   have q1485 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1477) (@Eq.refl Bool true)
   let q1486 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1477
   have q1487 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1484 q1485 (@RankCircuits.Cash.Proof.aj ℝ q6 q930 q1486)
   have q1488 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q54 q1487 q1483
   have q1489 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q930 q1486) RankCircuits.Cash.Proof.Kind.eq q1488
   have q1490 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q926) rfl
   have q1491 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 128, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1477) rfl
   let q1492 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q926
   have q1493 := @RankCircuits.Cash.Proof.aj ℝ q6 q1492 (RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q1477)
   have q1494 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1490 q1491 q1493
   have q1495 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q847 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1496 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q847 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1497 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q847) q1353 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q847) RankCircuits.Cash.Proof.z q1353 q1496 (@RankCircuits.Cash.Proof.azl ℝ q6 q1353)
   have q1498 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q852 q1355 q469 q1495 q1497
   have q1499 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1496 q1363 q60
   have q1500 := RankCircuits.Cash.L.negD _ _ 4 q1499 (RankCircuits.Cash.L.packD _ _ q1498)
   have q1501 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q847) rfl
   have q1502 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1352) rfl
   have q1503 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1501 q1502 (@RankCircuits.Cash.Proof.aj ℝ _ q854 _)
   have q1504 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q54 q1503 q1500
   have q1505 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q854 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1352)) RankCircuits.Cash.Proof.Kind.eq q1504
   have q1506 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨524288000, 0, 0⟩) (⟨524288000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q847) rfl
   have q1507 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨524288000, 0, 0⟩) (⟨0, 262144000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1352) rfl
   have q1508 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1506 q1507 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1509 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1477 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1510 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1477 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1511 := @RankCircuits.Cash.Proof.left1 ℝ _ q1029 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1477) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1477) RankCircuits.Cash.Proof.z q1029 q1510 (@RankCircuits.Cash.Proof.azr ℝ q6 q1029)
   have q1512 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1474 q1028 q26 q1509 q1511
   have q1513 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1512)
   have q1514 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1026) rfl
   have q1515 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32, 0, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1477) rfl
   let q1516 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q1026
   have q1517 := @RankCircuits.Cash.Proof.aj ℝ q6 q1516 (RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q1477)
   have q1518 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1514 q1515 q1517
   have q1519 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1505 q1508) (RankCircuits.Cash.Proof.heqMul _ _ _ q1513 q1518) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q1516 _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q1516) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q1520 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1477 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
   let q1521 := RankCircuits.Cash.Proof.leaf ⟨0, 262144000, 0⟩ q1352
   have q1522 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1520 (@RankCircuits.Cash.Proof.azr ℝ q6 q1521)
   have q1523 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1522 (@RankCircuits.Cash.Proof.aj ℝ q6 q1492 q1521)
   let q1524 := RankCircuits.Cash.Proof.leaf ⟨524288000, 0, 0⟩ q847
   let q1525 := RankCircuits.Cash.Proof.node q1492 q1521
   have q1526 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1524 q1516) q1525
   have q1527 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1523 q1526
   have q1528 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1489 q1494) q1519 q1527
   have q1529 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1468 q1473) q1528 (@RankCircuits.Cash.Proof.both ℝ _ q1471 q1472 _ q1525 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q1471 _) (@RankCircuits.Cash.Proof.aj ℝ _ q1472 q1525) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q1530 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q597 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1531 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q597 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1532 := @RankCircuits.Cash.Proof.left1 ℝ _ q595 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q597) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q597) RankCircuits.Cash.Proof.z q595 q1531 (@RankCircuits.Cash.Proof.azr ℝ q6 q595)
   have q1533 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q603 q600 q8 q1530 q1532
   have q1534 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1533)
   have q1535 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q594) rfl
   have q1536 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 2048, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q597) rfl
   let q1537 := RankCircuits.Cash.Proof.leaf ⟨1024, 0, 0⟩ q594
   let q1538 := RankCircuits.Cash.Proof.leaf ⟨0, 2048, 0⟩ q597
   have q1539 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1535 q1536 (@RankCircuits.Cash.Proof.aj ℝ q6 q1537 q1538)
   have q1540 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q430 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1541 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q430 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1542 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q430) q575 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q430) RankCircuits.Cash.Proof.z q575 q1541 (@RankCircuits.Cash.Proof.azl ℝ q6 q575)
   have q1543 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q436 q573 q481 q1540 q1542
   have q1544 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q571 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1545 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1541 q1544 q60
   have q1546 := RankCircuits.Cash.L.negD _ _ 4 q1545 (RankCircuits.Cash.L.packD _ _ q1543)
   have q1547 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q430) rfl
   have q1548 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q571) rfl
   have q1549 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1547 q1548 (@RankCircuits.Cash.Proof.aj ℝ _ q441 _)
   have q1550 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q54 q1549 q1546
   have q1551 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q441 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q571)) RankCircuits.Cash.Proof.Kind.eq q1550
   have q1552 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2097152000, 0, 0⟩) (⟨2097152000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q430) rfl
   have q1553 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2097152000, 0, 0⟩) (⟨0, 1048576000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q571) rfl
   have q1554 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1552 q1553 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1555 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1087 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1556 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1087 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1557 := @RankCircuits.Cash.Proof.left1 ℝ _ q1058 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1087) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1087) RankCircuits.Cash.Proof.z q1058 q1556 (@RankCircuits.Cash.Proof.azr ℝ q6 q1058)
   have q1558 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1090 q1057 q16 q1555 q1557
   have q1559 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1558)
   have q1560 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (⟨256, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1055) rfl
   have q1561 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨256, 0, 0⟩) (⟨0, 512, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1087) rfl
   let q1562 := RankCircuits.Cash.Proof.leaf ⟨256, 0, 0⟩ q1055
   let q1563 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 0⟩ q1087
   have q1564 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1560 q1561 (@RankCircuits.Cash.Proof.aj ℝ q6 q1562 q1563)
   have q1565 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1551 q1554) (RankCircuits.Cash.Proof.heqMul _ _ _ q1559 q1564) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q1562 q1563 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q1562) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1563) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q1566 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1534 q1539) q1565 (@RankCircuits.Cash.Proof.both ℝ _ q1537 q1538 _ _ _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ _ q1562 q1537 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1537 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1562)) (@RankCircuits.Cash.Proof.aj ℝ _ q1538 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q1567 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q197 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1568 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q197 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1569 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q197) q440 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q197) RankCircuits.Cash.Proof.z q440 q1568 (@RankCircuits.Cash.Proof.azl ℝ q6 q440)
   have q1570 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q193 q435 q450 q1567 q1569
   have q1571 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q433 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1572 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1568 q1571 q60
   have q1573 := RankCircuits.Cash.L.negD _ _ 4 q1572 (RankCircuits.Cash.L.packD _ _ q1570)
   have q1574 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q197) rfl
   have q1575 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q433) rfl
   let q1576 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q433
   have q1577 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1574 q1575 (@RankCircuits.Cash.Proof.aj ℝ q6 q198 q1576)
   have q1578 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q54 q1577 q1573
   have q1579 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q198 q1576) RankCircuits.Cash.Proof.Kind.eq q1578
   have q1580 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4096000, 0, 0⟩) (⟨4096000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q197) rfl
   have q1581 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4096000, 0, 0⟩) (⟨0, 2048000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q433) rfl
   let q1582 := RankCircuits.Cash.Proof.leaf ⟨4096000, 0, 0⟩ q197
   let q1583 := RankCircuits.Cash.Proof.leaf ⟨0, 2048000, 0⟩ q433
   have q1584 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1580 q1581 (@RankCircuits.Cash.Proof.aj ℝ q6 q1582 q1583)
   have q1585 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1303 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1586 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1303 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1587 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q350)
   have q1588 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1586 q1587
   have q1589 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1308 q347 q457 q1585 q1588
   have q1590 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q350 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1591 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1303) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q350) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1303) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q350) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1586 q1590 q60
   have q1592 := RankCircuits.Cash.L.negD _ _ 4 q1591 (RankCircuits.Cash.L.packD _ _ q1589)
   have q1593 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1303) rfl
   have q1594 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q350) rfl
   let q1595 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q350
   have q1596 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1593 q1594 (@RankCircuits.Cash.Proof.aj ℝ q6 q1310 q1595)
   have q1597 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q54 q1596 q1592
   have q1598 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q1310 q1595) RankCircuits.Cash.Proof.Kind.eq q1597
   have q1599 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨65536000, 0, 0⟩) (⟨65536000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1303) rfl
   have q1600 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨65536000, 0, 0⟩) (⟨0, 32768000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q350) rfl
   let q1601 := RankCircuits.Cash.Proof.leaf ⟨65536000, 0, 0⟩ q1303
   let q1602 := RankCircuits.Cash.Proof.leaf ⟨0, 32768000, 0⟩ q350
   have q1603 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1599 q1600 (@RankCircuits.Cash.Proof.aj ℝ q6 q1601 q1602)
   have q1604 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1579 q1584) (RankCircuits.Cash.Proof.heqMul _ _ _ q1598 q1603) (@RankCircuits.Cash.Proof.left1 ℝ _ q1582 q1583 _ _ _
     (@RankCircuits.Cash.Proof.right1 ℝ _ q1601 q1602 q1583 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1583 q1602) (@RankCircuits.Cash.Proof.aj ℝ _ q1601 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q1582 _))
   have q1605 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1566 q1604 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q1582 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q1582)
     (@RankCircuits.Cash.Proof.right1 ℝ _ q1601 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q1601 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q1606 := RankCircuits.Cash.Proof.node q1516 q1562
   have q1607 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1516 q1562) (@RankCircuits.Cash.Proof.aj ℝ q6 q1524 q1606)
   let q1608 := RankCircuits.Cash.Proof.node q1537 (RankCircuits.Cash.Proof.leaf ⟨2097152000, 0, 0⟩ q430)
   let q1609 := RankCircuits.Cash.Proof.node q1524 q1606
   have q1610 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1607 (@RankCircuits.Cash.Proof.aj ℝ q6 q1608 q1609)
   let q1611 := RankCircuits.Cash.Proof.node q1582 q1471
   let q1612 := RankCircuits.Cash.Proof.node q1608 q1609
   have q1613 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q1471 q1582) q1610 (@RankCircuits.Cash.Proof.aj ℝ q6 q1611 q1612)
   let q1614 := RankCircuits.Cash.Proof.node q1472 q1525
   let q1615 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1538 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1048576000, 0⟩ q571) q1563)) (RankCircuits.Cash.Proof.node q1583 q1602)
   let q1616 := RankCircuits.Cash.Proof.node q1614 q1615
   have q1617 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1614 q1615) (@RankCircuits.Cash.Proof.aj ℝ q6 q1601 q1616)
   have q1618 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1611 q1612) (RankCircuits.Cash.Proof.node q1601 q1616)
   have q1619 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1613 q1617 q1618
   have q1620 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1529 q1605 q1619
   have q1621 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q430 (⟨327680000, 0, 0⟩) (⟨2097152000, 0, 0⟩) (⟨2424832000, 0, 0⟩) rfl
   let q1622 := RankCircuits.Cash.Proof.leaf ⟨2424832000, 0, 0⟩ q430
   have q1623 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1621 (@RankCircuits.Cash.Proof.aj ℝ q6 q1622 q1280)
   let q1624 := RankCircuits.Cash.Proof.node q1274 q1537
   let q1625 := RankCircuits.Cash.Proof.node q1622 q1280
   have q1626 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1274 q1537) q1623 (@RankCircuits.Cash.Proof.aj ℝ q6 q1624 q1625)
   let q1627 := RankCircuits.Cash.Proof.node q1606 q1235
   have q1628 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q1235 q1606) (@RankCircuits.Cash.Proof.aj ℝ q6 q1524 q1627)
   let q1629 := RankCircuits.Cash.Proof.node q1624 q1625
   let q1630 := RankCircuits.Cash.Proof.node q1524 q1627
   have q1631 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1626 q1628 (@RankCircuits.Cash.Proof.aj ℝ q6 q1629 q1630)
   have q1632 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 68400751199397197766240, 17856⟩ RankCircuits.Cash.Proof.eps) q1582
   let q1633 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 68400751199397197766240, 17856⟩ RankCircuits.Cash.Proof.eps) q1582
   have q1634 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1632 (@RankCircuits.Cash.Proof.aj ℝ q6 q1633 q1348)
   let q1635 := RankCircuits.Cash.Proof.node q1633 q1348
   have q1636 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1634 (@RankCircuits.Cash.Proof.aj ℝ q6 q1635 q1471)
   have q1637 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1635 q1471) (RankCircuits.Cash.Proof.node q1629 q1630)
   have q1638 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1636 q1631 q1637
   have q1639 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1303 (⟨0, 65536000, 0⟩) (⟨65536000, 0, 0⟩) rfl
   have q1640 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨98681423633064000000000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1641 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1639 q1640
   have q1642 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨98681423633064000000000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1413
   have q1643 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1641 q1642
   have q1644 := @RankCircuits.Cash.Proof.aj ℝ q6 q1445 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨98681423633064000000000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1413)
   have q1645 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1643 q1644
   have q1646 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1304 (⟨65536000, 0, 0⟩) (⟨0, 65536000, 0⟩) rfl
   have q1647 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1352 (⟨262144000, 0, 0⟩) (⟨0, 262144000, 0⟩) rfl
   have q1648 := @RankCircuits.Cash.Proof.right1 ℝ _ q1492 q1521 q1373 RankCircuits.Cash.Proof.z q1492 q1647 (@RankCircuits.Cash.Proof.azr ℝ q6 q1492)
   have q1649 := @RankCircuits.Cash.Proof.both ℝ _ q1327 q1373 q1472 q1525 RankCircuits.Cash.Proof.z q1492 q1492 q1646 q1648 (@RankCircuits.Cash.Proof.azl ℝ q6 q1492)
   have q1650 := @RankCircuits.Cash.Proof.right0 ℝ _ q1614 q1615 q1430 q1492 (RankCircuits.Cash.Proof.node q1492 q1615) q1649 (@RankCircuits.Cash.Proof.aj ℝ q6 q1492 q1615)
   have q1651 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1645 q1650 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1652 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1638 q1651 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1653 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q1456 q1620 q1652
   have q1654 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨68400751199397197766240, 0, 17856⟩) (⟨0, 68400751199397197766240, 17856⟩) rfl
   have q1655 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q197 (⟨0, 4096000, 0⟩) (⟨4096000, 0, 0⟩) rfl
   have q1656 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨68400751199397197766240, 0, 17856⟩ RankCircuits.Cash.Proof.eps) q204 (RankCircuits.Cash.Proof.leaf
     ⟨0, 68400751199397197766240, 17856⟩ RankCircuits.Cash.Proof.eps) q1582 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1654 q1655 q60
   have q1657 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q216 (⟨0, 32000, 0⟩) (⟨32000, 0, 0⟩) rfl
   have q1658 := @RankCircuits.Cash.Proof.both ℝ _ q226 q223 q1633 q1348 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1656 q1657 q60
   have q1659 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q242 (⟨0, 131072000, 0⟩) (⟨131072000, 0, 0⟩) rfl
   have q1660 := @RankCircuits.Cash.Proof.both ℝ _ q227 q249 q1635 q1471 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1658 q1659 q60
   have q1661 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q569 (⟨0, 1048576000, 0⟩) (⟨1048576000, 0, 0⟩) rfl
   have q1662 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q594 (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
   have q1663 := @RankCircuits.Cash.Proof.both ℝ _ q587 q626 q1274 q1537 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1661 q1662 q60
   have q1664 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q430 (⟨0, 2424832000, 0⟩) (⟨2424832000, 0, 0⟩) rfl
   have q1665 := @RankCircuits.Cash.Proof.right0 ℝ _ q1622 q1280 q1199 RankCircuits.Cash.Proof.z q1280 q1664 (@RankCircuits.Cash.Proof.azl ℝ q6 q1280)
   have q1666 := @RankCircuits.Cash.Proof.both ℝ _ q794 q1199 q1624 q1625 RankCircuits.Cash.Proof.z q1280 q1280 q1663 q1665 (@RankCircuits.Cash.Proof.azl ℝ q6 q1280)
   have q1667 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q847 (⟨0, 524288000, 0⟩) (⟨524288000, 0, 0⟩) rfl
   have q1668 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1026 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q1669 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1055 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
   have q1670 := @RankCircuits.Cash.Proof.both ℝ _ q1042 q1071 q1516 q1562 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1668 q1669 q60
   have q1671 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1085 (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
   have q1672 := @RankCircuits.Cash.Proof.both ℝ _ q1206 q1110 q1606 q1235 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1670 q1671 q60
   have q1673 := @RankCircuits.Cash.Proof.both ℝ _ q871 (RankCircuits.Cash.Proof.node q1206 q1110) q1524 q1627 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1667 q1672 q60
   have q1674 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q794 q1199) (RankCircuits.Cash.Proof.node q871 (RankCircuits.Cash.Proof.node q1206 q1110)) q1629 q1630 q1280 RankCircuits.Cash.Proof.z q1280 q1666 q1673
     (@RankCircuits.Cash.Proof.azr ℝ q6 q1280)
   have q1675 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1660 q1674 (@RankCircuits.Cash.Proof.azl ℝ q6 q1280)
   have q1676 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     (⟨0, 98681423633064000000000, 17856⟩) (⟨98681423633064000000000, 0, 17856⟩) rfl
   have q1677 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q367 (⟨16000, 0, 0⟩) (⟨0, 16000, 0⟩) rfl
   have q1678 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q239 (⟨262144000, 0, 0⟩) (⟨0, 262144000, 0⟩) rfl
   have q1679 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 4000000000, 0⟩)
     (⟨4000000000, 0, 0⟩) rfl
   have q1680 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1678 q1679 q60
   have q1681 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1677 q1680 q60
   have q1682 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 98681423633064000000000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1217 (RankCircuits.Cash.Proof.leaf ⟨98681423633064000000000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1413 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1676 q1681 q60
   have q1683 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q596 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
   have q1684 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q739 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q1685 := @RankCircuits.Cash.Proof.both ℝ _ q623 q782 q1236 q1256 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1683 q1684 q60
   have q1686 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q848 (⟨524288000, 0, 0⟩) (⟨0, 524288000, 0⟩) rfl
   have q1687 := @RankCircuits.Cash.Proof.both ℝ _ q801 q872 (RankCircuits.Cash.Proof.node q1236 q1256) q1275 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1685 q1686 q60
   have q1688 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1687 q1682 q60
   have q1689 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q926 (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) rfl
   have q1690 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q433 (⟨2048000, 0, 0⟩) (⟨0, 2048000, 0⟩) rfl
   have q1691 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q350 (⟨32768000, 0, 0⟩) (⟨0, 32768000, 0⟩) rfl
   have q1692 := @RankCircuits.Cash.Proof.both ℝ _ q526 q361 q1583 q1602 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1690 q1691 q60
   have q1693 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q597 (⟨2048, 0, 0⟩) (⟨0, 2048, 0⟩) rfl
   have q1694 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q571 (⟨1048576000, 0, 0⟩) (⟨0, 1048576000, 0⟩) rfl
   have q1695 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1087 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
   have q1696 := @RankCircuits.Cash.Proof.both ℝ _ q590 q1108 (RankCircuits.Cash.Proof.leaf ⟨0, 1048576000, 0⟩ q571) q1563 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1694 q1695 q60
   have q1697 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1693 q1696 q60
   have q1698 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1697 q1692 q60
   have q1699 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1689 q1698 q60
   have q1700 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1688 q1699 q60
   have q1701 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1675 q1700 (@RankCircuits.Cash.Proof.azr ℝ q6 q1280)
   have q1702 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q1227 q1653 q1701
   have q1703 := RankCircuits.Cash.L.packD _ RankCircuits.Cash.Proof.Kind.gt q1702
   have q1705 := fun (q83 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q73) 5) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q84 q85 q87
     (@RankCircuits.Cash.Proof.azr ℝ _ _) _ _ 6 1 (RankCircuits.Cash.L.refute _ _ q168) q169 (@RankCircuits.Cash.L.negD ℝ _ _ _ 5 q82 q83) q1703 rfl
   have q1706 := RankCircuits.Cash.L.negD _ _ _ q82 (RankCircuits.Cash.L.refute _ _ q1705)
   have q1707 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q48) RankCircuits.Cash.Proof.Kind.gt q1706
   let q1710 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q62
   let q1711 := RankCircuits.Cash.Proof.node q1710 q49
   have q1712 := And.right (@RankCircuits.Cash.Rules.max_rule ℝ q6 q43 0)
   have q1720 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q1710
   let q1721 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q47
   have q1722 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q1721
   have q1723 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q59 (@RankCircuits.Cash.Proof.azl ℝ q6 q1710)
   let q1724 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1721) 1 RankCircuits.Cash.Proof.eps
   have q1725 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1724 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q1726 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1710) 1 RankCircuits.Cash.Proof.eps)
   have q1727 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1725 (@RankCircuits.Cash.Proof.azr ℝ q6 q1726)
   have q1728 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q47) rfl
   have q1729 := RankCircuits.Cash.L.posScaleD _ _ _ _ q75 q1728 (RankCircuits.Cash.L.refute _ _ q168)
   have q1731 := @RankCircuits.Cash.L.topD ℝ q6 (RankCircuits.Cash.Proof.node q1726 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1724))
   have q1739 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q62) rfl
   have q1740 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q44) (@Eq.refl Bool true)
   have q1741 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q62) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q44)
   have q1742 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1739 q1740 q1741
   have q1745 := fun (q1 : ¬Nat.cast (l e) ≤ 2 * q5) => have q58 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q57 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q65 := (RankCircuits.Cash.L.negD _ _ 1 q64
     (RankCircuits.Cash.L.packD _ _ q58) :); have q69 := (RankCircuits.Cash.L.posScaleD _ _ _ 2 q54 q68 q65 :); have q74 := (@RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q73 (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 1⟩ q62)) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q72 q69) :); have q79 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q74 q75 q78 :);
     have q1708 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q79 q1707 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ q48 _ q73 _
     (@RankCircuits.Cash.Proof.aLeaf ℝ _ q47 _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q73)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q1730 := (RankCircuits.Cash.L.posScaleD _ _ _ 1 q75 q78
     (RankCircuits.Cash.L.negD _ _ _ q72 q69) :); have q1733 := (fun (q1719 : RankCircuits.Cash.L.D q1710 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q1720 q1722 q1723 q1727 _ _ _ _ q1719 q1729 q1730 q1731
     (@Eq.refl Bool true) :); have q1734 := (@RankCircuits.Cash.L.weaken ℝ _ q1710 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1733) :); have q1736 := (fun (q1717 : q61 = 0) =>
     have q1718 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q61 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) (@RankCircuits.Cash.Proof.normNeg ℝ _ q61 q1710 _
     (@RankCircuits.Cash.Proof.normAtom ℝ _ q61) q63) (@RankCircuits.Cash.Proof.azl ℝ _ _)) q1717 :); have q1735 := (RankCircuits.Cash.L.intersect _ 4 3 (RankCircuits.Cash.L.packD _ _ q1718) (RankCircuits.Cash.L.negD _ _ _ q63 q1734) :);
     (RankCircuits.Cash.L.botD _ q1735 :) :); have q1737 := (fun (q1709 : RankCircuits.Cash.L.D q1711 3) => have q1716 := (fun (q1713 : q61 = q43) => have q1714 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _
     (@RankCircuits.Cash.Proof.normSub ℝ _ q43 q61 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q43) (@RankCircuits.Cash.Proof.normNeg ℝ _ q61 q1710 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q61) q63)
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) q1713 :); have q1715 := (RankCircuits.Cash.L.intersect _ 4 3 (RankCircuits.Cash.L.packD _ _ q1714) (@RankCircuits.Cash.L.negD ℝ _ q1711 _ 3
     (@RankCircuits.Cash.Proof.both ℝ _ q1710 q49 _ _ _ _ _ q63 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q44 _ _ (@Eq.refl Bool true)) q60) q1709) :); (RankCircuits.Cash.L.botD _ q1715 :) :); (Or.elim (And.right q1712) q1716 q1736 :) :);
     have q1738 := (@RankCircuits.Cash.L.unpackD ℝ q6 q1711 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1737) :); have q1743 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q1708
     (RankCircuits.Cash.Proof.heqMul _ _ _ q1738 q1742) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ q1710 _ _ _ q63 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q1744 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q53 q1743 (@RankCircuits.Cash.Proof.both ℝ _ _ q49 _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ q48 _ q73 _ _ _ q80 q70 q60)
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q44 _ _ (@Eq.refl Bool true)) q60) :); (RankCircuits.Cash.Proof.hfalse q1744 :)
   exact Classical.byContradiction q1745)

set_option maxHeartbeats 4000000 in
theorem m_upper (Z) : m e Z * Z.mass ≤ (1 + e.s^10) * l e := by
  have : (1:ℝ) ≤ e.s^10 * l e := by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := e.s
                                     let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                     let q5 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (l e)) 1 RankCircuits.Cash.Proof.eps
                                     let q6 := RankCircuits.Cash.Proof.pre q2 10 q5
                                     let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                     let q8 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q7) 1 RankCircuits.Cash.Proof.eps
                                     let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                     have q10 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q7
                                     have q11 := @RankCircuits.Cash.L.linkOne ℝ q4 RankCircuits.Cash.L.Rules.realLaw
                                     have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q13 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.azl ℝ q4 q7)
                                     have q15 := RankCircuits.Cash.Proof.preL q2 _ _ _ 10 (@RankCircuits.Cash.Proof.epsL ℝ q4 q5)
                                     have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                                     let q18 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 10 RankCircuits.Cash.Proof.eps)
                                     have q19 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                     have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 5 5 q19) rfl
                                     let q22 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 5 RankCircuits.Cash.Proof.eps)
                                     have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q19) rfl
                                     let q25 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 4 RankCircuits.Cash.Proof.eps)
                                     have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q19) rfl
                                     let q28 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 2 RankCircuits.Cash.Proof.eps)
                                     have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q19) rfl
                                     have q30 := And.right (And.right (And.right (And.right (eps_small e))))
                                     have q31 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)
                                       (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q30
                                     have q33 := fun (q27 : RankCircuits.Cash.L.D q28 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q29 1 1 _ (RankCircuits.Cash.L.packD _ _ q31) (RankCircuits.Cash.L.packD _ _ q31) q27 rfl
                                     have q35 := fun (q24 : RankCircuits.Cash.L.D q25 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ _ _ (RankCircuits.Cash.L.refute _ _ q33) (RankCircuits.Cash.L.refute _ _ q33) q24 rfl
                                     have q37 := fun (q21 : RankCircuits.Cash.L.D q22 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q23 _ 1 _ (RankCircuits.Cash.L.refute _ _ q35) (RankCircuits.Cash.L.packD _ _ q31) q21 rfl
                                     have q39 := fun (q17 : RankCircuits.Cash.L.D q18 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q20 _ _ _ (RankCircuits.Cash.L.refute _ _ q37) (RankCircuits.Cash.L.refute _ _ q37) q17 rfl
                                     let q41 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                     have q42 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q41
                                     let q44 := e.eps
                                     let q45 := q44⁻¹
                                     let q46 := RankCircuits.Cash.Proof.pre q45 4000 RankCircuits.Cash.Proof.eps
                                     let q47 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q46
                                     have q48 := RankCircuits.Cash.Proof.preB q45 _ _ _ 2000 2000 q19
                                     have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                                     let q51 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q45 2000 RankCircuits.Cash.Proof.eps)
                                     have q52 := RankCircuits.Cash.Proof.preB q45 _ _ _ 1000 1000 q19
                                     have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 rfl
                                     let q55 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q45 1000 RankCircuits.Cash.Proof.eps)
                                     have q56 := RankCircuits.Cash.Proof.preB q45 _ _ _ 500 500 q19
                                     have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
                                     let q59 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q45 500 RankCircuits.Cash.Proof.eps)
                                     have q60 := RankCircuits.Cash.Proof.preB q45 _ _ _ 250 250 q19
                                     have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
                                     let q63 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q45 250 RankCircuits.Cash.Proof.eps)
                                     have q64 := RankCircuits.Cash.Proof.preB q45 _ _ _ 125 125 q19
                                     have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
                                     let q67 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q45 125 RankCircuits.Cash.Proof.eps)
                                     have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q45 _ _ _ 124 1 q19) rfl
                                     let q70 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q45 124 RankCircuits.Cash.Proof.eps)
                                     have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q45 _ _ _ 62 62 q19) rfl
                                     let q73 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q45 62 RankCircuits.Cash.Proof.eps)
                                     have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q45 _ _ _ 31 31 q19) rfl
                                     let q76 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q45 31 RankCircuits.Cash.Proof.eps)
                                     have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q45 _ _ _ 30 1 q19) rfl
                                     let q79 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q45 30 RankCircuits.Cash.Proof.eps)
                                     have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q45 _ _ _ 15 15 q19) rfl
                                     let q82 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q45 15 RankCircuits.Cash.Proof.eps)
                                     have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q45 _ _ _ 14 1 q19) rfl
                                     let q85 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q45 14 RankCircuits.Cash.Proof.eps)
                                     have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q45 _ _ _ 7 7 q19) rfl
                                     let q88 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q45 7 RankCircuits.Cash.Proof.eps)
                                     have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q45 _ _ _ 6 1 q19) rfl
                                     let q91 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q45 6 RankCircuits.Cash.Proof.eps)
                                     have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q45 _ _ _ 3 3 q19) rfl
                                     let q94 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q45 3 RankCircuits.Cash.Proof.eps)
                                     have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q45 _ _ _ 2 1 q19) rfl
                                     let q97 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q45 2 RankCircuits.Cash.Proof.eps)
                                     have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q45 _ _ _ 1 1 q19) rfl
                                     have q100 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q4 q44)
                                     let q106 := RankCircuits.Cash.Proof.pre q44 1 RankCircuits.Cash.Proof.eps
                                     have q107 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q106 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q108 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q44) q107
                                     have q109 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q106)
                                     have q110 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q108 q109
                                     have q112 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q44 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q44)
                                       (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (And.right (eps_small e)))
                                     have q113 := RankCircuits.Cash.L.negD _ _ 1 q107 (RankCircuits.Cash.L.packD _ _ q112)
                                     have q115 := fun (q105 : q44 ≤ 0) => have q111 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q110 q105 :); have q114 := (RankCircuits.Cash.L.intersect _ 5 2
                                       (RankCircuits.Cash.L.packD _ _ q111) q113 :); (RankCircuits.Cash.L.botD _ q114 :)
                                     have q116 := fun (q99 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q45 1 RankCircuits.Cash.Proof.eps)) 6) => have q104 := (fun (q101 : 0 < q44⁻¹) =>
                                       have q102 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q44 q44 _ _
                                       (@RankCircuits.Cash.Proof.normAtom ℝ _ q44) (@RankCircuits.Cash.Proof.normAtom ℝ _ q44) (@RankCircuits.Cash.Proof.normAtom ℝ _ q45)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                                       (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q101 :); have q103 := (RankCircuits.Cash.L.intersect _ 1 _
                                       (RankCircuits.Cash.L.packD _ _ q102) q99 :); (RankCircuits.Cash.L.botD _ q103 :) :); (Or.elim (And.left (And.right q100)) q104 q115 :)
                                     have q118 := fun (q96 : RankCircuits.Cash.L.D q97 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q98 _ _ _ (RankCircuits.Cash.L.refute _ _ q116) (RankCircuits.Cash.L.refute _ _ q116) q96 rfl
                                     have q120 := fun (q93 : RankCircuits.Cash.L.D q94 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q95 _ _ _ (RankCircuits.Cash.L.refute _ _ q118) (RankCircuits.Cash.L.refute _ _ q116) q93 rfl
                                     have q122 := fun (q90 : RankCircuits.Cash.L.D q91 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q92 _ _ _ (RankCircuits.Cash.L.refute _ _ q120) (RankCircuits.Cash.L.refute _ _ q120) q90 rfl
                                     have q124 := fun (q87 : RankCircuits.Cash.L.D q88 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q89 _ _ _ (RankCircuits.Cash.L.refute _ _ q122) (RankCircuits.Cash.L.refute _ _ q116) q87 rfl
                                     have q126 := fun (q84 : RankCircuits.Cash.L.D q85 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q86 _ _ _ (RankCircuits.Cash.L.refute _ _ q124) (RankCircuits.Cash.L.refute _ _ q124) q84 rfl
                                     have q128 := fun (q81 : RankCircuits.Cash.L.D q82 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q83 _ _ _ (RankCircuits.Cash.L.refute _ _ q126) (RankCircuits.Cash.L.refute _ _ q116) q81 rfl
                                     have q130 := fun (q78 : RankCircuits.Cash.L.D q79 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q80 _ _ _ (RankCircuits.Cash.L.refute _ _ q128) (RankCircuits.Cash.L.refute _ _ q128) q78 rfl
                                     have q132 := fun (q75 : RankCircuits.Cash.L.D q76 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q77 _ _ _ (RankCircuits.Cash.L.refute _ _ q130) (RankCircuits.Cash.L.refute _ _ q116) q75 rfl
                                     have q134 := fun (q72 : RankCircuits.Cash.L.D q73 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q74 _ _ _ (RankCircuits.Cash.L.refute _ _ q132) (RankCircuits.Cash.L.refute _ _ q132) q72 rfl
                                     have q136 := fun (q69 : RankCircuits.Cash.L.D q70 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q71 _ _ _ (RankCircuits.Cash.L.refute _ _ q134) (RankCircuits.Cash.L.refute _ _ q134) q69 rfl
                                     have q138 := fun (q66 : RankCircuits.Cash.L.D q67 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q68 _ _ _ (RankCircuits.Cash.L.refute _ _ q136) (RankCircuits.Cash.L.refute _ _ q116) q66 rfl
                                     have q140 := fun (q62 : RankCircuits.Cash.L.D q63 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q65 _ _ _ (RankCircuits.Cash.L.refute _ _ q138) (RankCircuits.Cash.L.refute _ _ q138) q62 rfl
                                     have q142 := fun (q58 : RankCircuits.Cash.L.D q59 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q61 _ _ _ (RankCircuits.Cash.L.refute _ _ q140) (RankCircuits.Cash.L.refute _ _ q140) q58 rfl
                                     have q144 := fun (q54 : RankCircuits.Cash.L.D q55 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q57 _ _ _ (RankCircuits.Cash.L.refute _ _ q142) (RankCircuits.Cash.L.refute _ _ q142) q54 rfl
                                     have q146 := fun (q50 : RankCircuits.Cash.L.D q51 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q53 _ _ _ (RankCircuits.Cash.L.refute _ _ q144) (RankCircuits.Cash.L.refute _ _ q144) q50 rfl
                                     have q148 := fun (q43 : RankCircuits.Cash.L.D q47 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q49 _ _ _ (RankCircuits.Cash.L.refute _ _ q146) (RankCircuits.Cash.L.refute _ _ q146) q43 rfl
                                     have q149 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast (l e))
                                     have q150 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q45 1 _ q97 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q45 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q45)) q98)
                                       (@RankCircuits.Cash.Proof.normAtom ℝ q4 q45) q95
                                     have q151 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q150 q92
                                     have q152 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q151 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q45) q89
                                     have q153 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q152 q86
                                     have q154 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q153 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q45) q83
                                     have q155 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q154 q80
                                     have q156 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q155 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q45) q77
                                     have q157 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q156 q74
                                     have q158 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q157 q71
                                     have q159 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q158 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q45) q68
                                     have q160 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q159 q65
                                     have q161 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q160 q61
                                     have q162 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q161 q57
                                     have q163 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q162 q53
                                     have q164 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q163 q49
                                     have q165 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q166 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q149 (RankCircuits.Cash.Proof.normNeg _ _ _ q164 q165) (@RankCircuits.Cash.Proof.ajs ℝ _ q41 _)
                                     have q167 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q166 (l_lower e)
                                     have q168 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q169 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q170 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                     have q171 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q168 q169 q170
                                     have q172 := RankCircuits.Cash.L.negD _ _ 5 q171 (RankCircuits.Cash.L.packD _ _ q167)
                                     have q173 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q47
                                     have q174 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q175 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q174 (@RankCircuits.Cash.Proof.azr ℝ q4 q47)
                                     let q176 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q41) 1 RankCircuits.Cash.Proof.eps
                                     have q177 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q176 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     let q178 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q47) 1 RankCircuits.Cash.Proof.eps
                                     let q179 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q178
                                     have q180 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q177 (@RankCircuits.Cash.Proof.azl ℝ q4 q179)
                                     have q181 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q176 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q182 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q178 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     let q183 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q176
                                     let q184 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q178
                                     let q185 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q176
                                     have q186 := @RankCircuits.Cash.Proof.both ℝ _ q183 q184 q185 q179 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q181 q182 q170
                                     let q187 := RankCircuits.Cash.Proof.node q183 q184
                                     have q188 := RankCircuits.Cash.L.negD _ _ _ q186 (@RankCircuits.Cash.L.topD ℝ q4 q187)
                                     have q190 := fun (q40 : RankCircuits.Cash.L.D q41 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q173 q42 q175 q180 _ _ 6 7 (RankCircuits.Cash.L.refute _ _ q148) q40 q172 q188
                                       (@Eq.refl Bool true)
                                     have q192 := fun (q14 : RankCircuits.Cash.L.D q7 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q16 _ _ _ (RankCircuits.Cash.L.refute _ _ q39) (RankCircuits.Cash.L.refute _ _ q190) q14 rfl
                                     have q193 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                     have q194 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q2 1 _ q28 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _
                                       (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q29) q26
                                     have q195 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q194 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q23
                                     have q196 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q195 q20
                                     have q197 := @RankCircuits.Cash.Proof.normMul ℝ _ (q2 ^ 10 :) (Nat.cast (l e)) q18 q41 q7 q196 q149 q16
                                     have q198 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q199 := @RankCircuits.Cash.Proof.normNeg ℝ _ (q2 ^ 10 * Nat.cast (l e) :) q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6) q197 q198
                                     have q200 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q199 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q202 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q203 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q204 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6) (RankCircuits.Cash.Proof.leaf
                                       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q7 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q202 q203 q170
                                     have q208 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     let q212 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q94) 1 RankCircuits.Cash.Proof.eps
                                     let q213 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q212
                                     let q214 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q97) 1 RankCircuits.Cash.Proof.eps
                                     let q215 := RankCircuits.Cash.Proof.pre (Real.log q45) 1 RankCircuits.Cash.Proof.eps
                                     let q216 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q215
                                     let q217 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q213 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q214)) q216
                                     have q218 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q97
                                     have q219 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q94
                                     have q220 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Real.log q45)
                                     have q221 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q45) q220
                                     let q222 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q214
                                     let q223 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q215
                                     have q224 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q215 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q225 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q214 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q226 := @RankCircuits.Cash.Proof.left1 ℝ _ q213 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q214) q222 RankCircuits.Cash.Proof.z q213 q225 (@RankCircuits.Cash.Proof.azr ℝ q4 q213)
                                     have q227 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q226 q224 (@RankCircuits.Cash.Proof.azr ℝ q4 q213)
                                     have q228 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q218 q221 q219 q95 (@RankCircuits.Cash.Proof.aj ℝ q4 q222 q223) q227
                                     have q229 := @RankCircuits.Cash.L.weaken ℝ _ q94 1 3 rfl (RankCircuits.Cash.L.refute _ _ q120)
                                     have q231 := fun (q211 : RankCircuits.Cash.L.D q217 3) => RankCircuits.Cash.L.orClash _ _ _ _ q228 q229 q211
                                     have q232 := @RankCircuits.Cash.L.unpackD ℝ q4 q217 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q231)
                                     have q233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q215) (@Eq.refl Bool true)
                                     have q234 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q212) (@Eq.refl Bool true)
                                     have q235 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q214) (@Eq.refl Bool true)
                                     let q236 := RankCircuits.Cash.Proof.leaf ⟨1024, 0, 0⟩ q212
                                     let q237 := RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ q214
                                     have q238 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q234 q235 (@RankCircuits.Cash.Proof.aj ℝ q4 q236 q237)
                                     have q239 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q236 q237) (RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ q215)
                                     have q240 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q238 q233 q239
                                     let q242 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q67) 1 RankCircuits.Cash.Proof.eps
                                     let q243 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q242
                                     let q244 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q70) 1 RankCircuits.Cash.Proof.eps
                                     let q245 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q243 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q244)) q216
                                     have q246 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q70
                                     have q247 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q67
                                     let q248 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q244
                                     have q249 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q244 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q250 := @RankCircuits.Cash.Proof.left1 ℝ _ q243 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q244) q248 RankCircuits.Cash.Proof.z q243 q249 (@RankCircuits.Cash.Proof.azr ℝ q4 q243)
                                     have q251 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q250 q224 (@RankCircuits.Cash.Proof.azr ℝ q4 q243)
                                     have q252 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q246 q221 q247 q68 (@RankCircuits.Cash.Proof.aj ℝ q4 q248 q223) q251
                                     have q253 := @RankCircuits.Cash.L.weaken ℝ _ q67 1 3 rfl (RankCircuits.Cash.L.refute _ _ q138)
                                     have q255 := fun (q241 : RankCircuits.Cash.L.D q245 3) => RankCircuits.Cash.L.orClash _ _ _ _ q252 q253 q241
                                     have q256 := @RankCircuits.Cash.L.unpackD ℝ q4 q245 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q255)
                                     have q257 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q215) rfl
                                     have q258 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q242) (@Eq.refl Bool true)
                                     have q259 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q244) (@Eq.refl Bool true)
                                     let q260 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q242
                                     let q261 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q244
                                     have q262 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q258 q259 (@RankCircuits.Cash.Proof.aj ℝ q4 q260 q261)
                                     have q263 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q260 q261) (RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q215)
                                     have q264 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q262 q257 q263
                                     have q265 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q215 (⟨0, 1024, 0⟩) (⟨0, 32, 0⟩) (⟨0, 1056, 0⟩) rfl
                                     let q266 := RankCircuits.Cash.Proof.node q236 q260
                                     have q267 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q236 q260) (@RankCircuits.Cash.Proof.aj ℝ q4 q266 q261)
                                     let q268 := RankCircuits.Cash.Proof.node q266 q261
                                     have q269 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q267 (@RankCircuits.Cash.Proof.aj ℝ q4 q268 q237)
                                     have q270 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q268 q237) (RankCircuits.Cash.Proof.leaf ⟨0, 1056, 0⟩ q215)
                                     have q271 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q269 q265 q270
                                     have q272 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q232 q240) (RankCircuits.Cash.Proof.heqMul _ _ _ q256 q264) q271
                                     have q273 := RankCircuits.Cash.Proof.preB q2 _ _ _ 31250 31250 q19
                                     have q274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q273 rfl
                                     have q275 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 31250 RankCircuits.Cash.Proof.eps))
                                     have q276 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 62500 RankCircuits.Cash.Proof.eps))
                                     let q277 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 31250 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                                     have q278 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q277 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q279 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q277 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q280 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 62500 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                                     let q281 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q280
                                     have q282 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q279 (@RankCircuits.Cash.Proof.azr ℝ q4 q281)
                                     have q283 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q275 q276 q274 q278 q282
                                     have q284 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q283)
                                     have q285 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64000, 0⟩) (⟨0, 64000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q280) (@Eq.refl Bool true)
                                     have q286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 64000, 0⟩) (⟨128000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q277) (@Eq.refl Bool true)
                                     let q287 := RankCircuits.Cash.Proof.leaf ⟨0, 64000, 0⟩ q280
                                     let q288 := RankCircuits.Cash.Proof.leaf ⟨128000, 0, 0⟩ q277
                                     have q289 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q285 q286 (@RankCircuits.Cash.Proof.aj ℝ q4 q287 q288)
                                     let q291 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q18) 1 RankCircuits.Cash.Proof.eps
                                     let q292 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q291
                                     let q293 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q9 q185) q292
                                     have q294 := @RankCircuits.Cash.L.weaken ℝ _ q7 1 3 rfl (RankCircuits.Cash.L.refute _ _ q192)
                                     have q296 := fun (q290 : RankCircuits.Cash.L.D q293 3) => RankCircuits.Cash.L.orClash _ _ _ _ (@RankCircuits.Cash.L.prodLinked ℝ _ _ q18 q41 q7 _ q183 q9 _ q293
                                       (@RankCircuits.Cash.L.linkAtom ℝ _ _ q18) q42 q10 q16 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q183) (@RankCircuits.Cash.Proof.both ℝ _ _ q292 q183 _ q9 _ q9
                                       (@RankCircuits.Cash.Proof.left1 ℝ _ q9 q185 q183 _ q9 q177 (@RankCircuits.Cash.Proof.azr ℝ q4 q9)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q291 _ _ (@Eq.refl Bool true))
                                       (@RankCircuits.Cash.Proof.azr ℝ q4 q9))) q294 q290
                                     have q297 := @RankCircuits.Cash.L.unpackD ℝ q4 q293 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q296)
                                     have q298 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q284 q289) q297 (@RankCircuits.Cash.Proof.both ℝ _ q287 q288 _ q292 _ _ _
                                       (@RankCircuits.Cash.Proof.right0 ℝ _ q9 q185 q287 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q287 q9) (@RankCircuits.Cash.Proof.aj ℝ _ _ q185)) (@RankCircuits.Cash.Proof.aj ℝ _ q288 q292)
                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     have q299 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q73
                                     let q300 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q73) 1 RankCircuits.Cash.Proof.eps
                                     have q301 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q300 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q302 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q300 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q303 := @RankCircuits.Cash.Proof.left1 ℝ _ q248 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q300) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q300) RankCircuits.Cash.Proof.z q248 q302
                                       (@RankCircuits.Cash.Proof.azr ℝ q4 q248)
                                     have q304 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q299 q246 q71 q301 q303
                                     have q305 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q304)
                                     have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q244) rfl
                                     have q307 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32, 0, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q300) (@Eq.refl Bool true)
                                     let q308 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q244
                                     let q309 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q300
                                     have q310 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q306 q307 (@RankCircuits.Cash.Proof.aj ℝ q4 q308 q309)
                                     have q311 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q59
                                     have q312 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q55
                                     let q313 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q59) 1 RankCircuits.Cash.Proof.eps
                                     have q314 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q313 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q315 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q313 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q316 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q55) 1 RankCircuits.Cash.Proof.eps
                                     let q317 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q316
                                     have q318 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q315 (@RankCircuits.Cash.Proof.azr ℝ q4 q317)
                                     have q319 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q311 q312 q57 q314 q318
                                     have q320 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q319)
                                     have q321 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q316) (@Eq.refl Bool true)
                                     have q322 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q313) (@Eq.refl Bool true)
                                     let q323 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q316
                                     let q324 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q313
                                     have q325 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q321 q322 (@RankCircuits.Cash.Proof.aj ℝ q4 q323 q324)
                                     have q326 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q305 q310) (RankCircuits.Cash.Proof.heqMul _ _ _ q320 q325) (@RankCircuits.Cash.Proof.right0 ℝ _ q323 q324 _ _ _
                                       (@RankCircuits.Cash.Proof.left0 ℝ _ q308 q309 q323 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q308 q323) (@RankCircuits.Cash.Proof.aj ℝ _ _ q309)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q324))
                                     have q327 := RankCircuits.Cash.Proof.preB q2 _ _ _ 488 488 q19
                                     have q328 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q327 rfl
                                     let q329 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 488 RankCircuits.Cash.Proof.eps)
                                     have q330 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q329
                                     let q331 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 976 RankCircuits.Cash.Proof.eps)
                                     have q332 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q331
                                     let q333 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q329) 1 RankCircuits.Cash.Proof.eps
                                     have q334 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q333 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q335 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q333 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q336 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q331) 1 RankCircuits.Cash.Proof.eps
                                     let q337 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q336
                                     have q338 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q335 (@RankCircuits.Cash.Proof.azr ℝ q4 q337)
                                     have q339 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q330 q332 q328 q334 q338
                                     have q340 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q339)
                                     have q341 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4096000, 0⟩) (⟨0, 4096000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q336) (@Eq.refl Bool true)
                                     have q342 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4096000, 0⟩) (⟨8192000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q333) (@Eq.refl Bool true)
                                     let q343 := RankCircuits.Cash.Proof.leaf ⟨0, 4096000, 0⟩ q336
                                     let q344 := RankCircuits.Cash.Proof.leaf ⟨8192000, 0, 0⟩ q333
                                     have q345 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q341 q342 (@RankCircuits.Cash.Proof.aj ℝ q4 q343 q344)
                                     let q346 := RankCircuits.Cash.Proof.node q308 q323
                                     let q347 := RankCircuits.Cash.Proof.node q346 q343
                                     have q348 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q346 q343) (@RankCircuits.Cash.Proof.aj ℝ q4 q347 q309)
                                     let q349 := RankCircuits.Cash.Proof.node q347 q309
                                     have q350 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q348 (@RankCircuits.Cash.Proof.aj ℝ q4 q349 q324)
                                     have q351 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q349 q324) q344
                                     have q352 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q350 q351
                                     have q353 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q326 (RankCircuits.Cash.Proof.heqMul _ _ _ q340 q345) q352
                                     have q354 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q76
                                     let q355 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q76) 1 RankCircuits.Cash.Proof.eps
                                     have q356 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q355 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q357 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q355 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q358 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q300)
                                     have q359 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q357 q358
                                     have q360 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q354 q299 q74 q356 q359
                                     have q361 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q360)
                                     have q362 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q300) rfl
                                     have q363 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨64, 0, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q355) (@Eq.refl Bool true)
                                     let q364 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q355
                                     have q365 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q300) q364
                                     have q366 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q362 q363 q365
                                     have q367 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q300 (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) rfl
                                     have q368 := @RankCircuits.Cash.Proof.left1 ℝ _ q347 q309 (RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q300) RankCircuits.Cash.Proof.z q347 q367 (@RankCircuits.Cash.Proof.azr ℝ q4 q347)
                                     have q369 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q368 (@RankCircuits.Cash.Proof.aj ℝ q4 q347 q324)
                                     have q370 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q347 q324) (RankCircuits.Cash.Proof.node q344 q364)
                                     have q371 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q369 (@RankCircuits.Cash.Proof.aj ℝ q4 q344 q364) q370
                                     have q372 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q353 (RankCircuits.Cash.Proof.heqMul _ _ _ q361 q366) q371
                                     let q373 := RankCircuits.Cash.Proof.node q287 q9
                                     let q374 := RankCircuits.Cash.Proof.node q373 q347
                                     have q375 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q373 q347) (@RankCircuits.Cash.Proof.aj ℝ q4 q374 q324)
                                     let q376 := RankCircuits.Cash.Proof.node q364 q185
                                     have q377 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q185 q364) (@RankCircuits.Cash.Proof.aj ℝ q4 q344 q376)
                                     let q378 := RankCircuits.Cash.Proof.node q374 q324
                                     let q379 := RankCircuits.Cash.Proof.node q344 q376
                                     have q380 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q375 q377 (@RankCircuits.Cash.Proof.aj ℝ q4 q378 q379)
                                     have q381 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q378 q379) (RankCircuits.Cash.Proof.node q288 q292)
                                     have q382 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q380 q381
                                     have q383 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q298 q372 q382
                                     have q384 := RankCircuits.Cash.Proof.preB q2 _ _ _ 500000 500000 q19
                                     have q385 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q384 rfl
                                     let q386 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 500000 RankCircuits.Cash.Proof.eps)
                                     have q387 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q386
                                     let q388 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1000000 RankCircuits.Cash.Proof.eps)
                                     have q389 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q388
                                     let q390 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q386) 1 RankCircuits.Cash.Proof.eps
                                     have q391 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q390 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q392 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q390 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q393 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q388) 1 RankCircuits.Cash.Proof.eps
                                     let q394 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q393
                                     have q395 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q392 (@RankCircuits.Cash.Proof.azr ℝ q4 q394)
                                     have q396 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q387 q389 q385 q391 q395
                                     have q397 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q396)
                                     have q398 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4000, 0⟩) (⟨0, 4000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q393) (@Eq.refl Bool true)
                                     have q399 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4000, 0⟩) (⟨8000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q390) (@Eq.refl Bool true)
                                     let q400 := RankCircuits.Cash.Proof.leaf ⟨0, 4000, 0⟩ q393
                                     let q401 := RankCircuits.Cash.Proof.leaf ⟨8000, 0, 0⟩ q390
                                     have q402 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q398 q399 (@RankCircuits.Cash.Proof.aj ℝ q4 q400 q401)
                                     have q403 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                     have q404 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                     have q405 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q406 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                     have q407 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q405 q406
                                     have q408 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q404 q407)
                                     have q409 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q19 rfl
                                     have q410 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     have q411 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q410 rfl
                                     have q412 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q409 q411 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q413 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q403 q412 q408
                                     have q414 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                                       (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q413
                                     have q415 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨24428839652998328488481073423, 0, 6377499999⟩) rfl
                                     have q416 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨24428839652998328488481073423, 0, 6377499999⟩) (⟨24428839652998328488481073423, 0, 6377499999⟩) q19 rfl
                                     have q417 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨24428839652998328488481073423, 0, 6377499999⟩) (⟨0, 14097346136827491712680, 2550⟩) q410 rfl
                                     have q418 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q416 q417 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q419 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q414 q415 q418
                                     have q420 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q63
                                     let q421 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q63) 1 RankCircuits.Cash.Proof.eps
                                     have q422 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q421 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q423 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q421 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q424 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q313)
                                     have q425 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q423 q424
                                     have q426 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q420 q311 q61 q422 q425
                                     have q427 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q426)
                                     have q428 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q313) rfl
                                     have q429 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q421) (@Eq.refl Bool true)
                                     let q430 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q313
                                     let q431 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q421
                                     have q432 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q428 q429 (@RankCircuits.Cash.Proof.aj ℝ q4 q430 q431)
                                     have q433 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 15 15 q19) rfl
                                     let q434 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 15 RankCircuits.Cash.Proof.eps)
                                     have q435 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q434
                                     let q436 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 30 RankCircuits.Cash.Proof.eps)
                                     have q437 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q436
                                     let q438 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q434) 1 RankCircuits.Cash.Proof.eps
                                     have q439 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q438 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q440 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q438 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q441 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q436) 1 RankCircuits.Cash.Proof.eps
                                     let q442 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q441
                                     have q443 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q440 (@RankCircuits.Cash.Proof.azr ℝ q4 q442)
                                     have q444 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q435 q437 q433 q439 q443
                                     have q445 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q444)
                                     have q446 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 131072000, 0⟩) (⟨0, 131072000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q441) (@Eq.refl Bool true)
                                     have q447 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 131072000, 0⟩) (⟨262144000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q438) (@Eq.refl Bool true)
                                     let q448 := RankCircuits.Cash.Proof.leaf ⟨0, 131072000, 0⟩ q441
                                     have q449 := @RankCircuits.Cash.Proof.aj ℝ q4 q448 (RankCircuits.Cash.Proof.leaf ⟨262144000, 0, 0⟩ q438)
                                     have q450 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q446 q447 q449
                                     have q451 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q427 q432) (RankCircuits.Cash.Proof.heqMul _ _ _ q445 q450) (@RankCircuits.Cash.Proof.left0 ℝ _ q430 q431 _ _ _
                                       (@RankCircuits.Cash.Proof.right0 ℝ _ q448 _ q430 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q430 q448) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q431))
                                     let q453 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q438
                                     let q454 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 14 RankCircuits.Cash.Proof.eps)
                                     let q455 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q454) 1 RankCircuits.Cash.Proof.eps
                                     let q456 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                     let q457 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q456
                                     let q458 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q457) 1 RankCircuits.Cash.Proof.eps
                                     let q459 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q458
                                     let q460 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q453 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q455)) q459
                                     have q461 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q454
                                     have q462 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q457
                                     have q463 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 14 1 q19) rfl
                                     let q464 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q455
                                     let q465 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q458
                                     have q466 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q458 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q467 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q455 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q468 := @RankCircuits.Cash.Proof.left1 ℝ _ q453 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q455) q464 RankCircuits.Cash.Proof.z q453 q467 (@RankCircuits.Cash.Proof.azr ℝ q4 q453)
                                     have q469 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q468 q466 (@RankCircuits.Cash.Proof.azr ℝ q4 q453)
                                     have q470 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q461 q462 q435 q463 (@RankCircuits.Cash.Proof.aj ℝ q4 q464 q465) q469
                                     have q473 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 7 7 q19) rfl
                                     let q475 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 7 RankCircuits.Cash.Proof.eps)
                                     have q476 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 1 q19) rfl
                                     let q478 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 6 RankCircuits.Cash.Proof.eps)
                                     have q479 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q19) rfl
                                     let q481 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 3 RankCircuits.Cash.Proof.eps)
                                     have q482 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q19) rfl
                                     have q484 := fun (q480 : RankCircuits.Cash.L.D q481 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q482 _ 1 _ (RankCircuits.Cash.L.refute _ _ q33) (RankCircuits.Cash.L.packD _ _ q31) q480 rfl
                                     have q486 := fun (q477 : RankCircuits.Cash.L.D q478 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q479 _ _ _ (RankCircuits.Cash.L.refute _ _ q484) (RankCircuits.Cash.L.refute _ _ q484) q477 rfl
                                     have q488 := fun (q474 : RankCircuits.Cash.L.D q475 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q476 _ 1 _ (RankCircuits.Cash.L.refute _ _ q486) (RankCircuits.Cash.L.packD _ _ q31) q474 rfl
                                     have q490 := fun (q472 : RankCircuits.Cash.L.D q454 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q473 _ _ _ (RankCircuits.Cash.L.refute _ _ q488) (RankCircuits.Cash.L.refute _ _ q488) q472 rfl
                                     have q492 := fun (q471 : RankCircuits.Cash.L.D q434 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q463 _ 1 _ (RankCircuits.Cash.L.refute _ _ q490) (RankCircuits.Cash.L.packD _ _ q31) q471 rfl
                                     have q493 := @RankCircuits.Cash.L.weaken ℝ _ q434 1 3 rfl (RankCircuits.Cash.L.refute _ _ q492)
                                     have q495 := fun (q452 : RankCircuits.Cash.L.D q460 3) => RankCircuits.Cash.L.orClash _ _ _ _ q470 q493 q452
                                     have q496 := @RankCircuits.Cash.L.unpackD ℝ q4 q460 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q495)
                                     have q497 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 262144000, 0⟩) (⟨262144000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q458) rfl
                                     have q498 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 262144000, 0⟩) (⟨0, 262144000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q438) rfl
                                     have q499 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 262144000, 0⟩) (⟨262144000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q455) (@Eq.refl Bool true)
                                     let q500 := RankCircuits.Cash.Proof.leaf ⟨0, 262144000, 0⟩ q438
                                     let q501 := RankCircuits.Cash.Proof.leaf ⟨262144000, 0, 0⟩ q455
                                     have q502 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q498 q499 (@RankCircuits.Cash.Proof.aj ℝ q4 q500 q501)
                                     let q503 := RankCircuits.Cash.Proof.leaf ⟨262144000, 0, 0⟩ q458
                                     have q504 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q500 q501) q503
                                     have q505 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q502 q497 q504
                                     have q506 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q438 (⟨262144000, 0, 0⟩) (⟨0, 262144000, 0⟩) rfl
                                     let q507 := RankCircuits.Cash.Proof.node q430 q448
                                     have q508 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q506 (@RankCircuits.Cash.Proof.azr ℝ q4 q507)
                                     have q509 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q508 (@RankCircuits.Cash.Proof.aj ℝ q4 q507 q501)
                                     let q510 := RankCircuits.Cash.Proof.node q431 q503
                                     have q511 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q507 q501) q510
                                     have q512 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q509 (@RankCircuits.Cash.Proof.aj ℝ q4 q431 q503) q511
                                     have q513 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q451 (RankCircuits.Cash.Proof.heqMul _ _ _ q496 q505) q512
                                     let q515 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q88) 1 RankCircuits.Cash.Proof.eps
                                     let q516 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q515
                                     let q517 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q91) 1 RankCircuits.Cash.Proof.eps
                                     let q518 := RankCircuits.Cash.Proof.node q516 (RankCircuits.Cash.Proof.node q216 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q517))
                                     have q519 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q91
                                     have q520 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q88
                                     let q521 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q517
                                     have q522 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q517 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q523 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q224 q522 q170
                                     have q524 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q523 (@RankCircuits.Cash.Proof.azr ℝ q4 q516)
                                     have q525 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q519 q221 q520 q89 (@RankCircuits.Cash.Proof.ajs ℝ q4 q521 q223) q524
                                     have q526 := @RankCircuits.Cash.L.weaken ℝ _ q88 1 3 rfl (RankCircuits.Cash.L.refute _ _ q124)
                                     have q528 := fun (q514 : RankCircuits.Cash.L.D q518 3) => RankCircuits.Cash.L.orClash _ _ _ _ q525 q526 q514
                                     have q529 := @RankCircuits.Cash.L.unpackD ℝ q4 q518 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q528)
                                     have q530 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q515) (@Eq.refl Bool true)
                                     have q531 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q215) rfl
                                     have q532 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q517) rfl
                                     let q533 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 0⟩ q215
                                     let q534 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 0⟩ q517
                                     have q535 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q531 q532 (@RankCircuits.Cash.Proof.aj ℝ q4 q533 q534)
                                     let q536 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 0⟩ q515
                                     have q537 := @RankCircuits.Cash.Proof.aj ℝ q4 q536 (RankCircuits.Cash.Proof.node q533 q534)
                                     have q538 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q530 q535 q537
                                     have q539 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q513 (RankCircuits.Cash.Proof.heqMul _ _ _ q529 q538) (@RankCircuits.Cash.Proof.both ℝ _ _ q510 q536 _ _ _ _
                                       (@RankCircuits.Cash.Proof.left0 ℝ _ q507 q501 q536 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q507 q536) (@RankCircuits.Cash.Proof.aj ℝ _ _ q501)) (@RankCircuits.Cash.Proof.aj ℝ _ q510 _)
                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     have q540 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q419 q539 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                       (@RankCircuits.Cash.Proof.right0 ℝ _ _ q501 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q501)) (@RankCircuits.Cash.Proof.right1 ℝ _ q510 _ _ _ _
                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q510 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     let q541 := RankCircuits.Cash.Proof.node q534 q401
                                     have q542 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q401 q534) (@RankCircuits.Cash.Proof.aj ℝ q4 q533 q541)
                                     let q543 := RankCircuits.Cash.Proof.node q533 q541
                                     have q544 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 14097346136827491712680, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q543
                                     have q545 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q542 q544
                                     let q546 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 14097346136827491712680, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q543
                                     have q547 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q545 (@RankCircuits.Cash.Proof.aj ℝ q4 q510 q546)
                                     let q548 := RankCircuits.Cash.Proof.node q507 q536
                                     let q549 := RankCircuits.Cash.Proof.node q400 q548
                                     have q550 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨24428839652998328488481073423, 0, 6377499999⟩ RankCircuits.Cash.Proof.eps) q549
                                     have q551 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q400 q548) q550
                                     let q552 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨24428839652998328488481073423, 0, 6377499999⟩ RankCircuits.Cash.Proof.eps) q549
                                     have q553 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q551 (@RankCircuits.Cash.Proof.aj ℝ q4 q552 q501)
                                     have q554 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q552 q501) (RankCircuits.Cash.Proof.node q510 q546)
                                     have q555 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q553 q547 q554
                                     have q556 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q397 q402) q540 q555
                                     have q557 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q313 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                     have q558 := @RankCircuits.Cash.Proof.right0 ℝ _ q430 q448 q324 RankCircuits.Cash.Proof.z q448 q557 (@RankCircuits.Cash.Proof.azl ℝ q4 q448)
                                     let q559 := RankCircuits.Cash.Proof.node q448 q536
                                     have q560 := @RankCircuits.Cash.Proof.right0 ℝ _ q507 q536 q324 q448 q559 q558 (@RankCircuits.Cash.Proof.aj ℝ q4 q448 q536)
                                     have q561 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q560 (@RankCircuits.Cash.Proof.aj ℝ q4 q400 q559)
                                     let q562 := RankCircuits.Cash.Proof.node q400 q559
                                     have q563 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q561 (@RankCircuits.Cash.Proof.aj ℝ q4 q374 q562)
                                     let q564 := RankCircuits.Cash.Proof.node q374 q562
                                     have q565 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨24428839652998328488481073423, 0, 6377499999⟩ RankCircuits.Cash.Proof.eps) q564
                                     have q566 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q563 q565
                                     let q567 := RankCircuits.Cash.Proof.node q364 q501
                                     have q568 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q364 q501) (@RankCircuits.Cash.Proof.aj ℝ q4 q567 q185)
                                     let q569 := RankCircuits.Cash.Proof.node q567 q185
                                     have q570 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q568 (@RankCircuits.Cash.Proof.aj ℝ q4 q344 q569)
                                     let q571 := RankCircuits.Cash.Proof.node q344 q569
                                     have q572 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨24428839652998328488481073423, 0, 6377499999⟩ RankCircuits.Cash.Proof.eps) q564) q571
                                     have q573 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q566 q570 q572
                                     let q574 := RankCircuits.Cash.Proof.node q288 q503
                                     have q575 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q288 q503) (@RankCircuits.Cash.Proof.aj ℝ q4 q431 q574)
                                     let q576 := RankCircuits.Cash.Proof.node q533 q292
                                     have q577 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q292 q533) (@RankCircuits.Cash.Proof.aj ℝ q4 q576 q541)
                                     let q578 := RankCircuits.Cash.Proof.node q576 q541
                                     have q579 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 14097346136827491712680, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q578
                                     have q580 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q577 q579
                                     let q581 := RankCircuits.Cash.Proof.node q431 q574
                                     have q582 := @RankCircuits.Cash.Proof.aj ℝ q4 q581 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 14097346136827491712680, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q578)
                                     have q583 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q575 q580 q582
                                     have q584 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q573 q583 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q585 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q383 q556 q584
                                     have q586 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q244 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                     have q587 := @RankCircuits.Cash.Proof.right0 ℝ _ q308 q323 q261 RankCircuits.Cash.Proof.z q323 q586 (@RankCircuits.Cash.Proof.azl ℝ q4 q323)
                                     let q588 := RankCircuits.Cash.Proof.node q323 q343
                                     have q589 := @RankCircuits.Cash.Proof.right0 ℝ _ q346 q343 q261 q323 q588 q587 (@RankCircuits.Cash.Proof.aj ℝ q4 q323 q343)
                                     have q590 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q589 (@RankCircuits.Cash.Proof.aj ℝ q4 q373 q588)
                                     let q591 := RankCircuits.Cash.Proof.node q373 q588
                                     have q592 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q590 (@RankCircuits.Cash.Proof.aj ℝ q4 q591 q562)
                                     have q593 := @RankCircuits.Cash.Proof.ajs ℝ q4 q236 (RankCircuits.Cash.Proof.leaf ⟨24428839652998328488481073423, 0, 6377499999⟩ RankCircuits.Cash.Proof.eps)
                                     let q594 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨24428839652998328488481073423, 0, 6377499999⟩ RankCircuits.Cash.Proof.eps) q236
                                     have q595 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q593 (@RankCircuits.Cash.Proof.aj ℝ q4 q594 q260)
                                     let q596 := RankCircuits.Cash.Proof.node q594 q260
                                     let q597 := RankCircuits.Cash.Proof.node q591 q562
                                     have q598 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q595 q592 (@RankCircuits.Cash.Proof.aj ℝ q4 q596 q597)
                                     have q599 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q596 q597) (RankCircuits.Cash.Proof.node q237 q571)
                                     have q600 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q598 (@RankCircuits.Cash.Proof.aj ℝ q4 q237 q571) q599
                                     have q601 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q215 (⟨0, 1056, 0⟩) (⟨0, 512, 0⟩) (⟨0, 1568, 0⟩) rfl
                                     let q602 := RankCircuits.Cash.Proof.leaf ⟨0, 1568, 0⟩ q215
                                     have q603 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q601 (@RankCircuits.Cash.Proof.aj ℝ q4 q602 q292)
                                     let q604 := RankCircuits.Cash.Proof.node q602 q292
                                     have q605 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q603 (@RankCircuits.Cash.Proof.aj ℝ q4 q604 q541)
                                     let q606 := RankCircuits.Cash.Proof.node q604 q541
                                     have q607 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 14097346136827491712680, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q606
                                     have q608 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q605 q607
                                     have q609 := @RankCircuits.Cash.Proof.aj ℝ q4 q581 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 14097346136827491712680, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q606)
                                     have q610 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q608 q609
                                     have q611 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q600 q610 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q612 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q272 q585 q611
                                     have q613 := RankCircuits.Cash.Proof.preB q2 _ _ _ 1953 1953 q19
                                     have q614 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q613 rfl
                                     let q615 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1953 RankCircuits.Cash.Proof.eps)
                                     have q616 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q615
                                     let q617 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 3906 RankCircuits.Cash.Proof.eps)
                                     have q618 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q617
                                     let q619 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q615) 1 RankCircuits.Cash.Proof.eps
                                     have q620 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q619 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q621 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q619 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q622 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q617) 1 RankCircuits.Cash.Proof.eps
                                     let q623 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q622
                                     have q624 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q621 (@RankCircuits.Cash.Proof.azr ℝ q4 q623)
                                     have q625 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q616 q618 q614 q620 q624
                                     have q626 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q625)
                                     have q627 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024000, 0⟩) (⟨0, 1024000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q622) (@Eq.refl Bool true)
                                     have q628 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1024000, 0⟩) (⟨2048000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q619) (@Eq.refl Bool true)
                                     let q629 := RankCircuits.Cash.Proof.leaf ⟨0, 1024000, 0⟩ q622
                                     let q630 := RankCircuits.Cash.Proof.leaf ⟨2048000, 0, 0⟩ q619
                                     have q631 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q627 q628 (@RankCircuits.Cash.Proof.aj ℝ q4 q629 q630)
                                     have q632 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q28
                                     have q633 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q458 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q634 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q458 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q635 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q28) 1 RankCircuits.Cash.Proof.eps
                                     let q636 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q635
                                     have q637 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q634 (@RankCircuits.Cash.Proof.azr ℝ q4 q636)
                                     have q638 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q462 q632 q29 q633 q637
                                     have q639 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q638)
                                     have q640 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1048575996, 0⟩) (⟨0, 1048575996, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q635) (@Eq.refl Bool true)
                                     have q641 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1048575996, 0⟩) (⟨2097151992, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q458) rfl
                                     let q642 := RankCircuits.Cash.Proof.leaf ⟨0, 1048575996, 0⟩ q635
                                     let q643 := RankCircuits.Cash.Proof.leaf ⟨2097151992, 0, 0⟩ q458
                                     have q644 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q640 q641 (@RankCircuits.Cash.Proof.aj ℝ q4 q642 q643)
                                     have q645 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q626 q631) (RankCircuits.Cash.Proof.heqMul _ _ _ q639 q644)
                                       (@RankCircuits.Cash.Proof.both ℝ _ q629 q630 q642 q643 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q629 q642) (@RankCircuits.Cash.Proof.ajs ℝ _ q630 q643) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     have q646 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl
                                     have q647 := RankCircuits.Cash.Proof.preB q2 _ _ _ 976 976 q19
                                     have q648 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q647 rfl
                                     have q649 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q336 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q650 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1952 RankCircuits.Cash.Proof.eps)
                                     have q651 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q650
                                     have q652 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q336 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q653 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q650) 1 RankCircuits.Cash.Proof.eps
                                     let q654 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q653
                                     have q655 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q652 (@RankCircuits.Cash.Proof.azl ℝ q4 q654)
                                     have q656 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q332 q651 q648 q649 q655
                                     have q657 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q653 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q658 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q652 q657 q170
                                     have q659 := RankCircuits.Cash.L.negD _ _ 4 q658 (RankCircuits.Cash.L.packD _ _ q656)
                                     have q660 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q336) rfl
                                     have q661 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q653) rfl
                                     let q662 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q653
                                     have q663 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q660 q661 (@RankCircuits.Cash.Proof.aj ℝ q4 q337 q662)
                                     have q664 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q646 q663 q659
                                     have q665 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q337 q662) RankCircuits.Cash.Proof.Kind.eq q664
                                     have q666 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4096000, 0, 0⟩) (⟨4096000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q336) rfl
                                     have q667 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4096000, 0, 0⟩) (⟨0, 2048000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q653) rfl
                                     let q668 := RankCircuits.Cash.Proof.leaf ⟨4096000, 0, 0⟩ q336
                                     let q669 := RankCircuits.Cash.Proof.leaf ⟨0, 2048000, 0⟩ q653
                                     have q670 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q666 q667 (@RankCircuits.Cash.Proof.aj ℝ q4 q668 q669)
                                     have q671 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q82
                                     have q672 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q79
                                     let q673 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q82) 1 RankCircuits.Cash.Proof.eps
                                     have q674 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q673 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q675 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q673 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q676 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q79) 1 RankCircuits.Cash.Proof.eps
                                     let q677 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q676
                                     have q678 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q675 (@RankCircuits.Cash.Proof.azr ℝ q4 q677)
                                     have q679 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q671 q672 q80 q674 q678
                                     have q680 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q679)
                                     have q681 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q676) (@Eq.refl Bool true)
                                     have q682 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨128, 0, 0⟩) (⟨0, 256, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q673) (@Eq.refl Bool true)
                                     let q683 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q676
                                     let q684 := RankCircuits.Cash.Proof.leaf ⟨0, 256, 0⟩ q673
                                     have q685 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q681 q682 (@RankCircuits.Cash.Proof.aj ℝ q4 q683 q684)
                                     have q686 := RankCircuits.Cash.Proof.preB q2 _ _ _ 122 122 q19
                                     have q687 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q686 rfl
                                     let q688 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 122 RankCircuits.Cash.Proof.eps)
                                     have q689 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q688
                                     let q690 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 244 RankCircuits.Cash.Proof.eps)
                                     have q691 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q690
                                     let q692 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q688) 1 RankCircuits.Cash.Proof.eps
                                     have q693 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q692 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q694 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q692 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q695 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q690) 1 RankCircuits.Cash.Proof.eps
                                     let q696 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q695
                                     have q697 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q694 (@RankCircuits.Cash.Proof.azr ℝ q4 q696)
                                     have q698 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q689 q691 q687 q693 q697
                                     have q699 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q698)
                                     have q700 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16384000, 0⟩) (⟨0, 16384000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q695) (@Eq.refl Bool true)
                                     have q701 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 16384000, 0⟩) (⟨32768000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q692) (@Eq.refl Bool true)
                                     let q702 := RankCircuits.Cash.Proof.leaf ⟨0, 16384000, 0⟩ q695
                                     let q703 := RankCircuits.Cash.Proof.leaf ⟨32768000, 0, 0⟩ q692
                                     have q704 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q700 q701 (@RankCircuits.Cash.Proof.aj ℝ q4 q702 q703)
                                     have q705 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q680 q685) (RankCircuits.Cash.Proof.heqMul _ _ _ q699 q704) (@RankCircuits.Cash.Proof.right0 ℝ _ q702 q703 _ _ _
                                       (@RankCircuits.Cash.Proof.left0 ℝ _ q683 q684 q702 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q683 q702) (@RankCircuits.Cash.Proof.aj ℝ _ _ q684)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q703))
                                     let q706 := RankCircuits.Cash.Proof.node q683 q702
                                     let q707 := RankCircuits.Cash.Proof.node q669 q706
                                     have q708 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q669 q706) (@RankCircuits.Cash.Proof.aj ℝ q4 q707 q684)
                                     let q709 := RankCircuits.Cash.Proof.node q707 q684
                                     have q710 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q708 (@RankCircuits.Cash.Proof.aj ℝ q4 q668 q709)
                                     have q711 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q668 q709) q703
                                     have q712 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q710 q711
                                     have q713 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q665 q670) q705 q712
                                     let q715 := RankCircuits.Cash.Proof.pre (Real.log q44) 1 RankCircuits.Cash.Proof.eps
                                     let q716 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q715
                                     let q717 := RankCircuits.Cash.Proof.node q394 q716
                                     have q718 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2)
                                     have q719 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q718 q29
                                     have q720 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q719 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q482
                                     have q721 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q720 q479
                                     have q722 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q721 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q476
                                     have q723 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q722 q473
                                     have q724 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q723 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q463
                                     have q725 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q724 q433
                                     have q726 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 30 30 q19) rfl
                                     have q727 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q725 q726
                                     have q728 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 60 1 q19) rfl
                                     have q729 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q727 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q728
                                     have q730 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 61 61 q19) rfl
                                     have q731 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q729 q730
                                     have q732 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q731 q687
                                     have q733 := RankCircuits.Cash.Proof.preB q2 _ _ _ 244 244 q19
                                     have q734 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q733 rfl
                                     have q735 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q732 q734
                                     have q736 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q735 q328
                                     have q737 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q736 q648
                                     have q738 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1952 1 q19) rfl
                                     have q739 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q737 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q738
                                     have q740 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q739 q614
                                     have q741 := RankCircuits.Cash.Proof.preB q2 _ _ _ 3906 3906 q19
                                     have q742 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q741 rfl
                                     have q743 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q740 q742
                                     have q744 := RankCircuits.Cash.Proof.preB q2 _ _ _ 7812 7812 q19
                                     have q745 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q744 rfl
                                     have q746 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q743 q745
                                     have q747 := RankCircuits.Cash.Proof.preB q2 _ _ _ 15624 1 q19
                                     have q748 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q747 rfl
                                     have q749 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q746 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q748
                                     have q750 := RankCircuits.Cash.Proof.preB q2 _ _ _ 15625 15625 q19
                                     have q751 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q750 rfl
                                     have q752 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q749 q751
                                     have q753 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q752 q274
                                     have q754 := RankCircuits.Cash.Proof.preB q2 _ _ _ 62500 62500 q19
                                     have q755 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q754 rfl
                                     have q756 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q753 q755
                                     have q757 := RankCircuits.Cash.Proof.preB q2 _ _ _ 125000 125000 q19
                                     have q758 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q757 rfl
                                     have q759 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q756 q758
                                     have q760 := RankCircuits.Cash.Proof.preB q2 _ _ _ 250000 250000 q19
                                     have q761 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q760 rfl
                                     have q762 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q759 q761
                                     have q763 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q762 q385
                                     have q764 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q763 q108 (@RankCircuits.Cash.Proof.aj ℝ _ q388 _)
                                     have q765 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q764 (And.left (eps_small e))
                                     have q766 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Real.log q44)
                                     have q767 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q44) q766
                                     have q768 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q106 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q769 := @RankCircuits.Cash.Proof.left1 ℝ _ q388 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q106) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q106) RankCircuits.Cash.Proof.z q388 q768
                                       (@RankCircuits.Cash.Proof.azr ℝ q4 q388)
                                     have q770 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q715 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q771 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q770 (@RankCircuits.Cash.Proof.azr ℝ q4 q394)
                                     have q773 := fun (q714 : RankCircuits.Cash.L.D q717 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q389 q767 q769 q771 _ 1 5 _ (@RankCircuits.Cash.L.topD ℝ q4 q388)
                                       (RankCircuits.Cash.L.packD _ _ q112) (RankCircuits.Cash.L.packD _ _ q765) q714 (@Eq.refl Bool true)
                                     have q774 := @RankCircuits.Cash.L.unpackD ℝ q4 q717 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q773)
                                     have q775 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨4000, 0, 0⟩) rfl
                                     have q776 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4000, 0, 0⟩) (⟨4000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q393) rfl
                                     have q777 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4000, 0, 0⟩) (⟨0, 4000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q715) rfl
                                     let q778 := RankCircuits.Cash.Proof.leaf ⟨4000, 0, 0⟩ q393
                                     let q779 := RankCircuits.Cash.Proof.leaf ⟨0, 4000, 0⟩ q715
                                     have q780 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q776 q777 (@RankCircuits.Cash.Proof.aj ℝ q4 q778 q779)
                                     have q781 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q774 q775 q780
                                     have q782 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q441 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q783 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 60 RankCircuits.Cash.Proof.eps)
                                     have q784 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q783
                                     have q785 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q441 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q786 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q783) 1 RankCircuits.Cash.Proof.eps
                                     let q787 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q786
                                     have q788 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q785 (@RankCircuits.Cash.Proof.azl ℝ q4 q787)
                                     have q789 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q437 q784 q726 q782 q788
                                     have q790 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q786 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q791 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q785 q790 q170
                                     have q792 := RankCircuits.Cash.L.negD _ _ 4 q791 (RankCircuits.Cash.L.packD _ _ q789)
                                     have q793 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q441) rfl
                                     have q794 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q786) rfl
                                     let q795 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q786
                                     have q796 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q793 q794 (@RankCircuits.Cash.Proof.aj ℝ q4 q442 q795)
                                     have q797 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q646 q796 q792
                                     have q798 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q442 q795) RankCircuits.Cash.Proof.Kind.eq q797
                                     have q799 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨131072000, 0, 0⟩) (⟨131072000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q441) rfl
                                     have q800 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨131072000, 0, 0⟩) (⟨0, 65536000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q786) rfl
                                     let q801 := RankCircuits.Cash.Proof.leaf ⟨131072000, 0, 0⟩ q441
                                     let q802 := RankCircuits.Cash.Proof.leaf ⟨0, 65536000, 0⟩ q786
                                     have q803 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q799 q800 (@RankCircuits.Cash.Proof.aj ℝ q4 q801 q802)
                                     have q804 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q781 (RankCircuits.Cash.Proof.heqMul _ _ _ q798 q803) (@RankCircuits.Cash.Proof.both ℝ _ q778 q779 q801 q802 _ _ _
                                       (@RankCircuits.Cash.Proof.aj ℝ _ q778 q801) (@RankCircuits.Cash.Proof.aj ℝ _ q779 q802) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     have q805 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q215 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q806 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q215 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q807 := @RankCircuits.Cash.Proof.left1 ℝ _ q222 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q215) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q215) RankCircuits.Cash.Proof.z q222 q806
                                       (@RankCircuits.Cash.Proof.azr ℝ q4 q222)
                                     have q808 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q221 q218 q98 q805 q807
                                     have q809 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q808)
                                     have q810 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q214) rfl
                                     have q811 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 2048, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q215) rfl
                                     let q812 := RankCircuits.Cash.Proof.leaf ⟨1024, 0, 0⟩ q214
                                     let q813 := RankCircuits.Cash.Proof.leaf ⟨0, 2048, 0⟩ q215
                                     have q814 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q810 q811 (@RankCircuits.Cash.Proof.aj ℝ q4 q812 q813)
                                     have q815 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q804 (RankCircuits.Cash.Proof.heqMul _ _ _ q809 q814) (@RankCircuits.Cash.Proof.right0 ℝ _ q812 q813 _ _ _
                                       (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q812 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q812) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q813))
                                     let q816 := RankCircuits.Cash.Proof.node q778 q801
                                     let q817 := RankCircuits.Cash.Proof.node q779 q802
                                     let q818 := RankCircuits.Cash.Proof.node q817 q812
                                     let q819 := RankCircuits.Cash.Proof.node q707 q818
                                     have q820 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q707 q818) (@RankCircuits.Cash.Proof.aj ℝ q4 q819 q684)
                                     let q821 := RankCircuits.Cash.Proof.node q668 q816
                                     let q822 := RankCircuits.Cash.Proof.node q819 q684
                                     have q823 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q668 q816) q820 (@RankCircuits.Cash.Proof.aj ℝ q4 q821 q822)
                                     have q824 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q821 q822) (RankCircuits.Cash.Proof.node q703 q813)
                                     have q825 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q823 (@RankCircuits.Cash.Proof.aj ℝ q4 q703 q813) q824
                                     have q826 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q713 q815 q825
                                     let q827 := RankCircuits.Cash.Proof.node q629 q642
                                     let q828 := RankCircuits.Cash.Proof.node q827 q819
                                     have q829 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q827 q819) (@RankCircuits.Cash.Proof.aj ℝ q4 q828 q684)
                                     let q830 := RankCircuits.Cash.Proof.node q828 q684
                                     have q831 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q829 (@RankCircuits.Cash.Proof.aj ℝ q4 q821 q830)
                                     let q832 := RankCircuits.Cash.Proof.node q703 q643
                                     let q833 := RankCircuits.Cash.Proof.node q813 q630
                                     have q834 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q643 q703) (@RankCircuits.Cash.Proof.ajs ℝ q4 q630 q813) (@RankCircuits.Cash.Proof.aj ℝ q4 q832 q833)
                                     let q835 := RankCircuits.Cash.Proof.node q832 q833
                                     have q836 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q821 q830) q835
                                     have q837 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q831 q834 q836
                                     have q838 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q645 q826 q837
                                     have q839 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q85
                                     have q840 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q515 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q841 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q515 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q842 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q85) 1 RankCircuits.Cash.Proof.eps
                                     let q843 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q842
                                     have q844 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q841 (@RankCircuits.Cash.Proof.azl ℝ q4 q843)
                                     have q845 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q520 q839 q86 q840 q844
                                     have q846 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q842 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q847 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q841 q846 q170
                                     have q848 := RankCircuits.Cash.L.negD _ _ 4 q847 (RankCircuits.Cash.L.packD _ _ q845)
                                     have q849 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q515) rfl
                                     have q850 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q842) rfl
                                     let q851 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q842
                                     have q852 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q849 q850 (@RankCircuits.Cash.Proof.aj ℝ q4 q516 q851)
                                     have q853 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q646 q852 q848
                                     have q854 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q516 q851) RankCircuits.Cash.Proof.Kind.eq q853
                                     have q855 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q515) rfl
                                     have q856 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 512, 0⟩) (⟨256, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q842) rfl
                                     let q857 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 0⟩ q515
                                     let q858 := RankCircuits.Cash.Proof.leaf ⟨256, 0, 0⟩ q842
                                     have q859 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q855 q856 (@RankCircuits.Cash.Proof.aj ℝ q4 q857 q858)
                                     let q860 := RankCircuits.Cash.Proof.node q801 q857
                                     have q861 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q801 q857) (@RankCircuits.Cash.Proof.aj ℝ q4 q778 q860)
                                     let q862 := RankCircuits.Cash.Proof.node q778 q860
                                     have q863 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q861 (@RankCircuits.Cash.Proof.aj ℝ q4 q668 q862)
                                     let q864 := RankCircuits.Cash.Proof.node q828 q858
                                     have q865 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q828 q858) (@RankCircuits.Cash.Proof.aj ℝ q4 q864 q684)
                                     let q866 := RankCircuits.Cash.Proof.node q668 q862
                                     let q867 := RankCircuits.Cash.Proof.node q864 q684
                                     have q868 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q863 q865 (@RankCircuits.Cash.Proof.aj ℝ q4 q866 q867)
                                     have q869 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q866 q867) q835
                                     have q870 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q868 q869
                                     have q871 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q838 (RankCircuits.Cash.Proof.heqMul _ _ _ q854 q859) q870
                                     let q872 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 7812 RankCircuits.Cash.Proof.eps)
                                     have q873 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q872
                                     let q874 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 15624 RankCircuits.Cash.Proof.eps)
                                     have q875 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q874
                                     let q876 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q872) 1 RankCircuits.Cash.Proof.eps
                                     have q877 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q876 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q878 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q876 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q879 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q874) 1 RankCircuits.Cash.Proof.eps
                                     let q880 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q879
                                     have q881 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q878 (@RankCircuits.Cash.Proof.azr ℝ q4 q880)
                                     have q882 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q873 q875 q745 q877 q881
                                     have q883 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q882)
                                     have q884 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256000, 0⟩) (⟨0, 256000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q879) (@Eq.refl Bool true)
                                     have q885 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 256000, 0⟩) (⟨512000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q876) (@Eq.refl Bool true)
                                     let q886 := RankCircuits.Cash.Proof.leaf ⟨0, 256000, 0⟩ q879
                                     let q887 := RankCircuits.Cash.Proof.leaf ⟨512000, 0, 0⟩ q876
                                     have q888 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q884 q885 (@RankCircuits.Cash.Proof.aj ℝ q4 q886 q887)
                                     have q889 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q695 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q890 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q695 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q891 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q333)
                                     have q892 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q890 q891
                                     have q893 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q691 q330 q734 q889 q892
                                     have q894 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q333 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q895 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q695) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q333) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q695)
                                       (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q333) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q890 q894 q170
                                     have q896 := RankCircuits.Cash.L.negD _ _ 4 q895 (RankCircuits.Cash.L.packD _ _ q893)
                                     have q897 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q695) rfl
                                     have q898 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q333) rfl
                                     let q899 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q333
                                     have q900 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q897 q898 (@RankCircuits.Cash.Proof.aj ℝ q4 q696 q899)
                                     have q901 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q646 q900 q896
                                     have q902 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q696 q899) RankCircuits.Cash.Proof.Kind.eq q901
                                     have q903 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16384000, 0, 0⟩) (⟨16384000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q695) rfl
                                     have q904 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨16384000, 0, 0⟩) (⟨0, 8192000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q333) rfl
                                     let q905 := RankCircuits.Cash.Proof.leaf ⟨16384000, 0, 0⟩ q695
                                     let q906 := RankCircuits.Cash.Proof.leaf ⟨0, 8192000, 0⟩ q333
                                     have q907 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q903 q904 (@RankCircuits.Cash.Proof.aj ℝ q4 q905 q906)
                                     let q909 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q481) 1 RankCircuits.Cash.Proof.eps
                                     let q910 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q636 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q909)) q465
                                     have q911 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q481
                                     have q912 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q635 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     let q913 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q909
                                     have q914 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q912 (@RankCircuits.Cash.Proof.azl ℝ q4 q913)
                                     have q915 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q914 q466 (@RankCircuits.Cash.Proof.azr ℝ q4 q913)
                                     have q916 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q632 q462 q911 q482 (@RankCircuits.Cash.Proof.aj ℝ q4 q636 q465) q915
                                     have q917 := @RankCircuits.Cash.L.weaken ℝ _ q481 1 3 rfl (RankCircuits.Cash.L.refute _ _ q484)
                                     have q918 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q458 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q919 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q635 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q920 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q909 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q921 := @RankCircuits.Cash.Proof.both ℝ _ q636 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q909) (RankCircuits.Cash.Proof.leaf
                                       ⟨0, 1, 0⟩ q635) q913 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q919 q920 q170
                                     have q922 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q921 q918 q170
                                     have q924 := fun (q908 : RankCircuits.Cash.L.D q910 3) => RankCircuits.Cash.L.orClash _ _ _ _ q916 q917 (RankCircuits.Cash.L.negD _ _ _ q922 q908)
                                     have q925 := @RankCircuits.Cash.L.unpackD ℝ q4 q910 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q924)
                                     have q926 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1048576000, 0, 0⟩) (⟨1048576000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q458) rfl
                                     have q927 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1048576000, 0, 0⟩) (⟨1048576000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q635) rfl
                                     have q928 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1048576000, 0, 0⟩) (⟨0, 1048576000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q909) rfl
                                     let q929 := RankCircuits.Cash.Proof.leaf ⟨1048576000, 0, 0⟩ q635
                                     let q930 := RankCircuits.Cash.Proof.leaf ⟨0, 1048576000, 0⟩ q909
                                     have q931 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q927 q928 (@RankCircuits.Cash.Proof.aj ℝ q4 q929 q930)
                                     have q932 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q929 q930) (RankCircuits.Cash.Proof.leaf ⟨1048576000, 0, 0⟩ q458)
                                     have q933 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q931 q926 q932
                                     have q934 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q902 q907) (RankCircuits.Cash.Proof.heqMul _ _ _ q925 q933) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
                                       (@RankCircuits.Cash.Proof.both ℝ _ q905 q906 q929 q930 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q905 q929) (@RankCircuits.Cash.Proof.aj ℝ _ q906 q930) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     let q936 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q843 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q673)) q223
                                     have q937 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q842 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     let q938 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q673
                                     have q939 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q937 (@RankCircuits.Cash.Proof.azl ℝ q4 q938)
                                     have q940 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q939 q224 (@RankCircuits.Cash.Proof.azr ℝ q4 q938)
                                     have q941 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q839 q221 q671 q83 (@RankCircuits.Cash.Proof.aj ℝ q4 q843 q223) q940
                                     have q942 := @RankCircuits.Cash.L.weaken ℝ _ q82 1 3 rfl (RankCircuits.Cash.L.refute _ _ q128)
                                     have q943 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q215 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q944 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q673 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q945 := @RankCircuits.Cash.Proof.both ℝ _ q843 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q673) (RankCircuits.Cash.Proof.leaf
                                       ⟨0, 1, 0⟩ q842) q938 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q846 q944 q170
                                     have q946 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q945 q943 q170
                                     have q948 := fun (q935 : RankCircuits.Cash.L.D q936 3) => RankCircuits.Cash.L.orClash _ _ _ _ q941 q942 (RankCircuits.Cash.L.negD _ _ _ q946 q935)
                                     have q949 := @RankCircuits.Cash.L.unpackD ℝ q4 q936 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q948)
                                     have q950 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q215) rfl
                                     have q951 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q842) rfl
                                     have q952 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q673) rfl
                                     let q953 := RankCircuits.Cash.Proof.leaf ⟨0, 256, 0⟩ q842
                                     let q954 := RankCircuits.Cash.Proof.leaf ⟨256, 0, 0⟩ q673
                                     have q955 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q951 q952 (@RankCircuits.Cash.Proof.aj ℝ q4 q953 q954)
                                     have q956 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q953 q954) (RankCircuits.Cash.Proof.leaf ⟨0, 256, 0⟩ q215)
                                     have q957 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q955 q950 q956
                                     have q958 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q934 (RankCircuits.Cash.Proof.heqMul _ _ _ q949 q957) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                       (@RankCircuits.Cash.Proof.both ℝ _ _ _ q953 q954 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q953) (@RankCircuits.Cash.Proof.aj ℝ _ _ q954) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     have q959 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q883 q888) q958 (@RankCircuits.Cash.Proof.both ℝ _ q886 q887 _ _ _ _ _
                                       (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q886 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q886 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ q887 _ _
                                       (@RankCircuits.Cash.Proof.aj ℝ _ q887 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     let q961 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q677 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q355)) q223
                                     have q962 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q676 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     let q963 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q355
                                     have q964 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q962 (@RankCircuits.Cash.Proof.azl ℝ q4 q963)
                                     have q965 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q964 q224 (@RankCircuits.Cash.Proof.azr ℝ q4 q963)
                                     have q966 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q672 q221 q354 q77 (@RankCircuits.Cash.Proof.aj ℝ q4 q677 q223) q965
                                     have q967 := @RankCircuits.Cash.L.weaken ℝ _ q76 1 3 rfl (RankCircuits.Cash.L.refute _ _ q132)
                                     have q968 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q676 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q969 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q355 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q970 := @RankCircuits.Cash.Proof.both ℝ _ q677 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q355) (RankCircuits.Cash.Proof.leaf
                                       ⟨0, 1, 0⟩ q676) q963 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q968 q969 q170
                                     have q971 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q970 q943 q170
                                     have q973 := fun (q960 : RankCircuits.Cash.L.D q961 3) => RankCircuits.Cash.L.orClash _ _ _ _ q966 q967 (RankCircuits.Cash.L.negD _ _ _ q971 q960)
                                     have q974 := @RankCircuits.Cash.L.unpackD ℝ q4 q961 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q973)
                                     have q975 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q215) rfl
                                     have q976 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q676) rfl
                                     have q977 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q355) rfl
                                     let q978 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q676
                                     let q979 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q355
                                     have q980 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q976 q977 (@RankCircuits.Cash.Proof.aj ℝ q4 q978 q979)
                                     let q981 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q215
                                     have q982 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q978 q979) q981
                                     have q983 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q980 q975 q982
                                     have q984 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q475
                                     let q985 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q475) 1 RankCircuits.Cash.Proof.eps
                                     have q986 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q985 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q987 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q985 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q988 := @RankCircuits.Cash.Proof.left1 ℝ _ q464 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q985) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q985) RankCircuits.Cash.Proof.z q464 q987
                                       (@RankCircuits.Cash.Proof.azr ℝ q4 q464)
                                     have q989 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q984 q461 q473 q986 q988
                                     have q990 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q989)
                                     have q991 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 262144000, 0⟩) (⟨0, 262144000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q455) rfl
                                     have q992 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 262144000, 0⟩) (⟨524288000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q985) (@Eq.refl Bool true)
                                     let q993 := RankCircuits.Cash.Proof.leaf ⟨0, 262144000, 0⟩ q455
                                     let q994 := RankCircuits.Cash.Proof.leaf ⟨524288000, 0, 0⟩ q985
                                     have q995 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q991 q992 (@RankCircuits.Cash.Proof.aj ℝ q4 q993 q994)
                                     have q996 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q974 q983) (RankCircuits.Cash.Proof.heqMul _ _ _ q990 q995)
                                       (@RankCircuits.Cash.Proof.both ℝ _ _ q981 q993 q994 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q978 q979 q993 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q979 q993) (@RankCircuits.Cash.Proof.aj ℝ _ q978 _))
                                       (@RankCircuits.Cash.Proof.ajs ℝ _ q981 q994) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     have q999 := fun (q997 : RankCircuits.Cash.L.D q187 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q173 q42 q175 q180 _ _ 6 1 (RankCircuits.Cash.L.refute _ _ q148)
                                       (@RankCircuits.Cash.L.topD ℝ q4 q41) q172 (@RankCircuits.Cash.L.negD ℝ _ q187 _ 2 q186 q997) rfl
                                     have q1000 := @RankCircuits.Cash.L.unpackD ℝ q4 q187 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q999)
                                     let q1001 := RankCircuits.Cash.Proof.node q979 q993
                                     let q1002 := RankCircuits.Cash.Proof.node q1001 q183
                                     have q1003 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1001 q183) (@RankCircuits.Cash.Proof.aj ℝ q4 q1002 q184)
                                     let q1004 := RankCircuits.Cash.Proof.node q1002 q184
                                     have q1005 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1003 (@RankCircuits.Cash.Proof.aj ℝ q4 q978 q1004)
                                     let q1006 := RankCircuits.Cash.Proof.node q994 q981
                                     have q1007 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q978 q1004) q1006
                                     have q1008 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1005 q1007
                                     have q1009 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q996 q1000 q1008
                                     let q1011 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q22) 1 RankCircuits.Cash.Proof.eps
                                     let q1012 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1011
                                     let q1013 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q25) 1 RankCircuits.Cash.Proof.eps
                                     let q1014 := RankCircuits.Cash.Proof.node q1012 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1013) q459)
                                     have q1015 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q25
                                     have q1016 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q22
                                     let q1017 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1013
                                     have q1018 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1013 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q1019 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1018 q466 q170
                                     have q1020 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1019 (@RankCircuits.Cash.Proof.azr ℝ q4 q1012)
                                     have q1021 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1015 q462 q1016 q23 (@RankCircuits.Cash.Proof.aj ℝ q4 q1017 q465) q1020
                                     have q1022 := @RankCircuits.Cash.L.weaken ℝ _ q22 1 3 rfl (RankCircuits.Cash.L.refute _ _ q37)
                                     have q1024 := fun (q1010 : RankCircuits.Cash.L.D q1014 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1021 q1022 q1010
                                     have q1025 := @RankCircuits.Cash.L.unpackD ℝ q4 q1014 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1024)
                                     have q1026 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1011) (@Eq.refl Bool true)
                                     have q1027 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1013) rfl
                                     have q1028 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q458) rfl
                                     have q1029 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1027 q1028 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     let q1030 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1011
                                     let q1031 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1013
                                     let q1032 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q458
                                     have q1033 := @RankCircuits.Cash.Proof.aj ℝ q4 q1030 (RankCircuits.Cash.Proof.node q1031 q1032)
                                     have q1034 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1026 q1029 q1033
                                     have q1035 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q51
                                     let q1036 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q51) 1 RankCircuits.Cash.Proof.eps
                                     have q1037 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1036 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q1038 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1036 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q1039 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1036
                                     let q1040 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1036
                                     have q1041 := @RankCircuits.Cash.Proof.left1 ℝ _ q179 q1039 q1040 RankCircuits.Cash.Proof.z q179 q1038 (@RankCircuits.Cash.Proof.azr ℝ q4 q179)
                                     have q1042 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1035 q173 q49 q1037 q1041
                                     have q1043 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1042)
                                     have q1044 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1025 q1034) q1043 (@RankCircuits.Cash.Proof.both ℝ _ q1030 _ q179 q1039 _ _ _
                                       (@RankCircuits.Cash.Proof.aj ℝ _ q1030 q179) (@RankCircuits.Cash.Proof.left0 ℝ _ q1031 q1032 q1039 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1031 q1039) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1032))
                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     have q1045 := @RankCircuits.Cash.Proof.right1 ℝ _ q1030 q179 q184 RankCircuits.Cash.Proof.z q1030 q182 (@RankCircuits.Cash.Proof.azr ℝ q4 q1030)
                                     let q1046 := RankCircuits.Cash.Proof.node q1002 q1030
                                     have q1047 := @RankCircuits.Cash.Proof.left1 ℝ _ q1002 q184 (RankCircuits.Cash.Proof.node q1030 q179) q1030 q1046 q1045 (@RankCircuits.Cash.Proof.aj ℝ q4 q1002 q1030)
                                     have q1048 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1047 (@RankCircuits.Cash.Proof.aj ℝ q4 q978 q1046)
                                     let q1049 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1031 q1039) q1032
                                     have q1050 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q978 q1046) (RankCircuits.Cash.Proof.node q1049 q1006)
                                     have q1051 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1048 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1006 q1049) q1050
                                     have q1052 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q1009 q1044 q1051
                                     let q1053 := RankCircuits.Cash.Proof.node q978 q905
                                     have q1054 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q905 q978) (@RankCircuits.Cash.Proof.aj ℝ q4 q929 q1053)
                                     let q1055 := RankCircuits.Cash.Proof.node q929 q1053
                                     have q1056 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1054 (@RankCircuits.Cash.Proof.aj ℝ q4 q1055 q953)
                                     let q1057 := RankCircuits.Cash.Proof.node q906 q930
                                     let q1058 := RankCircuits.Cash.Proof.node q886 (RankCircuits.Cash.Proof.node q1057 q954)
                                     have q1059 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1055 q953) (RankCircuits.Cash.Proof.node q1058 q1046)
                                     have q1060 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1056 (@RankCircuits.Cash.Proof.aj ℝ q4 q1058 q1046) q1059
                                     have q1061 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q458 (⟨1048576000, 0, 0⟩) (⟨0, 2, 0⟩) (⟨1048575998, 0, 0⟩) rfl
                                     let q1062 := RankCircuits.Cash.Proof.node q1039 q887
                                     have q1063 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q887 q1039) (@RankCircuits.Cash.Proof.aj ℝ q4 q1031 q1062)
                                     let q1064 := RankCircuits.Cash.Proof.node q1031 q1062
                                     let q1065 := RankCircuits.Cash.Proof.leaf ⟨1048575998, 0, 0⟩ q458
                                     have q1066 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1063 q1061 (@RankCircuits.Cash.Proof.aj ℝ q4 q1064 q1065)
                                     have q1067 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q215 (⟨0, 256, 0⟩) (⟨0, 128, 0⟩) (⟨0, 384, 0⟩) rfl
                                     let q1068 := RankCircuits.Cash.Proof.leaf ⟨0, 384, 0⟩ q215
                                     have q1069 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1067 (@RankCircuits.Cash.Proof.aj ℝ q4 q994 q1068)
                                     have q1070 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1064 q1065) (RankCircuits.Cash.Proof.node q994 q1068)
                                     have q1071 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1066 q1069 q1070
                                     have q1072 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1060 q1071 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q1073 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q959 q1052 q1072
                                     have q1074 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q676 (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) rfl
                                     have q1075 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q695 (⟨0, 16384000, 0⟩) (⟨16384000, 0, 0⟩) rfl
                                     have q1076 := @RankCircuits.Cash.Proof.both ℝ _ q683 q702 q978 q905 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1074 q1075 q170
                                     have q1077 := @RankCircuits.Cash.Proof.left1 ℝ _ q669 q706 q1053 RankCircuits.Cash.Proof.z q669 q1076 (@RankCircuits.Cash.Proof.azr ℝ q4 q669)
                                     let q1078 := RankCircuits.Cash.Proof.node q669 q818
                                     have q1079 := @RankCircuits.Cash.Proof.left0 ℝ _ q707 q818 q1053 q669 q1078 q1077 (@RankCircuits.Cash.Proof.aj ℝ q4 q669 q818)
                                     have q1080 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q635 (⟨0, 1048575996, 0⟩) (⟨1048576000, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                     let q1081 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q635
                                     have q1082 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1080 (@RankCircuits.Cash.Proof.aj ℝ q4 q629 q1081)
                                     let q1083 := RankCircuits.Cash.Proof.node q629 q1081
                                     have q1084 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1082 q1079 (@RankCircuits.Cash.Proof.aj ℝ q4 q1083 q1078)
                                     have q1085 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q842 (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
                                     have q1086 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1084 q1085 (@RankCircuits.Cash.Proof.azr ℝ _ _)
                                     have q1087 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q673 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
                                     have q1088 := @RankCircuits.Cash.Proof.right1 ℝ _ q1057 q954 q684 RankCircuits.Cash.Proof.z q1057 q1087 (@RankCircuits.Cash.Proof.azr ℝ q4 q1057)
                                     let q1089 := RankCircuits.Cash.Proof.node q886 q1057
                                     have q1090 := @RankCircuits.Cash.Proof.right1 ℝ _ q886 (RankCircuits.Cash.Proof.node q1057 q954) q684 q1057 q1089 q1088 (@RankCircuits.Cash.Proof.aj ℝ q4 q886 q1057)
                                     have q1091 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1090 (@RankCircuits.Cash.Proof.aj ℝ q4 q1089 q1046)
                                     have q1092 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1086 q1091 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q1093 := @RankCircuits.Cash.Proof.aj ℝ q4 q866 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1083 q1078) (RankCircuits.Cash.Proof.node q1089 q1046))
                                     have q1094 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1092 q1093
                                     have q1095 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q458 (⟨2097151992, 0, 0⟩) (⟨1048575998, 0, 0⟩) (⟨3145727990, 0, 0⟩) rfl
                                     let q1096 := RankCircuits.Cash.Proof.leaf ⟨3145727990, 0, 0⟩ q458
                                     have q1097 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1095 (@RankCircuits.Cash.Proof.aj ℝ q4 q703 q1096)
                                     let q1098 := RankCircuits.Cash.Proof.node q703 q1096
                                     have q1099 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1097 (@RankCircuits.Cash.Proof.aj ℝ q4 q1064 q1098)
                                     have q1100 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q215 (⟨0, 2048, 0⟩) (⟨0, 384, 0⟩) (⟨0, 2432, 0⟩) rfl
                                     let q1101 := RankCircuits.Cash.Proof.leaf ⟨0, 2432, 0⟩ q215
                                     have q1102 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1100 (@RankCircuits.Cash.Proof.aj ℝ q4 q1101 q630)
                                     let q1103 := RankCircuits.Cash.Proof.node q1101 q630
                                     have q1104 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1102 (@RankCircuits.Cash.Proof.aj ℝ q4 q994 q1103)
                                     have q1105 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1064 q1098) (RankCircuits.Cash.Proof.node q994 q1103)
                                     have q1106 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1099 q1104 q1105
                                     have q1107 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1094 q1106 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q1108 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q871 q1073 q1107
                                     have q1109 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q393 (⟨0, 4000, 0⟩) (⟨4000, 0, 0⟩) rfl
                                     have q1110 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q441 (⟨0, 131072000, 0⟩) (⟨131072000, 0, 0⟩) rfl
                                     have q1111 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q515 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
                                     have q1112 := @RankCircuits.Cash.Proof.both ℝ _ q448 q536 q801 q857 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1110 q1111 q170
                                     have q1113 := @RankCircuits.Cash.Proof.both ℝ _ q400 q559 q778 q860 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1109 q1112 q170
                                     have q1114 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q336 (⟨0, 4096000, 0⟩) (⟨4096000, 0, 0⟩) rfl
                                     have q1115 := @RankCircuits.Cash.Proof.left1 ℝ _ q323 q343 q668 RankCircuits.Cash.Proof.z q323 q1114 (@RankCircuits.Cash.Proof.azr ℝ q4 q323)
                                     let q1116 := RankCircuits.Cash.Proof.node q373 q323
                                     have q1117 := @RankCircuits.Cash.Proof.left1 ℝ _ q373 q588 q668 q323 q1116 q1115 (@RankCircuits.Cash.Proof.aj ℝ q4 q373 q323)
                                     have q1118 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1117 q1113 (@RankCircuits.Cash.Proof.azr ℝ q4 q1116)
                                     have q1119 := @RankCircuits.Cash.Proof.left1 ℝ _ q596 q597 q866 q1116 (RankCircuits.Cash.Proof.node q596 q1116) q1118 (@RankCircuits.Cash.Proof.aj ℝ q4 q596 q1116)
                                     have q1120 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q214 (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
                                     have q1121 := @RankCircuits.Cash.Proof.right1 ℝ _ q817 q812 q237 RankCircuits.Cash.Proof.z q817 q1120 (@RankCircuits.Cash.Proof.azr ℝ q4 q817)
                                     have q1122 := @RankCircuits.Cash.Proof.right1 ℝ _ q669 q818 q237 q817 (RankCircuits.Cash.Proof.node q669 q817) q1121 (@RankCircuits.Cash.Proof.aj ℝ q4 q669 q817)
                                     have q1123 := @RankCircuits.Cash.Proof.aj ℝ q4 q1083 (RankCircuits.Cash.Proof.node q669 q817)
                                     have q1124 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1122 q1123
                                     have q1125 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q355 (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
                                     have q1126 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q455 (⟨262144000, 0, 0⟩) (⟨0, 262144000, 0⟩) rfl
                                     have q1127 := @RankCircuits.Cash.Proof.both ℝ _ q364 q501 q979 q993 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1125 q1126 q170
                                     have q1128 := @RankCircuits.Cash.Proof.both ℝ _ q567 q185 q1001 q183 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1127 q177 q170
                                     have q1129 := @RankCircuits.Cash.Proof.right0 ℝ _ q1002 q1030 q569 RankCircuits.Cash.Proof.z q1030 q1128 (@RankCircuits.Cash.Proof.azl ℝ q4 q1030)
                                     have q1130 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q333 (⟨8192000, 0, 0⟩) (⟨0, 8192000, 0⟩) rfl
                                     have q1131 := @RankCircuits.Cash.Proof.right0 ℝ _ q906 q930 q344 RankCircuits.Cash.Proof.z q930 q1130 (@RankCircuits.Cash.Proof.azl ℝ q4 q930)
                                     have q1132 := @RankCircuits.Cash.Proof.right1 ℝ _ q886 q1057 q344 q930 (RankCircuits.Cash.Proof.node q886 q930) q1131 (@RankCircuits.Cash.Proof.aj ℝ q4 q886 q930)
                                     have q1133 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q886 q930) q1030
                                     have q1134 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1132 q1129 q1133
                                     have q1135 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1124 q1134 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q1136 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1119 q1135 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q1137 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q458 (⟨262144000, 0, 0⟩) (⟨3145727990, 0, 0⟩) (⟨3407871990, 0, 0⟩) rfl
                                     let q1138 := RankCircuits.Cash.Proof.leaf ⟨3407871990, 0, 0⟩ q458
                                     have q1139 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1137 (@RankCircuits.Cash.Proof.aj ℝ q4 q288 q1138)
                                     let q1140 := RankCircuits.Cash.Proof.node q288 q1138
                                     have q1141 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1139 (@RankCircuits.Cash.Proof.aj ℝ q4 q431 q1140)
                                     let q1142 := RankCircuits.Cash.Proof.node q431 q1140
                                     have q1143 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1141 (@RankCircuits.Cash.Proof.aj ℝ q4 q703 q1142)
                                     have q1144 := @RankCircuits.Cash.Proof.aj ℝ q4 q1064 (RankCircuits.Cash.Proof.node q703 q1142)
                                     have q1145 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1143 q1144
                                     have q1146 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 14097346136827491712680, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q994
                                     have q1147 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q215 (⟨0, 1568, 0⟩) (⟨0, 2432, 0⟩) (⟨0, 4000, 0⟩) rfl
                                     let q1148 := RankCircuits.Cash.Proof.leaf ⟨0, 4000, 0⟩ q215
                                     let q1149 := RankCircuits.Cash.Proof.node q630 q292
                                     have q1150 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1147 (@RankCircuits.Cash.Proof.ajs ℝ q4 q292 q630) (@RankCircuits.Cash.Proof.aj ℝ q4 q1148 q1149)
                                     let q1151 := RankCircuits.Cash.Proof.node q1148 q1149
                                     have q1152 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1150 (@RankCircuits.Cash.Proof.aj ℝ q4 q1151 q541)
                                     have q1153 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q994 (RankCircuits.Cash.Proof.leaf ⟨0, 14097346136827491712680, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.node q1151 q541)
                                     have q1154 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1146 q1152 q1153
                                     have q1155 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1145 q1154 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q1156 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1136 q1155 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q1157 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q612 q1108 q1156
                                     have q1158 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q635 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q1159 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q635 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q1160 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q635) q1017 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q635) RankCircuits.Cash.Proof.z q1017 q1159
                                       (@RankCircuits.Cash.Proof.azl ℝ q4 q1017)
                                     have q1161 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q632 q1015 q26 q1158 q1160
                                     have q1162 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1013 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q1163 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1159 q1162 q170
                                     have q1164 := RankCircuits.Cash.L.negD _ _ 4 q1163 (RankCircuits.Cash.L.packD _ _ q1161)
                                     have q1165 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q635) rfl
                                     have q1166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1013) rfl
                                     let q1167 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1013
                                     have q1168 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1165 q1166 (@RankCircuits.Cash.Proof.aj ℝ q4 q636 q1167)
                                     have q1169 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q646 q1168 q1164
                                     have q1170 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q636 q1167) RankCircuits.Cash.Proof.Kind.eq q1169
                                     have q1171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q635) rfl
                                     have q1172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1013) rfl
                                     let q1173 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q635
                                     let q1174 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1013
                                     have q1175 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1171 q1172 (@RankCircuits.Cash.Proof.aj ℝ q4 q1173 q1174)
                                     let q1177 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 61 RankCircuits.Cash.Proof.eps)
                                     let q1178 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1177) 1 RankCircuits.Cash.Proof.eps
                                     let q1179 := RankCircuits.Cash.Proof.node q787 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1178) q465)
                                     have q1180 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1177
                                     have q1181 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q786 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     let q1182 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1178
                                     have q1183 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q466 (@RankCircuits.Cash.Proof.azr ℝ q4 q1182)
                                     have q1184 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1181 q1183 (@RankCircuits.Cash.Proof.azl ℝ q4 q1182)
                                     have q1185 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q784 q462 q1180 q728 (@RankCircuits.Cash.Proof.aj ℝ q4 q787 q465) q1184
                                     have q1190 := fun (q1188 : RankCircuits.Cash.L.D q436 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q433 _ _ _ (RankCircuits.Cash.L.refute _ _ q492) (RankCircuits.Cash.L.refute _ _ q492) q1188 rfl
                                     have q1192 := fun (q1187 : RankCircuits.Cash.L.D q783 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q726 _ _ _ (RankCircuits.Cash.L.refute _ _ q1190) (RankCircuits.Cash.L.refute _ _ q1190) q1187 rfl
                                     have q1194 := fun (q1186 : RankCircuits.Cash.L.D q1177 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q728 _ 1 _ (RankCircuits.Cash.L.refute _ _ q1192) (RankCircuits.Cash.L.packD _ _ q31) q1186 rfl
                                     have q1195 := @RankCircuits.Cash.L.weaken ℝ _ q1177 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1194)
                                     have q1196 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1178 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q1197 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1196 q918 q170
                                     have q1198 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q790 q1197 q170
                                     have q1200 := fun (q1176 : RankCircuits.Cash.L.D q1179 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1185 q1195 (RankCircuits.Cash.L.negD _ _ _ q1198 q1176)
                                     have q1201 := @RankCircuits.Cash.L.unpackD ℝ q4 q1179 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1200)
                                     have q1202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨65536000, 0, 0⟩) (⟨65536000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q786) rfl
                                     have q1203 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨65536000, 0, 0⟩) (⟨0, 65536000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1178) rfl
                                     have q1204 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨65536000, 0, 0⟩) (⟨65536000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q458) rfl
                                     have q1205 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1203 q1204 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     let q1206 := RankCircuits.Cash.Proof.leaf ⟨65536000, 0, 0⟩ q786
                                     let q1207 := RankCircuits.Cash.Proof.leaf ⟨0, 65536000, 0⟩ q1178
                                     let q1208 := RankCircuits.Cash.Proof.leaf ⟨65536000, 0, 0⟩ q458
                                     have q1209 := @RankCircuits.Cash.Proof.aj ℝ q4 q1206 (RankCircuits.Cash.Proof.node q1207 q1208)
                                     have q1210 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1202 q1205 q1209
                                     have q1211 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1170 q1175) (RankCircuits.Cash.Proof.heqMul _ _ _ q1201 q1210)
                                       (@RankCircuits.Cash.Proof.both ℝ _ q1173 q1174 q1206 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1173 q1206) (@RankCircuits.Cash.Proof.right0 ℝ _ q1207 q1208 q1174 _ _
                                       (@RankCircuits.Cash.Proof.aj ℝ _ q1174 q1207) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1208)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     have q1212 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q316 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q1213 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q316 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q1214 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1036)
                                     have q1215 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1213 q1214
                                     have q1216 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q312 q1035 q53 q1212 q1215
                                     have q1217 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1036 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q1218 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q316) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1036) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q316)
                                       (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1036) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1213 q1217 q170
                                     have q1219 := RankCircuits.Cash.L.negD _ _ 4 q1218 (RankCircuits.Cash.L.packD _ _ q1216)
                                     have q1220 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q316) rfl
                                     have q1221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1036) (@Eq.refl Bool true)
                                     let q1222 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1036
                                     have q1223 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1220 q1221 (@RankCircuits.Cash.Proof.aj ℝ q4 q317 q1222)
                                     have q1224 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q646 q1223 q1219
                                     have q1225 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q317 q1222) RankCircuits.Cash.Proof.Kind.eq q1224
                                     have q1226 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q316) rfl
                                     have q1227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1036) rfl
                                     let q1228 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q316
                                     have q1229 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1226 q1227 (@RankCircuits.Cash.Proof.aj ℝ q4 q1228 q1040)
                                     have q1230 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q622 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q1231 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q622 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q1232 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q876)
                                     have q1233 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1231 q1232
                                     have q1234 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q618 q873 q742 q1230 q1233
                                     have q1235 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q876 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q1236 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q622) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q876) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q622)
                                       (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q876) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1231 q1235 q170
                                     have q1237 := RankCircuits.Cash.L.negD _ _ 4 q1236 (RankCircuits.Cash.L.packD _ _ q1234)
                                     have q1238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q622) rfl
                                     have q1239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q876) rfl
                                     let q1240 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q876
                                     have q1241 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1238 q1239 (@RankCircuits.Cash.Proof.aj ℝ q4 q623 q1240)
                                     have q1242 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q646 q1241 q1237
                                     have q1243 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q623 q1240) RankCircuits.Cash.Proof.Kind.eq q1242
                                     have q1244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024000, 0, 0⟩) (⟨1024000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q622) rfl
                                     have q1245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1024000, 0, 0⟩) (⟨0, 512000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q876) rfl
                                     let q1246 := RankCircuits.Cash.Proof.leaf ⟨1024000, 0, 0⟩ q622
                                     let q1247 := RankCircuits.Cash.Proof.leaf ⟨0, 512000, 0⟩ q876
                                     have q1248 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1244 q1245 (@RankCircuits.Cash.Proof.aj ℝ q4 q1246 q1247)
                                     have q1249 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1225 q1229) (RankCircuits.Cash.Proof.heqMul _ _ _ q1243 q1248)
                                       (@RankCircuits.Cash.Proof.both ℝ _ q1228 q1040 q1246 q1247 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1228 q1246) (@RankCircuits.Cash.Proof.aj ℝ _ q1040 q1247) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     let q1250 := RankCircuits.Cash.Proof.node q1246 q1173
                                     have q1251 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1173 q1246) (@RankCircuits.Cash.Proof.aj ℝ q4 q1250 q1206)
                                     let q1252 := RankCircuits.Cash.Proof.node q1250 q1206
                                     have q1253 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1251 (@RankCircuits.Cash.Proof.aj ℝ q4 q1228 q1252)
                                     let q1254 := RankCircuits.Cash.Proof.node q1174 q1207
                                     let q1255 := RankCircuits.Cash.Proof.node q1040 q1247
                                     let q1256 := RankCircuits.Cash.Proof.node q1254 q1255
                                     have q1257 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1254 q1255) (@RankCircuits.Cash.Proof.aj ℝ q4 q1256 q1208)
                                     have q1258 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1228 q1252) (RankCircuits.Cash.Proof.node q1256 q1208)
                                     have q1259 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1253 q1257 q1258
                                     have q1260 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1211 q1249 q1259
                                     have q1261 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1178 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q1262 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1178 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q1263 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q692)
                                     have q1264 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1262 q1263
                                     have q1265 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1180 q689 q730 q1261 q1264
                                     have q1266 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q692 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q1267 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1178) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q692) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1178)
                                       (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q692) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1262 q1266 q170
                                     have q1268 := RankCircuits.Cash.L.negD _ _ 4 q1267 (RankCircuits.Cash.L.packD _ _ q1265)
                                     have q1269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1178) rfl
                                     have q1270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q692) rfl
                                     let q1271 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q692
                                     have q1272 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1269 q1270 (@RankCircuits.Cash.Proof.aj ℝ q4 q1182 q1271)
                                     have q1273 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q646 q1272 q1268
                                     have q1274 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1182 q1271) RankCircuits.Cash.Proof.Kind.eq q1273
                                     have q1275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨65536000, 0, 0⟩) (⟨65536000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1178) rfl
                                     have q1276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨65536000, 0, 0⟩) (⟨0, 32768000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q692) rfl
                                     let q1277 := RankCircuits.Cash.Proof.leaf ⟨65536000, 0, 0⟩ q1178
                                     let q1278 := RankCircuits.Cash.Proof.leaf ⟨0, 32768000, 0⟩ q692
                                     have q1279 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1275 q1276 (@RankCircuits.Cash.Proof.aj ℝ q4 q1277 q1278)
                                     have q1280 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 17856⟩) rfl
                                     have q1281 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                     have q1282 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
                                     have q1283 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨15625, 0, 0⟩) rfl
                                     have q1284 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     have q1285 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q1284 rfl
                                     have q1286 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     have q1287 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q1286 (@Eq.refl Bool true)
                                     have q1288 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                     have q1289 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q1290 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1288 q1289
                                     have q1291 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q404 q1281 q1282 q1283 q1285 q1287 q1290 (@Eq.refl Bool true)
                                     have q1292 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) q410 rfl
                                     have q1293 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     have q1294 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) q1293 (@Eq.refl Bool true)
                                     have q1295 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q1296 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1294 q1292 q1295
                                     have q1297 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q1280 q1296 (RankCircuits.Cash.L.packD _ _ q1291)
                                     have q1298 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q1297
                                     have q1299 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨3999999990, 0, 0⟩) rfl
                                     have q1300 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨3999999990, 0, 0⟩) (⟨0, 142157713930320, 2550⟩) q410 rfl
                                     have q1301 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3999999990, 0, 0⟩) (⟨3999999990, 0, 0⟩) q1293 rfl
                                     have q1302 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨3999999990, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 142157713930320, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q1303 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1301 q1300 q1302
                                     have q1304 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1298 q1299 q1303
                                     let q1305 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 125000 RankCircuits.Cash.Proof.eps)
                                     have q1306 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1305
                                     let q1307 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 250000 RankCircuits.Cash.Proof.eps)
                                     have q1308 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1307
                                     let q1309 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1305) 1 RankCircuits.Cash.Proof.eps
                                     have q1310 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1309 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q1311 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1309 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q1312 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1307) 1 RankCircuits.Cash.Proof.eps
                                     let q1313 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1312
                                     have q1314 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1311 (@RankCircuits.Cash.Proof.azr ℝ q4 q1313)
                                     have q1315 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1306 q1308 q758 q1310 q1314
                                     have q1316 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1315)
                                     have q1317 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16000, 0⟩) (⟨0, 16000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1312) (@Eq.refl Bool true)
                                     have q1318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 16000, 0⟩) (⟨32000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1309) (@Eq.refl Bool true)
                                     let q1319 := RankCircuits.Cash.Proof.leaf ⟨0, 16000, 0⟩ q1312
                                     let q1320 := RankCircuits.Cash.Proof.leaf ⟨32000, 0, 0⟩ q1309
                                     have q1321 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1317 q1318 (@RankCircuits.Cash.Proof.aj ℝ q4 q1319 q1320)
                                     have q1322 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q1304 (RankCircuits.Cash.Proof.heqMul _ _ _ q1316 q1321) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q1319 q1320 _ _ _
                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ q1319) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q1320) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     have q1323 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1274 q1279) q1322 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
                                       (@RankCircuits.Cash.Proof.left1 ℝ _ q1277 q1278 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1278 _) (@RankCircuits.Cash.Proof.aj ℝ _ q1277 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     have q1324 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q242 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q1325 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q242 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q1326 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q421)
                                     have q1327 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1325 q1326
                                     have q1328 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q247 q420 q65 q1324 q1327
                                     have q1329 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q421 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q1330 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q242) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q421) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q242)
                                       (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q421) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1325 q1329 q170
                                     have q1331 := RankCircuits.Cash.L.negD _ _ 4 q1330 (RankCircuits.Cash.L.packD _ _ q1328)
                                     have q1332 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q242) rfl
                                     have q1333 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q421) rfl
                                     let q1334 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q421
                                     have q1335 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1332 q1333 (@RankCircuits.Cash.Proof.aj ℝ q4 q243 q1334)
                                     have q1336 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q646 q1335 q1331
                                     have q1337 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q243 q1334) RankCircuits.Cash.Proof.Kind.eq q1336
                                     have q1338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q242) rfl
                                     have q1339 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q421) rfl
                                     let q1340 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q242
                                     let q1341 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q421
                                     have q1342 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1338 q1339 (@RankCircuits.Cash.Proof.aj ℝ q4 q1340 q1341)
                                     let q1343 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 15625 RankCircuits.Cash.Proof.eps)
                                     have q1344 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1343
                                     let q1345 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1343) 1 RankCircuits.Cash.Proof.eps
                                     have q1346 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1345 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q1347 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1345 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q1348 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q277)
                                     have q1349 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1347 q1348
                                     have q1350 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1344 q275 q751 q1346 q1349
                                     have q1351 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1350)
                                     have q1352 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128000, 0⟩) (⟨0, 128000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q277) rfl
                                     have q1353 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 128000, 0⟩) (⟨256000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1345) (@Eq.refl Bool true)
                                     let q1354 := RankCircuits.Cash.Proof.leaf ⟨0, 128000, 0⟩ q277
                                     let q1355 := RankCircuits.Cash.Proof.leaf ⟨256000, 0, 0⟩ q1345
                                     have q1356 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1352 q1353 (@RankCircuits.Cash.Proof.aj ℝ q4 q1354 q1355)
                                     have q1358 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨8, 0, 0⟩) rfl
                                     have q1359 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q19 rfl
                                     have q1360 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                     have q1361 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl
                                     have q1362 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q19 rfl
                                     have q1363 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                     have q1364 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q19 rfl
                                     have q1365 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q1366 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q404 q404 q1282 q1282 q1364 q1365
                                     have q1367 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q1366 q404 q1361 q1282 q1362 q1363
                                     have q1368 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q1367 q1367 q1358 q1358 q1359 q1360
                                     have q1369 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨64, 0, 0⟩) rfl
                                     have q1370 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q19 rfl
                                     have q1371 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q1368 q1281 q1369 q1283 q1370 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                     have q1372 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999⟩) rfl
                                     have q1373 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1000000, 0, 0⟩) rfl
                                     have q1374 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                                     have q1375 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                     have q1376 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q1377 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1376 q1375 q170
                                     have q1378 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q11 q1371 q1372 q1373 q1374 q1377
                                     have q1379 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                     have q1380 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q457 (RankCircuits.Cash.Proof.leaf
                                       ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q457 q1379 (@RankCircuits.Cash.Proof.azl ℝ q4 q457)
                                     have q1381 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q19 rfl
                                     have q1382 := RankCircuits.Cash.L.posScaleD _ _ _ _ q1372 q1381 q193
                                     have q1383 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                     have q1384 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q19 rfl
                                     have q1385 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 1000000) q1384
                                     have q1386 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q1385 q1381
                                     have q1387 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 1 1000000) q1386
                                     have q1388 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q456 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q1389 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q1388
                                     have q1390 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q456)
                                     have q1391 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q1387 q1389 q1390
                                     have q1392 := And.left (And.right (And.right (And.right (eps_small e))))
                                     have q1393 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q1391 q1392
                                     have q1394 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q456) rfl
                                     have q1395 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1374 q1394 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q1396 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q1373 q1395 (RankCircuits.Cash.L.packD _ _ q1393)
                                     have q1397 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q456 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                     have q1398 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q202 q1397 q170
                                     have q1399 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q19 rfl
                                     have q1400 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q456) rfl
                                     have q1401 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q457
                                     have q1402 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1399 q1400 q1401
                                     have q1403 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q1372 q1402 (RankCircuits.Cash.L.negD _ _ _ q1398 q1396)
                                     have q1404 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                     have q1405 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q1406 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1405 (@RankCircuits.Cash.Proof.azl ℝ q4 q465)
                                     have q1407 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1406 q1404 (@RankCircuits.Cash.Proof.azr ℝ q4 q465)
                                     have q1409 := fun (q1357 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                       (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q465) (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) 1) =>
                                       RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q462 q1378 q1380 q1407 1 _ _ _ (RankCircuits.Cash.L.packD _ _ q31) q1382 q1403 q1357 (@Eq.refl Bool true)
                                     have q1410 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ q465 _ q459 _ _ _ q1405 q918 q170) q1404 q170
                                     have q1411 := RankCircuits.Cash.L.negD _ _ _ q1410 (RankCircuits.Cash.L.refute _ _ q1409)
                                     have q1412 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                       (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q459) (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre
                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.ge q1411
                                     have q1413 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨3999999990, 0, 0⟩) (⟨0, 23999999940, 0⟩) q410 rfl
                                     have q1414 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3999999990, 0, 0⟩) (⟨0, 3999999990, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q458) rfl
                                     have q1415 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3999999990, 0, 0⟩) (⟨0, 3999999990, 0⟩) q1293 rfl
                                     let q1416 := RankCircuits.Cash.Proof.leaf ⟨0, 3999999990, 0⟩ q458
                                     have q1417 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 3999999990, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1416
                                     have q1418 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1415 q1414 q1417
                                     have q1419 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 3999999990, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                       (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1416) (RankCircuits.Cash.Proof.leaf ⟨0, 23999999940, 0⟩ (RankCircuits.Cash.Proof.pre
                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q1420 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1418 q1413 q1419
                                     have q1421 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1412 q1299 q1420
                                     have q1422 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1351 q1356) q1421 (@RankCircuits.Cash.Proof.both ℝ _ q1354 q1355 _ _ _ _ _
                                       (@RankCircuits.Cash.Proof.right1 ℝ _ _ q1416 q1354 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1354 q1416) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q1355 _)
                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     let q1423 := RankCircuits.Cash.Proof.node q1354 q1416
                                     let q1424 := RankCircuits.Cash.Proof.node q1341 q1423
                                     have q1425 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 3999999990, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1424
                                     have q1426 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1341 q1423) q1425
                                     let q1427 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 3999999990, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1424
                                     let q1428 := RankCircuits.Cash.Proof.node q1355 (RankCircuits.Cash.Proof.leaf ⟨0, 23999999940, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q1429 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1426 (@RankCircuits.Cash.Proof.aj ℝ q4 q1427 q1428)
                                     have q1430 := @RankCircuits.Cash.Proof.aj ℝ q4 q1340 (RankCircuits.Cash.Proof.node q1427 q1428)
                                     have q1431 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1429 q1430
                                     have q1432 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1337 q1342) q1422 q1431
                                     have q1433 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3999999990, 0, 0⟩) (⟨0, 3999999990, 0⟩) rfl
                                     have q1434 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1433 (@RankCircuits.Cash.Proof.azl ℝ q4 q1319)
                                     have q1435 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1434 (@RankCircuits.Cash.Proof.aj ℝ q4 q1278 q1319)
                                     let q1436 := RankCircuits.Cash.Proof.node q1278 q1319
                                     have q1437 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1435 (@RankCircuits.Cash.Proof.aj ℝ q4 q1436 q1424)
                                     let q1438 := RankCircuits.Cash.Proof.node q1436 q1424
                                     have q1439 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1437 (@RankCircuits.Cash.Proof.aj ℝ q4 q1277 q1438)
                                     have q1440 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨0, 142157713930320, 2550⟩) (⟨0, 23999999940, 0⟩) (⟨0, 203381713777260, 2550⟩) rfl
                                     let q1441 := RankCircuits.Cash.Proof.node q1320 q1355
                                     have q1442 := @RankCircuits.Cash.Proof.aj ℝ q4 q1441 (RankCircuits.Cash.Proof.leaf ⟨0, 203381713777260, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q1443 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1320 q1355) q1440 q1442
                                     let q1444 := RankCircuits.Cash.Proof.node q1277 q1438
                                     let q1445 := RankCircuits.Cash.Proof.node q1441 (RankCircuits.Cash.Proof.leaf ⟨0, 203381713777260, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q1446 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1439 q1443 (@RankCircuits.Cash.Proof.aj ℝ q4 q1444 q1445)
                                     have q1447 := @RankCircuits.Cash.Proof.aj ℝ q4 q1340 (RankCircuits.Cash.Proof.node q1444 q1445)
                                     have q1448 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1446 q1447
                                     have q1449 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q1323 q1432 q1448
                                     have q1450 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q458 (⟨65536000, 0, 0⟩) (⟨0, 3999999990, 0⟩) (⟨0, 3934463990, 0⟩) rfl
                                     let q1451 := RankCircuits.Cash.Proof.leaf ⟨0, 3934463990, 0⟩ q458
                                     have q1452 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1450 (@RankCircuits.Cash.Proof.aj ℝ q4 q1354 q1451)
                                     let q1453 := RankCircuits.Cash.Proof.node q1354 q1451
                                     have q1454 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1452 (@RankCircuits.Cash.Proof.aj ℝ q4 q1341 q1453)
                                     let q1455 := RankCircuits.Cash.Proof.node q1341 q1453
                                     have q1456 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1454 (@RankCircuits.Cash.Proof.aj ℝ q4 q1436 q1455)
                                     have q1457 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1178 (⟨0, 65536000, 0⟩) (⟨65536000, 0, 0⟩) rfl
                                     have q1458 := @RankCircuits.Cash.Proof.left1 ℝ _ q1174 q1207 q1277 RankCircuits.Cash.Proof.z q1174 q1457 (@RankCircuits.Cash.Proof.azr ℝ q4 q1174)
                                     let q1459 := RankCircuits.Cash.Proof.node q1174 q1255
                                     have q1460 := @RankCircuits.Cash.Proof.left0 ℝ _ q1254 q1255 q1277 q1174 q1459 q1458 (@RankCircuits.Cash.Proof.aj ℝ q4 q1174 q1255)
                                     let q1461 := RankCircuits.Cash.Proof.node q1436 q1455
                                     have q1462 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1460 q1456 (@RankCircuits.Cash.Proof.aj ℝ q4 q1459 q1461)
                                     let q1463 := RankCircuits.Cash.Proof.node q1459 q1461
                                     have q1464 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1462 (@RankCircuits.Cash.Proof.aj ℝ q4 q1463 q1445)
                                     let q1465 := RankCircuits.Cash.Proof.node q1340 q1228
                                     have q1466 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1228 q1340) (@RankCircuits.Cash.Proof.aj ℝ q4 q1465 q1252)
                                     have q1467 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1465 q1252) (RankCircuits.Cash.Proof.node q1463 q1445)
                                     have q1468 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1466 q1464 q1467
                                     have q1469 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q1260 q1449 q1468
                                     have q1470 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q280 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q1471 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q280 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q1472 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1309)
                                     have q1473 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1471 q1472
                                     have q1474 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q276 q1306 q755 q1470 q1473
                                     have q1475 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1309 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q1476 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q280) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1309) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q280)
                                       (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1309) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1471 q1475 q170
                                     have q1477 := RankCircuits.Cash.L.negD _ _ 4 q1476 (RankCircuits.Cash.L.packD _ _ q1474)
                                     have q1478 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q280) rfl
                                     have q1479 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1309) rfl
                                     let q1480 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1309
                                     have q1481 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1478 q1479 (@RankCircuits.Cash.Proof.aj ℝ q4 q281 q1480)
                                     have q1482 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q646 q1481 q1477
                                     have q1483 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q281 q1480) RankCircuits.Cash.Proof.Kind.eq q1482
                                     have q1484 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64000, 0, 0⟩) (⟨64000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q280) rfl
                                     have q1485 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨64000, 0, 0⟩) (⟨0, 32000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1309) rfl
                                     let q1486 := RankCircuits.Cash.Proof.leaf ⟨64000, 0, 0⟩ q280
                                     let q1487 := RankCircuits.Cash.Proof.leaf ⟨0, 32000, 0⟩ q1309
                                     have q1488 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1484 q1485 (@RankCircuits.Cash.Proof.aj ℝ q4 q1486 q1487)
                                     have q1489 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q478
                                     have q1490 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q909 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q1491 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q909 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q1492 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q478) 1 RankCircuits.Cash.Proof.eps
                                     let q1493 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1492
                                     have q1494 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1491 (@RankCircuits.Cash.Proof.azl ℝ q4 q1493)
                                     have q1495 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q911 q1489 q479 q1490 q1494
                                     have q1496 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1492 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q1497 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1491 q1496 q170
                                     have q1498 := RankCircuits.Cash.L.negD _ _ 4 q1497 (RankCircuits.Cash.L.packD _ _ q1495)
                                     have q1499 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q909) rfl
                                     have q1500 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1492) rfl
                                     have q1501 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1499 q1500 (@RankCircuits.Cash.Proof.aj ℝ _ q913 _)
                                     have q1502 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q646 q1501 q1498
                                     have q1503 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q913 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1492)) RankCircuits.Cash.Proof.Kind.eq q1502
                                     have q1504 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1048576000, 0, 0⟩) (⟨1048576000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q909) rfl
                                     have q1505 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1048576000, 0, 0⟩) (⟨0, 524288000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1492) rfl
                                     have q1506 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1504 q1505 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     let q1508 := RankCircuits.Cash.Proof.node q880 (RankCircuits.Cash.Proof.node q465 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1345))
                                     have q1509 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q879 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q1510 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1345)
                                     have q1511 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q466 q1510
                                     have q1512 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1509 q1511 q1510
                                     have q1513 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q875 q462 q1344 q748 (@RankCircuits.Cash.Proof.aj ℝ q4 q880 q465) q1512
                                     have q1525 := fun (q1523 : RankCircuits.Cash.L.D q688 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q730 _ _ _ (RankCircuits.Cash.L.refute _ _ q1194) (RankCircuits.Cash.L.refute _ _ q1194) q1523 rfl
                                     have q1527 := fun (q1522 : RankCircuits.Cash.L.D q690 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q687 _ _ _ (RankCircuits.Cash.L.refute _ _ q1525) (RankCircuits.Cash.L.refute _ _ q1525) q1522 rfl
                                     have q1529 := fun (q1521 : RankCircuits.Cash.L.D q329 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q734 _ _ _ (RankCircuits.Cash.L.refute _ _ q1527) (RankCircuits.Cash.L.refute _ _ q1527) q1521 rfl
                                     have q1531 := fun (q1520 : RankCircuits.Cash.L.D q331 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q328 _ _ _ (RankCircuits.Cash.L.refute _ _ q1529) (RankCircuits.Cash.L.refute _ _ q1529) q1520 rfl
                                     have q1533 := fun (q1519 : RankCircuits.Cash.L.D q650 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q648 _ _ _ (RankCircuits.Cash.L.refute _ _ q1531) (RankCircuits.Cash.L.refute _ _ q1531) q1519 rfl
                                     have q1535 := fun (q1518 : RankCircuits.Cash.L.D q615 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q738 _ 1 _ (RankCircuits.Cash.L.refute _ _ q1533) (RankCircuits.Cash.L.packD _ _ q31) q1518 rfl
                                     have q1537 := fun (q1517 : RankCircuits.Cash.L.D q617 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q614 _ _ _ (RankCircuits.Cash.L.refute _ _ q1535) (RankCircuits.Cash.L.refute _ _ q1535) q1517 rfl
                                     have q1539 := fun (q1516 : RankCircuits.Cash.L.D q872 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q742 _ _ _ (RankCircuits.Cash.L.refute _ _ q1537) (RankCircuits.Cash.L.refute _ _ q1537) q1516 rfl
                                     have q1541 := fun (q1515 : RankCircuits.Cash.L.D q874 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q745 _ _ _ (RankCircuits.Cash.L.refute _ _ q1539) (RankCircuits.Cash.L.refute _ _ q1539) q1515 rfl
                                     have q1543 := fun (q1514 : RankCircuits.Cash.L.D q1343 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q748 _ 1 _ (RankCircuits.Cash.L.refute _ _ q1541) (RankCircuits.Cash.L.packD _ _ q31) q1514 rfl
                                     have q1544 := @RankCircuits.Cash.L.weaken ℝ _ q1343 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1543)
                                     have q1545 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q879 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q1546 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1345 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q1547 := @RankCircuits.Cash.Proof.both ℝ _ q465 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1345) q459 (RankCircuits.Cash.Proof.leaf
                                       ⟨1, 0, 0⟩ q1345) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q918 q1546 q170
                                     have q1548 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1545 q1547 q170
                                     have q1550 := fun (q1507 : RankCircuits.Cash.L.D q1508 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1513 q1544 (RankCircuits.Cash.L.negD _ _ _ q1548 q1507)
                                     have q1551 := @RankCircuits.Cash.L.unpackD ℝ q4 q1508 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1550)
                                     have q1552 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256000, 0, 0⟩) (⟨256000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q879) rfl
                                     have q1553 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256000, 0, 0⟩) (⟨256000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q458) rfl
                                     have q1554 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨256000, 0, 0⟩) (⟨0, 256000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1345) rfl
                                     let q1555 := RankCircuits.Cash.Proof.leaf ⟨256000, 0, 0⟩ q458
                                     let q1556 := RankCircuits.Cash.Proof.leaf ⟨0, 256000, 0⟩ q1345
                                     have q1557 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1553 q1554 (@RankCircuits.Cash.Proof.aj ℝ q4 q1555 q1556)
                                     let q1558 := RankCircuits.Cash.Proof.leaf ⟨256000, 0, 0⟩ q879
                                     have q1559 := @RankCircuits.Cash.Proof.aj ℝ q4 q1558 (RankCircuits.Cash.Proof.node q1555 q1556)
                                     have q1560 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1552 q1557 q1559
                                     let q1562 := RankCircuits.Cash.Proof.node q465 (RankCircuits.Cash.Proof.node q1493 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q985))
                                     have q1563 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1492 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q1564 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q985)
                                     have q1565 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1563 q1564
                                     have q1566 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q466 q1565 q1564
                                     have q1567 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1489 q462 q984 q476 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1493 q465) q1566
                                     have q1568 := @RankCircuits.Cash.L.weaken ℝ _ q475 1 3 rfl (RankCircuits.Cash.L.refute _ _ q488)
                                     have q1569 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q985 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q1570 := @RankCircuits.Cash.Proof.both ℝ _ q1493 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q985) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1492) (RankCircuits.Cash.Proof.leaf
                                       ⟨1, 0, 0⟩ q985) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1496 q1569 q170
                                     have q1571 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q918 q1570 q170
                                     have q1573 := fun (q1561 : RankCircuits.Cash.L.D q1562 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1567 q1568 (RankCircuits.Cash.L.negD _ _ _ q1571 q1561)
                                     have q1574 := @RankCircuits.Cash.L.unpackD ℝ q4 q1562 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1573)
                                     have q1575 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨524288000, 0, 0⟩) (⟨524288000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q458) rfl
                                     have q1576 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨524288000, 0, 0⟩) (⟨524288000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1492) rfl
                                     have q1577 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨524288000, 0, 0⟩) (⟨0, 524288000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q985) rfl
                                     let q1578 := RankCircuits.Cash.Proof.leaf ⟨524288000, 0, 0⟩ q1492
                                     let q1579 := RankCircuits.Cash.Proof.leaf ⟨0, 524288000, 0⟩ q985
                                     have q1580 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1576 q1577 (@RankCircuits.Cash.Proof.aj ℝ q4 q1578 q1579)
                                     have q1581 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨524288000, 0, 0⟩ q458) (RankCircuits.Cash.Proof.node q1578 q1579)
                                     have q1582 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1575 q1580 q1581
                                     have q1583 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q458 (⟨256000, 0, 0⟩) (⟨524288000, 0, 0⟩) (⟨524544000, 0, 0⟩) rfl
                                     let q1584 := RankCircuits.Cash.Proof.node q1556 q1579
                                     have q1585 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1556 q1579) (@RankCircuits.Cash.Proof.aj ℝ q4 q1578 q1584)
                                     let q1586 := RankCircuits.Cash.Proof.leaf ⟨524544000, 0, 0⟩ q458
                                     let q1587 := RankCircuits.Cash.Proof.node q1578 q1584
                                     have q1588 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1583 q1585 (@RankCircuits.Cash.Proof.aj ℝ q4 q1586 q1587)
                                     have q1589 := @RankCircuits.Cash.Proof.aj ℝ q4 q1558 (RankCircuits.Cash.Proof.node q1586 q1587)
                                     have q1590 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1588 q1589
                                     have q1591 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1551 q1560) (RankCircuits.Cash.Proof.heqMul _ _ _ q1574 q1582) q1590
                                     let q1592 := RankCircuits.Cash.Proof.leaf ⟨1048576000, 0, 0⟩ q909
                                     have q1593 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1492 (⟨0, 524288000, 0⟩) (⟨524288000, 0, 0⟩) rfl
                                     have q1594 := @RankCircuits.Cash.Proof.right0 ℝ _ q1578 q1584 (RankCircuits.Cash.Proof.leaf ⟨0, 524288000, 0⟩ q1492) RankCircuits.Cash.Proof.z q1584 q1593 (@RankCircuits.Cash.Proof.azl ℝ q4 q1584)
                                     have q1595 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1594 (@RankCircuits.Cash.Proof.aj ℝ q4 q1586 q1584)
                                     let q1596 := RankCircuits.Cash.Proof.node q1558 q1592
                                     have q1597 := @RankCircuits.Cash.Proof.aj ℝ q4 q1596 (RankCircuits.Cash.Proof.node q1586 q1584)
                                     have q1598 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1592 q1558) q1595 q1597
                                     have q1599 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1503 q1506) q1591 q1598
                                     have q1600 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1483 q1488) q1599 (@RankCircuits.Cash.Proof.both ℝ _ q1486 q1487 q1596 _ _ _ _
                                       (@RankCircuits.Cash.Proof.aj ℝ _ q1486 q1596) (@RankCircuits.Cash.Proof.right1 ℝ _ q1586 q1584 q1487 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1487 q1584) (@RankCircuits.Cash.Proof.aj ℝ _ q1586 _))
                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     have q1601 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                     have q1602 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                     have q1603 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q1604 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1602 q1603
                                     have q1605 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q404 q1604)
                                     have q1606 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q1607 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1602 q1606 q170
                                     have q1608 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q19 rfl
                                     have q1609 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q410 rfl
                                     have q1610 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1608 q1609 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q1611 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q1601 q1610 (RankCircuits.Cash.L.negD _ _ 1 q1607 q1605)
                                     have q1612 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                     have q1613 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q202 q1612 q170
                                     have q1614 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                                       (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                                       (RankCircuits.Cash.L.negD _ _ _ q1613 q1611)
                                     have q1615 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨24428839652998328488481073423, 0, 6377499999⟩) (⟨0, 24428839652998328488481073423, 6377499999⟩) q19 rfl
                                     have q1616 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨24428839652998328488481073423, 0, 6377499999⟩) (⟨14097346340209205489940, 0, 2550⟩) q410 rfl
                                     have q1617 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1615 q1616 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q1618 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1614 q415 q1617
                                     have q1619 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q1600 q1618 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                       (@RankCircuits.Cash.Proof.left0 ℝ _ q1486 q1596 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q1486 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1596)) (@RankCircuits.Cash.Proof.left1 ℝ _ q1586 _ _ _ _
                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q1586 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     have q1620 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q44))
                                     have q1621 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q715 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q1622 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q766 q1621) (RankCircuits.Cash.Proof.normNeg _ _ _ q220 q943) (@RankCircuits.Cash.Proof.aj ℝ q4 q716 q216)
                                     have q1623 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q1622 q1620
                                     have q1624 := RankCircuits.Cash.L.negD _ _ 4 (@RankCircuits.Cash.Proof.both ℝ _ q716 q216 _ q223 _ _ _ q770 q224 q170) (RankCircuits.Cash.L.packD _ _ q1623)
                                     have q1625 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q715) q223) RankCircuits.Cash.Proof.Kind.eq q1624
                                     have q1626 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4000, 0, 0⟩) (⟨4000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q715) rfl
                                     have q1627 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4000, 0, 0⟩) (⟨4000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q215) rfl
                                     let q1628 := RankCircuits.Cash.Proof.leaf ⟨4000, 0, 0⟩ q715
                                     let q1629 := RankCircuits.Cash.Proof.leaf ⟨4000, 0, 0⟩ q215
                                     have q1630 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1626 q1627 (@RankCircuits.Cash.Proof.aj ℝ q4 q1628 q1629)
                                     let q1632 := RankCircuits.Cash.Proof.node q654 (RankCircuits.Cash.Proof.node q465 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q619))
                                     have q1633 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q653 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q1634 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q619)
                                     have q1635 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q466 q1634
                                     have q1636 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1633 q1635 q1634
                                     have q1637 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q651 q462 q616 q738 (@RankCircuits.Cash.Proof.aj ℝ q4 q654 q465) q1636
                                     have q1638 := @RankCircuits.Cash.L.weaken ℝ _ q615 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1535)
                                     have q1639 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q619 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q1640 := @RankCircuits.Cash.Proof.both ℝ _ q465 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q619) q459 (RankCircuits.Cash.Proof.leaf
                                       ⟨1, 0, 0⟩ q619) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q918 q1639 q170
                                     have q1641 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q657 q1640 q170
                                     have q1643 := fun (q1631 : RankCircuits.Cash.L.D q1632 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1637 q1638 (RankCircuits.Cash.L.negD _ _ _ q1641 q1631)
                                     have q1644 := @RankCircuits.Cash.L.unpackD ℝ q4 q1632 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1643)
                                     have q1645 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2048000, 0, 0⟩) (⟨2048000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q653) rfl
                                     have q1646 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2048000, 0, 0⟩) (⟨2048000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q458) rfl
                                     have q1647 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2048000, 0, 0⟩) (⟨0, 2048000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q619) rfl
                                     let q1648 := RankCircuits.Cash.Proof.leaf ⟨2048000, 0, 0⟩ q458
                                     let q1649 := RankCircuits.Cash.Proof.leaf ⟨0, 2048000, 0⟩ q619
                                     have q1650 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1646 q1647 (@RankCircuits.Cash.Proof.aj ℝ q4 q1648 q1649)
                                     let q1651 := RankCircuits.Cash.Proof.leaf ⟨2048000, 0, 0⟩ q653
                                     have q1652 := @RankCircuits.Cash.Proof.aj ℝ q4 q1651 (RankCircuits.Cash.Proof.node q1648 q1649)
                                     have q1653 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1645 q1650 q1652
                                     have q1654 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q18
                                     have q1655 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1011 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q1656 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1011 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q1657 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q291
                                     have q1658 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1656 (@RankCircuits.Cash.Proof.azl ℝ q4 q1657)
                                     have q1659 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1016 q1654 q20 q1655 q1658
                                     have q1660 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q291 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q1661 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1656 q1660 q170
                                     have q1662 := RankCircuits.Cash.L.negD _ _ 4 q1661 (RankCircuits.Cash.L.packD _ _ q1659)
                                     have q1663 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1011) rfl
                                     have q1664 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q291) rfl
                                     let q1665 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q291
                                     have q1666 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1663 q1664 (@RankCircuits.Cash.Proof.aj ℝ q4 q1012 q1665)
                                     have q1667 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q646 q1666 q1662
                                     have q1668 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1012 q1665) RankCircuits.Cash.Proof.Kind.eq q1667
                                     have q1669 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1011) rfl
                                     have q1670 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q291) rfl
                                     let q1671 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1011
                                     have q1672 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1669 q1670 (@RankCircuits.Cash.Proof.aj ℝ q4 q1671 q1657)
                                     have q1673 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1644 q1653) (RankCircuits.Cash.Proof.heqMul _ _ _ q1668 q1672)
                                       (@RankCircuits.Cash.Proof.both ℝ _ q1651 _ q1671 q1657 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1651 q1671) (@RankCircuits.Cash.Proof.left1 ℝ _ q1648 q1649 q1657 _ _
                                       (@RankCircuits.Cash.Proof.aj ℝ _ q1649 q1657) (@RankCircuits.Cash.Proof.aj ℝ _ q1648 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     have q1674 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1625 q1630) q1673 (@RankCircuits.Cash.Proof.both ℝ _ q1628 q1629 _ _ _ _ _
                                       (@RankCircuits.Cash.Proof.right0 ℝ _ q1651 q1671 q1628 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q1628 q1651) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1671))
                                       (@RankCircuits.Cash.Proof.right1 ℝ _ q1648 _ q1629 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1629 _) (@RankCircuits.Cash.Proof.aj ℝ _ q1648 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     have q1675 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q212 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q1676 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q212 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q1677 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q212) q521 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q212) RankCircuits.Cash.Proof.z q521 q1676
                                       (@RankCircuits.Cash.Proof.azl ℝ q4 q521)
                                     have q1678 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q219 q519 q92 q1675 q1677
                                     have q1679 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q517 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q1680 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1676 q1679 q170
                                     have q1681 := RankCircuits.Cash.L.negD _ _ 4 q1680 (RankCircuits.Cash.L.packD _ _ q1678)
                                     have q1682 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q212) rfl
                                     have q1683 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q517) rfl
                                     let q1684 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q517
                                     have q1685 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1682 q1683 (@RankCircuits.Cash.Proof.aj ℝ q4 q213 q1684)
                                     have q1686 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q646 q1685 q1681
                                     have q1687 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q213 q1684) RankCircuits.Cash.Proof.Kind.eq q1686
                                     have q1688 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q212) rfl
                                     have q1689 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1024, 0⟩) (⟨512, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q517) rfl
                                     let q1690 := RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ q212
                                     let q1691 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 0⟩ q517
                                     have q1692 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1688 q1689 (@RankCircuits.Cash.Proof.aj ℝ q4 q1690 q1691)
                                     have q1693 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1312 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q1694 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1312 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q1695 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q390)
                                     have q1696 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1694 q1695
                                     have q1697 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1308 q387 q761 q1693 q1696
                                     have q1698 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q390 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q1699 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1312) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q390) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1312)
                                       (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q390) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1694 q1698 q170
                                     have q1700 := RankCircuits.Cash.L.negD _ _ 4 q1699 (RankCircuits.Cash.L.packD _ _ q1697)
                                     have q1701 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1312) rfl
                                     have q1702 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q390) rfl
                                     let q1703 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q390
                                     have q1704 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1701 q1702 (@RankCircuits.Cash.Proof.aj ℝ q4 q1313 q1703)
                                     have q1705 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q646 q1704 q1700
                                     have q1706 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1313 q1703) RankCircuits.Cash.Proof.Kind.eq q1705
                                     have q1707 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16000, 0, 0⟩) (⟨16000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1312) rfl
                                     have q1708 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨16000, 0, 0⟩) (⟨0, 8000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q390) rfl
                                     let q1709 := RankCircuits.Cash.Proof.leaf ⟨16000, 0, 0⟩ q1312
                                     let q1710 := RankCircuits.Cash.Proof.leaf ⟨0, 8000, 0⟩ q390
                                     have q1711 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1707 q1708 (@RankCircuits.Cash.Proof.aj ℝ q4 q1709 q1710)
                                     have q1712 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1687 q1692) (RankCircuits.Cash.Proof.heqMul _ _ _ q1706 q1711)
                                       (@RankCircuits.Cash.Proof.left1 ℝ _ q1690 q1691 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q1709 q1710 q1691 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1691 q1710) (@RankCircuits.Cash.Proof.aj ℝ _ q1709 _))
                                       (@RankCircuits.Cash.Proof.aj ℝ _ q1690 _))
                                     have q1713 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1674 q1712 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q1690 _ _ _ _
                                       (@RankCircuits.Cash.Proof.ajs ℝ _ _ q1690) (@RankCircuits.Cash.Proof.both ℝ _ q1648 _ q1709 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q1648 q1709) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     have q1714 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 24428839652998328488481073423, 6377499999⟩ RankCircuits.Cash.Proof.eps) q1690
                                     let q1715 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 24428839652998328488481073423, 6377499999⟩ RankCircuits.Cash.Proof.eps) q1690
                                     have q1716 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1714 (@RankCircuits.Cash.Proof.aj ℝ q4 q1715 q1486)
                                     let q1717 := RankCircuits.Cash.Proof.node q1651 q1628
                                     let q1718 := RankCircuits.Cash.Proof.node q1596 q1671
                                     have q1719 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1596 q1671) (@RankCircuits.Cash.Proof.aj ℝ q4 q1717 q1718)
                                     let q1720 := RankCircuits.Cash.Proof.node q1715 q1486
                                     let q1721 := RankCircuits.Cash.Proof.node q1717 q1718
                                     have q1722 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1716 q1719 (@RankCircuits.Cash.Proof.aj ℝ q4 q1720 q1721)
                                     have q1723 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q458 (⟨524544000, 0, 0⟩) (⟨2048000, 0, 0⟩) (⟨526592000, 0, 0⟩) rfl
                                     let q1724 := RankCircuits.Cash.Proof.leaf ⟨526592000, 0, 0⟩ q458
                                     have q1725 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1723 (@RankCircuits.Cash.Proof.aj ℝ q4 q1709 q1724)
                                     let q1726 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1487 q1584) (RankCircuits.Cash.Proof.leaf ⟨14097346340209205489940, 0, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     let q1727 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1629 (RankCircuits.Cash.Proof.node q1649 q1657)) (RankCircuits.Cash.Proof.node q1691 q1710)
                                     let q1728 := RankCircuits.Cash.Proof.node q1709 q1724
                                     let q1729 := RankCircuits.Cash.Proof.node q1726 q1727
                                     have q1730 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1725 (@RankCircuits.Cash.Proof.aj ℝ q4 q1726 q1727) (@RankCircuits.Cash.Proof.aj ℝ q4 q1728 q1729)
                                     have q1731 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1720 q1721) (RankCircuits.Cash.Proof.node q1728 q1729)
                                     have q1732 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1722 q1730 q1731
                                     have q1733 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q1619 q1713 q1732
                                     let q1734 := RankCircuits.Cash.Proof.node q1628 q1206
                                     have q1735 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1206 q1628) (@RankCircuits.Cash.Proof.aj ℝ q4 q1651 q1734)
                                     let q1736 := RankCircuits.Cash.Proof.node q1651 q1734
                                     have q1737 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1735 (@RankCircuits.Cash.Proof.aj ℝ q4 q1250 q1736)
                                     let q1738 := RankCircuits.Cash.Proof.node q1250 q1736
                                     have q1739 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1737 (@RankCircuits.Cash.Proof.aj ℝ q4 q1738 q1718)
                                     let q1740 := RankCircuits.Cash.Proof.node q1715 q1340
                                     let q1741 := RankCircuits.Cash.Proof.node q1486 q1228
                                     have q1742 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1340 q1715) (@RankCircuits.Cash.Proof.ajs ℝ q4 q1228 q1486) (@RankCircuits.Cash.Proof.aj ℝ q4 q1740 q1741)
                                     have q1743 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1740 q1741) (RankCircuits.Cash.Proof.node q1738 q1718)
                                     have q1744 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1742 q1739 q1743
                                     have q1745 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1312 (⟨0, 16000, 0⟩) (⟨16000, 0, 0⟩) rfl
                                     have q1746 := @RankCircuits.Cash.Proof.left1 ℝ _ q1278 q1319 q1709 RankCircuits.Cash.Proof.z q1278 q1745 (@RankCircuits.Cash.Proof.azr ℝ q4 q1278)
                                     have q1747 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q458 (⟨0, 3934463990, 0⟩) (⟨526592000, 0, 0⟩) (⟨0, 3407871990, 0⟩) rfl
                                     let q1748 := RankCircuits.Cash.Proof.leaf ⟨0, 3407871990, 0⟩ q458
                                     have q1749 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1747 (@RankCircuits.Cash.Proof.aj ℝ q4 q1354 q1748)
                                     let q1750 := RankCircuits.Cash.Proof.node q1354 q1748
                                     have q1751 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1749 (@RankCircuits.Cash.Proof.aj ℝ q4 q1341 q1750)
                                     let q1752 := RankCircuits.Cash.Proof.node q1341 q1750
                                     have q1753 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1746 q1751 (@RankCircuits.Cash.Proof.aj ℝ q4 q1278 q1752)
                                     have q1754 := @RankCircuits.Cash.Proof.aj ℝ q4 q1459 (RankCircuits.Cash.Proof.node q1278 q1752)
                                     have q1755 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1753 q1754
                                     have q1756 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1309 (⟨32000, 0, 0⟩) (⟨0, 32000, 0⟩) rfl
                                     have q1757 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1345 (⟨256000, 0, 0⟩) (⟨0, 256000, 0⟩) rfl
                                     have q1758 := @RankCircuits.Cash.Proof.right0 ℝ _ q1556 q1579 q1355 RankCircuits.Cash.Proof.z q1579 q1757 (@RankCircuits.Cash.Proof.azl ℝ q4 q1579)
                                     have q1759 := @RankCircuits.Cash.Proof.both ℝ _ q1320 q1355 q1487 q1584 RankCircuits.Cash.Proof.z q1579 q1579 q1756 q1758 (@RankCircuits.Cash.Proof.azl ℝ q4 q1579)
                                     have q1760 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨0, 203381713777260, 2550⟩) (⟨14097346340209205489940, 0, 2550⟩) (⟨14097346136827491712680, 0, 2550⟩) rfl
                                     have q1761 := @RankCircuits.Cash.Proof.aj ℝ q4 q1579 (RankCircuits.Cash.Proof.leaf ⟨14097346136827491712680, 0, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q1762 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1759 q1760 q1761
                                     have q1763 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1579 (RankCircuits.Cash.Proof.leaf ⟨14097346136827491712680, 0, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q1727
                                     have q1764 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1762 q1763
                                     have q1765 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1755 q1764 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q1766 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1744 q1765 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q1767 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q1469 q1733 q1766
                                     have q1768 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q242 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                     have q1769 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨24428839652998328488481073423, 0, 6377499999⟩) (⟨0, 24428839652998328488481073423, 6377499999⟩) rfl
                                     have q1770 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q212 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
                                     have q1771 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨24428839652998328488481073423, 0, 6377499999⟩ RankCircuits.Cash.Proof.eps) q236 (RankCircuits.Cash.Proof.leaf
                                       ⟨0, 24428839652998328488481073423, 6377499999⟩ RankCircuits.Cash.Proof.eps) q1690 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1769 q1770 q170
                                     have q1772 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1771 q1768 q170
                                     have q1773 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q280 (⟨0, 64000, 0⟩) (⟨64000, 0, 0⟩) rfl
                                     have q1774 := @RankCircuits.Cash.Proof.left0 ℝ _ q287 q9 q1486 RankCircuits.Cash.Proof.z q9 q1773 (@RankCircuits.Cash.Proof.azl ℝ q4 q9)
                                     have q1775 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q316 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                     have q1776 := @RankCircuits.Cash.Proof.both ℝ _ q373 q323 q1486 q1228 q9 RankCircuits.Cash.Proof.z q9 q1774 q1775 (@RankCircuits.Cash.Proof.azr ℝ q4 q9)
                                     have q1777 := @RankCircuits.Cash.Proof.both ℝ _ q596 q1116 q1740 q1741 RankCircuits.Cash.Proof.z q9 q9 q1772 q1776 (@RankCircuits.Cash.Proof.azl ℝ q4 q9)
                                     have q1778 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q622 (⟨0, 1024000, 0⟩) (⟨1024000, 0, 0⟩) rfl
                                     have q1779 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q635 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                     have q1780 := @RankCircuits.Cash.Proof.both ℝ _ q629 q1081 q1246 q1173 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1778 q1779 q170
                                     have q1781 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q653 (⟨0, 2048000, 0⟩) (⟨2048000, 0, 0⟩) rfl
                                     have q1782 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q715 (⟨0, 4000, 0⟩) (⟨4000, 0, 0⟩) rfl
                                     have q1783 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q786 (⟨0, 65536000, 0⟩) (⟨65536000, 0, 0⟩) rfl
                                     have q1784 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1782 q1783 q170
                                     have q1785 := @RankCircuits.Cash.Proof.both ℝ _ q669 q817 q1651 q1734 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1781 q1784 q170
                                     have q1786 := @RankCircuits.Cash.Proof.both ℝ _ q1083 (RankCircuits.Cash.Proof.node q669 q817) q1250 q1736 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1780 q1785 q170
                                     have q1787 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q879 (⟨0, 256000, 0⟩) (⟨256000, 0, 0⟩) rfl
                                     have q1788 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q909 (⟨0, 1048576000, 0⟩) (⟨1048576000, 0, 0⟩) rfl
                                     have q1789 := @RankCircuits.Cash.Proof.both ℝ _ q886 q930 q1558 q1592 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1787 q1788 q170
                                     have q1790 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1011 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                     have q1791 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q886 q930) q1030 q1596 q1671 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1789 q1790 q170
                                     have q1792 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1786 q1791 q170
                                     have q1793 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1777 q1792 (@RankCircuits.Cash.Proof.azr ℝ q4 q9)
                                     have q1794 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1013 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q1795 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q876 (⟨512000, 0, 0⟩) (⟨0, 512000, 0⟩) rfl
                                     have q1796 := @RankCircuits.Cash.Proof.both ℝ _ q1039 q887 q1040 q1247 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1038 q1795 q170
                                     have q1797 := @RankCircuits.Cash.Proof.both ℝ _ q1031 q1062 q1174 q1255 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1794 q1796 q170
                                     have q1798 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q692 (⟨32768000, 0, 0⟩) (⟨0, 32768000, 0⟩) rfl
                                     have q1799 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q421 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                                     have q1800 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q277 (⟨128000, 0, 0⟩) (⟨0, 128000, 0⟩) rfl
                                     have q1801 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q458 (⟨3407871990, 0, 0⟩) (⟨0, 3407871990, 0⟩) rfl
                                     have q1802 := @RankCircuits.Cash.Proof.both ℝ _ q288 q1138 q1354 q1748 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1800 q1801 q170
                                     have q1803 := @RankCircuits.Cash.Proof.both ℝ _ q431 q1140 q1341 q1750 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1799 q1802 q170
                                     have q1804 := @RankCircuits.Cash.Proof.both ℝ _ q703 q1142 q1278 q1752 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1798 q1803 q170
                                     have q1805 := @RankCircuits.Cash.Proof.both ℝ _ q1064 (RankCircuits.Cash.Proof.node q703 q1142) q1459
                                       (RankCircuits.Cash.Proof.node q1278 q1752) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1797 q1804 q170
                                     have q1806 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q517 (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
                                     have q1807 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q390 (⟨8000, 0, 0⟩) (⟨0, 8000, 0⟩) rfl
                                     have q1808 := @RankCircuits.Cash.Proof.both ℝ _ q534 q401 q1691 q1710 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1806 q1807 q170
                                     have q1809 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q215 (⟨0, 4000, 0⟩) (⟨4000, 0, 0⟩) rfl
                                     have q1810 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q619 (⟨2048000, 0, 0⟩) (⟨0, 2048000, 0⟩) rfl
                                     have q1811 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q291 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q1812 := @RankCircuits.Cash.Proof.both ℝ _ q630 q292 q1649 q1657 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1810 q1811 q170
                                     have q1813 := @RankCircuits.Cash.Proof.both ℝ _ q1148 q1149 q1629 (RankCircuits.Cash.Proof.node q1649 q1657) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1809 q1812 q170
                                     have q1814 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1813 q1808 q170
                                     have q1815 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q985 (⟨524288000, 0, 0⟩) (⟨0, 524288000, 0⟩) rfl
                                     have q1816 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨0, 14097346136827491712680, 2550⟩) (⟨14097346136827491712680, 0, 2550⟩) rfl
                                     have q1817 := @RankCircuits.Cash.Proof.both ℝ _ q994 (RankCircuits.Cash.Proof.leaf ⟨0, 14097346136827491712680, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1579 (RankCircuits.Cash.Proof.leaf ⟨14097346136827491712680, 0, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1815 q1816 q170
                                     have q1818 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1817 q1814 q170
                                     have q1819 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1805 q1818 q170
                                     have q1820 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1793 q1819 (@RankCircuits.Cash.Proof.azr ℝ q4 q9)
                                     have q1821 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q1157 q1767 q1820
                                     have q1822 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q1824 := fun (q1 : (¬1 ≤ q2 ^ 10 * Nat.cast (l e) :)) => have q201 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q200 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                       have q205 := (RankCircuits.Cash.L.negD _ _ 1 q204 (RankCircuits.Cash.L.packD _ _ q201) :); have q207 := (fun (q3 : RankCircuits.Cash.L.D q9 5) =>
                                       RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q10 q11 q13 (@RankCircuits.Cash.Proof.azr ℝ q4 q9) _ _ 2 _ (RankCircuits.Cash.L.refute _ _ q192) q193 q205 q3 rfl :);
                                       have q209 := (RankCircuits.Cash.L.negD _ _ _ q208 (RankCircuits.Cash.L.refute _ _ q207) :); have q210 := (@RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.leaf
                                       ⟨0, 1, 0⟩ q8) RankCircuits.Cash.Proof.Kind.gt q209 :); have q1823 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q210 q1821 q1822 :); (RankCircuits.Cash.Proof.hfalse q1823 :)
                                     exact Classical.byContradiction q1824)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Sector.mass Z
   let q3 := e.s
   let q4 : ℝ := Nat.cast (l e)
   let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q7 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   have q8 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q8
   have q10 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
   have q11 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q9 q10
   have q13 := fun (q5 : q2 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q11 q5
   let q15 := RankCircuits.Cash.Proof.pre q2⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q16 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q15)
   have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
   have q18 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q2⁻¹)) q17
   let q19 := RankCircuits.Cash.Proof.pre q2 1 q15
   have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q21 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) (RankCircuits.Cash.Proof.normNeg _ _ _ q18 q20) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q23 := fun (q14 : q2 * q2⁻¹ = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q21 q14
   have q24 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q6 q2)
   have q25 := Or.imp q13 q23 (And.right (And.right (And.right q24)))
   have q27 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
   have q28 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q27
   have q29 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
   have q30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q28 q29
   have q31 := @Sector.mass_pos (I e) (instFintypeSum (Fin e.d) Tag) Z
   have q32 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q30 q31
   have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q35 := fun (q26 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7)) => have q34 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q26 q32 q33 :);
     (RankCircuits.Cash.Proof.hfalse q34 :)
   let q36 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
   have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q36) rfl
   have q38 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q19 RankCircuits.Cash.Proof.eps q19 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q19)
   have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q38 (@Eq.refl Bool true)
   let q40 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q36
   let q41 := RankCircuits.Cash.Proof.pre q4 1 q19
   have q42 := @RankCircuits.Cash.Proof.aj ℝ q6 q40 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q41)
   have q43 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q37 q39 q42
   have q44 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q25 q35) q43
   let q46 := q4 / q2
   let q47 : ℝ := Int.cast ⌈q46⌉
   let q48 := max q47 0
   let q49 := RankCircuits.Cash.Proof.pre q48 1 RankCircuits.Cash.Proof.eps
   have q50 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q51 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q48) q50
   let q52 := RankCircuits.Cash.Proof.pre q47 1 RankCircuits.Cash.Proof.eps
   let q53 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q52
   let q54 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q49
   have q55 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q47) q51 (@RankCircuits.Cash.Proof.ajs ℝ q6 q53 q54)
   have q57 := fun (q45 : q48 = q47) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q55 q45
   have q59 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q51 (@RankCircuits.Cash.Proof.azl ℝ q6 q54)
   have q61 := fun (q58 : q48 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q59 q58
   have q62 := @And.right (q47 ≤ q48) (0 ≤ q48 ∧ (q48 = q47 ∨ q48 = 0)) (@RankCircuits.Cash.Rules.max_rule ℝ q6 q47 0)
   have q64 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl
   have q65 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
   have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q65) rfl
   have q67 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q66
   have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q65) rfl
   have q69 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q67 q68
   have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 1 q65) rfl
   have q71 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q69 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q70
   have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 5 5 q65) rfl
   have q73 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q71 q72
   have q74 := RankCircuits.Cash.Proof.preL q3 _ _ _ 10 (@RankCircuits.Cash.Proof.epsL ℝ q6 q36)
   have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
   have q76 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q73 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q75
   have q77 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q78 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q77
   have q79 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q76 q78 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q80 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q79 this
   have q81 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q64 q80 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q77 (@RankCircuits.Cash.Proof.azl ℝ _ _))
   have q82 := Eq.trans (RankCircuits.Cash.Rules.realNCeil q46) (@Eq.trans ℝ _ q48 _ (@RankCircuits.Cash.Rules.castIntToNat ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q48))
   have q83 := RankCircuits.Cash.Proof.preL q48 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q7)
   have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 rfl
   have q85 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q82 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q84
   have q86 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q73 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4)
     (@RankCircuits.Cash.Proof.mulL ℝ _ _ _ q40 q40 _ _ q37 q75 (@RankCircuits.Cash.Proof.ajs ℝ _ q40 _))
   have q87 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q88 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre q3 10 q36) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q89 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q88 q87 q27
   have q90 := RankCircuits.Cash.Proof.normSub (Nat.cast (m e Z) * q2) _ _ _ _ q85 (RankCircuits.Cash.Proof.normNeg _ _ _ q86 q89) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q93 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q27
   have q94 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q93 (@RankCircuits.Cash.Proof.azr ℝ q6 q40)
   have q95 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q94 (@RankCircuits.Cash.Rules.natNonneg ℝ q6 (l e))
   have q96 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q48 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q48) q93 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left q62)
   have q97 := @Sector.mass_le (I e) (instFintypeSum (Fin e.d) Tag) Z
   have q98 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q2 _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q9 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q97
   have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q49) (@Eq.refl Bool true)
   have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q83 rfl
   let q101 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q49
   let q102 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q48 1 q7)
   have q103 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q99 q100 (@RankCircuits.Cash.Proof.aj ℝ q6 q101 q102)
   have q104 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q96 q98 q103
   have q105 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q101 q40) q102
   have q106 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q40 q101) q105
   have q107 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q95 q104 q106
   have q109 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q113 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q15)
   have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 rfl
   have q115 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q2⁻¹)) q114
   have q116 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 q4 q2) q115
   have q117 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q116 (@RankCircuits.Cash.Proof.normOne ℝ q6) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q118 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q119 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q52
   have q120 := @RankCircuits.Cash.Proof.normNeg ℝ _ q47 q53 q119 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q47) q118
   let q121 := RankCircuits.Cash.Proof.pre q4 1 q15
   let q122 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q121
   have q123 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q122) q119
   have q124 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q117 q120 q123
   have q125 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q124 (And.right (RankCircuits.Cash.Rules.realCeil q46))
   have q128 := And.left (@RankCircuits.Cash.Rules.max_rule ℝ q6 q47 0)
   have q129 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q48 q47 q101 q119 _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q48) q120
     (@RankCircuits.Cash.Proof.aj ℝ _ q101 q119)) q128
   have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q52) (@Eq.refl Bool true)
   have q131 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q52)
   have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q131 rfl
   let q133 := RankCircuits.Cash.Proof.pre q2 1 q52
   let q134 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q133
   have q135 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q130 q132 (@RankCircuits.Cash.Proof.ajs ℝ q6 q119 q134)
   have q136 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q103 q135 (@RankCircuits.Cash.Proof.both ℝ _ q101 q102 q134 q119 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q101 q134) (@RankCircuits.Cash.Proof.aj ℝ _ q102 q119)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q137 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q129 q98 q136
   have q139 := @RankCircuits.Cash.Proof.both ℝ _ q54 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 10 q36)) q101 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
     (RankCircuits.Cash.Proof.pre q3 10 q36)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q109 q88 q27
   have q140 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q139 (@RankCircuits.Cash.Proof.azr ℝ q6 q122)
   let q141 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q36
   let q142 := RankCircuits.Cash.Proof.node q141 q134
   have q143 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q140 (@RankCircuits.Cash.Proof.aj ℝ q6 q122 q142)
   have q144 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q122 q142) q119
   have q145 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q143 q144
   have q147 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q121 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q148 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q121
   have q149 := @RankCircuits.Cash.Proof.normNeg ℝ _ q46 q122 q148 q116 q147
   have q150 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q47) q149 (@RankCircuits.Cash.Proof.ajs ℝ q6 q53 q148)
   have q151 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q150 (And.left (RankCircuits.Cash.Rules.realCeil q46))
   have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q121) (@Eq.refl Bool true)
   have q153 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q15)
   have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q4 _ _ _ 1 q153) (@Eq.refl Bool true)
   let q155 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q41
   have q156 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q152 q154 (@RankCircuits.Cash.Proof.aj ℝ q6 q148 q155)
   have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q52) rfl
   have q158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q131 rfl
   let q159 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q133
   have q160 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q157 q158 (@RankCircuits.Cash.Proof.ajs ℝ q6 q53 q159)
   have q161 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q148 q159) (RankCircuits.Cash.Proof.node q53 q155)
   have q162 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q148 q159) (@RankCircuits.Cash.Proof.ajs ℝ q6 q155 q53) q161
   have q163 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q156 q160 q162
   have q164 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q151 q98 q163
   have q165 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q133 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q166 := @RankCircuits.Cash.Proof.left1 ℝ _ q141 q134 q159 RankCircuits.Cash.Proof.z q141 q165 (@RankCircuits.Cash.Proof.azr ℝ q6 q141)
   have q167 := @RankCircuits.Cash.Proof.both ℝ _ q122 q142 q148 q159 RankCircuits.Cash.Proof.z q141 q141 q147 q166 (@RankCircuits.Cash.Proof.azl ℝ q6 q141)
   have q168 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q169 := @RankCircuits.Cash.Proof.right0 ℝ _ q53 q155 q119 RankCircuits.Cash.Proof.z q155 q168 (@RankCircuits.Cash.Proof.azl ℝ q6 q155)
   have q170 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q122 q142) q119 (RankCircuits.Cash.Proof.node q148 q159) (RankCircuits.Cash.Proof.node q53 q155) q141 q155 (RankCircuits.Cash.Proof.node q141 q155) q167 q169
     (@RankCircuits.Cash.Proof.aj ℝ q6 q141 q155)
   have q173 := fun (q1 : (¬Nat.cast (m e Z) * q2 ≤ (1 + q3 ^ 10) * q4 :)) => have q91 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q90 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q92 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q81 q91 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q88 (@RankCircuits.Cash.Proof.azl ℝ _ _))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q108 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q92 q107 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q102 q101 _ q101
     (@RankCircuits.Cash.Proof.right1 ℝ _ q101 q40 _ _ q101 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q36 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q101)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.azr ℝ _ q101)) :); have q111 := (fun (q63 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q54) =>
     have q110 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q63 q108 q109 :); (RankCircuits.Cash.Proof.hfalse q110 :) :); have q112 := (Or.resolve_right (Or.imp q57 q61 (And.right q62)) q111 :);
     have q126 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q112 q125 (@RankCircuits.Cash.Proof.both ℝ _ q54 q53 _ q119 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q54 _) q118 (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
     have q127 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q126 q80 (@RankCircuits.Cash.Proof.both ℝ _ _ q54 _ _ q122 _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ q122 _ _ q122 q77
     (@RankCircuits.Cash.Proof.azl ℝ _ q122)) (@RankCircuits.Cash.Proof.aj ℝ _ q54 _) (@RankCircuits.Cash.Proof.aj ℝ _ q122 _)) :); have q138 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q91 q137
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ q119 _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ q101 q134 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q101) (@RankCircuits.Cash.Proof.aj ℝ _ _ q134) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     (@RankCircuits.Cash.Proof.right0 ℝ _ q102 q119 _ _ q119 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q119)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q119)) :);
     have q146 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q127 q138 q145 :);
     have q171 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q146 q164 q170 :); have q172 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q44 q171
     (@RankCircuits.Cash.Proof.both ℝ _ q40 _ q141 q155 _ _ _ q87 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q41 _ _ (@Eq.refl Bool true)) q27) :); (RankCircuits.Cash.Proof.hfalse q172 :)
   exact Classical.byContradiction q173)

set_option maxHeartbeats 4000000 in
theorem m_bdd (Z) (h : e.eps ^ 100 ≤ Z.mass) : (m e Z : ℝ) ≤ e.eps⁻¹ ^ 5000 := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast (m e Z)
   let q3 := e.eps
   let q4 := q3⁻¹
   let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q7 := RankCircuits.Cash.Proof.pre q4 4000 RankCircuits.Cash.Proof.eps
   let q8 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q7
   let q9 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q8) 1 RankCircuits.Cash.Proof.eps
   let q10 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9
   let q11 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (l e)) 1 RankCircuits.Cash.Proof.eps
   let q12 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11
   let q13 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q12) 1 RankCircuits.Cash.Proof.eps
   let q14 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13
   let q15 := RankCircuits.Cash.Proof.node q10 q14
   have q16 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q8
   have q17 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q12
   have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q11) rfl
   let q20 := e.s
   have q21 := RankCircuits.Cash.Proof.preL q20 _ _ _ 10 (@RankCircuits.Cash.Proof.epsL ℝ q6 q11)
   have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
   let q23 := RankCircuits.Cash.Proof.pre q20 10 q11
   let q24 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q23
   have q25 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q19 q22 (@RankCircuits.Cash.Proof.ajs ℝ q6 q12 q24)
   let q27 := RankCircuits.Cash.Proof.pre q20 10 RankCircuits.Cash.Proof.eps
   let q28 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q27
   let q29 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q28
   have q30 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q28
   have q31 := @RankCircuits.Cash.L.linkOne ℝ q6 RankCircuits.Cash.L.Rules.realLaw
   have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q33 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q32 (@RankCircuits.Cash.Proof.azl ℝ q6 q28)
   have q35 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
   have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q20 _ _ _ 5 5 q35) rfl
   let q38 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 5 RankCircuits.Cash.Proof.eps)
   have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q20 _ _ _ 4 1 q35) rfl
   let q41 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 4 RankCircuits.Cash.Proof.eps)
   have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q20 _ _ _ 2 2 q35) rfl
   let q44 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 2 RankCircuits.Cash.Proof.eps)
   have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q20 _ _ _ 1 1 q35) rfl
   have q46 := And.right (And.right (And.right (And.right (eps_small e))))
   have q47 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q20 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q20) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q46
   have q49 := fun (q43 : RankCircuits.Cash.L.D q44 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q45 1 1 _ (RankCircuits.Cash.L.packD _ _ q47) (RankCircuits.Cash.L.packD _ _ q47) q43 rfl
   have q51 := fun (q40 : RankCircuits.Cash.L.D q41 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q42 _ _ _ (RankCircuits.Cash.L.refute _ _ q49) (RankCircuits.Cash.L.refute _ _ q49) q40 rfl
   have q53 := fun (q37 : RankCircuits.Cash.L.D q38 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q39 _ 1 _ (RankCircuits.Cash.L.refute _ _ q51) (RankCircuits.Cash.L.packD _ _ q47) q37 rfl
   have q55 := fun (q34 : RankCircuits.Cash.L.D q28 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q36 _ _ _ (RankCircuits.Cash.L.refute _ _ q53) (RankCircuits.Cash.L.refute _ _ q53) q34 rfl
   have q56 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl
   have q57 := RankCircuits.Cash.L.negD _ _ 1 q32 (RankCircuits.Cash.L.packD _ _ q56)
   have q59 := fun (q26 : RankCircuits.Cash.L.D q29 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q30 (RankCircuits.Cash.L.linkNeg _ _ _ q31 q32) q33 (@RankCircuits.Cash.Proof.azr ℝ _ _) _ 2 _ _
     (RankCircuits.Cash.L.refute _ _ q55) q57 q26 (@RankCircuits.Cash.L.topD ℝ _ _) rfl
   let q61 := RankCircuits.Cash.Proof.node q24 q12
   have q62 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q61
   let q64 := RankCircuits.Cash.Proof.pre (Sector.mass Z) 1 RankCircuits.Cash.Proof.eps
   let q65 := RankCircuits.Cash.Proof.pre q2 1 q64
   let q66 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q65
   have q67 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q64)
   have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
   let q70 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   let q71 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q70
   have q72 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q71
   let q74 := RankCircuits.Cash.Proof.pre q4 5000 RankCircuits.Cash.Proof.eps
   let q75 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q74
   have q76 := RankCircuits.Cash.Proof.preB q4 _ _ _ 2500 2500 q35
   have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 rfl
   let q79 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 2500 RankCircuits.Cash.Proof.eps)
   have q80 := RankCircuits.Cash.Proof.preB q4 _ _ _ 1250 1250 q35
   have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q80 rfl
   let q83 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1250 RankCircuits.Cash.Proof.eps)
   have q84 := RankCircuits.Cash.Proof.preB q4 _ _ _ 625 625 q35
   have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 rfl
   let q87 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 625 RankCircuits.Cash.Proof.eps)
   have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 624 1 q35) rfl
   let q90 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 624 RankCircuits.Cash.Proof.eps)
   have q91 := RankCircuits.Cash.Proof.preB q4 _ _ _ 312 312 q35
   have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 rfl
   let q94 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 312 RankCircuits.Cash.Proof.eps)
   have q95 := RankCircuits.Cash.Proof.preB q4 _ _ _ 156 156 q35
   have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q95 rfl
   let q98 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 156 RankCircuits.Cash.Proof.eps)
   have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 78 78 q35) rfl
   let q101 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 78 RankCircuits.Cash.Proof.eps)
   have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 39 39 q35) rfl
   let q104 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 39 RankCircuits.Cash.Proof.eps)
   have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 38 1 q35) rfl
   let q107 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 38 RankCircuits.Cash.Proof.eps)
   have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 19 19 q35) rfl
   let q110 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 19 RankCircuits.Cash.Proof.eps)
   have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 18 1 q35) rfl
   let q113 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 18 RankCircuits.Cash.Proof.eps)
   have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 9 9 q35) rfl
   let q116 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 9 RankCircuits.Cash.Proof.eps)
   have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 8 1 q35) rfl
   let q119 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 8 RankCircuits.Cash.Proof.eps)
   have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 4 4 q35) rfl
   let q122 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 4 RankCircuits.Cash.Proof.eps)
   have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 2 q35) rfl
   let q125 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 2 RankCircuits.Cash.Proof.eps)
   have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q35) rfl
   have q128 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q6 q3)
   let q134 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   have q135 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q134 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q136 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q135
   have q137 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q134)
   have q138 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q136 q137
   have q140 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ q6) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (And.right (eps_small e)))
   have q141 := RankCircuits.Cash.L.negD _ _ 1 q135 (RankCircuits.Cash.L.packD _ _ q140)
   have q143 := fun (q133 : q3 ≤ 0) => have q139 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q138 q133 :); have q142 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q139) q141 :);
     (RankCircuits.Cash.L.botD _ q142 :)
   have q144 := fun (q127 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps)) 6) => have q132 := (fun (q129 : 0 < q3⁻¹) =>
     have q130 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q3 q3 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)
     (@RankCircuits.Cash.Proof.normAtom ℝ _ q3) (@RankCircuits.Cash.Proof.normAtom ℝ _ q4)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _))
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) q129 :); have q131 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q130) q127 :); (RankCircuits.Cash.L.botD _ q131 :) :); (Or.elim (And.left (And.right q128)) q132 q143 :)
   have q146 := fun (q124 : RankCircuits.Cash.L.D q125 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q126 _ _ _ (RankCircuits.Cash.L.refute _ _ q144) (RankCircuits.Cash.L.refute _ _ q144) q124 rfl
   have q148 := fun (q121 : RankCircuits.Cash.L.D q122 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q123 _ _ _ (RankCircuits.Cash.L.refute _ _ q146) (RankCircuits.Cash.L.refute _ _ q146) q121 rfl
   have q150 := fun (q118 : RankCircuits.Cash.L.D q119 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q120 _ _ _ (RankCircuits.Cash.L.refute _ _ q148) (RankCircuits.Cash.L.refute _ _ q148) q118 rfl
   have q152 := fun (q115 : RankCircuits.Cash.L.D q116 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q117 _ _ _ (RankCircuits.Cash.L.refute _ _ q150) (RankCircuits.Cash.L.refute _ _ q144) q115 rfl
   have q154 := fun (q112 : RankCircuits.Cash.L.D q113 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q114 _ _ _ (RankCircuits.Cash.L.refute _ _ q152) (RankCircuits.Cash.L.refute _ _ q152) q112 rfl
   have q156 := fun (q109 : RankCircuits.Cash.L.D q110 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q111 _ _ _ (RankCircuits.Cash.L.refute _ _ q154) (RankCircuits.Cash.L.refute _ _ q144) q109 rfl
   have q158 := fun (q106 : RankCircuits.Cash.L.D q107 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q108 _ _ _ (RankCircuits.Cash.L.refute _ _ q156) (RankCircuits.Cash.L.refute _ _ q156) q106 rfl
   have q160 := fun (q103 : RankCircuits.Cash.L.D q104 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q105 _ _ _ (RankCircuits.Cash.L.refute _ _ q158) (RankCircuits.Cash.L.refute _ _ q144) q103 rfl
   have q162 := fun (q100 : RankCircuits.Cash.L.D q101 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q102 _ _ _ (RankCircuits.Cash.L.refute _ _ q160) (RankCircuits.Cash.L.refute _ _ q160) q100 rfl
   have q164 := fun (q97 : RankCircuits.Cash.L.D q98 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q99 _ _ _ (RankCircuits.Cash.L.refute _ _ q162) (RankCircuits.Cash.L.refute _ _ q162) q97 rfl
   have q166 := fun (q93 : RankCircuits.Cash.L.D q94 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q96 _ _ _ (RankCircuits.Cash.L.refute _ _ q164) (RankCircuits.Cash.L.refute _ _ q164) q93 rfl
   have q168 := fun (q89 : RankCircuits.Cash.L.D q90 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q92 _ _ _ (RankCircuits.Cash.L.refute _ _ q166) (RankCircuits.Cash.L.refute _ _ q166) q89 rfl
   have q170 := fun (q86 : RankCircuits.Cash.L.D q87 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q88 _ _ _ (RankCircuits.Cash.L.refute _ _ q168) (RankCircuits.Cash.L.refute _ _ q144) q86 rfl
   have q172 := fun (q82 : RankCircuits.Cash.L.D q83 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q85 _ _ _ (RankCircuits.Cash.L.refute _ _ q170) (RankCircuits.Cash.L.refute _ _ q170) q82 rfl
   have q174 := fun (q78 : RankCircuits.Cash.L.D q79 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q81 _ _ _ (RankCircuits.Cash.L.refute _ _ q172) (RankCircuits.Cash.L.refute _ _ q172) q78 rfl
   have q176 := fun (q73 : RankCircuits.Cash.L.D q75 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q77 _ _ _ (RankCircuits.Cash.L.refute _ _ q174) (RankCircuits.Cash.L.refute _ _ q174) q73 rfl
   have q177 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q4 1 _ q125 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q4 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q4)) q126) q123
   have q178 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q177 q120
   have q179 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q178 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q117
   have q180 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q179 q114
   have q181 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q180 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q111
   have q182 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q181 q108
   have q183 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q182 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q105
   have q184 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q183 q102
   have q185 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q184 q99
   have q186 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q185 q96
   have q187 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q186 q92
   have q188 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q187 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q88
   have q189 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q188 q85
   have q190 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q189 q81
   have q191 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q190 q77
   have q192 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q193 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q191 q192) (@RankCircuits.Cash.Proof.ajs ℝ _ q71 _)
   have q195 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q196 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q197 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
   have q198 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q195 q196 q197
   have q200 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q201 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q192 q200 q197
   have q202 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q75
   have q203 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q74) q71 q75 RankCircuits.Cash.Proof.z q71 q195 (@RankCircuits.Cash.Proof.azl ℝ q6 q71)
   let q204 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q75) 1 RankCircuits.Cash.Proof.eps
   have q205 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q204 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q206 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q71) 1 RankCircuits.Cash.Proof.eps
   let q207 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q206
   have q208 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q205 (@RankCircuits.Cash.Proof.azr ℝ q6 q207)
   let q209 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q204
   let q210 := RankCircuits.Cash.Proof.node q207 q209
   let q214 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q64
   have q215 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q214
   let q217 := RankCircuits.Cash.Proof.pre q3 100 RankCircuits.Cash.Proof.eps
   let q218 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q217
   have q219 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 50 50 q35) rfl
   let q221 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 50 RankCircuits.Cash.Proof.eps)
   have q222 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 25 25 q35) rfl
   let q224 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 25 RankCircuits.Cash.Proof.eps)
   have q225 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 24 1 q35) rfl
   let q227 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 24 RankCircuits.Cash.Proof.eps)
   have q228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 12 12 q35) rfl
   let q230 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 12 RankCircuits.Cash.Proof.eps)
   have q231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 6 q35) rfl
   let q233 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 6 RankCircuits.Cash.Proof.eps)
   have q234 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 3 q35) rfl
   let q236 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 3 RankCircuits.Cash.Proof.eps)
   have q237 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q35) rfl
   let q239 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 2 RankCircuits.Cash.Proof.eps)
   have q240 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q35) rfl
   have q242 := fun (q238 : RankCircuits.Cash.L.D q239 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q240 1 1 _ (RankCircuits.Cash.L.packD _ _ q140) (RankCircuits.Cash.L.packD _ _ q140) q238 rfl
   have q244 := fun (q235 : RankCircuits.Cash.L.D q236 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q237 _ 1 _ (RankCircuits.Cash.L.refute _ _ q242) (RankCircuits.Cash.L.packD _ _ q140) q235 rfl
   have q246 := fun (q232 : RankCircuits.Cash.L.D q233 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q234 _ _ _ (RankCircuits.Cash.L.refute _ _ q244) (RankCircuits.Cash.L.refute _ _ q244) q232 rfl
   have q248 := fun (q229 : RankCircuits.Cash.L.D q230 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q231 _ _ _ (RankCircuits.Cash.L.refute _ _ q246) (RankCircuits.Cash.L.refute _ _ q246) q229 rfl
   have q250 := fun (q226 : RankCircuits.Cash.L.D q227 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q228 _ _ _ (RankCircuits.Cash.L.refute _ _ q248) (RankCircuits.Cash.L.refute _ _ q248) q226 rfl
   have q252 := fun (q223 : RankCircuits.Cash.L.D q224 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q225 _ 1 _ (RankCircuits.Cash.L.refute _ _ q250) (RankCircuits.Cash.L.packD _ _ q140) q223 rfl
   have q254 := fun (q220 : RankCircuits.Cash.L.D q221 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q222 _ _ _ (RankCircuits.Cash.L.refute _ _ q252) (RankCircuits.Cash.L.refute _ _ q252) q220 rfl
   have q256 := fun (q216 : RankCircuits.Cash.L.D q218 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q219 _ _ _ (RankCircuits.Cash.L.refute _ _ q254) (RankCircuits.Cash.L.refute _ _ q254) q216 rfl
   have q257 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Sector.mass Z)
   have q258 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q3 2 q239 _ q236 (@RankCircuits.Cash.Proof.powDouble ℝ _ q3 1 _ q239 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _
     (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3)) q240) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q237) q234
   have q259 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q258 q231
   have q260 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q259 q228
   have q261 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q260 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q225
   have q262 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q261 q222
   have q263 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q262 q219
   have q264 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q217 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q265 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q257 (RankCircuits.Cash.Proof.normNeg _ _ _ q263 q264) (@RankCircuits.Cash.Proof.ajs ℝ _ q214 _)
   have q266 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q265 h
   have q267 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q217 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q268 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q269 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q267 q268 q197
   have q270 := RankCircuits.Cash.L.negD _ _ 5 q269 (RankCircuits.Cash.L.packD _ _ q266)
   have q271 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q218
   have q272 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q273 := @RankCircuits.Cash.Proof.left1 ℝ _ q218 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q64) q214 RankCircuits.Cash.Proof.z q218 q272 (@RankCircuits.Cash.Proof.azr ℝ q6 q218)
   let q274 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q214) 1 RankCircuits.Cash.Proof.eps
   have q275 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q274 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q276 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q218) 1 RankCircuits.Cash.Proof.eps
   let q277 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q276
   have q278 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q275 (@RankCircuits.Cash.Proof.azr ℝ q6 q277)
   let q279 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q274
   let q280 := RankCircuits.Cash.Proof.node q277 q279
   have q282 := fun (q213 : RankCircuits.Cash.L.D q214 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q271 q215 q273 q278 _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q256) q213 q270 (@RankCircuits.Cash.L.topD ℝ q6 q280)
     (@Eq.refl Bool true)
   have q285 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q20 1 _ q44 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q20 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q20)) q45) q42
   have q286 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q285 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q20) q39
   have q287 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q286 q36
   have q288 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q28
   have q289 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q287 q288
   have q290 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Nat.cast (l e))
   have q291 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q289 q290 q25
   have q292 := @RankCircuits.Cash.Proof.normMul ℝ _ q2 (Sector.mass Z) q71 q214 q66 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q257 q68
   have q293 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q294 := @RankCircuits.Cash.Proof.normNeg ℝ _ (q2 * Sector.mass Z) q66 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q65) q292 q293
   have q295 := @RankCircuits.Cash.Proof.ajs ℝ q6 q61 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q65)
   have q296 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q291 q294 q295
   have q297 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q296 (m_upper e Z)
   have q298 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q299 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q300 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q301 := @RankCircuits.Cash.Proof.both ℝ _ q24 q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q23) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q299 q300 q197
   have q302 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q298 q301 q197
   have q303 := RankCircuits.Cash.L.negD _ _ 5 q302 (RankCircuits.Cash.L.packD _ _ q297)
   have q304 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q305 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q306 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q23) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11) q24 q12 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q304 q305 q197
   have q307 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q293 q306 q197
   have q308 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q66
   have q309 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q298 (@RankCircuits.Cash.Proof.azl ℝ q6 q61)
   let q310 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q66) 1 RankCircuits.Cash.Proof.eps
   have q311 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q310 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q312 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q61) 1 RankCircuits.Cash.Proof.eps
   let q313 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q312
   have q314 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q311 (@RankCircuits.Cash.Proof.azr ℝ q6 q313)
   let q315 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q310
   let q316 := RankCircuits.Cash.Proof.node q313 q315
   have q321 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl
   have q322 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl
   have q323 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 3 3 q35) rfl
   have q324 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 1 q35) rfl
   have q325 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q4 1 _ q125 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q4 _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4)) q126)
     (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q324
   have q326 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q325 q323
   have q327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 6 1 q35) rfl
   have q328 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q326 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q327
   have q329 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 7 7 q35) rfl
   have q330 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q328 q329
   have q331 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 14 1 q35) rfl
   have q332 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q330 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q331
   have q333 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 15 15 q35) rfl
   have q334 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q332 q333
   have q335 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 30 1 q35) rfl
   have q336 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q334 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q335
   have q337 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 31 31 q35) rfl
   have q338 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q336 q337
   have q339 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 62 62 q35) rfl
   have q340 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q338 q339
   have q341 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 124 1 q35) rfl
   have q342 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q340 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q341
   have q343 := RankCircuits.Cash.Proof.preB q4 _ _ _ 125 125 q35
   have q344 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q343 rfl
   have q345 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q342 q344
   have q346 := RankCircuits.Cash.Proof.preB q4 _ _ _ 250 250 q35
   have q347 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q346 rfl
   have q348 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q345 q347
   have q349 := RankCircuits.Cash.Proof.preB q4 _ _ _ 500 500 q35
   have q350 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q349 rfl
   have q351 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q348 q350
   have q352 := RankCircuits.Cash.Proof.preB q4 _ _ _ 1000 1000 q35
   have q353 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q352 rfl
   have q354 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q351 q353
   have q355 := RankCircuits.Cash.Proof.preB q4 _ _ _ 2000 2000 q35
   have q356 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q355 rfl
   have q357 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q354 q356
   have q358 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q7) rfl
   have q359 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 2) q357 q358
   have q360 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q359 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q12 _ q290 q300) (@RankCircuits.Cash.Proof.aj ℝ _ q8 _)
   have q361 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q360 (l_upper e)
   have q362 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q7) rfl
   have q363 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q11) rfl
   have q364 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q362 q363 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q365 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q322 q364 (RankCircuits.Cash.L.packD _ _ q361)
   have q366 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q7) rfl
   have q367 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q11) rfl
   have q368 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q366 q367 (@RankCircuits.Cash.Proof.aj ℝ _ q8 _)
   have q369 := RankCircuits.Cash.L.posScaleD _ _ _ _ q321 q368 q365
   have q370 := @RankCircuits.Cash.Proof.left1 ℝ _ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11) q12 RankCircuits.Cash.Proof.z q8 q305 (@RankCircuits.Cash.Proof.azr ℝ q6 q8)
   have q371 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q372 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   have q373 := @RankCircuits.Cash.Proof.left1 ℝ _ q10 q14 q372 RankCircuits.Cash.Proof.z q10 q371 (@RankCircuits.Cash.Proof.azr ℝ q6 q10)
   have q374 := RankCircuits.Cash.L.posScaleD _ _ _ _ q321 q366 (@RankCircuits.Cash.L.topD ℝ _ _)
   have q378 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
   have q379 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q380 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q381 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
   have q382 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q380 q381
   have q383 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q379 q382)
   have q384 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q35 rfl
   have q385 := @RankCircuits.Cash.Proof.epsR ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q386 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q385 rfl
   have q387 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q384 q386 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q388 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q378 q387 q383
   have q389 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q388
   have q390 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨769508450888433580113794320303, 0, 892849999999⟩) rfl
   have q391 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨769508450888433580113794320303, 0, 892849999999⟩) (⟨769508450888433580113794320303, 0, 892849999999⟩) q35 rfl
   have q392 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨769508450888433580113794320303, 0, 892849999999⟩) (⟨0, 22203320217988147080674, 17856⟩) q385 rfl
   have q393 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q391 q392 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q394 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q389 q390 q393
   have q395 := RankCircuits.Cash.Proof.preB q20 _ _ _ 488 488 q35
   have q396 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q395 rfl
   let q397 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 488 RankCircuits.Cash.Proof.eps)
   have q398 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q397
   let q399 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 976 RankCircuits.Cash.Proof.eps)
   have q400 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q399
   let q401 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q397) 1 RankCircuits.Cash.Proof.eps
   have q402 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q401 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q403 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q401 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q404 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q399) 1 RankCircuits.Cash.Proof.eps
   let q405 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q404
   have q406 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q403 (@RankCircuits.Cash.Proof.azr ℝ q6 q405)
   have q407 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q398 q400 q396 q402 q406
   have q408 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q407)
   have q409 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 921600, 0⟩) (⟨0, 921600, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q404) (@Eq.refl Bool true)
   have q410 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 921600, 0⟩) (⟨1843200, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q401) (@Eq.refl Bool true)
   let q411 := RankCircuits.Cash.Proof.leaf ⟨0, 921600, 0⟩ q404
   let q412 := RankCircuits.Cash.Proof.leaf ⟨1843200, 0, 0⟩ q401
   have q413 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q409 q410 (@RankCircuits.Cash.Proof.aj ℝ q6 q411 q412)
   have q414 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q221
   let q415 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q221) 1 RankCircuits.Cash.Proof.eps
   have q416 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q415 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q417 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q415 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q418 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q415
   let q419 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q415
   have q420 := @RankCircuits.Cash.Proof.left1 ℝ _ q277 q418 q419 RankCircuits.Cash.Proof.z q277 q417 (@RankCircuits.Cash.Proof.azr ℝ q6 q277)
   have q421 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q414 q271 q219 q416 q420
   have q422 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q421)
   have q423 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q408 q413) q422 (@RankCircuits.Cash.Proof.right0 ℝ _ q277 q418 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q411 q412 q277 _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q411 q277) (@RankCircuits.Cash.Proof.aj ℝ _ _ q412)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q418))
   have q424 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q394 q423 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q418 _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ q412 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q412)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q418) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q425 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q233
   have q426 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q230
   let q427 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q233) 1 RankCircuits.Cash.Proof.eps
   have q428 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q427 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q429 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q427 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q430 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q230) 1 RankCircuits.Cash.Proof.eps
   let q431 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q430
   have q432 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q429 (@RankCircuits.Cash.Proof.azr ℝ q6 q431)
   have q433 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q425 q426 q231 q428 q432
   have q434 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q433)
   have q435 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q430) (@Eq.refl Bool true)
   have q436 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q427) (@Eq.refl Bool true)
   let q437 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q430
   let q438 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q427
   have q439 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q435 q436 (@RankCircuits.Cash.Proof.aj ℝ q6 q437 q438)
   let q440 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨769508450888433580113794320303, 0, 892849999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q411 q277)
   let q441 := RankCircuits.Cash.Proof.node q440 q437
   have q442 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q440 q437) (@RankCircuits.Cash.Proof.aj ℝ q6 q441 q438)
   let q443 := RankCircuits.Cash.Proof.node q441 q438
   have q444 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q442 (@RankCircuits.Cash.Proof.aj ℝ q6 q443 q412)
   have q445 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q443 q412) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 22203320217988147080674, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q418)
   have q446 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q444 q445
   have q447 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q424 (RankCircuits.Cash.Proof.heqMul _ _ _ q434 q439) q446
   let q448 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 62 RankCircuits.Cash.Proof.eps)
   have q449 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q448
   let q450 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 124 RankCircuits.Cash.Proof.eps)
   have q451 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q450
   let q452 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q448) 1 RankCircuits.Cash.Proof.eps
   have q453 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q452 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q454 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q452 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q455 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q450) 1 RankCircuits.Cash.Proof.eps
   let q456 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q455
   have q457 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q454 (@RankCircuits.Cash.Proof.azr ℝ q6 q456)
   have q458 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q449 q451 q339 q453 q457
   have q459 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q458)
   have q460 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q455) (@Eq.refl Bool true)
   have q461 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 32, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q452) (@Eq.refl Bool true)
   let q462 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q455
   let q463 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q452
   have q464 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q460 q461 (@RankCircuits.Cash.Proof.aj ℝ q6 q462 q463)
   let q465 := RankCircuits.Cash.Proof.node q441 q462
   have q466 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q441 q462) (@RankCircuits.Cash.Proof.aj ℝ q6 q465 q438)
   let q467 := RankCircuits.Cash.Proof.node q465 q438
   have q468 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q466 (@RankCircuits.Cash.Proof.aj ℝ q6 q467 q412)
   have q469 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 22203320217988147080674, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q463
   let q470 := RankCircuits.Cash.Proof.node q463 (RankCircuits.Cash.Proof.leaf ⟨0, 22203320217988147080674, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q471 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q469 (@RankCircuits.Cash.Proof.aj ℝ q6 q470 q418)
   let q472 := RankCircuits.Cash.Proof.node q470 q418
   have q473 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q467 q412) q472
   have q474 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q468 q471 q473
   have q475 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q447 (RankCircuits.Cash.Proof.heqMul _ _ _ q459 q464) q474
   have q476 := RankCircuits.Cash.Proof.preB q20 _ _ _ 62500 62500 q35
   have q477 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q476 rfl
   have q478 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 62500 RankCircuits.Cash.Proof.eps))
   let q479 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 125000 RankCircuits.Cash.Proof.eps)
   have q480 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q479
   let q481 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 62500 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
   have q482 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q481 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q483 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q481 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q484 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q479) 1 RankCircuits.Cash.Proof.eps
   let q485 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q484
   have q486 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q483 (@RankCircuits.Cash.Proof.azr ℝ q6 q485)
   have q487 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q478 q480 q477 q482 q486
   have q488 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q487)
   have q489 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 7200, 0⟩) (⟨0, 7200, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q484) (@Eq.refl Bool true)
   have q490 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 7200, 0⟩) (⟨14400, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q481) (@Eq.refl Bool true)
   let q491 := RankCircuits.Cash.Proof.leaf ⟨0, 7200, 0⟩ q484
   let q492 := RankCircuits.Cash.Proof.leaf ⟨14400, 0, 0⟩ q481
   have q493 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q489 q490 (@RankCircuits.Cash.Proof.aj ℝ q6 q491 q492)
   let q494 := RankCircuits.Cash.Proof.node q465 q491
   let q495 := RankCircuits.Cash.Proof.node q492 q438
   have q496 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q465 q491) (@RankCircuits.Cash.Proof.ajs ℝ q6 q438 q492) (@RankCircuits.Cash.Proof.aj ℝ q6 q494 q495)
   let q497 := RankCircuits.Cash.Proof.node q494 q495
   have q498 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q496 (@RankCircuits.Cash.Proof.aj ℝ q6 q497 q412)
   have q499 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q497 q412) q472
   have q500 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q498 q499
   have q501 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q475 (RankCircuits.Cash.Proof.heqMul _ _ _ q488 q493) q500
   have q502 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q20 _ _ _ 15 15 q35) rfl
   let q503 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 15 RankCircuits.Cash.Proof.eps)
   have q504 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q503
   let q505 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 30 RankCircuits.Cash.Proof.eps)
   have q506 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q505
   let q507 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q503) 1 RankCircuits.Cash.Proof.eps
   have q508 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q507 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q509 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q507 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q510 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q505) 1 RankCircuits.Cash.Proof.eps
   let q511 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q510
   have q512 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q509 (@RankCircuits.Cash.Proof.azr ℝ q6 q511)
   have q513 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q504 q506 q502 q508 q512
   have q514 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q513)
   have q515 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 29491200, 0⟩) (⟨0, 29491200, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q510) (@Eq.refl Bool true)
   have q516 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 29491200, 0⟩) (⟨58982400, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q507) (@Eq.refl Bool true)
   let q517 := RankCircuits.Cash.Proof.leaf ⟨0, 29491200, 0⟩ q510
   let q518 := RankCircuits.Cash.Proof.leaf ⟨58982400, 0, 0⟩ q507
   have q519 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q515 q516 (@RankCircuits.Cash.Proof.aj ℝ q6 q517 q518)
   have q520 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q116
   have q521 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q113
   let q522 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q116) 1 RankCircuits.Cash.Proof.eps
   have q523 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q522 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q524 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q522 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q525 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q113) 1 RankCircuits.Cash.Proof.eps
   let q526 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q525
   have q527 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q524 (@RankCircuits.Cash.Proof.azr ℝ q6 q526)
   have q528 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q520 q521 q114 q523 q527
   have q529 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q528)
   have q530 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (⟨256, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q525) (@Eq.refl Bool true)
   have q531 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨256, 0, 0⟩) (⟨0, 512, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q522) (@Eq.refl Bool true)
   let q532 := RankCircuits.Cash.Proof.leaf ⟨256, 0, 0⟩ q525
   let q533 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 0⟩ q522
   have q534 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q530 q531 (@RankCircuits.Cash.Proof.aj ℝ q6 q532 q533)
   have q535 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q514 q519) (RankCircuits.Cash.Proof.heqMul _ _ _ q529 q534) (@RankCircuits.Cash.Proof.left0 ℝ _ q517 q518 _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ q532 q533 q517 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q517 q532) (@RankCircuits.Cash.Proof.aj ℝ _ _ q533)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q518))
   have q536 := RankCircuits.Cash.Proof.preB q20 _ _ _ 31250 31250 q35
   have q537 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q536 rfl
   have q538 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 31250 RankCircuits.Cash.Proof.eps))
   let q539 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 31250 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
   have q540 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q539 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q541 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q539 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q542 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q481)
   have q543 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q541 q542
   have q544 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q538 q478 q537 q540 q543
   have q545 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q544)
   have q546 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 14400, 0⟩) (⟨0, 14400, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q481) rfl
   have q547 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 14400, 0⟩) (⟨28800, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q539) (@Eq.refl Bool true)
   let q548 := RankCircuits.Cash.Proof.leaf ⟨0, 14400, 0⟩ q481
   let q549 := RankCircuits.Cash.Proof.leaf ⟨28800, 0, 0⟩ q539
   have q550 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q546 q547 (@RankCircuits.Cash.Proof.aj ℝ q6 q548 q549)
   have q551 := RankCircuits.Cash.Proof.preB q20 _ _ _ 500000 500000 q35
   have q552 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q551 rfl
   let q553 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 500000 RankCircuits.Cash.Proof.eps)
   have q554 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q553
   let q555 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 1000000 RankCircuits.Cash.Proof.eps)
   have q556 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q555
   let q557 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q553) 1 RankCircuits.Cash.Proof.eps
   have q558 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q557 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q559 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q557 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q560 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q555) 1 RankCircuits.Cash.Proof.eps
   let q561 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q560
   have q562 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q559 (@RankCircuits.Cash.Proof.azr ℝ q6 q561)
   have q563 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q554 q556 q552 q558 q562
   have q564 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q563)
   have q565 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 900, 0⟩) (⟨0, 900, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q560) (@Eq.refl Bool true)
   have q566 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 900, 0⟩) (⟨1800, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q557) (@Eq.refl Bool true)
   let q567 := RankCircuits.Cash.Proof.leaf ⟨0, 900, 0⟩ q560
   let q568 := RankCircuits.Cash.Proof.leaf ⟨1800, 0, 0⟩ q557
   have q569 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q565 q566 (@RankCircuits.Cash.Proof.aj ℝ q6 q567 q568)
   have q570 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q545 q550) (RankCircuits.Cash.Proof.heqMul _ _ _ q564 q569) (@RankCircuits.Cash.Proof.right0 ℝ _ q567 q568 _ _ _
     (@RankCircuits.Cash.Proof.left0 ℝ _ q548 q549 q567 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q548 q567) (@RankCircuits.Cash.Proof.aj ℝ _ _ q549)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q568))
   let q571 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 250 RankCircuits.Cash.Proof.eps)
   have q572 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q571
   let q573 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 500 RankCircuits.Cash.Proof.eps)
   have q574 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q573
   let q575 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q571) 1 RankCircuits.Cash.Proof.eps
   have q576 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q575 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q577 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q575 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q578 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q573) 1 RankCircuits.Cash.Proof.eps
   let q579 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q578
   have q580 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q577 (@RankCircuits.Cash.Proof.azr ℝ q6 q579)
   have q581 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q572 q574 q347 q576 q580
   have q582 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q581)
   have q583 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q578) (@Eq.refl Bool true)
   have q584 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q575) (@Eq.refl Bool true)
   let q585 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q578
   let q586 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q575
   have q587 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q583 q584 (@RankCircuits.Cash.Proof.aj ℝ q6 q585 q586)
   let q588 := RankCircuits.Cash.Proof.node q548 q567
   let q589 := RankCircuits.Cash.Proof.node q588 q585
   have q590 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q588 q585) (@RankCircuits.Cash.Proof.aj ℝ q6 q589 q549)
   let q591 := RankCircuits.Cash.Proof.node q589 q549
   have q592 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q590 (@RankCircuits.Cash.Proof.aj ℝ q6 q591 q568)
   have q593 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q591 q568) q586
   have q594 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q592 q593
   have q595 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q570 (RankCircuits.Cash.Proof.heqMul _ _ _ q582 q587) q594
   let q600 := RankCircuits.Cash.Proof.node q589 q207
   have q601 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q589 q207) (@RankCircuits.Cash.Proof.aj ℝ q6 q600 q549)
   let q602 := RankCircuits.Cash.Proof.node q600 q549
   have q603 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q601 (@RankCircuits.Cash.Proof.aj ℝ q6 q602 q568)
   have q604 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q602 q568) (RankCircuits.Cash.Proof.node q586 q209)
   have q605 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q603 (@RankCircuits.Cash.Proof.aj ℝ q6 q586 q209) q604
   have q607 := RankCircuits.Cash.Proof.preB q20 _ _ _ 15625 15625 q35
   have q608 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q607 rfl
   let q609 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 15625 RankCircuits.Cash.Proof.eps)
   have q610 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q609
   let q611 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q609) 1 RankCircuits.Cash.Proof.eps
   have q612 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q611 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q613 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q611 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q614 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q539)
   have q615 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q613 q614
   have q616 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q610 q538 q608 q612 q615
   have q617 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q616)
   have q618 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 28800, 0⟩) (⟨0, 28800, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q539) rfl
   have q619 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 28800, 0⟩) (⟨57600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q611) (@Eq.refl Bool true)
   let q620 := RankCircuits.Cash.Proof.leaf ⟨57600, 0, 0⟩ q611
   have q621 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 28800, 0⟩ q539) q620
   have q622 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q618 q619 q621
   let q623 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 2000 RankCircuits.Cash.Proof.eps)
   have q624 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q623
   let q625 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
   have q626 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q625
   let q627 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q623) 1 RankCircuits.Cash.Proof.eps
   have q628 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q627 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q629 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q627 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q630 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q625) 1 RankCircuits.Cash.Proof.eps
   let q631 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q630
   have q632 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q629 (@RankCircuits.Cash.Proof.azr ℝ q6 q631)
   have q633 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q624 q626 q356 q628 q632
   have q634 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q633)
   have q635 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q630) (@Eq.refl Bool true)
   have q636 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q627) (@Eq.refl Bool true)
   let q637 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q630
   let q638 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q627
   have q639 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q635 q636 (@RankCircuits.Cash.Proof.aj ℝ q6 q637 q638)
   have q640 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q617 q622) (RankCircuits.Cash.Proof.heqMul _ _ _ q634 q639) (@RankCircuits.Cash.Proof.both ℝ _ _ q620 q637 q638 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q637) (@RankCircuits.Cash.Proof.ajs ℝ _ q620 q638) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q641 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q539 (⟨28800, 0, 0⟩) (⟨0, 28800, 0⟩) rfl
   have q642 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 28800, 0⟩ q539) q637 q549 RankCircuits.Cash.Proof.z q637 q641 (@RankCircuits.Cash.Proof.azl ℝ q6 q637)
   have q643 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q642 (@RankCircuits.Cash.Proof.aj ℝ q6 q600 q637)
   let q644 := RankCircuits.Cash.Proof.node q600 q637
   have q645 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q643 (@RankCircuits.Cash.Proof.aj ℝ q6 q644 q568)
   let q646 := RankCircuits.Cash.Proof.node q638 q586
   let q647 := RankCircuits.Cash.Proof.node q209 q620
   have q648 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q586 q638) (@RankCircuits.Cash.Proof.aj ℝ q6 q209 q620) (@RankCircuits.Cash.Proof.aj ℝ q6 q646 q647)
   have q649 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q644 q568) (RankCircuits.Cash.Proof.node q646 q647)
   have q650 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q645 q648 q649
   let q652 := RankCircuits.Cash.Proof.node q517 q532
   let q653 := RankCircuits.Cash.Proof.node q652 q644
   have q654 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q652 q644) (@RankCircuits.Cash.Proof.aj ℝ q6 q653 q568)
   let q655 := RankCircuits.Cash.Proof.node q620 q533
   have q656 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q533 q620) (@RankCircuits.Cash.Proof.aj ℝ q6 q209 q655)
   let q657 := RankCircuits.Cash.Proof.node q209 q655
   have q658 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q656 (@RankCircuits.Cash.Proof.aj ℝ q6 q646 q657)
   let q659 := RankCircuits.Cash.Proof.node q653 q568
   let q660 := RankCircuits.Cash.Proof.node q646 q657
   have q661 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q654 q658 (@RankCircuits.Cash.Proof.aj ℝ q6 q659 q660)
   have q662 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q659 q660) q518
   have q663 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q661 q662
   have q665 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q236
   let q666 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q236) 1 RankCircuits.Cash.Proof.eps
   have q667 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q666 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q668 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q666 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q669 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q427)
   have q670 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q668 q669
   have q671 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q665 q425 q234 q667 q670
   have q672 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q671)
   have q673 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q427) rfl
   have q674 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q666) (@Eq.refl Bool true)
   let q675 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q427
   let q676 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q666
   have q677 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q673 q674 (@RankCircuits.Cash.Proof.aj ℝ q6 q675 q676)
   have q678 := RankCircuits.Cash.Proof.preB q20 _ _ _ 122 122 q35
   have q679 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q678 rfl
   let q680 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 122 RankCircuits.Cash.Proof.eps)
   have q681 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q680
   let q682 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 244 RankCircuits.Cash.Proof.eps)
   have q683 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q682
   let q684 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q680) 1 RankCircuits.Cash.Proof.eps
   have q685 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q684 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q686 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q684 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q687 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q682) 1 RankCircuits.Cash.Proof.eps
   let q688 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q687
   have q689 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q686 (@RankCircuits.Cash.Proof.azr ℝ q6 q688)
   have q690 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q681 q683 q679 q685 q689
   have q691 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q690)
   have q692 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3686400, 0⟩) (⟨0, 3686400, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q687) (@Eq.refl Bool true)
   have q693 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 3686400, 0⟩) (⟨7372800, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q684) (@Eq.refl Bool true)
   let q694 := RankCircuits.Cash.Proof.leaf ⟨0, 3686400, 0⟩ q687
   let q695 := RankCircuits.Cash.Proof.leaf ⟨7372800, 0, 0⟩ q684
   have q696 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q692 q693 (@RankCircuits.Cash.Proof.aj ℝ q6 q694 q695)
   have q697 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q672 q677) (RankCircuits.Cash.Proof.heqMul _ _ _ q691 q696) (@RankCircuits.Cash.Proof.both ℝ _ q675 q676 q694 q695 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q675 q694) (@RankCircuits.Cash.Proof.aj ℝ _ q676 q695) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q698 := RankCircuits.Cash.Proof.preB q20 _ _ _ 250000 250000 q35
   have q699 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q698 rfl
   let q700 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 250000 RankCircuits.Cash.Proof.eps)
   have q701 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q700
   let q702 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q700) 1 RankCircuits.Cash.Proof.eps
   have q703 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q702 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q704 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q702 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q705 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q557)
   have q706 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q704 q705
   have q707 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q701 q554 q699 q703 q706
   have q708 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q707)
   have q709 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1800, 0⟩) (⟨0, 1800, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q557) rfl
   have q710 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1800, 0⟩) (⟨3600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q702) (@Eq.refl Bool true)
   let q711 := RankCircuits.Cash.Proof.leaf ⟨0, 1800, 0⟩ q557
   let q712 := RankCircuits.Cash.Proof.leaf ⟨3600, 0, 0⟩ q702
   have q713 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q709 q710 (@RankCircuits.Cash.Proof.aj ℝ q6 q711 q712)
   have q714 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q98
   have q715 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q94
   let q716 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q98) 1 RankCircuits.Cash.Proof.eps
   have q717 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q716 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q718 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q716 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q719 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q94) 1 RankCircuits.Cash.Proof.eps
   let q720 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q719
   have q721 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q718 (@RankCircuits.Cash.Proof.azr ℝ q6 q720)
   have q722 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q714 q715 q96 q717 q721
   have q723 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q722)
   have q724 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q719) (@Eq.refl Bool true)
   have q725 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q716) (@Eq.refl Bool true)
   let q726 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q719
   have q727 := @RankCircuits.Cash.Proof.aj ℝ q6 q726 (RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q716)
   have q728 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q724 q725 q727
   have q729 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q708 q713) (RankCircuits.Cash.Proof.heqMul _ _ _ q723 q728) (@RankCircuits.Cash.Proof.left0 ℝ _ q711 q712 _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ q726 _ q711 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q711 q726) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q712))
   have q730 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q101
   let q731 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q101) 1 RankCircuits.Cash.Proof.eps
   have q732 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q731 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q733 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q731 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q734 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q716)
   have q735 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q733 q734
   have q736 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q730 q714 q99 q732 q735
   have q737 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q736)
   have q738 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q716) rfl
   have q739 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32, 0, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q731) (@Eq.refl Bool true)
   let q740 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q731
   have q741 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q716) q740
   have q742 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q738 q739 q741
   have q743 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q716 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   let q744 := RankCircuits.Cash.Proof.node q711 q726
   have q745 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q743 (@RankCircuits.Cash.Proof.azr ℝ q6 q744)
   have q746 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q745 (@RankCircuits.Cash.Proof.aj ℝ q6 q744 q740)
   have q747 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q744 q740) q712
   have q748 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q746 q747
   have q749 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q729 (RankCircuits.Cash.Proof.heqMul _ _ _ q737 q742) q748
   let q751 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 1953 RankCircuits.Cash.Proof.eps)
   let q752 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q751) 1 RankCircuits.Cash.Proof.eps
   let q753 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q752
   let q754 := RankCircuits.Cash.Proof.pre q20 1 RankCircuits.Cash.Proof.eps
   let q755 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q754
   let q756 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q755) 1 RankCircuits.Cash.Proof.eps
   let q757 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q756
   let q758 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 1952 RankCircuits.Cash.Proof.eps)
   let q759 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q758) 1 RankCircuits.Cash.Proof.eps
   let q760 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q753 q757) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q759)
   have q761 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q758
   have q762 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q755
   have q763 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q751
   have q764 := RankCircuits.Cash.Proof.preB q20 _ _ _ 1952 1 q35
   have q765 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q764 rfl
   let q766 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q759
   let q767 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q756
   have q768 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q756 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q769 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q768 (@RankCircuits.Cash.Proof.azr ℝ q6 q753)
   have q770 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q759 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q771 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q769 q770 (@RankCircuits.Cash.Proof.azr ℝ q6 q753)
   have q772 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q761 q762 q763 q765 (@RankCircuits.Cash.Proof.ajs ℝ q6 q766 q767) q771
   have q775 := RankCircuits.Cash.Proof.preB q20 _ _ _ 976 976 q35
   have q776 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q775 rfl
   have q779 := RankCircuits.Cash.Proof.preB q20 _ _ _ 244 244 q35
   have q780 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q779 rfl
   have q783 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q20 _ _ _ 61 61 q35) rfl
   let q785 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 61 RankCircuits.Cash.Proof.eps)
   have q786 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q20 _ _ _ 60 1 q35) rfl
   let q788 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 60 RankCircuits.Cash.Proof.eps)
   have q789 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q20 _ _ _ 30 30 q35) rfl
   have q792 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q20 _ _ _ 14 1 q35) rfl
   let q794 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 14 RankCircuits.Cash.Proof.eps)
   have q795 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q20 _ _ _ 7 7 q35) rfl
   let q797 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 7 RankCircuits.Cash.Proof.eps)
   have q798 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q20 _ _ _ 6 1 q35) rfl
   let q800 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 6 RankCircuits.Cash.Proof.eps)
   have q801 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q20 _ _ _ 3 3 q35) rfl
   let q803 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 3 RankCircuits.Cash.Proof.eps)
   have q804 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q20 _ _ _ 2 1 q35) rfl
   have q806 := fun (q802 : RankCircuits.Cash.L.D q803 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q804 _ 1 _ (RankCircuits.Cash.L.refute _ _ q49) (RankCircuits.Cash.L.packD _ _ q47) q802 rfl
   have q808 := fun (q799 : RankCircuits.Cash.L.D q800 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q801 _ _ _ (RankCircuits.Cash.L.refute _ _ q806) (RankCircuits.Cash.L.refute _ _ q806) q799 rfl
   have q810 := fun (q796 : RankCircuits.Cash.L.D q797 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q798 _ 1 _ (RankCircuits.Cash.L.refute _ _ q808) (RankCircuits.Cash.L.packD _ _ q47) q796 rfl
   have q812 := fun (q793 : RankCircuits.Cash.L.D q794 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q795 _ _ _ (RankCircuits.Cash.L.refute _ _ q810) (RankCircuits.Cash.L.refute _ _ q810) q793 rfl
   have q814 := fun (q791 : RankCircuits.Cash.L.D q503 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q792 _ 1 _ (RankCircuits.Cash.L.refute _ _ q812) (RankCircuits.Cash.L.packD _ _ q47) q791 rfl
   have q816 := fun (q790 : RankCircuits.Cash.L.D q505 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q502 _ _ _ (RankCircuits.Cash.L.refute _ _ q814) (RankCircuits.Cash.L.refute _ _ q814) q790 rfl
   have q818 := fun (q787 : RankCircuits.Cash.L.D q788 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q789 _ _ _ (RankCircuits.Cash.L.refute _ _ q816) (RankCircuits.Cash.L.refute _ _ q816) q787 rfl
   have q820 := fun (q784 : RankCircuits.Cash.L.D q785 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q786 _ 1 _ (RankCircuits.Cash.L.refute _ _ q818) (RankCircuits.Cash.L.packD _ _ q47) q784 rfl
   have q822 := fun (q782 : RankCircuits.Cash.L.D q680 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q783 _ _ _ (RankCircuits.Cash.L.refute _ _ q820) (RankCircuits.Cash.L.refute _ _ q820) q782 rfl
   have q824 := fun (q781 : RankCircuits.Cash.L.D q682 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q679 _ _ _ (RankCircuits.Cash.L.refute _ _ q822) (RankCircuits.Cash.L.refute _ _ q822) q781 rfl
   have q826 := fun (q778 : RankCircuits.Cash.L.D q397 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q780 _ _ _ (RankCircuits.Cash.L.refute _ _ q824) (RankCircuits.Cash.L.refute _ _ q824) q778 rfl
   have q828 := fun (q777 : RankCircuits.Cash.L.D q399 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q396 _ _ _ (RankCircuits.Cash.L.refute _ _ q826) (RankCircuits.Cash.L.refute _ _ q826) q777 rfl
   have q830 := fun (q774 : RankCircuits.Cash.L.D q758 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q776 _ _ _ (RankCircuits.Cash.L.refute _ _ q828) (RankCircuits.Cash.L.refute _ _ q828) q774 rfl
   have q832 := fun (q773 : RankCircuits.Cash.L.D q751 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q765 _ 1 _ (RankCircuits.Cash.L.refute _ _ q830) (RankCircuits.Cash.L.packD _ _ q47) q773 rfl
   have q833 := @RankCircuits.Cash.L.weaken ℝ _ q751 1 3 rfl (RankCircuits.Cash.L.refute _ _ q832)
   have q835 := fun (q750 : RankCircuits.Cash.L.D q760 3) => RankCircuits.Cash.L.orClash _ _ _ _ q772 q833 q750
   have q836 := @RankCircuits.Cash.L.unpackD ℝ q6 q760 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q835)
   have q837 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 460800, 0⟩) (⟨460800, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q759) rfl
   have q838 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 460800, 0⟩) (⟨0, 460800, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q752) (@Eq.refl Bool true)
   have q839 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 460800, 0⟩) (⟨460800, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q756) rfl
   let q840 := RankCircuits.Cash.Proof.leaf ⟨0, 460800, 0⟩ q752
   let q841 := RankCircuits.Cash.Proof.leaf ⟨460800, 0, 0⟩ q756
   have q842 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q838 q839 (@RankCircuits.Cash.Proof.aj ℝ q6 q840 q841)
   let q843 := RankCircuits.Cash.Proof.leaf ⟨460800, 0, 0⟩ q759
   have q844 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q840 q841) q843
   have q845 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q842 q837 q844
   have q846 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q749 (RankCircuits.Cash.Proof.heqMul _ _ _ q836 q845) (@RankCircuits.Cash.Proof.both ℝ _ _ q712 _ q843 _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ q744 q740 q840 q841 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q744 q840) (@RankCircuits.Cash.Proof.ajs ℝ _ q740 q841) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q712 q843)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q847 := RankCircuits.Cash.Proof.node q675 q694
   let q848 := RankCircuits.Cash.Proof.node q744 q840
   let q849 := RankCircuits.Cash.Proof.node q847 q848
   let q850 := RankCircuits.Cash.Proof.node q841 q740
   have q851 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q847 q848) (@RankCircuits.Cash.Proof.aj ℝ q6 q849 q850)
   let q852 := RankCircuits.Cash.Proof.node q843 q695
   have q853 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q695 q843) (@RankCircuits.Cash.Proof.aj ℝ q6 q676 q852)
   let q854 := RankCircuits.Cash.Proof.node q676 q852
   have q855 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q853 (@RankCircuits.Cash.Proof.aj ℝ q6 q712 q854)
   have q856 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q849 q850) (RankCircuits.Cash.Proof.node q712 q854)
   have q857 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q851 q855 q856
   have q858 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q697 q846 q857
   have q859 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q557 (⟨1800, 0, 0⟩) (⟨0, 1800, 0⟩) rfl
   have q860 := @RankCircuits.Cash.Proof.right0 ℝ _ q711 q726 q568 RankCircuits.Cash.Proof.z q726 q859 (@RankCircuits.Cash.Proof.azl ℝ q6 q726)
   let q861 := RankCircuits.Cash.Proof.node q726 q840
   have q862 := @RankCircuits.Cash.Proof.right0 ℝ _ q744 q840 q568 q726 q861 q860 (@RankCircuits.Cash.Proof.aj ℝ q6 q726 q840)
   have q863 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q862 (@RankCircuits.Cash.Proof.aj ℝ q6 q847 q861)
   let q864 := RankCircuits.Cash.Proof.node q847 q861
   have q865 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q863 (@RankCircuits.Cash.Proof.aj ℝ q6 q653 q864)
   let q866 := RankCircuits.Cash.Proof.node q638 q841
   have q867 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q638 q841) (@RankCircuits.Cash.Proof.aj ℝ q6 q866 q586)
   let q868 := RankCircuits.Cash.Proof.node q620 q740
   have q869 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q620 q740) (@RankCircuits.Cash.Proof.aj ℝ q6 q868 q533)
   let q870 := RankCircuits.Cash.Proof.node q868 q533
   have q871 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q869 (@RankCircuits.Cash.Proof.aj ℝ q6 q209 q870)
   let q872 := RankCircuits.Cash.Proof.node q866 q586
   let q873 := RankCircuits.Cash.Proof.node q209 q870
   have q874 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q867 q871 (@RankCircuits.Cash.Proof.aj ℝ q6 q872 q873)
   have q875 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q865 q874 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q876 := RankCircuits.Cash.Proof.node q712 q518
   have q877 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q518 q712) (@RankCircuits.Cash.Proof.aj ℝ q6 q876 q854)
   have q878 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q653 q864) (RankCircuits.Cash.Proof.node q872 q873)) (RankCircuits.Cash.Proof.node q876 q854)
   have q879 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q875 q877 q878
   have q881 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q481 (⟨14400, 0, 0⟩) (⟨0, 14400, 0⟩) rfl
   have q882 := @RankCircuits.Cash.Proof.right0 ℝ _ q548 q567 q492 RankCircuits.Cash.Proof.z q567 q881 (@RankCircuits.Cash.Proof.azl ℝ q6 q567)
   let q883 := RankCircuits.Cash.Proof.node q567 q585
   have q884 := @RankCircuits.Cash.Proof.right0 ℝ _ q588 q585 q492 q567 q883 q882 (@RankCircuits.Cash.Proof.aj ℝ q6 q567 q585)
   have q885 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q884 (@RankCircuits.Cash.Proof.aj ℝ q6 q883 q207)
   let q886 := RankCircuits.Cash.Proof.node q883 q207
   have q887 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q885 (@RankCircuits.Cash.Proof.aj ℝ q6 q886 q637)
   let q888 := RankCircuits.Cash.Proof.node q886 q637
   have q889 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q887 (@RankCircuits.Cash.Proof.aj ℝ q6 q652 q888)
   have q890 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q427 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
   have q891 := @RankCircuits.Cash.Proof.right0 ℝ _ q675 q694 q438 RankCircuits.Cash.Proof.z q694 q890 (@RankCircuits.Cash.Proof.azl ℝ q6 q694)
   let q892 := RankCircuits.Cash.Proof.node q694 q861
   have q893 := @RankCircuits.Cash.Proof.right0 ℝ _ q847 q861 q438 q694 q892 q891 (@RankCircuits.Cash.Proof.aj ℝ q6 q694 q861)
   let q894 := RankCircuits.Cash.Proof.node q652 q888
   have q895 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q889 q893 (@RankCircuits.Cash.Proof.aj ℝ q6 q894 q892)
   have q896 := @RankCircuits.Cash.Proof.aj ℝ q6 q494 (RankCircuits.Cash.Proof.node q894 q892)
   have q897 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q895 q896
   let q898 := RankCircuits.Cash.Proof.node q841 q412
   have q899 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q412 q841) (@RankCircuits.Cash.Proof.aj ℝ q6 q638 q898)
   let q900 := RankCircuits.Cash.Proof.node q638 q898
   have q901 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q899 (@RankCircuits.Cash.Proof.aj ℝ q6 q900 q586)
   have q902 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q900 q586) q873
   have q903 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q901 q902
   have q904 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q897 q903 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q905 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 22203320217988147080674, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q518
   let q906 := RankCircuits.Cash.Proof.node q518 (RankCircuits.Cash.Proof.leaf ⟨0, 22203320217988147080674, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q907 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q905 (@RankCircuits.Cash.Proof.aj ℝ q6 q712 q906)
   let q908 := RankCircuits.Cash.Proof.node q712 q906
   have q909 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q907 (@RankCircuits.Cash.Proof.aj ℝ q6 q463 q908)
   let q910 := RankCircuits.Cash.Proof.node q676 q418
   have q911 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q418 q676) (@RankCircuits.Cash.Proof.aj ℝ q6 q910 q852)
   have q912 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q463 q908) (RankCircuits.Cash.Proof.node q910 q852)
   have q913 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q909 q911 q912
   have q914 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q904 q913 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q916 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1000 RankCircuits.Cash.Proof.eps)
   have q917 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q916
   let q918 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q916) 1 RankCircuits.Cash.Proof.eps
   have q919 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q918 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q920 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q918 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q921 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q627)
   have q922 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q920 q921
   have q923 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q917 q624 q353 q919 q922
   have q924 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q923)
   have q925 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q627) rfl
   have q926 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q918) (@Eq.refl Bool true)
   let q927 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q627
   let q928 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q918
   have q929 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q925 q926 (@RankCircuits.Cash.Proof.aj ℝ q6 q927 q928)
   let q931 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q803) 1 RankCircuits.Cash.Proof.eps
   let q932 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q931
   let q933 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q44) 1 RankCircuits.Cash.Proof.eps
   let q934 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q932 q757) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q933)
   have q935 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q44
   have q936 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q803
   let q937 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q933
   have q938 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q768 (@RankCircuits.Cash.Proof.azr ℝ q6 q932)
   have q939 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q933 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q940 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q938 q939 (@RankCircuits.Cash.Proof.azr ℝ q6 q932)
   have q941 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q935 q762 q936 q804 (@RankCircuits.Cash.Proof.ajs ℝ q6 q937 q767) q940
   have q942 := @RankCircuits.Cash.L.weaken ℝ _ q803 1 3 rfl (RankCircuits.Cash.L.refute _ _ q806)
   have q944 := fun (q930 : RankCircuits.Cash.L.D q934 3) => RankCircuits.Cash.L.orClash _ _ _ _ q941 q942 q930
   have q945 := @RankCircuits.Cash.L.unpackD ℝ q6 q934 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q944)
   have q946 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 235929600, 0⟩) (⟨235929600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q933) rfl
   have q947 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 235929600, 0⟩) (⟨0, 235929600, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q931) (@Eq.refl Bool true)
   have q948 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 235929600, 0⟩) (⟨235929600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q756) rfl
   let q949 := RankCircuits.Cash.Proof.leaf ⟨0, 235929600, 0⟩ q931
   let q950 := RankCircuits.Cash.Proof.leaf ⟨235929600, 0, 0⟩ q756
   have q951 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q947 q948 (@RankCircuits.Cash.Proof.aj ℝ q6 q949 q950)
   let q952 := RankCircuits.Cash.Proof.leaf ⟨235929600, 0, 0⟩ q933
   have q953 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q949 q950) q952
   have q954 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q951 q946 q953
   have q955 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q924 q929) (RankCircuits.Cash.Proof.heqMul _ _ _ q945 q954) (@RankCircuits.Cash.Proof.both ℝ _ q927 q928 _ q952 _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ q949 q950 q927 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q927 q949) (@RankCircuits.Cash.Proof.aj ℝ _ _ q950)) (@RankCircuits.Cash.Proof.ajs ℝ _ q928 q952) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q956 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 17856⟩) rfl
   have q957 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q958 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨15625, 0, 0⟩) rfl
   have q959 := @RankCircuits.Cash.Proof.epsL ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q960 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q959 rfl
   have q961 := @RankCircuits.Cash.Proof.epsL ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q962 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q961 (@Eq.refl Bool true)
   have q963 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 248776, 0⟩)
     (⟨248776, 0, 0⟩) rfl
   have q964 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q965 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q963 q964
   have q966 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q379 q957 q321 q958 q960 q962 q965 (@Eq.refl Bool true)
   have q967 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) q385 rfl
   have q968 := @RankCircuits.Cash.Proof.epsR ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q969 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) q968 (@Eq.refl Bool true)
   have q970 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q971 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q969 q967 q970
   have q972 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q956 q971 (RankCircuits.Cash.L.packD _ _ q966)
   have q973 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q972
   have q974 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨900000000, 0, 0⟩) rfl
   have q975 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨900000000, 0, 0⟩) (⟨0, 223898400000000, 17856⟩) q385 rfl
   have q976 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨900000000, 0, 0⟩) (⟨900000000, 0, 0⟩) q968 rfl
   have q977 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨900000000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 223898400000000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q978 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q976 q975 q977
   have q979 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q973 q974 q978
   have q980 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q955 q979 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ q950 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q950)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q982 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨8, 0, 0⟩) rfl
   have q983 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q35 rfl
   have q984 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩)
     (⟨6, 0, 0⟩) rfl
   have q985 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl
   have q986 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q35 rfl
   have q987 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨3, 0, 0⟩) rfl
   have q988 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q35 rfl
   have q989 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨2, 0, 0⟩) rfl
   have q990 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q379 q379 q321 q321 q988 q989
   have q991 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q990 q379 q985 q321 q986 q987
   have q992 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q991 q991 q982 q982 q983 q984
   have q993 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨64, 0, 0⟩) rfl
   have q994 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q35 rfl
   have q995 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q992 q957 q993 q958 q994 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q996 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 999999⟩) rfl
   have q997 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1000000, 0, 0⟩) rfl
   have q998 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
   have q999 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
   have q1000 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1001 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1000 q999 q197
   have q1002 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q31 q995 q996 q997 q998 q1001
   have q1003 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
   have q1004 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q755 (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q755 q1003 (@RankCircuits.Cash.Proof.azl ℝ q6 q755)
   have q1005 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q35 rfl
   have q1006 := @RankCircuits.Cash.L.topD ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q1007 := RankCircuits.Cash.L.posScaleD _ _ _ _ q996 q1005 q1006
   have q1008 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
   have q1009 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q35 rfl
   have q1010 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 1000000) q1009
   have q1011 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q1010 q1005
   have q1012 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 1 1000000) q1011
   have q1013 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q754 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1014 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q20) q1013
   have q1015 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q754)
   have q1016 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q1012 q1014 q1015
   have q1017 := And.left (And.right (And.right (And.right (eps_small e))))
   have q1018 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q1016 q1017
   have q1019 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q754) rfl
   have q1020 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q998 q1019 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1021 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q997 q1020 (RankCircuits.Cash.L.packD _ _ q1018)
   have q1022 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q754 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
   have q1023 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q32 q1022 q197
   have q1024 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q35 rfl
   have q1025 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q754) rfl
   have q1026 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q755
   have q1027 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1024 q1025 q1026
   have q1028 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q996 q1027 (RankCircuits.Cash.L.negD _ _ _ q1023 q1021)
   have q1029 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
   have q1030 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1031 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1030 (@RankCircuits.Cash.Proof.azl ℝ q6 q767)
   have q1032 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1031 q1029 (@RankCircuits.Cash.Proof.azr ℝ q6 q767)
   have q1034 := fun (q981 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q767) (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q762 q1002 q1004 q1032 1 _ _ _ (RankCircuits.Cash.L.packD _ _ q47) q1007 q1028 q981 (@Eq.refl Bool true)
   have q1035 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ q767 _ q757 _ _ _ q1030 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q756 _ _ (@Eq.refl Bool true)) q197) q1029 q197
   have q1036 := RankCircuits.Cash.L.negD _ _ _ q1035 (RankCircuits.Cash.L.refute _ _ q1034)
   have q1037 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q757) (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.ge q1036
   have q1038 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨900000000, 0, 0⟩) (⟨0, 5400000000, 0⟩) q385 rfl
   have q1039 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨900000000, 0, 0⟩) (⟨0, 900000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q756) rfl
   have q1040 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨900000000, 0, 0⟩) (⟨0, 900000000, 0⟩) q968 rfl
   let q1041 := RankCircuits.Cash.Proof.leaf ⟨0, 900000000, 0⟩ q756
   have q1042 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 900000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1041
   have q1043 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1040 q1039 q1042
   have q1044 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 900000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1041) (RankCircuits.Cash.Proof.leaf ⟨0, 5400000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1045 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1043 q1038 q1044
   have q1046 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1037 q974 q1045
   have q1047 := RankCircuits.Cash.Proof.preB q20 _ _ _ 7812 7812 q35
   have q1048 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1047 rfl
   let q1049 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 7812 RankCircuits.Cash.Proof.eps)
   have q1050 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q1049
   let q1051 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 15624 RankCircuits.Cash.Proof.eps)
   have q1052 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q1051
   let q1053 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1049) 1 RankCircuits.Cash.Proof.eps
   have q1054 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1053 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1055 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1053 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1056 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1051) 1 RankCircuits.Cash.Proof.eps
   let q1057 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1056
   have q1058 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1055 (@RankCircuits.Cash.Proof.azr ℝ q6 q1057)
   have q1059 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1050 q1052 q1048 q1054 q1058
   have q1060 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1059)
   have q1061 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 57600, 0⟩) (⟨0, 57600, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1056) (@Eq.refl Bool true)
   have q1062 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 57600, 0⟩) (⟨115200, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1053) (@Eq.refl Bool true)
   let q1063 := RankCircuits.Cash.Proof.leaf ⟨0, 57600, 0⟩ q1056
   let q1064 := RankCircuits.Cash.Proof.leaf ⟨115200, 0, 0⟩ q1053
   have q1065 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1061 q1062 (@RankCircuits.Cash.Proof.aj ℝ q6 q1063 q1064)
   have q1066 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q83
   have q1067 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q79
   let q1068 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q83) 1 RankCircuits.Cash.Proof.eps
   have q1069 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1068 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1070 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1068 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1071 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q79) 1 RankCircuits.Cash.Proof.eps
   let q1072 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1071
   have q1073 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1070 (@RankCircuits.Cash.Proof.azr ℝ q6 q1072)
   have q1074 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1066 q1067 q81 q1069 q1073
   have q1075 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1074)
   have q1076 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1071) (@Eq.refl Bool true)
   have q1077 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1068) (@Eq.refl Bool true)
   let q1078 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1071
   let q1079 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q1068
   have q1080 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1076 q1077 (@RankCircuits.Cash.Proof.aj ℝ q6 q1078 q1079)
   have q1081 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1060 q1065) (RankCircuits.Cash.Proof.heqMul _ _ _ q1075 q1080) (@RankCircuits.Cash.Proof.right0 ℝ _ q1078 q1079 _ _ _
     (@RankCircuits.Cash.Proof.left0 ℝ _ q1063 q1064 q1078 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1063 q1078) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1064)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1079))
   let q1082 := RankCircuits.Cash.Proof.node q1063 q1078
   let q1083 := RankCircuits.Cash.Proof.node q1041 q1082
   have q1084 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 900000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1083
   have q1085 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1041 q1082) q1084
   let q1086 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 900000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1083
   have q1087 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1085 (@RankCircuits.Cash.Proof.aj ℝ q6 q1086 q1064)
   have q1088 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 5400000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1079
   let q1089 := RankCircuits.Cash.Proof.node q1079 (RankCircuits.Cash.Proof.leaf ⟨0, 5400000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1090 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1086 q1064) q1089
   have q1091 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1087 q1088 q1090
   have q1092 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q1046 q1081 q1091
   have q1093 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q90
   have q1094 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q719 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1095 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q719 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1096 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q90) 1 RankCircuits.Cash.Proof.eps
   let q1097 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1096
   have q1098 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1095 (@RankCircuits.Cash.Proof.azl ℝ q6 q1097)
   have q1099 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q715 q1093 q92 q1094 q1098
   have q1100 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1096 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1101 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1095 q1100 q197
   have q1102 := RankCircuits.Cash.L.negD _ _ 4 q1101 (RankCircuits.Cash.L.packD _ _ q1099)
   have q1103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q719) rfl
   have q1104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1096) rfl
   let q1105 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1096
   have q1106 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1103 q1104 (@RankCircuits.Cash.Proof.aj ℝ q6 q720 q1105)
   have q1107 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q322 q1106 q1102
   have q1108 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q720 q1105) RankCircuits.Cash.Proof.Kind.eq q1107
   have q1109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q719) rfl
   have q1110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1096) rfl
   let q1111 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q719
   let q1112 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q1096
   have q1113 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1109 q1110 (@RankCircuits.Cash.Proof.aj ℝ q6 q1111 q1112)
   have q1114 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q687 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1115 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q687 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1116 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q401)
   have q1117 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1115 q1116
   have q1118 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q683 q398 q780 q1114 q1117
   have q1119 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q401 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1120 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q687) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q401) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q687) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q401) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1115 q1119 q197
   have q1121 := RankCircuits.Cash.L.negD _ _ 4 q1120 (RankCircuits.Cash.L.packD _ _ q1118)
   have q1122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q687) rfl
   have q1123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q401) rfl
   let q1124 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q401
   have q1125 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1122 q1123 (@RankCircuits.Cash.Proof.aj ℝ q6 q688 q1124)
   have q1126 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q322 q1125 q1121
   have q1127 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q688 q1124) RankCircuits.Cash.Proof.Kind.eq q1126
   have q1128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3686400, 0, 0⟩) (⟨3686400, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q687) rfl
   have q1129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨3686400, 0, 0⟩) (⟨0, 1843200, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q401) rfl
   let q1130 := RankCircuits.Cash.Proof.leaf ⟨3686400, 0, 0⟩ q687
   let q1131 := RankCircuits.Cash.Proof.leaf ⟨0, 1843200, 0⟩ q401
   have q1132 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1128 q1129 (@RankCircuits.Cash.Proof.aj ℝ q6 q1130 q1131)
   have q1133 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1108 q1113) (RankCircuits.Cash.Proof.heqMul _ _ _ q1127 q1132) (@RankCircuits.Cash.Proof.both ℝ _ q1111 q1112 q1130 q1131 _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q1111 q1130) (@RankCircuits.Cash.Proof.aj ℝ _ q1112 q1131) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q1134 := RankCircuits.Cash.Proof.node q1112 q1131
   let q1135 := RankCircuits.Cash.Proof.node q1083 q1134
   have q1136 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 900000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1135
   have q1137 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1083 q1134) q1136
   let q1138 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 900000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1135
   have q1139 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1137 (@RankCircuits.Cash.Proof.aj ℝ q6 q1138 q1064)
   let q1140 := RankCircuits.Cash.Proof.node q1130 q1111
   let q1141 := RankCircuits.Cash.Proof.node q1138 q1064
   have q1142 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1139 (@RankCircuits.Cash.Proof.aj ℝ q6 q1140 q1141)
   have q1143 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1140 q1141) q1089
   have q1144 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1142 q1143
   have q1145 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q1092 q1133 q1144
   have q1146 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨900000000, 0, 0⟩)
     (⟨0, 900000000, 0⟩) rfl
   let q1147 := RankCircuits.Cash.Proof.node q927 q949
   have q1148 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1146 (@RankCircuits.Cash.Proof.azr ℝ q6 q1147)
   have q1149 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q756 (⟨235929600, 0, 0⟩) (⟨0, 900000000, 0⟩) (⟨0, 664070400, 0⟩) rfl
   let q1150 := RankCircuits.Cash.Proof.leaf ⟨0, 664070400, 0⟩ q756
   have q1151 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1149 (@RankCircuits.Cash.Proof.aj ℝ q6 q1150 q1082)
   let q1152 := RankCircuits.Cash.Proof.node q1150 q1082
   have q1153 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1151 (@RankCircuits.Cash.Proof.aj ℝ q6 q1152 q1134)
   let q1154 := RankCircuits.Cash.Proof.node q1152 q1134
   have q1155 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1148 q1153 (@RankCircuits.Cash.Proof.aj ℝ q6 q1147 q1154)
   let q1156 := RankCircuits.Cash.Proof.node q1147 q1154
   have q1157 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1155 (@RankCircuits.Cash.Proof.aj ℝ q6 q1156 q1064)
   let q1158 := RankCircuits.Cash.Proof.node q1156 q1064
   have q1159 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1157 (@RankCircuits.Cash.Proof.aj ℝ q6 q1140 q1158)
   have q1160 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 223898400000000, 17856⟩)
     (⟨0, 5400000000, 0⟩) (⟨0, 320326200000000, 17856⟩) rfl
   have q1161 := @RankCircuits.Cash.Proof.aj ℝ q6 q1079 (RankCircuits.Cash.Proof.leaf ⟨0, 320326200000000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1162 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1160 q1161
   let q1163 := RankCircuits.Cash.Proof.node q1079 (RankCircuits.Cash.Proof.leaf ⟨0, 320326200000000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   let q1164 := RankCircuits.Cash.Proof.node q952 q928
   have q1165 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1162 (@RankCircuits.Cash.Proof.aj ℝ q6 q1163 q1164)
   have q1166 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1140 q1158) (RankCircuits.Cash.Proof.node q1163 q1164)
   have q1167 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1159 q1165 q1166
   have q1168 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q980 q1145 q1167
   have q1169 := RankCircuits.Cash.Proof.preB q20 _ _ _ 1953 1953 q35
   have q1170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1169 rfl
   have q1171 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q752 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1172 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q20 3906 RankCircuits.Cash.Proof.eps)
   have q1173 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q1172
   have q1174 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q752 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1175 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1172) 1 RankCircuits.Cash.Proof.eps
   let q1176 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1175
   have q1177 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1174 (@RankCircuits.Cash.Proof.azl ℝ q6 q1176)
   have q1178 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q763 q1173 q1170 q1171 q1177
   have q1179 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1175 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1180 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1174 q1179 q197
   have q1181 := RankCircuits.Cash.L.negD _ _ 4 q1180 (RankCircuits.Cash.L.packD _ _ q1178)
   have q1182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q752) rfl
   have q1183 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1175) rfl
   let q1184 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1175
   have q1185 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1182 q1183 (@RankCircuits.Cash.Proof.aj ℝ q6 q753 q1184)
   have q1186 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q322 q1185 q1181
   have q1187 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q753 q1184) RankCircuits.Cash.Proof.Kind.eq q1186
   have q1188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨460800, 0, 0⟩) (⟨460800, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q752) rfl
   have q1189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨460800, 0, 0⟩) (⟨0, 230400, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1175) rfl
   let q1190 := RankCircuits.Cash.Proof.leaf ⟨460800, 0, 0⟩ q752
   let q1191 := RankCircuits.Cash.Proof.leaf ⟨0, 230400, 0⟩ q1175
   have q1192 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1188 q1189 (@RankCircuits.Cash.Proof.aj ℝ q6 q1190 q1191)
   let q1193 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 125 RankCircuits.Cash.Proof.eps)
   have q1194 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q1193
   let q1195 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1193) 1 RankCircuits.Cash.Proof.eps
   have q1196 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1195 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1197 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1195 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1198 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q575)
   have q1199 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1197 q1198
   have q1200 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1194 q572 q344 q1196 q1199
   have q1201 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1200)
   have q1202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q575) rfl
   have q1203 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 16, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1195) (@Eq.refl Bool true)
   let q1204 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q575
   let q1205 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q1195
   have q1206 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1202 q1203 (@RankCircuits.Cash.Proof.aj ℝ q6 q1204 q1205)
   have q1207 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1187 q1192) (RankCircuits.Cash.Proof.heqMul _ _ _ q1201 q1206) (@RankCircuits.Cash.Proof.right0 ℝ _ q1204 q1205 _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ q1190 q1191 q1204 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1191 q1204) (@RankCircuits.Cash.Proof.aj ℝ _ q1190 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1205))
   let q1208 := RankCircuits.Cash.Proof.node q1111 q1190
   have q1209 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1111 q1190) (@RankCircuits.Cash.Proof.aj ℝ q6 q1130 q1208)
   let q1210 := RankCircuits.Cash.Proof.node q1191 q1204
   let q1211 := RankCircuits.Cash.Proof.node q1156 q1210
   have q1212 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1156 q1210) (@RankCircuits.Cash.Proof.aj ℝ q6 q1211 q1064)
   let q1213 := RankCircuits.Cash.Proof.node q1130 q1208
   let q1214 := RankCircuits.Cash.Proof.node q1211 q1064
   have q1215 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1209 q1212 (@RankCircuits.Cash.Proof.aj ℝ q6 q1213 q1214)
   have q1216 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 320326200000000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1205
   let q1217 := RankCircuits.Cash.Proof.node q1205 (RankCircuits.Cash.Proof.leaf ⟨0, 320326200000000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1218 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1216 (@RankCircuits.Cash.Proof.aj ℝ q6 q1079 q1217)
   let q1219 := RankCircuits.Cash.Proof.node q1079 q1217
   have q1220 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1218 (@RankCircuits.Cash.Proof.aj ℝ q6 q1219 q1164)
   have q1221 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1213 q1214) (RankCircuits.Cash.Proof.node q1219 q1164)
   have q1222 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1215 q1220 q1221
   have q1223 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q1168 q1207 q1222
   let q1225 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q29) 1 RankCircuits.Cash.Proof.eps
   let q1226 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1225
   let q1227 := RankCircuits.Cash.Proof.node q28 q1226
   have q1228 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q29
   have q1229 := @RankCircuits.Cash.Proof.ajs ℝ q6 q28 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q1231 := fun (q1224 : RankCircuits.Cash.L.D q1227 2) => RankCircuits.Cash.L.tangentWeak _ _ _ _ q1228 q1229 (@RankCircuits.Cash.Proof.left1 ℝ _ q28 q1226 _ _ q28 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q1225 _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.azr ℝ _ q28)) (RankCircuits.Cash.L.refute _ _ q59) q1224
   have q1232 := @RankCircuits.Cash.L.unpackD ℝ q6 q1227 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q1231)
   let q1234 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q797) 1 RankCircuits.Cash.Proof.eps
   let q1235 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q800) 1 RankCircuits.Cash.Proof.eps
   let q1236 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1235
   let q1237 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q767 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1234)) q1236
   have q1238 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q800
   have q1239 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q797
   have q1240 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1235 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q1241 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1234
   have q1242 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q768 (@RankCircuits.Cash.Proof.azl ℝ q6 q1241)
   have q1243 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1242 q1240 (@RankCircuits.Cash.Proof.azr ℝ q6 q1241)
   have q1244 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1238 q762 q1239 q798 (@RankCircuits.Cash.Proof.ajs ℝ q6 q1236 q767) q1243
   have q1245 := @RankCircuits.Cash.L.weaken ℝ _ q797 1 3 rfl (RankCircuits.Cash.L.refute _ _ q810)
   have q1246 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1235 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1247 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q756 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1248 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1234 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1249 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1247 q1248 q197
   have q1250 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1249 q1246 q197
   have q1252 := fun (q1233 : RankCircuits.Cash.L.D q1237 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1244 q1245 (RankCircuits.Cash.L.negD _ _ _ q1250 q1233)
   have q1253 := @RankCircuits.Cash.L.unpackD ℝ q6 q1237 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1252)
   have q1254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨117964800, 0, 0⟩) (⟨117964800, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1235) rfl
   have q1255 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨117964800, 0, 0⟩) (⟨117964800, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q756) rfl
   have q1256 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨117964800, 0, 0⟩) (⟨0, 117964800, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1234) rfl
   have q1257 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1255 q1256 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q1258 := RankCircuits.Cash.Proof.leaf ⟨117964800, 0, 0⟩ q756
   let q1259 := RankCircuits.Cash.Proof.leaf ⟨0, 117964800, 0⟩ q1234
   let q1260 := RankCircuits.Cash.Proof.leaf ⟨117964800, 0, 0⟩ q1235
   have q1261 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1258 q1259) q1260
   have q1262 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1257 q1254 q1261
   have q1263 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q1232 (RankCircuits.Cash.Proof.heqMul _ _ _ q1253 q1262) (@RankCircuits.Cash.Proof.both ℝ _ q28 q1226 _ q1260 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q1258 q1259 q28 _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q28 q1259) (@RankCircuits.Cash.Proof.aj ℝ _ q1258 _)) (@RankCircuits.Cash.Proof.ajs ℝ _ q1226 q1260) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q1264 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1071 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1265 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1071 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1266 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q204
   have q1267 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1265 (@RankCircuits.Cash.Proof.azl ℝ q6 q1266)
   have q1268 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1067 q202 q77 q1264 q1267
   have q1269 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q204 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1270 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1265 q1269 q197
   have q1271 := RankCircuits.Cash.L.negD _ _ 4 q1270 (RankCircuits.Cash.L.packD _ _ q1268)
   have q1272 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1071) rfl
   have q1273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q204) rfl
   let q1274 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q204
   have q1275 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1272 q1273 (@RankCircuits.Cash.Proof.aj ℝ q6 q1072 q1274)
   have q1276 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q322 q1275 q1271
   have q1277 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q1072 q1274) RankCircuits.Cash.Proof.Kind.eq q1276
   have q1278 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1071) rfl
   have q1279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q204) rfl
   let q1280 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1071
   have q1281 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1278 q1279 (@RankCircuits.Cash.Proof.aj ℝ q6 q1280 q1266)
   let q1283 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q110) 1 RankCircuits.Cash.Proof.eps
   let q1284 := RankCircuits.Cash.Proof.pre (Real.log q4) 1 RankCircuits.Cash.Proof.eps
   let q1285 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1284
   let q1286 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q526 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1283)) q1285
   have q1287 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q110
   have q1288 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Real.log q4)
   have q1289 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q1288
   have q1290 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1284 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1291 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q525 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q1292 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1283
   have q1293 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1291 (@RankCircuits.Cash.Proof.azl ℝ q6 q1292)
   have q1294 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1293 q1290 (@RankCircuits.Cash.Proof.azr ℝ q6 q1292)
   have q1295 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q521 q1289 q1287 q111 (@RankCircuits.Cash.Proof.aj ℝ q6 q526 q1285) q1294
   have q1296 := @RankCircuits.Cash.L.weaken ℝ _ q110 1 3 rfl (RankCircuits.Cash.L.refute _ _ q156)
   have q1297 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1284 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1298 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q525 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1299 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1283 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1300 := @RankCircuits.Cash.Proof.both ℝ _ q526 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1283) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q525) q1292 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1298 q1299 q197
   have q1301 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1300 q1297 q197
   have q1303 := fun (q1282 : RankCircuits.Cash.L.D q1286 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1295 q1296 (RankCircuits.Cash.L.negD _ _ _ q1301 q1282)
   have q1304 := @RankCircuits.Cash.L.unpackD ℝ q6 q1286 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1303)
   have q1305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1284) (@Eq.refl Bool true)
   have q1306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q525) rfl
   have q1307 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1283) rfl
   let q1308 := RankCircuits.Cash.Proof.leaf ⟨0, 256, 0⟩ q525
   let q1309 := RankCircuits.Cash.Proof.leaf ⟨256, 0, 0⟩ q1283
   have q1310 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1306 q1307 (@RankCircuits.Cash.Proof.aj ℝ q6 q1308 q1309)
   let q1311 := RankCircuits.Cash.Proof.leaf ⟨0, 256, 0⟩ q1284
   have q1312 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1308 q1309) q1311
   have q1313 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1310 q1305 q1312
   let q1314 := RankCircuits.Cash.Proof.node q1266 q1309
   have q1315 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1266 q1309) (@RankCircuits.Cash.Proof.aj ℝ q6 q1280 q1314)
   let q1316 := RankCircuits.Cash.Proof.node q1280 q1314
   have q1317 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1315 (@RankCircuits.Cash.Proof.aj ℝ q6 q1308 q1316)
   have q1318 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1308 q1316) q1311
   have q1319 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1317 q1318
   have q1320 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1277 q1281) (RankCircuits.Cash.Proof.heqMul _ _ _ q1304 q1313) q1319
   have q1321 := RankCircuits.Cash.Proof.preB q20 _ _ _ 3906 3906 q35
   have q1322 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1321 rfl
   have q1323 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1175 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1324 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1175 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1325 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1053)
   have q1326 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1324 q1325
   have q1327 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1173 q1050 q1322 q1323 q1326
   have q1328 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1053 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1329 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1175) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1053) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1175) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q1053) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1324 q1328 q197
   have q1330 := RankCircuits.Cash.L.negD _ _ 4 q1329 (RankCircuits.Cash.L.packD _ _ q1327)
   have q1331 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1175) rfl
   have q1332 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1053) rfl
   let q1333 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1053
   have q1334 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1331 q1332 (@RankCircuits.Cash.Proof.aj ℝ q6 q1176 q1333)
   have q1335 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q322 q1334 q1330
   have q1336 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q1176 q1333) RankCircuits.Cash.Proof.Kind.eq q1335
   have q1337 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨230400, 0, 0⟩) (⟨230400, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1175) rfl
   have q1338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨230400, 0, 0⟩) (⟨0, 115200, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1053) rfl
   let q1339 := RankCircuits.Cash.Proof.leaf ⟨230400, 0, 0⟩ q1175
   let q1340 := RankCircuits.Cash.Proof.leaf ⟨0, 115200, 0⟩ q1053
   have q1341 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1337 q1338 (@RankCircuits.Cash.Proof.aj ℝ q6 q1339 q1340)
   let q1342 := RankCircuits.Cash.Proof.node q1280 q1339
   let q1343 := RankCircuits.Cash.Proof.node q1314 q1340
   have q1344 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1280 q1339) (@RankCircuits.Cash.Proof.aj ℝ q6 q1314 q1340) (@RankCircuits.Cash.Proof.aj ℝ q6 q1342 q1343)
   let q1345 := RankCircuits.Cash.Proof.node q1342 q1343
   have q1346 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1344 (@RankCircuits.Cash.Proof.aj ℝ q6 q1308 q1345)
   have q1347 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1308 q1345) q1311
   have q1348 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1346 q1347
   have q1349 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1320 (RankCircuits.Cash.Proof.heqMul _ _ _ q1336 q1341) q1348
   let q1350 := RankCircuits.Cash.Proof.node q1258 q1280
   have q1351 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1258 q1280) (@RankCircuits.Cash.Proof.aj ℝ q6 q1350 q1339)
   let q1352 := RankCircuits.Cash.Proof.node q28 q1259
   let q1353 := RankCircuits.Cash.Proof.node q1350 q1339
   let q1354 := RankCircuits.Cash.Proof.node q1352 q1343
   have q1355 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1351 (@RankCircuits.Cash.Proof.aj ℝ q6 q1352 q1343) (@RankCircuits.Cash.Proof.aj ℝ q6 q1353 q1354)
   let q1356 := RankCircuits.Cash.Proof.node q1353 q1354
   have q1357 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1355 (@RankCircuits.Cash.Proof.aj ℝ q6 q1308 q1356)
   let q1358 := RankCircuits.Cash.Proof.node q1311 q1226
   have q1359 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q1226 q1311) (@RankCircuits.Cash.Proof.aj ℝ q6 q1260 q1358)
   have q1360 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1308 q1356) (RankCircuits.Cash.Proof.node q1260 q1358)
   have q1361 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1357 q1359 q1360
   have q1362 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q1263 q1349 q1361
   let q1364 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q767 q1057) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q611)
   have q1365 := RankCircuits.Cash.Proof.preB q20 _ _ _ 15624 1 q35
   have q1366 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1365 rfl
   have q1367 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1056 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1368 := @RankCircuits.Cash.Proof.both ℝ _ q757 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1056) q767 q1057 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q768 q1367 q197
   have q1369 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q611)
   have q1370 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1368 q1369
   have q1371 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1052 q762 q610 q1366 (@RankCircuits.Cash.Proof.ajs ℝ q6 q1057 q767) q1370
   have q1377 := fun (q1375 : RankCircuits.Cash.L.D q1172 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1170 _ _ _ (RankCircuits.Cash.L.refute _ _ q832) (RankCircuits.Cash.L.refute _ _ q832) q1375 rfl
   have q1379 := fun (q1374 : RankCircuits.Cash.L.D q1049 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1322 _ _ _ (RankCircuits.Cash.L.refute _ _ q1377) (RankCircuits.Cash.L.refute _ _ q1377) q1374 rfl
   have q1381 := fun (q1373 : RankCircuits.Cash.L.D q1051 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1048 _ _ _ (RankCircuits.Cash.L.refute _ _ q1379) (RankCircuits.Cash.L.refute _ _ q1379) q1373 rfl
   have q1383 := fun (q1372 : RankCircuits.Cash.L.D q609 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1366 _ 1 _ (RankCircuits.Cash.L.refute _ _ q1381) (RankCircuits.Cash.L.packD _ _ q47) q1372 rfl
   have q1384 := @RankCircuits.Cash.L.weaken ℝ _ q609 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1383)
   have q1385 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q611 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1386 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1056 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1387 := @RankCircuits.Cash.Proof.both ℝ _ q767 q1057 q757 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1056) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1247 q1386 q197
   have q1388 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1387 q1385 q197
   have q1390 := fun (q1363 : RankCircuits.Cash.L.D q1364 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1371 q1384 (RankCircuits.Cash.L.negD _ _ _ q1388 q1363)
   have q1391 := @RankCircuits.Cash.L.unpackD ℝ q6 q1364 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1390)
   have q1392 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨57600, 0, 0⟩) (⟨0, 57600, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q611) rfl
   have q1393 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨57600, 0, 0⟩) (⟨57600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q756) rfl
   have q1394 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨57600, 0, 0⟩) (⟨57600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1056) rfl
   let q1395 := RankCircuits.Cash.Proof.leaf ⟨57600, 0, 0⟩ q756
   let q1396 := RankCircuits.Cash.Proof.leaf ⟨57600, 0, 0⟩ q1056
   have q1397 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1393 q1394 (@RankCircuits.Cash.Proof.aj ℝ q6 q1395 q1396)
   let q1398 := RankCircuits.Cash.Proof.node q1395 q1396
   let q1399 := RankCircuits.Cash.Proof.leaf ⟨0, 57600, 0⟩ q611
   have q1400 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1397 q1392 (@RankCircuits.Cash.Proof.aj ℝ q6 q1398 q1399)
   have q1401 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q104
   let q1402 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q104) 1 RankCircuits.Cash.Proof.eps
   have q1403 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1402 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1404 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1402 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1405 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q731)
   have q1406 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1404 q1405
   have q1407 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1401 q730 q102 q1403 q1406
   have q1408 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1407)
   have q1409 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q731) rfl
   have q1410 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨64, 0, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1402) (@Eq.refl Bool true)
   let q1411 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q731
   let q1412 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q1402
   have q1413 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1409 q1410 (@RankCircuits.Cash.Proof.aj ℝ q6 q1411 q1412)
   have q1414 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1391 q1400) (RankCircuits.Cash.Proof.heqMul _ _ _ q1408 q1413) (@RankCircuits.Cash.Proof.right0 ℝ _ q1411 q1412 _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ q1398 q1399 q1411 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1399 q1411) (@RankCircuits.Cash.Proof.aj ℝ _ q1398 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1412))
   let q1416 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q522
   let q1417 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1284
   let q1418 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q119) 1 RankCircuits.Cash.Proof.eps
   let q1419 := RankCircuits.Cash.Proof.node q1416 (RankCircuits.Cash.Proof.node q1417 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1418))
   have q1420 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q119
   let q1421 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1418
   have q1422 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1418 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1423 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1290 q1422 q197
   have q1424 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1423 (@RankCircuits.Cash.Proof.azr ℝ q6 q1416)
   have q1425 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1420 q1289 q520 q117 (@RankCircuits.Cash.Proof.ajs ℝ q6 q1421 q1285) q1424
   have q1426 := @RankCircuits.Cash.L.weaken ℝ _ q116 1 3 rfl (RankCircuits.Cash.L.refute _ _ q152)
   have q1428 := fun (q1415 : RankCircuits.Cash.L.D q1419 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1425 q1426 q1415
   have q1429 := @RankCircuits.Cash.L.unpackD ℝ q6 q1419 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1428)
   have q1430 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q522) rfl
   have q1431 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1284) rfl
   have q1432 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1418) rfl
   let q1433 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 0⟩ q1284
   let q1434 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 0⟩ q1418
   have q1435 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1431 q1432 (@RankCircuits.Cash.Proof.aj ℝ q6 q1433 q1434)
   let q1436 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 0⟩ q522
   have q1437 := @RankCircuits.Cash.Proof.aj ℝ q6 q1436 (RankCircuits.Cash.Proof.node q1433 q1434)
   have q1438 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1430 q1435 q1437
   have q1439 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1414 (RankCircuits.Cash.Proof.heqMul _ _ _ q1429 q1438) (@RankCircuits.Cash.Proof.both ℝ _ _ q1412 q1436 _ _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ q1398 _ q1436 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q1436) (@RankCircuits.Cash.Proof.aj ℝ _ q1398 _)) (@RankCircuits.Cash.Proof.right0 ℝ _ q1433 q1434 q1412 _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q1412 q1433) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1434)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q1440 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q125
   have q1441 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q122
   let q1442 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q125) 1 RankCircuits.Cash.Proof.eps
   have q1443 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1442 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1444 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1442 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1445 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q122) 1 RankCircuits.Cash.Proof.eps
   let q1446 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1445
   have q1447 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1444 (@RankCircuits.Cash.Proof.azr ℝ q6 q1446)
   have q1448 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1440 q1441 q123 q1443 q1447
   have q1449 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1448)
   have q1450 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1445) (@Eq.refl Bool true)
   have q1451 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 2048, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1442) (@Eq.refl Bool true)
   let q1452 := RankCircuits.Cash.Proof.leaf ⟨1024, 0, 0⟩ q1445
   have q1453 := @RankCircuits.Cash.Proof.aj ℝ q6 q1452 (RankCircuits.Cash.Proof.leaf ⟨0, 2048, 0⟩ q1442)
   have q1454 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1450 q1451 q1453
   let q1456 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 3 RankCircuits.Cash.Proof.eps)
   let q1457 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1456) 1 RankCircuits.Cash.Proof.eps
   let q1458 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1457
   let q1459 := RankCircuits.Cash.Proof.node q1458 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1442) q1417)
   have q1460 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q1456
   let q1461 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1442
   have q1462 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1442 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1463 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1442) q1417 q1461 q1285 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1462 q1290 q197
   have q1464 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1463 (@RankCircuits.Cash.Proof.azr ℝ q6 q1458)
   have q1465 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1440 q1289 q1460 q324 (@RankCircuits.Cash.Proof.aj ℝ q6 q1461 q1285) q1464
   have q1468 := fun (q1466 : RankCircuits.Cash.L.D q1456 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q324 _ _ _ (RankCircuits.Cash.L.refute _ _ q146) (RankCircuits.Cash.L.refute _ _ q144) q1466 rfl
   have q1469 := @RankCircuits.Cash.L.weaken ℝ _ q1456 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1468)
   have q1471 := fun (q1455 : RankCircuits.Cash.L.D q1459 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1465 q1469 q1455
   have q1472 := @RankCircuits.Cash.L.unpackD ℝ q6 q1459 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1471)
   have q1473 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1457) (@Eq.refl Bool true)
   have q1474 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1442) rfl
   have q1475 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1284) rfl
   let q1476 := RankCircuits.Cash.Proof.leaf ⟨1024, 0, 0⟩ q1442
   let q1477 := RankCircuits.Cash.Proof.leaf ⟨1024, 0, 0⟩ q1284
   have q1478 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1474 q1475 (@RankCircuits.Cash.Proof.aj ℝ q6 q1476 q1477)
   let q1479 := RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ q1457
   have q1480 := @RankCircuits.Cash.Proof.aj ℝ q6 q1479 (RankCircuits.Cash.Proof.node q1476 q1477)
   have q1481 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1473 q1478 q1480
   have q1482 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1442 (⟨0, 2048, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
   let q1483 := RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ q1442
   have q1484 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1482 (@RankCircuits.Cash.Proof.aj ℝ q6 q1483 q1477)
   let q1485 := RankCircuits.Cash.Proof.node q1452 q1479
   have q1486 := @RankCircuits.Cash.Proof.aj ℝ q6 q1485 (RankCircuits.Cash.Proof.node q1483 q1477)
   have q1487 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1452 q1479) q1484 q1486
   have q1488 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1449 q1454) (RankCircuits.Cash.Proof.heqMul _ _ _ q1472 q1481) q1487
   have q1489 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1284 (⟨0, 512, 0⟩) (⟨1024, 0, 0⟩) (⟨512, 0, 0⟩) rfl
   let q1490 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 0⟩ q1284
   have q1491 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1489 (@RankCircuits.Cash.Proof.aj ℝ q6 q1412 q1490)
   let q1492 := RankCircuits.Cash.Proof.node q1412 q1490
   have q1493 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1491 (@RankCircuits.Cash.Proof.aj ℝ q6 q1492 q1434)
   let q1494 := RankCircuits.Cash.Proof.node q1492 q1434
   have q1495 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1493 (@RankCircuits.Cash.Proof.aj ℝ q6 q1483 q1494)
   let q1496 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1399 q1411) q1436
   let q1497 := RankCircuits.Cash.Proof.node q1496 q1485
   have q1498 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1496 q1485) (@RankCircuits.Cash.Proof.aj ℝ q6 q1398 q1497)
   have q1499 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1398 q1497) (RankCircuits.Cash.Proof.node q1483 q1494)
   have q1500 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1498 q1495 q1499
   have q1501 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1439 q1488 q1500
   have q1502 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q756 (⟨117964800, 0, 0⟩) (⟨57600, 0, 0⟩) (⟨118022400, 0, 0⟩) rfl
   let q1503 := RankCircuits.Cash.Proof.leaf ⟨118022400, 0, 0⟩ q756
   let q1504 := RankCircuits.Cash.Proof.node q1396 q1280
   have q1505 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1502 (@RankCircuits.Cash.Proof.ajs ℝ q6 q1280 q1396) (@RankCircuits.Cash.Proof.aj ℝ q6 q1503 q1504)
   let q1506 := RankCircuits.Cash.Proof.node q1503 q1504
   have q1507 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1505 (@RankCircuits.Cash.Proof.aj ℝ q6 q1506 q1339)
   let q1508 := RankCircuits.Cash.Proof.node q1506 q1339
   let q1509 := RankCircuits.Cash.Proof.node q1354 q1497
   have q1510 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1507 (@RankCircuits.Cash.Proof.aj ℝ q6 q1354 q1497) (@RankCircuits.Cash.Proof.aj ℝ q6 q1508 q1509)
   have q1511 := @RankCircuits.Cash.Proof.aj ℝ q6 q1308 (RankCircuits.Cash.Proof.node q1508 q1509)
   have q1512 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1510 q1511
   have q1513 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1284 (⟨0, 256, 0⟩) (⟨512, 0, 0⟩) (⟨256, 0, 0⟩) rfl
   let q1514 := RankCircuits.Cash.Proof.leaf ⟨256, 0, 0⟩ q1284
   have q1515 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1513 (@RankCircuits.Cash.Proof.aj ℝ q6 q1412 q1514)
   let q1516 := RankCircuits.Cash.Proof.node q1412 q1514
   have q1517 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1515 (@RankCircuits.Cash.Proof.aj ℝ q6 q1516 q1226)
   let q1518 := RankCircuits.Cash.Proof.node q1516 q1226
   have q1519 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1517 (@RankCircuits.Cash.Proof.aj ℝ q6 q1518 q1434)
   let q1520 := RankCircuits.Cash.Proof.node q1483 q1260
   have q1521 := @RankCircuits.Cash.Proof.aj ℝ q6 q1520 (RankCircuits.Cash.Proof.node q1518 q1434)
   have q1522 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q1260 q1483) q1519 q1521
   have q1523 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1512 q1522 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1524 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q1362 q1501 q1523
   have q1525 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q756 (⟨0, 664070400, 0⟩) (⟨118022400, 0, 0⟩) (⟨0, 546048000, 0⟩) rfl
   have q1526 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1056 (⟨0, 57600, 0⟩) (⟨57600, 0, 0⟩) rfl
   have q1527 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1071 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q1528 := @RankCircuits.Cash.Proof.both ℝ _ q1063 q1078 q1396 q1280 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1526 q1527 q197
   let q1529 := RankCircuits.Cash.Proof.leaf ⟨0, 546048000, 0⟩ q756
   have q1530 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1525 q1528 (@RankCircuits.Cash.Proof.azr ℝ q6 q1529)
   have q1531 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1530 (@RankCircuits.Cash.Proof.aj ℝ q6 q1529 q1134)
   let q1532 := RankCircuits.Cash.Proof.node q1529 q1134
   have q1533 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1531 (@RankCircuits.Cash.Proof.aj ℝ q6 q1147 q1532)
   have q1534 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1175 (⟨0, 230400, 0⟩) (⟨230400, 0, 0⟩) rfl
   have q1535 := @RankCircuits.Cash.Proof.left0 ℝ _ q1191 q1204 q1339 RankCircuits.Cash.Proof.z q1204 q1534 (@RankCircuits.Cash.Proof.azl ℝ q6 q1204)
   let q1536 := RankCircuits.Cash.Proof.node q1147 q1532
   have q1537 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1533 q1535 (@RankCircuits.Cash.Proof.aj ℝ q6 q1536 q1204)
   have q1538 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1053 (⟨115200, 0, 0⟩) (⟨0, 115200, 0⟩) rfl
   have q1539 := @RankCircuits.Cash.Proof.right1 ℝ _ q1314 q1340 q1064 RankCircuits.Cash.Proof.z q1314 q1538 (@RankCircuits.Cash.Proof.azr ℝ q6 q1314)
   let q1540 := RankCircuits.Cash.Proof.node q1352 q1314
   have q1541 := @RankCircuits.Cash.Proof.right1 ℝ _ q1352 q1343 q1064 q1314 q1540 q1539 (@RankCircuits.Cash.Proof.aj ℝ q6 q1352 q1314)
   have q1542 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1541 (@RankCircuits.Cash.Proof.aj ℝ q6 q1540 q1497)
   have q1543 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1537 q1542 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1544 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1308 q1213) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1536 q1204) (RankCircuits.Cash.Proof.node q1540 q1497))
   have q1545 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q1213 q1308) q1543 q1544
   let q1546 := RankCircuits.Cash.Proof.node q952 q1434
   have q1547 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q952 q1434) (@RankCircuits.Cash.Proof.aj ℝ q6 q1546 q928)
   let q1548 := RankCircuits.Cash.Proof.node q1546 q928
   have q1549 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1547 (@RankCircuits.Cash.Proof.aj ℝ q6 q1518 q1548)
   have q1550 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1520 q1219) (RankCircuits.Cash.Proof.node q1518 q1548)
   have q1551 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q1219 q1520) q1549 q1550
   have q1552 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1545 q1551 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1553 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q1223 q1524 q1552
   have q1554 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q687 (⟨0, 3686400, 0⟩) (⟨3686400, 0, 0⟩) rfl
   have q1555 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q719 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
   have q1556 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q752 (⟨0, 460800, 0⟩) (⟨460800, 0, 0⟩) rfl
   have q1557 := @RankCircuits.Cash.Proof.both ℝ _ q726 q840 q1111 q1190 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1555 q1556 q197
   have q1558 := @RankCircuits.Cash.Proof.both ℝ _ q694 q861 q1130 q1208 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1554 q1557 q197
   have q1559 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q525 (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
   have q1560 := @RankCircuits.Cash.Proof.left1 ℝ _ q517 q532 q1308 RankCircuits.Cash.Proof.z q517 q1559 (@RankCircuits.Cash.Proof.azr ℝ q6 q517)
   let q1561 := RankCircuits.Cash.Proof.node q517 q888
   have q1562 := @RankCircuits.Cash.Proof.left0 ℝ _ q652 q888 q1308 q517 q1561 q1560 (@RankCircuits.Cash.Proof.aj ℝ q6 q517 q888)
   have q1563 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1562 q1558 (@RankCircuits.Cash.Proof.azr ℝ q6 q1561)
   have q1564 := @RankCircuits.Cash.Proof.left1 ℝ _ q494 (RankCircuits.Cash.Proof.node q894 q892) (RankCircuits.Cash.Proof.node q1308 q1213) q1561 (RankCircuits.Cash.Proof.node q494 q1561) q1563 (@RankCircuits.Cash.Proof.aj ℝ q6 q494 q1561)
   have q1565 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q627 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q1566 := @RankCircuits.Cash.Proof.right0 ℝ _ q927 q949 q638 RankCircuits.Cash.Proof.z q949 q1565 (@RankCircuits.Cash.Proof.azl ℝ q6 q949)
   have q1567 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q756 (⟨460800, 0, 0⟩) (⟨0, 546048000, 0⟩) (⟨0, 545587200, 0⟩) rfl
   have q1568 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q401 (⟨1843200, 0, 0⟩) (⟨0, 1843200, 0⟩) rfl
   have q1569 := @RankCircuits.Cash.Proof.right1 ℝ _ q1112 q1131 q412 RankCircuits.Cash.Proof.z q1112 q1568 (@RankCircuits.Cash.Proof.azr ℝ q6 q1112)
   let q1570 := RankCircuits.Cash.Proof.leaf ⟨0, 545587200, 0⟩ q756
   have q1571 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1567 q1569 (@RankCircuits.Cash.Proof.aj ℝ q6 q1570 q1112)
   let q1572 := RankCircuits.Cash.Proof.node q1570 q1112
   have q1573 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1566 q1571 (@RankCircuits.Cash.Proof.aj ℝ q6 q949 q1572)
   have q1574 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q575 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
   have q1575 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.node q949 q1572)
   have q1576 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1573 q1574 q1575
   have q1577 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q611 (⟨57600, 0, 0⟩) (⟨0, 57600, 0⟩) rfl
   have q1578 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q731 (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) rfl
   have q1579 := @RankCircuits.Cash.Proof.both ℝ _ q620 q740 q1399 q1411 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1577 q1578 q197
   have q1580 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q522 (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
   have q1581 := @RankCircuits.Cash.Proof.both ℝ _ q868 q533 (RankCircuits.Cash.Proof.node q1399 q1411) q1436 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1579 q1580 q197
   have q1582 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1581 (@RankCircuits.Cash.Proof.azl ℝ q6 q1485)
   have q1583 := @RankCircuits.Cash.Proof.right0 ℝ _ q1266 q1309 q209 RankCircuits.Cash.Proof.z q1309 q205 (@RankCircuits.Cash.Proof.azl ℝ q6 q1309)
   have q1584 := @RankCircuits.Cash.Proof.right1 ℝ _ q1352 q1314 q209 q1309 (RankCircuits.Cash.Proof.node q1352 q1309) q1583 (@RankCircuits.Cash.Proof.aj ℝ q6 q1352 q1309)
   have q1585 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1352 q1309) q1485
   have q1586 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1584 q1582 q1585
   have q1587 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1576 q1586 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1588 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1564 q1587 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1589 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     (⟨0, 22203320217988147080674, 17856⟩) (⟨0, 320326200000000, 17856⟩) (⟨0, 22203320538314347080674, 17856⟩) rfl
   have q1590 := @RankCircuits.Cash.Proof.aj ℝ q6 q518 (RankCircuits.Cash.Proof.leaf ⟨0, 22203320538314347080674, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1591 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1589 q1590
   let q1592 := RankCircuits.Cash.Proof.node q1205 q712
   let q1593 := RankCircuits.Cash.Proof.node q518 (RankCircuits.Cash.Proof.leaf ⟨0, 22203320538314347080674, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1594 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q712 q1205) q1591 (@RankCircuits.Cash.Proof.aj ℝ q6 q1592 q1593)
   let q1595 := RankCircuits.Cash.Proof.node q463 q1079
   let q1596 := RankCircuits.Cash.Proof.node q1592 q1593
   have q1597 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q463 q1079) q1594 (@RankCircuits.Cash.Proof.aj ℝ q6 q1595 q1596)
   have q1598 := @RankCircuits.Cash.Proof.aj ℝ q6 q1520 (RankCircuits.Cash.Proof.node q1595 q1596)
   have q1599 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1597 q1598
   let q1600 := RankCircuits.Cash.Proof.node q928 q852
   have q1601 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q852 q928) (@RankCircuits.Cash.Proof.aj ℝ q6 q910 q1600)
   let q1602 := RankCircuits.Cash.Proof.node q910 q1600
   have q1603 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1601 (@RankCircuits.Cash.Proof.aj ℝ q6 q1546 q1602)
   have q1604 := @RankCircuits.Cash.Proof.aj ℝ q6 q1518 (RankCircuits.Cash.Proof.node q1546 q1602)
   have q1605 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1603 q1604
   have q1606 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1599 q1605 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1607 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1588 q1606 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1609 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1284 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1610 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1284 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1611 := @RankCircuits.Cash.Proof.left1 ℝ _ q1461 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1284) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1284) RankCircuits.Cash.Proof.z q1461 q1610 (@RankCircuits.Cash.Proof.azr ℝ q6 q1461)
   have q1612 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1289 q1440 q126 q1609 q1611
   have q1613 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1612)
   have q1614 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1442) rfl
   have q1615 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 2048, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1284) rfl
   have q1616 := @RankCircuits.Cash.Proof.aj ℝ q6 q1476 (RankCircuits.Cash.Proof.leaf ⟨0, 2048, 0⟩ q1284)
   have q1617 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1614 q1615 q1616
   let q1623 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 15 RankCircuits.Cash.Proof.eps)
   have q1624 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q1623
   let q1625 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 30 RankCircuits.Cash.Proof.eps)
   have q1626 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q1625
   let q1627 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1623) 1 RankCircuits.Cash.Proof.eps
   have q1628 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1627 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1629 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1627 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1630 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1625) 1 RankCircuits.Cash.Proof.eps
   let q1631 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1630
   have q1632 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1629 (@RankCircuits.Cash.Proof.azr ℝ q6 q1631)
   have q1633 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1624 q1626 q333 q1628 q1632
   have q1634 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1633)
   have q1635 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1630) (@Eq.refl Bool true)
   have q1636 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 128, 0⟩) (⟨256, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1627) (@Eq.refl Bool true)
   let q1637 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q1630
   let q1638 := RankCircuits.Cash.Proof.leaf ⟨256, 0, 0⟩ q1627
   have q1639 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1635 q1636 (@RankCircuits.Cash.Proof.aj ℝ q6 q1637 q1638)
   let q1641 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q9
   let q1642 := RankCircuits.Cash.Proof.node q631 (RankCircuits.Cash.Proof.node q1641 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   let q1652 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 31 RankCircuits.Cash.Proof.eps)
   let q1656 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 14 RankCircuits.Cash.Proof.eps)
   let q1658 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 7 RankCircuits.Cash.Proof.eps)
   let q1660 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 6 RankCircuits.Cash.Proof.eps)
   have q1662 := fun (q1659 : RankCircuits.Cash.L.D q1660 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q323 _ _ _ (RankCircuits.Cash.L.refute _ _ q1468) (RankCircuits.Cash.L.refute _ _ q1468) q1659 rfl
   have q1664 := fun (q1657 : RankCircuits.Cash.L.D q1658 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q327 _ _ _ (RankCircuits.Cash.L.refute _ _ q1662) (RankCircuits.Cash.L.refute _ _ q144) q1657 rfl
   have q1666 := fun (q1655 : RankCircuits.Cash.L.D q1656 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q329 _ _ _ (RankCircuits.Cash.L.refute _ _ q1664) (RankCircuits.Cash.L.refute _ _ q1664) q1655 rfl
   have q1668 := fun (q1654 : RankCircuits.Cash.L.D q1623 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q331 _ _ _ (RankCircuits.Cash.L.refute _ _ q1666) (RankCircuits.Cash.L.refute _ _ q144) q1654 rfl
   have q1670 := fun (q1653 : RankCircuits.Cash.L.D q1625 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q333 _ _ _ (RankCircuits.Cash.L.refute _ _ q1668) (RankCircuits.Cash.L.refute _ _ q1668) q1653 rfl
   have q1672 := fun (q1651 : RankCircuits.Cash.L.D q1652 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q335 _ _ _ (RankCircuits.Cash.L.refute _ _ q1670) (RankCircuits.Cash.L.refute _ _ q144) q1651 rfl
   have q1674 := fun (q1650 : RankCircuits.Cash.L.D q448 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q337 _ _ _ (RankCircuits.Cash.L.refute _ _ q1672) (RankCircuits.Cash.L.refute _ _ q1672) q1650 rfl
   have q1676 := fun (q1649 : RankCircuits.Cash.L.D q450 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q339 _ _ _ (RankCircuits.Cash.L.refute _ _ q1674) (RankCircuits.Cash.L.refute _ _ q1674) q1649 rfl
   have q1678 := fun (q1648 : RankCircuits.Cash.L.D q1193 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q341 _ _ _ (RankCircuits.Cash.L.refute _ _ q1676) (RankCircuits.Cash.L.refute _ _ q144) q1648 rfl
   have q1680 := fun (q1647 : RankCircuits.Cash.L.D q571 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q344 _ _ _ (RankCircuits.Cash.L.refute _ _ q1678) (RankCircuits.Cash.L.refute _ _ q1678) q1647 rfl
   have q1682 := fun (q1646 : RankCircuits.Cash.L.D q573 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q347 _ _ _ (RankCircuits.Cash.L.refute _ _ q1680) (RankCircuits.Cash.L.refute _ _ q1680) q1646 rfl
   have q1684 := fun (q1645 : RankCircuits.Cash.L.D q916 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q350 _ _ _ (RankCircuits.Cash.L.refute _ _ q1682) (RankCircuits.Cash.L.refute _ _ q1682) q1645 rfl
   have q1686 := fun (q1644 : RankCircuits.Cash.L.D q623 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q353 _ _ _ (RankCircuits.Cash.L.refute _ _ q1684) (RankCircuits.Cash.L.refute _ _ q1684) q1644 rfl
   have q1688 := fun (q1643 : RankCircuits.Cash.L.D q625 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q356 _ _ _ (RankCircuits.Cash.L.refute _ _ q1686) (RankCircuits.Cash.L.refute _ _ q1686) q1643 rfl
   have q1689 := @RankCircuits.Cash.L.weaken ℝ _ q625 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1688)
   have q1690 := RankCircuits.Cash.L.posScaleD _ _ _ _ q321 q366 q1689
   have q1691 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q630 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1692 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1693 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1694 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1692 q1693 q197
   have q1695 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1691 q1694 q197
   have q1696 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q631
   have q1697 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q630 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1698 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q380 (@RankCircuits.Cash.Proof.azr ℝ q6 q10)
   have q1699 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1697 q1698 (@RankCircuits.Cash.Proof.azl ℝ q6 q10)
   have q1700 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q379 q626 q16 q358 q1696 q1699
   have q1702 := fun (q1640 : RankCircuits.Cash.L.D q1642 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1700 q1690 (RankCircuits.Cash.L.negD _ _ _ q1695 q1640)
   have q1703 := @RankCircuits.Cash.L.unpackD ℝ q6 q1642 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1702)
   let q1704 := RankCircuits.Cash.Proof.node q1637 q1641
   have q1705 := @RankCircuits.Cash.Proof.aj ℝ q6 q1704 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1706 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1637 q1641) q1705
   let q1707 := RankCircuits.Cash.Proof.node q1704 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1708 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1706 (@RankCircuits.Cash.Proof.aj ℝ q6 q1707 q1638)
   have q1709 := @RankCircuits.Cash.Proof.aj ℝ q6 q631 (RankCircuits.Cash.Proof.node q1707 q1638)
   have q1710 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1708 q1709
   have q1711 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1634 q1639) q1703 q1710
   let q1713 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q87) 1 RankCircuits.Cash.Proof.eps
   let q1714 := RankCircuits.Cash.Proof.node q1097 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1713) q1285)
   have q1715 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q87
   have q1716 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1096 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q1717 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1713
   have q1718 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1290 (@RankCircuits.Cash.Proof.azr ℝ q6 q1717)
   have q1719 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1716 q1718 (@RankCircuits.Cash.Proof.azl ℝ q6 q1717)
   have q1720 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1093 q1289 q1715 q88 (@RankCircuits.Cash.Proof.aj ℝ q6 q1097 q1285) q1719
   have q1721 := @RankCircuits.Cash.L.weaken ℝ _ q87 1 3 rfl (RankCircuits.Cash.L.refute _ _ q170)
   have q1722 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1713 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1723 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1722 q1297 q197
   have q1724 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1100 q1723 q197
   have q1726 := fun (q1712 : RankCircuits.Cash.L.D q1714 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1720 q1721 (RankCircuits.Cash.L.negD _ _ _ q1724 q1712)
   have q1727 := @RankCircuits.Cash.L.unpackD ℝ q6 q1714 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1726)
   have q1728 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1096) rfl
   have q1729 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1713) rfl
   have q1730 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1284) rfl
   let q1731 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q1713
   let q1732 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q1284
   have q1733 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1729 q1730 (@RankCircuits.Cash.Proof.aj ℝ q6 q1731 q1732)
   let q1734 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q1096
   have q1735 := @RankCircuits.Cash.Proof.aj ℝ q6 q1734 (RankCircuits.Cash.Proof.node q1731 q1732)
   have q1736 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1728 q1733 q1735
   let q1737 := RankCircuits.Cash.Proof.node q1704 q1731
   have q1738 := @RankCircuits.Cash.Proof.aj ℝ q6 q1737 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1739 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1704 q1731) q1738
   let q1740 := RankCircuits.Cash.Proof.node q1737 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   let q1741 := RankCircuits.Cash.Proof.node q1732 q1638
   have q1742 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1739 (@RankCircuits.Cash.Proof.ajs ℝ q6 q1638 q1732) (@RankCircuits.Cash.Proof.aj ℝ q6 q1740 q1741)
   let q1743 := RankCircuits.Cash.Proof.node q631 q1734
   have q1744 := @RankCircuits.Cash.Proof.aj ℝ q6 q1743 (RankCircuits.Cash.Proof.node q1740 q1741)
   have q1745 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q631 q1734) q1742 q1744
   have q1746 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1711 (RankCircuits.Cash.Proof.heqMul _ _ _ q1727 q1736) q1745
   let q1747 := RankCircuits.Cash.Proof.node q1476 q313
   let q1748 := RankCircuits.Cash.Proof.node q1747 q1737
   have q1749 := @RankCircuits.Cash.Proof.aj ℝ q6 q1748 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1750 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1747 q1737) q1749
   have q1751 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1284 (⟨0, 2048, 0⟩) (⟨0, 8, 0⟩) (⟨0, 2056, 0⟩) rfl
   let q1752 := RankCircuits.Cash.Proof.leaf ⟨0, 2056, 0⟩ q1284
   let q1753 := RankCircuits.Cash.Proof.node q1638 q315
   have q1754 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1751 (@RankCircuits.Cash.Proof.ajs ℝ q6 q315 q1638) (@RankCircuits.Cash.Proof.aj ℝ q6 q1752 q1753)
   let q1755 := RankCircuits.Cash.Proof.node q1748 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   let q1756 := RankCircuits.Cash.Proof.node q1752 q1753
   have q1757 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1750 q1754 (@RankCircuits.Cash.Proof.aj ℝ q6 q1755 q1756)
   have q1758 := @RankCircuits.Cash.Proof.aj ℝ q6 q1743 (RankCircuits.Cash.Proof.node q1755 q1756)
   have q1759 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1757 q1758
   let q1762 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q313 q14) q1226
   have q1767 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1225) (@Eq.refl Bool true)
   have q1768 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q312) (@Eq.refl Bool true)
   have q1769 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q13) (@Eq.refl Bool true)
   let q1770 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q312
   have q1771 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1768 q1769 (@RankCircuits.Cash.Proof.aj ℝ q6 q1770 q372)
   let q1772 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1225
   have q1773 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1770 q372) q1772
   have q1774 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1771 q1767 q1773
   have q1775 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q931 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1776 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q931 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1777 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q931) q1236 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q931) RankCircuits.Cash.Proof.z q1236 q1776 (@RankCircuits.Cash.Proof.azl ℝ q6 q1236)
   have q1778 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q936 q1238 q801 q1775 q1777
   have q1779 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1776 q1246 q197
   have q1780 := RankCircuits.Cash.L.negD _ _ 4 q1779 (RankCircuits.Cash.L.packD _ _ q1778)
   have q1781 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q931) rfl
   have q1782 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1235) rfl
   let q1783 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1235
   have q1784 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1781 q1782 (@RankCircuits.Cash.Proof.aj ℝ q6 q932 q1783)
   have q1785 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q322 q1784 q1780
   have q1786 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q932 q1783) RankCircuits.Cash.Proof.Kind.eq q1785
   have q1787 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨235929600, 0, 0⟩) (⟨235929600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q931) rfl
   have q1788 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨235929600, 0, 0⟩) (⟨0, 117964800, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1235) rfl
   let q1789 := RankCircuits.Cash.Proof.leaf ⟨235929600, 0, 0⟩ q931
   let q1790 := RankCircuits.Cash.Proof.leaf ⟨0, 117964800, 0⟩ q1235
   have q1791 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1787 q1788 (@RankCircuits.Cash.Proof.aj ℝ q6 q1789 q1790)
   let q1792 := RankCircuits.Cash.Proof.node q372 q1790
   have q1793 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q372 q1790) (@RankCircuits.Cash.Proof.aj ℝ q6 q1770 q1792)
   let q1794 := RankCircuits.Cash.Proof.node q1770 q1792
   have q1795 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1793 (@RankCircuits.Cash.Proof.aj ℝ q6 q1794 q1772)
   have q1796 := @RankCircuits.Cash.Proof.aj ℝ q6 q1789 (RankCircuits.Cash.Proof.node q1794 q1772)
   have q1797 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1795 q1796
   have q1799 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q312 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1800 := @RankCircuits.Cash.Proof.left1 ℝ _ q1476 q313 q1770 RankCircuits.Cash.Proof.z q1476 q1799 (@RankCircuits.Cash.Proof.azr ℝ q6 q1476)
   let q1801 := RankCircuits.Cash.Proof.node q1476 q1737
   have q1802 := @RankCircuits.Cash.Proof.left0 ℝ _ q1747 q1737 q1770 q1476 q1801 q1800 (@RankCircuits.Cash.Proof.aj ℝ q6 q1476 q1737)
   have q1803 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1802 (@RankCircuits.Cash.Proof.aj ℝ q6 q1801 q1792)
   let q1804 := RankCircuits.Cash.Proof.node q1801 q1792
   have q1805 := @RankCircuits.Cash.Proof.aj ℝ q6 q1804 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1806 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1803 q1805
   let q1807 := RankCircuits.Cash.Proof.node q1638 q1772
   have q1808 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1638 q1772) (@RankCircuits.Cash.Proof.aj ℝ q6 q1807 q315)
   let q1809 := RankCircuits.Cash.Proof.node q1807 q315
   have q1810 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1808 (@RankCircuits.Cash.Proof.aj ℝ q6 q1752 q1809)
   let q1811 := RankCircuits.Cash.Proof.node q1804 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   let q1812 := RankCircuits.Cash.Proof.node q1752 q1809
   have q1813 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1806 q1810 (@RankCircuits.Cash.Proof.aj ℝ q6 q1811 q1812)
   let q1814 := RankCircuits.Cash.Proof.node q1789 q1734
   have q1815 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q1734 q1789) (@RankCircuits.Cash.Proof.aj ℝ q6 q631 q1814)
   have q1816 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q631 q1814) (RankCircuits.Cash.Proof.node q1811 q1812)
   have q1817 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1815 q1813 q1816
   have q1819 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q1652
   let q1820 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1652) 1 RankCircuits.Cash.Proof.eps
   have q1821 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1820 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1822 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1820 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1823 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q452)
   have q1824 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1822 q1823
   have q1825 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1819 q449 q337 q1821 q1824
   have q1826 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1825)
   have q1827 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q452) rfl
   have q1828 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 64, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1820) (@Eq.refl Bool true)
   let q1829 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q452
   let q1830 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q1820
   have q1831 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1827 q1828 (@RankCircuits.Cash.Proof.aj ℝ q6 q1829 q1830)
   have q1832 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1713 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1833 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1713 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1834 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1068)
   have q1835 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1833 q1834
   have q1836 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1715 q1066 q85 q1832 q1835
   have q1837 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1068 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1838 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1713) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1068) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1713) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q1068) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1833 q1837 q197
   have q1839 := RankCircuits.Cash.L.negD _ _ 4 q1838 (RankCircuits.Cash.L.packD _ _ q1836)
   have q1840 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1713) rfl
   have q1841 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1068) rfl
   let q1842 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1068
   have q1843 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1840 q1841 (@RankCircuits.Cash.Proof.aj ℝ q6 q1717 q1842)
   have q1844 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q322 q1843 q1839
   have q1845 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q1717 q1842) RankCircuits.Cash.Proof.Kind.eq q1844
   have q1846 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1713) rfl
   have q1847 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1068) rfl
   let q1848 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q1713
   let q1849 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q1068
   have q1850 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1846 q1847 (@RankCircuits.Cash.Proof.aj ℝ q6 q1848 q1849)
   have q1851 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1826 q1831) (RankCircuits.Cash.Proof.heqMul _ _ _ q1845 q1850) (@RankCircuits.Cash.Proof.left0 ℝ _ q1829 q1830 _ _ _
     (@RankCircuits.Cash.Proof.right1 ℝ _ q1848 q1849 q1829 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1829 q1849) (@RankCircuits.Cash.Proof.aj ℝ _ q1848 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1830))
   let q1853 := RankCircuits.Cash.Proof.pre (Real.log q3) 1 RankCircuits.Cash.Proof.eps
   let q1854 := RankCircuits.Cash.Proof.node q561 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1853)
   have q1855 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q20)
   have q1856 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1855 q45
   have q1857 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1856 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q20) q804
   have q1858 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1857 q801
   have q1859 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1858 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q20) q798
   have q1860 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1859 q795
   have q1861 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1860 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q20) q792
   have q1862 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1861 q502
   have q1863 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1862 q789
   have q1864 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1863 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q20) q786
   have q1865 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1864 q783
   have q1866 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1865 q679
   have q1867 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1866 q780
   have q1868 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1867 q396
   have q1869 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1868 q776
   have q1870 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1869 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q20) q765
   have q1871 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1870 q1170
   have q1872 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1871 q1322
   have q1873 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1872 q1048
   have q1874 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1873 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q20) q1366
   have q1875 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1874 q608
   have q1876 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1875 q537
   have q1877 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1876 q477
   have q1878 := RankCircuits.Cash.Proof.preB q20 _ _ _ 125000 125000 q35
   have q1879 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1878 rfl
   have q1880 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1877 q1879
   have q1881 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1880 q699
   have q1882 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1881 q552
   have q1883 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q1882 q136 (@RankCircuits.Cash.Proof.aj ℝ _ q555 _)
   have q1884 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q1883 (And.left (eps_small e))
   have q1885 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Real.log q3)
   have q1886 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q1885
   have q1887 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q134 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1888 := @RankCircuits.Cash.Proof.left1 ℝ _ q555 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q134) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q134) RankCircuits.Cash.Proof.z q555 q1887 (@RankCircuits.Cash.Proof.azr ℝ q6 q555)
   have q1889 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1853 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1890 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1889 (@RankCircuits.Cash.Proof.azr ℝ q6 q561)
   have q1892 := fun (q1852 : RankCircuits.Cash.L.D q1854 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q556 q1886 q1888 q1890 _ 1 5 _ (@RankCircuits.Cash.L.topD ℝ q6 q555) (RankCircuits.Cash.L.packD _ _ q140)
     (RankCircuits.Cash.L.packD _ _ q1884) q1852 (@Eq.refl Bool true)
   have q1893 := @RankCircuits.Cash.L.unpackD ℝ q6 q1854 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q1892)
   have q1894 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨900, 0, 0⟩) rfl
   have q1895 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨900, 0, 0⟩) (⟨900, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q560) rfl
   have q1896 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨900, 0, 0⟩) (⟨0, 900, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1853) rfl
   let q1897 := RankCircuits.Cash.Proof.leaf ⟨900, 0, 0⟩ q560
   let q1898 := RankCircuits.Cash.Proof.leaf ⟨0, 900, 0⟩ q1853
   have q1899 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1895 q1896 (@RankCircuits.Cash.Proof.aj ℝ q6 q1897 q1898)
   have q1900 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1893 q1894 q1899
   let q1902 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q785) 1 RankCircuits.Cash.Proof.eps
   let q1903 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q788) 1 RankCircuits.Cash.Proof.eps
   let q1904 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1903
   let q1905 := RankCircuits.Cash.Proof.node q767 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1902) q1904)
   have q1906 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q788
   have q1907 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q785
   have q1908 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1903 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q1909 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1902
   have q1910 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1908 (@RankCircuits.Cash.Proof.azr ℝ q6 q1909)
   have q1911 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q768 q1910 (@RankCircuits.Cash.Proof.azl ℝ q6 q1909)
   have q1912 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1906 q762 q1907 q786 (@RankCircuits.Cash.Proof.ajs ℝ q6 q1904 q767) q1911
   have q1913 := @RankCircuits.Cash.L.weaken ℝ _ q785 1 3 rfl (RankCircuits.Cash.L.refute _ _ q820)
   have q1914 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1902 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1915 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1903 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1916 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1914 q1915 q197
   have q1917 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1247 q1916 q197
   have q1919 := fun (q1901 : RankCircuits.Cash.L.D q1905 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1912 q1913 (RankCircuits.Cash.L.negD _ _ _ q1917 q1901)
   have q1920 := @RankCircuits.Cash.L.unpackD ℝ q6 q1905 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1919)
   have q1921 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨14745600, 0, 0⟩) (⟨14745600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q756) rfl
   have q1922 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨14745600, 0, 0⟩) (⟨0, 14745600, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1902) rfl
   have q1923 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨14745600, 0, 0⟩) (⟨14745600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1903) rfl
   have q1924 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1922 q1923 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q1925 := RankCircuits.Cash.Proof.leaf ⟨14745600, 0, 0⟩ q756
   let q1926 := RankCircuits.Cash.Proof.leaf ⟨0, 14745600, 0⟩ q1902
   let q1927 := RankCircuits.Cash.Proof.leaf ⟨14745600, 0, 0⟩ q1903
   have q1928 := @RankCircuits.Cash.Proof.aj ℝ q6 q1925 (RankCircuits.Cash.Proof.node q1926 q1927)
   have q1929 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1921 q1924 q1928
   have q1930 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q1900 (RankCircuits.Cash.Proof.heqMul _ _ _ q1920 q1929) (@RankCircuits.Cash.Proof.both ℝ _ q1897 q1898 q1925 _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q1897 q1925) (@RankCircuits.Cash.Proof.right0 ℝ _ q1926 q1927 q1898 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1898 q1926) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1927)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q1931 := RankCircuits.Cash.Proof.node q1829 q1849
   let q1932 := RankCircuits.Cash.Proof.node q1898 q1926
   let q1933 := RankCircuits.Cash.Proof.node q1931 q1932
   have q1934 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1931 q1932) (@RankCircuits.Cash.Proof.aj ℝ q6 q1848 q1933)
   let q1935 := RankCircuits.Cash.Proof.node q1848 q1933
   let q1936 := RankCircuits.Cash.Proof.node q1927 q1830
   have q1937 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1934 (@RankCircuits.Cash.Proof.ajs ℝ q6 q1830 q1927) (@RankCircuits.Cash.Proof.aj ℝ q6 q1935 q1936)
   have q1938 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1897 q1925) (RankCircuits.Cash.Proof.node q1935 q1936)
   have q1939 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1937 q1938
   have q1940 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q1851 q1930 q1939
   let q1942 := RankCircuits.Cash.Proof.node q456 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1195) q1285)
   have q1943 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q455 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q1944 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1195
   have q1945 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1290 (@RankCircuits.Cash.Proof.azr ℝ q6 q1944)
   have q1946 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1943 q1945 (@RankCircuits.Cash.Proof.azl ℝ q6 q1944)
   have q1947 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q451 q1289 q1194 q341 (@RankCircuits.Cash.Proof.aj ℝ q6 q456 q1285) q1946
   have q1948 := @RankCircuits.Cash.L.weaken ℝ _ q1193 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1678)
   have q1949 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q455 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1950 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1195 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1951 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1195) q1285 q1944 q1417 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1950 q1297 q197
   have q1952 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1949 q1951 q197
   have q1954 := fun (q1941 : RankCircuits.Cash.L.D q1942 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1947 q1948 (RankCircuits.Cash.L.negD _ _ _ q1952 q1941)
   have q1955 := @RankCircuits.Cash.L.unpackD ℝ q6 q1942 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1954)
   have q1956 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q455) rfl
   have q1957 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1195) rfl
   have q1958 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1284) rfl
   let q1959 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q1195
   let q1960 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q1284
   have q1961 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1957 q1958 (@RankCircuits.Cash.Proof.aj ℝ q6 q1959 q1960)
   let q1962 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q455
   have q1963 := @RankCircuits.Cash.Proof.aj ℝ q6 q1962 (RankCircuits.Cash.Proof.node q1959 q1960)
   have q1964 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1956 q1961 q1963
   have q1965 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q484 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1966 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q484 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1967 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q702)
   have q1968 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1966 q1967
   have q1969 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q480 q701 q1879 q1965 q1968
   have q1970 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q702 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1971 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q484) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q702) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q484) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q702) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1966 q1970 q197
   have q1972 := RankCircuits.Cash.L.negD _ _ 4 q1971 (RankCircuits.Cash.L.packD _ _ q1969)
   have q1973 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q484) rfl
   have q1974 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q702) rfl
   let q1975 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q702
   have q1976 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1973 q1974 (@RankCircuits.Cash.Proof.aj ℝ q6 q485 q1975)
   have q1977 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q322 q1976 q1972
   have q1978 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q485 q1975) RankCircuits.Cash.Proof.Kind.eq q1977
   have q1979 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7200, 0, 0⟩) (⟨7200, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q484) rfl
   have q1980 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨7200, 0, 0⟩) (⟨0, 3600, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q702) rfl
   let q1981 := RankCircuits.Cash.Proof.leaf ⟨7200, 0, 0⟩ q484
   let q1982 := RankCircuits.Cash.Proof.leaf ⟨0, 3600, 0⟩ q702
   have q1983 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1979 q1980 (@RankCircuits.Cash.Proof.aj ℝ q6 q1981 q1982)
   have q1984 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1955 q1964) (RankCircuits.Cash.Proof.heqMul _ _ _ q1978 q1983) (@RankCircuits.Cash.Proof.both ℝ _ q1962 _ q1981 q1982 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q1962 q1981) (@RankCircuits.Cash.Proof.left0 ℝ _ q1959 q1960 q1982 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1959 q1982) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1960)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q1986 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1853
   let q1987 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q224) 1 RankCircuits.Cash.Proof.eps
   let q1988 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q227) 1 RankCircuits.Cash.Proof.eps
   let q1989 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1988
   let q1990 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1986 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1987)) q1989
   have q1991 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q227
   have q1992 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q224
   have q1993 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1988 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q1994 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1987
   have q1995 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1889 (@RankCircuits.Cash.Proof.azl ℝ q6 q1994)
   have q1996 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1995 q1993 (@RankCircuits.Cash.Proof.azr ℝ q6 q1994)
   have q1997 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1991 q1886 q1992 q225 (@RankCircuits.Cash.Proof.ajs ℝ q6 q1989 q1986) q1996
   have q1998 := @RankCircuits.Cash.L.weaken ℝ _ q224 1 3 rfl (RankCircuits.Cash.L.refute _ _ q252)
   have q1999 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1988 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2000 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1853 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2001 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1987 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2002 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2000 q2001 q197
   have q2003 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2002 q1999 q197
   have q2005 := fun (q1985 : RankCircuits.Cash.L.D q1990 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1997 q1998 (RankCircuits.Cash.L.negD _ _ _ q2003 q1985)
   have q2006 := @RankCircuits.Cash.L.unpackD ℝ q6 q1990 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2005)
   have q2007 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1988) rfl
   have q2008 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1853) rfl
   have q2009 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1987) rfl
   have q2010 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2008 q2009 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q2011 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q1853
   let q2012 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q1987
   let q2013 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q1988
   have q2014 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q2011 q2012) q2013
   have q2015 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2010 q2007 q2014
   let q2017 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1658) 1 RankCircuits.Cash.Proof.eps
   let q2018 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2017
   let q2019 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1660) 1 RankCircuits.Cash.Proof.eps
   let q2020 := RankCircuits.Cash.Proof.node q2018 (RankCircuits.Cash.Proof.node q1417 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2019))
   have q2021 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q1660
   have q2022 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q1658
   let q2023 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2019
   have q2024 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q2019 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2025 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1290 q2024 q197
   have q2026 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2025 (@RankCircuits.Cash.Proof.azr ℝ q6 q2018)
   have q2027 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q2021 q1289 q2022 q327 (@RankCircuits.Cash.Proof.ajs ℝ q6 q2023 q1285) q2026
   have q2028 := @RankCircuits.Cash.L.weaken ℝ _ q1658 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1664)
   have q2030 := fun (q2016 : RankCircuits.Cash.L.D q2020 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2027 q2028 q2016
   have q2031 := @RankCircuits.Cash.L.unpackD ℝ q6 q2020 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2030)
   have q2032 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q2017) (@Eq.refl Bool true)
   have q2033 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1284) rfl
   have q2034 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q2019) rfl
   let q2035 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 0⟩ q2019
   have q2036 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2033 q2034 (@RankCircuits.Cash.Proof.aj ℝ q6 q1490 q2035)
   let q2037 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 0⟩ q2017
   have q2038 := @RankCircuits.Cash.Proof.aj ℝ q6 q2037 (RankCircuits.Cash.Proof.node q1490 q2035)
   have q2039 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2032 q2036 q2038
   have q2040 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2006 q2015) (RankCircuits.Cash.Proof.heqMul _ _ _ q2031 q2039) (@RankCircuits.Cash.Proof.both ℝ _ _ q2013 q2037 _ _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ q2011 q2012 q2037 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2012 q2037) (@RankCircuits.Cash.Proof.aj ℝ _ q2011 _)) (@RankCircuits.Cash.Proof.right1 ℝ _ q1490 q2035 q2013 _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q2013 q2035) (@RankCircuits.Cash.Proof.aj ℝ _ q1490 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q2041 := RankCircuits.Cash.Proof.node q1959 q1982
   let q2042 := RankCircuits.Cash.Proof.node q2012 q2037
   let q2043 := RankCircuits.Cash.Proof.node q2041 q2042
   have q2044 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q2041 q2042) (@RankCircuits.Cash.Proof.aj ℝ q6 q2011 q2043)
   have q2045 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1284 (⟨32, 0, 0⟩) (⟨512, 0, 0⟩) (⟨544, 0, 0⟩) rfl
   let q2046 := RankCircuits.Cash.Proof.leaf ⟨544, 0, 0⟩ q1284
   let q2047 := RankCircuits.Cash.Proof.node q2013 q2035
   have q2048 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2045 (@RankCircuits.Cash.Proof.aj ℝ q6 q2046 q2047)
   let q2049 := RankCircuits.Cash.Proof.node q2011 q2043
   let q2050 := RankCircuits.Cash.Proof.node q2046 q2047
   have q2051 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2044 q2048 (@RankCircuits.Cash.Proof.aj ℝ q6 q2049 q2050)
   have q2052 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1962 q1981) (RankCircuits.Cash.Proof.node q2049 q2050)
   have q2053 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2051 q2052
   have q2054 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1984 q2040 q2053
   let q2056 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q794) 1 RankCircuits.Cash.Proof.eps
   let q2057 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2056
   let q2058 := RankCircuits.Cash.Proof.node q767 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q507) q2057)
   have q2059 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q794
   have q2060 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q2056 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q2061 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q507
   have q2062 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2060 (@RankCircuits.Cash.Proof.azr ℝ q6 q2061)
   have q2063 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q768 q2062 (@RankCircuits.Cash.Proof.azl ℝ q6 q2061)
   have q2064 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q2059 q762 q504 q792 (@RankCircuits.Cash.Proof.ajs ℝ q6 q2057 q767) q2063
   have q2065 := @RankCircuits.Cash.L.weaken ℝ _ q503 1 3 rfl (RankCircuits.Cash.L.refute _ _ q814)
   have q2066 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q507 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2067 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q2056 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2068 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q507) q2057 q2061 (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q2056) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2066 q2067 q197
   have q2069 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1247 q2068 q197
   have q2071 := fun (q2055 : RankCircuits.Cash.L.D q2058 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2064 q2065 (RankCircuits.Cash.L.negD _ _ _ q2069 q2055)
   have q2072 := @RankCircuits.Cash.L.unpackD ℝ q6 q2058 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2071)
   have q2073 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨58982400, 0, 0⟩) (⟨58982400, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q756) rfl
   have q2074 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨58982400, 0, 0⟩) (⟨0, 58982400, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q507) rfl
   have q2075 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨58982400, 0, 0⟩) (⟨58982400, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q2056) rfl
   let q2076 := RankCircuits.Cash.Proof.leaf ⟨0, 58982400, 0⟩ q507
   let q2077 := RankCircuits.Cash.Proof.leaf ⟨58982400, 0, 0⟩ q2056
   have q2078 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2074 q2075 (@RankCircuits.Cash.Proof.aj ℝ q6 q2076 q2077)
   let q2079 := RankCircuits.Cash.Proof.leaf ⟨58982400, 0, 0⟩ q756
   have q2080 := @RankCircuits.Cash.Proof.aj ℝ q6 q2079 (RankCircuits.Cash.Proof.node q2076 q2077)
   have q2081 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2073 q2078 q2080
   let q2083 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q274
   let q2084 := RankCircuits.Cash.Proof.node q207 (RankCircuits.Cash.Proof.node q2083 q315)
   have q2085 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q206 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q2086 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q310
   have q2087 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q275 (@RankCircuits.Cash.Proof.azl ℝ q6 q2086)
   have q2088 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2085 q2087 (@RankCircuits.Cash.Proof.azl ℝ q6 q2086)
   have q2089 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q72 q215 q308 q68 (@RankCircuits.Cash.Proof.aj ℝ q6 q207 q2083) q2088
   have q2091 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q206 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2092 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q274 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2093 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2092 q311 q197
   let q2094 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q206
   have q2095 := @RankCircuits.Cash.Proof.both ℝ _ q207 (RankCircuits.Cash.Proof.node q2083 q315) q2094 (RankCircuits.Cash.Proof.node q279 q2086) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2091 q2093 q197
   have q2099 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q206) (@Eq.refl Bool true)
   have q2100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q274) rfl
   have q2101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q310) (@Eq.refl Bool true)
   have q2102 := @RankCircuits.Cash.Proof.mulL ℝ _ q2083 q315 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q279 q2086 (RankCircuits.Cash.Proof.node q279 q2086) q2100 q2101
     (@RankCircuits.Cash.Proof.aj ℝ q6 q279 q2086)
   have q2103 := @RankCircuits.Cash.Proof.aj ℝ q6 q2094 (RankCircuits.Cash.Proof.node q279 q2086)
   have q2104 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2099 q2102 q2103
   have q2106 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
   have q2107 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q2108 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q2109 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2107 q2108
   have q2110 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q379 q2109)
   have q2111 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2107 q1693 q197
   have q2112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q35 rfl
   have q2113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q385 rfl
   have q2114 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2112 q2113 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2115 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q2106 q2114 (RankCircuits.Cash.L.negD _ _ 1 q2111 q2110)
   have q2116 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
     (⟨50000000, 0, 34657358⟩) rfl
   have q2117 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q32 q2116 q197
   have q2118 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q2117 q2115)
   have q2119 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨769508450888433581006644320303, 0, 892849999999⟩) rfl
   have q2120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨769508450888433581006644320303, 0, 892849999999⟩) (⟨0, 769508450888433581006644320303, 892849999999⟩) q35 rfl
   have q2121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨769508450888433581006644320303, 0, 892849999999⟩) (⟨22203320538314347062817, 0, 17856⟩) q385 rfl
   have q2122 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2120 q2121 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2123 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q2118 q2119 q2122
   have q2125 := @RankCircuits.Cash.Proof.ajs ℝ q6 q1962 (RankCircuits.Cash.Proof.leaf ⟨0, 769508450888433581006644320303, 892849999999⟩ RankCircuits.Cash.Proof.eps)
   let q2126 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 769508450888433581006644320303, 892849999999⟩ RankCircuits.Cash.Proof.eps) q1962
   have q2127 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2125 (@RankCircuits.Cash.Proof.aj ℝ q6 q2126 q1981)
   let q2128 := RankCircuits.Cash.Proof.node q2126 q1981
   have q2129 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2127 (@RankCircuits.Cash.Proof.aj ℝ q6 q2128 q2094)
   have q2130 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q2128 q2094) q2079
   have q2131 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2129 q2130
   let q2132 := RankCircuits.Cash.Proof.node q2076 q279
   let q2133 := RankCircuits.Cash.Proof.node q2132 (RankCircuits.Cash.Proof.leaf ⟨22203320538314347062817, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   let q2134 := RankCircuits.Cash.Proof.node q2043 q2133
   have q2135 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q2043 q2133) (@RankCircuits.Cash.Proof.aj ℝ q6 q2011 q2134)
   let q2136 := RankCircuits.Cash.Proof.node q2086 q2035
   have q2137 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q2035 q2086) (@RankCircuits.Cash.Proof.aj ℝ q6 q2013 q2136)
   let q2138 := RankCircuits.Cash.Proof.node q2077 q2046
   let q2139 := RankCircuits.Cash.Proof.node q2013 q2136
   have q2140 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q2046 q2077) q2137 (@RankCircuits.Cash.Proof.aj ℝ q6 q2138 q2139)
   have q2141 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q2011 q2134) (RankCircuits.Cash.Proof.node q2138 q2139)
   have q2142 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2135 q2140 q2141
   have q2143 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2131 q2142 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2145 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1853 (⟨0, 900, 0⟩) (⟨0, 4, 0⟩) (⟨0, 904, 0⟩) rfl
   let q2146 := RankCircuits.Cash.Proof.leaf ⟨0, 904, 0⟩ q1853
   have q2147 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2145 (@RankCircuits.Cash.Proof.aj ℝ q6 q2146 q1926)
   let q2148 := RankCircuits.Cash.Proof.node q2146 q1926
   have q2149 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2147 (@RankCircuits.Cash.Proof.aj ℝ q6 q1931 q2148)
   let q2150 := RankCircuits.Cash.Proof.node q1931 q2148
   have q2151 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2149 (@RankCircuits.Cash.Proof.aj ℝ q6 q2150 q2134)
   let q2152 := RankCircuits.Cash.Proof.node q2150 q2134
   have q2153 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2151 (@RankCircuits.Cash.Proof.aj ℝ q6 q1848 q2152)
   let q2154 := RankCircuits.Cash.Proof.node q1927 q2077
   have q2155 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1927 q2077) (@RankCircuits.Cash.Proof.aj ℝ q6 q2154 q2046)
   let q2156 := RankCircuits.Cash.Proof.node q2154 q2046
   have q2157 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2155 (@RankCircuits.Cash.Proof.aj ℝ q6 q2156 q2139)
   let q2158 := RankCircuits.Cash.Proof.node q2156 q2139
   have q2159 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2157 (@RankCircuits.Cash.Proof.aj ℝ q6 q2158 q1830)
   have q2160 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2153 q2159 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2161 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q756 (⟨14745600, 0, 0⟩) (⟨58982400, 0, 0⟩) (⟨73728000, 0, 0⟩) rfl
   let q2162 := RankCircuits.Cash.Proof.node q1897 q2094
   have q2163 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1897 q2094) (@RankCircuits.Cash.Proof.aj ℝ q6 q2128 q2162)
   let q2164 := RankCircuits.Cash.Proof.node q2128 q2162
   let q2165 := RankCircuits.Cash.Proof.leaf ⟨73728000, 0, 0⟩ q756
   have q2166 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2163 q2161 (@RankCircuits.Cash.Proof.aj ℝ q6 q2164 q2165)
   have q2167 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q2164 q2165) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1848 q2152) (RankCircuits.Cash.Proof.node q2158 q1830))
   have q2168 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2166 q2160 q2167
   have q2170 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1713 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q2171 := @RankCircuits.Cash.Proof.left1 ℝ _ q1704 q1731 q1848 RankCircuits.Cash.Proof.z q1704 q2170 (@RankCircuits.Cash.Proof.azr ℝ q6 q1704)
   let q2172 := RankCircuits.Cash.Proof.node q1476 q1704
   have q2173 := @RankCircuits.Cash.Proof.left1 ℝ _ q1476 q1737 q1848 q1704 q2172 q2171 (@RankCircuits.Cash.Proof.aj ℝ q6 q1476 q1704)
   have q2174 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2173 (@RankCircuits.Cash.Proof.aj ℝ q6 q2172 q1792)
   have q2175 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
     (⟨22203320538314347062817, 0, 17856⟩) (⟨22203320538314347080674, 0, 17856⟩) rfl
   have q2176 := @RankCircuits.Cash.Proof.aj ℝ q6 q2132 (RankCircuits.Cash.Proof.leaf ⟨22203320538314347080674, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q2177 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2175 q2176
   let q2178 := RankCircuits.Cash.Proof.node q2132 (RankCircuits.Cash.Proof.leaf ⟨22203320538314347080674, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q2179 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2177 (@RankCircuits.Cash.Proof.aj ℝ q6 q2043 q2178)
   let q2180 := RankCircuits.Cash.Proof.node q2043 q2178
   have q2181 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2179 (@RankCircuits.Cash.Proof.aj ℝ q6 q2150 q2180)
   have q2182 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2174 q2181 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2183 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1284 (⟨0, 2056, 0⟩) (⟨544, 0, 0⟩) (⟨0, 1512, 0⟩) rfl
   let q2184 := RankCircuits.Cash.Proof.leaf ⟨0, 1512, 0⟩ q1284
   have q2185 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2183 (@RankCircuits.Cash.Proof.aj ℝ q6 q2154 q2184)
   have q2186 := @RankCircuits.Cash.Proof.right0 ℝ _ q2086 q2035 q315 RankCircuits.Cash.Proof.z q2035 q311 (@RankCircuits.Cash.Proof.azl ℝ q6 q2035)
   let q2187 := RankCircuits.Cash.Proof.node q1772 q2013
   have q2188 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1772 q2013) (@RankCircuits.Cash.Proof.aj ℝ q6 q1638 q2187)
   let q2189 := RankCircuits.Cash.Proof.node q1638 q2187
   have q2190 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2188 q2186 (@RankCircuits.Cash.Proof.aj ℝ q6 q2189 q2035)
   let q2191 := RankCircuits.Cash.Proof.node q2154 q2184
   let q2192 := RankCircuits.Cash.Proof.node q2189 q2035
   have q2193 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2185 q2190 (@RankCircuits.Cash.Proof.aj ℝ q6 q2191 q2192)
   let q2194 := RankCircuits.Cash.Proof.node q2191 q2192
   have q2195 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2193 (@RankCircuits.Cash.Proof.aj ℝ q6 q2194 q1830)
   have q2196 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2182 q2195 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q2197 := RankCircuits.Cash.Proof.node q2162 q631
   have q2198 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q631 q2162) (@RankCircuits.Cash.Proof.aj ℝ q6 q2128 q2197)
   let q2199 := RankCircuits.Cash.Proof.node q2165 q1734
   have q2200 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q1734 q2165) (@RankCircuits.Cash.Proof.aj ℝ q6 q1789 q2199)
   let q2201 := RankCircuits.Cash.Proof.node q2128 q2197
   let q2202 := RankCircuits.Cash.Proof.node q1789 q2199
   have q2203 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2198 q2200 (@RankCircuits.Cash.Proof.aj ℝ q6 q2201 q2202)
   have q2204 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q2201 q2202) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q2172 q1792) (RankCircuits.Cash.Proof.node q2150 q2180))
     (RankCircuits.Cash.Proof.node q2194 q1830))
   have q2205 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2203 q2196 q2204
   have q2207 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q510 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2208 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q510 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2209 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q510) q1904 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q510) RankCircuits.Cash.Proof.z q1904 q2208 (@RankCircuits.Cash.Proof.azl ℝ q6 q1904)
   have q2210 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q506 q1906 q789 q2207 q2209
   have q2211 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2208 q1915 q197
   have q2212 := RankCircuits.Cash.L.negD _ _ 4 q2211 (RankCircuits.Cash.L.packD _ _ q2210)
   have q2213 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q510) rfl
   have q2214 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1903) rfl
   let q2215 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1903
   have q2216 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2213 q2214 (@RankCircuits.Cash.Proof.aj ℝ q6 q511 q2215)
   have q2217 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q322 q2216 q2212
   have q2218 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q511 q2215) RankCircuits.Cash.Proof.Kind.eq q2217
   have q2219 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨29491200, 0, 0⟩) (⟨29491200, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q510) rfl
   have q2220 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨29491200, 0, 0⟩) (⟨0, 14745600, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1903) rfl
   let q2221 := RankCircuits.Cash.Proof.leaf ⟨29491200, 0, 0⟩ q510
   let q2222 := RankCircuits.Cash.Proof.leaf ⟨0, 14745600, 0⟩ q1903
   have q2223 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2219 q2220 (@RankCircuits.Cash.Proof.aj ℝ q6 q2221 q2222)
   have q2224 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q107
   have q2225 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1283 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2226 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1283 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q2227 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q107) 1 RankCircuits.Cash.Proof.eps
   let q2228 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2227
   have q2229 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2226 (@RankCircuits.Cash.Proof.azl ℝ q6 q2228)
   have q2230 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1287 q2224 q108 q2225 q2229
   have q2231 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q2227 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2232 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2226 q2231 q197
   have q2233 := RankCircuits.Cash.L.negD _ _ 4 q2232 (RankCircuits.Cash.L.packD _ _ q2230)
   have q2234 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1283) rfl
   have q2235 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q2227) rfl
   have q2236 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2234 q2235 (@RankCircuits.Cash.Proof.aj ℝ _ q1292 _)
   have q2237 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q322 q2236 q2233
   have q2238 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q1292 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2227)) RankCircuits.Cash.Proof.Kind.eq q2237
   have q2239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1283) rfl
   have q2240 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 256, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q2227) rfl
   have q2241 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2239 q2240 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2242 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1234 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2243 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1234 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2244 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1234) q2057 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1234) RankCircuits.Cash.Proof.z q2057 q2243 (@RankCircuits.Cash.Proof.azl ℝ q6 q2057)
   have q2245 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1239 q2059 q795 q2242 q2244
   have q2246 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2243 q2067 q197
   have q2247 := RankCircuits.Cash.L.negD _ _ 4 q2246 (RankCircuits.Cash.L.packD _ _ q2245)
   have q2248 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1234) rfl
   have q2249 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q2056) rfl
   have q2250 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2248 q2249 (@RankCircuits.Cash.Proof.aj ℝ _ q1241 _)
   have q2251 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q322 q2250 q2247
   have q2252 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q1241 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2056)) RankCircuits.Cash.Proof.Kind.eq q2251
   have q2253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨117964800, 0, 0⟩) (⟨117964800, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1234) rfl
   have q2254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨117964800, 0, 0⟩) (⟨0, 58982400, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q2056) rfl
   have q2255 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2253 q2254 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q2257 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q2228 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1402)) q1285
   have q2258 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q2227 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q2259 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1402
   have q2260 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2258 (@RankCircuits.Cash.Proof.azl ℝ q6 q2259)
   have q2261 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2260 q1290 (@RankCircuits.Cash.Proof.azr ℝ q6 q2259)
   have q2262 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q2224 q1289 q1401 q105 (@RankCircuits.Cash.Proof.aj ℝ q6 q2228 q1285) q2261
   have q2263 := @RankCircuits.Cash.L.weaken ℝ _ q104 1 3 rfl (RankCircuits.Cash.L.refute _ _ q160)
   have q2264 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1402 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2265 := @RankCircuits.Cash.Proof.both ℝ _ q2228 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1402) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q2227) q2259 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2231 q2264 q197
   have q2266 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2265 q1297 q197
   have q2268 := fun (q2256 : RankCircuits.Cash.L.D q2257 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2262 q2263 (RankCircuits.Cash.L.negD _ _ _ q2266 q2256)
   have q2269 := @RankCircuits.Cash.L.unpackD ℝ q6 q2257 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2268)
   have q2270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1284) rfl
   have q2271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q2227) rfl
   have q2272 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1402) rfl
   let q2273 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q2227
   let q2274 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q1402
   have q2275 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2271 q2272 (@RankCircuits.Cash.Proof.aj ℝ q6 q2273 q2274)
   let q2276 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q1284
   have q2277 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q2273 q2274) q2276
   have q2278 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2275 q2270 q2277
   let q2279 := RankCircuits.Cash.Proof.leaf ⟨0, 58982400, 0⟩ q2056
   let q2280 := RankCircuits.Cash.Proof.node q2279 q2274
   have q2281 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q2279 q2274) (@RankCircuits.Cash.Proof.aj ℝ q6 q2273 q2280)
   let q2282 := RankCircuits.Cash.Proof.node q2273 q2280
   have q2283 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2281 (@RankCircuits.Cash.Proof.aj ℝ q6 q2282 q2276)
   let q2284 := RankCircuits.Cash.Proof.leaf ⟨117964800, 0, 0⟩ q1234
   have q2285 := @RankCircuits.Cash.Proof.aj ℝ q6 q2284 (RankCircuits.Cash.Proof.node q2282 q2276)
   have q2286 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2283 q2285
   have q2287 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2252 q2255) (RankCircuits.Cash.Proof.heqMul _ _ _ q2269 q2278) q2286
   let q2288 := RankCircuits.Cash.Proof.leaf ⟨0, 256, 0⟩ q1283
   have q2289 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q2227 (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) rfl
   have q2290 := @RankCircuits.Cash.Proof.right0 ℝ _ q2273 q2280 (RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q2227) RankCircuits.Cash.Proof.z q2280 q2289 (@RankCircuits.Cash.Proof.azl ℝ q6 q2280)
   have q2291 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2290 (@RankCircuits.Cash.Proof.aj ℝ q6 q2280 q2276)
   let q2292 := RankCircuits.Cash.Proof.node q2284 q2288
   have q2293 := @RankCircuits.Cash.Proof.aj ℝ q6 q2292 (RankCircuits.Cash.Proof.node q2280 q2276)
   have q2294 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q2288 q2284) q2291 q2293
   have q2295 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2238 q2241) q2287 q2294
   have q2296 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2218 q2223) q2295 (@RankCircuits.Cash.Proof.both ℝ _ q2221 q2222 q2292 _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q2221 q2292) (@RankCircuits.Cash.Proof.right0 ℝ _ q2280 q2276 q2222 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2222 q2280) (@RankCircuits.Cash.Proof.aj ℝ _ _ q2276)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q2297 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q3))
   have q2298 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ q1417 _ (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q1986 _ q1885 q2000)
     (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q1285 q1417 q1288 q1297) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1417)) q2297
   have q2299 := RankCircuits.Cash.L.negD _ _ 4 (@RankCircuits.Cash.Proof.both ℝ _ _ q1417 q1986 q1285 _ _ _ q1889 q1290 q197) (RankCircuits.Cash.L.packD _ _ q2298)
   have q2300 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q1986 q1285) RankCircuits.Cash.Proof.Kind.eq q2299
   have q2301 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1853) rfl
   have q2302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1284) rfl
   let q2303 := RankCircuits.Cash.Proof.leaf ⟨1000, 0, 0⟩ q1853
   have q2304 := @RankCircuits.Cash.Proof.aj ℝ q6 q2303 (RankCircuits.Cash.Proof.leaf ⟨1000, 0, 0⟩ q1284)
   have q2305 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2301 q2302 q2304
   have q2306 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1284 (⟨0, 128, 0⟩) (⟨1000, 0, 0⟩) (⟨872, 0, 0⟩) rfl
   let q2307 := RankCircuits.Cash.Proof.node q2222 q2280
   let q2308 := RankCircuits.Cash.Proof.leaf ⟨872, 0, 0⟩ q1284
   have q2309 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2306 (@RankCircuits.Cash.Proof.aj ℝ q6 q2307 q2308)
   let q2310 := RankCircuits.Cash.Proof.node q2307 q2308
   have q2311 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2309 (@RankCircuits.Cash.Proof.aj ℝ q6 q2303 q2310)
   have q2312 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q2221 q2292) (RankCircuits.Cash.Proof.node q2303 q2310)
   have q2313 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2311 q2312
   have q2314 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q2296 (RankCircuits.Cash.Proof.heqMul _ _ _ q2300 q2305) q2313
   let q2316 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1656) 1 RankCircuits.Cash.Proof.eps
   let q2317 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2316
   let q2318 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1285 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1627)) q2317
   have q2319 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q1656
   have q2320 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q2316 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q2321 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1627
   have q2322 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1290 (@RankCircuits.Cash.Proof.azl ℝ q6 q2321)
   have q2323 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2322 q2320 (@RankCircuits.Cash.Proof.azr ℝ q6 q2321)
   have q2324 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q2319 q1289 q1624 q331 (@RankCircuits.Cash.Proof.ajs ℝ q6 q2317 q1285) q2323
   have q2325 := @RankCircuits.Cash.L.weaken ℝ _ q1623 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1668)
   have q2326 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q2316 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2327 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1627 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2328 := @RankCircuits.Cash.Proof.both ℝ _ q1285 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1627) q1417 q2321 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1297 q2327 q197
   have q2329 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2328 q2326 q197
   have q2331 := fun (q2315 : RankCircuits.Cash.L.D q2318 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2324 q2325 (RankCircuits.Cash.L.negD _ _ _ q2329 q2315)
   have q2332 := @RankCircuits.Cash.L.unpackD ℝ q6 q2318 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2331)
   have q2333 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (⟨256, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q2316) rfl
   have q2334 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (⟨256, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1284) rfl
   have q2335 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1627) rfl
   let q2336 := RankCircuits.Cash.Proof.leaf ⟨0, 256, 0⟩ q1627
   have q2337 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2334 q2335 (@RankCircuits.Cash.Proof.aj ℝ q6 q1514 q2336)
   let q2338 := RankCircuits.Cash.Proof.leaf ⟨256, 0, 0⟩ q2316
   have q2339 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1514 q2336) q2338
   have q2340 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2337 q2333 q2339
   have q2341 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q239
   have q2342 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1853 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2343 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1853 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q2344 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q239) 1 RankCircuits.Cash.Proof.eps
   let q2345 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2344
   have q2346 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2343 (@RankCircuits.Cash.Proof.azl ℝ q6 q2345)
   have q2347 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1886 q2341 q240 q2342 q2346
   have q2348 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q2344 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2349 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2343 q2348 q197
   have q2350 := RankCircuits.Cash.L.negD _ _ 4 q2349 (RankCircuits.Cash.L.packD _ _ q2347)
   have q2351 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1853) rfl
   have q2352 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q2344) rfl
   have q2353 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2351 q2352 (@RankCircuits.Cash.Proof.aj ℝ _ q1986 _)
   have q2354 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q322 q2353 q2350
   have q2355 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q1986 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2344)) RankCircuits.Cash.Proof.Kind.eq q2354
   have q2356 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1853) rfl
   have q2357 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q2344) rfl
   have q2358 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2356 q2357 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q2359 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q2344
   let q2360 := RankCircuits.Cash.Proof.node q2336 q2359
   have q2361 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q2336 q2359) (@RankCircuits.Cash.Proof.aj ℝ q6 q1514 q2360)
   let q2362 := RankCircuits.Cash.Proof.node q1514 q2360
   have q2363 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2361 (@RankCircuits.Cash.Proof.aj ℝ q6 q2362 q2338)
   let q2364 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q1853
   have q2365 := @RankCircuits.Cash.Proof.aj ℝ q6 q2364 (RankCircuits.Cash.Proof.node q2362 q2338)
   have q2366 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2363 q2365
   have q2367 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2332 q2340) (RankCircuits.Cash.Proof.heqMul _ _ _ q2355 q2358) q2366
   have q2368 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q430 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2369 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q430 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2370 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q430) q1989 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q430) RankCircuits.Cash.Proof.z q1989 q2369 (@RankCircuits.Cash.Proof.azl ℝ q6 q1989)
   have q2371 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q426 q1991 q228 q2368 q2370
   have q2372 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2369 q1999 q197
   have q2373 := RankCircuits.Cash.L.negD _ _ 4 q2372 (RankCircuits.Cash.L.packD _ _ q2371)
   have q2374 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q430) rfl
   have q2375 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1988) rfl
   let q2376 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1988
   have q2377 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2374 q2375 (@RankCircuits.Cash.Proof.aj ℝ q6 q431 q2376)
   have q2378 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q322 q2377 q2373
   have q2379 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q431 q2376) RankCircuits.Cash.Proof.Kind.eq q2378
   have q2380 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q430) rfl
   have q2381 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1988) rfl
   let q2382 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q430
   let q2383 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q1988
   have q2384 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2380 q2381 (@RankCircuits.Cash.Proof.aj ℝ q6 q2382 q2383)
   let q2385 := RankCircuits.Cash.Proof.node q2360 q2383
   have q2386 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q2360 q2383) (@RankCircuits.Cash.Proof.aj ℝ q6 q1514 q2385)
   let q2387 := RankCircuits.Cash.Proof.node q1514 q2385
   have q2388 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2386 (@RankCircuits.Cash.Proof.aj ℝ q6 q2387 q2338)
   let q2389 := RankCircuits.Cash.Proof.node q2387 q2338
   have q2390 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2388 (@RankCircuits.Cash.Proof.aj ℝ q6 q2364 q2389)
   have q2391 := @RankCircuits.Cash.Proof.aj ℝ q6 q2382 (RankCircuits.Cash.Proof.node q2364 q2389)
   have q2392 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2390 q2391
   have q2393 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q2367 (RankCircuits.Cash.Proof.heqMul _ _ _ q2379 q2384) q2392
   have q2396 := fun (q2394 : RankCircuits.Cash.L.D q280 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q271 q215 q273 q278 _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q256) (@RankCircuits.Cash.L.topD ℝ q6 q214) q270 q2394 rfl
   have q2397 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q276 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2398 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2397 q275 q197
   have q2399 := RankCircuits.Cash.L.negD _ _ _ q2398 (RankCircuits.Cash.L.refute _ _ q2396)
   let q2400 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q276
   have q2401 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q2400 q2083) RankCircuits.Cash.Proof.Kind.ge q2399
   have q2402 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1457 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2403 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1457 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2404 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1457) q2023 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1457) RankCircuits.Cash.Proof.z q2023 q2403 (@RankCircuits.Cash.Proof.azl ℝ q6 q2023)
   have q2405 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1460 q2021 q323 q2402 q2404
   have q2406 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q2019 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2407 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2403 q2406 q197
   have q2408 := RankCircuits.Cash.L.negD _ _ 4 q2407 (RankCircuits.Cash.L.packD _ _ q2405)
   have q2409 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1457) rfl
   have q2410 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q2019) rfl
   let q2411 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2019
   have q2412 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2409 q2410 (@RankCircuits.Cash.Proof.aj ℝ q6 q1458 q2411)
   have q2413 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q322 q2412 q2408
   have q2414 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q1458 q2411) RankCircuits.Cash.Proof.Kind.eq q2413
   have q2415 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1457) rfl
   have q2416 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1024, 0, 0⟩) (⟨0, 512, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q2019) rfl
   let q2417 := RankCircuits.Cash.Proof.leaf ⟨1024, 0, 0⟩ q1457
   let q2418 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 0⟩ q2019
   have q2419 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2415 q2416 (@RankCircuits.Cash.Proof.aj ℝ q6 q2417 q2418)
   have q2420 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q2401 (RankCircuits.Cash.Proof.heqMul _ _ _ q2414 q2419) (@RankCircuits.Cash.Proof.both ℝ _ q2400 q2083 q2417 q2418 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2400 q2417)
     (@RankCircuits.Cash.Proof.aj ℝ _ q2083 q2418) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q2421 := RankCircuits.Cash.Proof.node q2385 q2418
   have q2422 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q2385 q2418) (@RankCircuits.Cash.Proof.aj ℝ q6 q1514 q2421)
   let q2423 := RankCircuits.Cash.Proof.node q1514 q2421
   have q2424 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2422 (@RankCircuits.Cash.Proof.aj ℝ q6 q2423 q2338)
   let q2425 := RankCircuits.Cash.Proof.node q2364 q2083
   let q2426 := RankCircuits.Cash.Proof.node q2423 q2338
   have q2427 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q2364 q2083) q2424 (@RankCircuits.Cash.Proof.aj ℝ q6 q2425 q2426)
   let q2428 := RankCircuits.Cash.Proof.node q2400 q2382
   have q2429 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q2382 q2400) (@RankCircuits.Cash.Proof.aj ℝ q6 q2428 q2417)
   have q2430 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q2428 q2417) (RankCircuits.Cash.Proof.node q2425 q2426)
   have q2431 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2429 q2427 q2430
   have q2432 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q2393 q2420 q2431
   have q2433 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1284 (⟨872, 0, 0⟩) (⟨256, 0, 0⟩) (⟨1128, 0, 0⟩) rfl
   let q2434 := RankCircuits.Cash.Proof.leaf ⟨1128, 0, 0⟩ q1284
   have q2435 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2433 (@RankCircuits.Cash.Proof.aj ℝ q6 q2307 q2434)
   let q2436 := RankCircuits.Cash.Proof.node q2307 q2434
   have q2437 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2435 (@RankCircuits.Cash.Proof.aj ℝ q6 q2436 q2421)
   let q2438 := RankCircuits.Cash.Proof.node q2436 q2421
   have q2439 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2437 (@RankCircuits.Cash.Proof.aj ℝ q6 q2438 q2338)
   have q2440 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1853 (⟨1000, 0, 0⟩) (⟨0, 64, 0⟩) (⟨936, 0, 0⟩) rfl
   have q2441 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2440 (@RankCircuits.Cash.Proof.aj ℝ _ _ q2083)
   let q2442 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨936, 0, 0⟩ q1853) q2083
   let q2443 := RankCircuits.Cash.Proof.node q2438 q2338
   have q2444 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2441 q2439 (@RankCircuits.Cash.Proof.aj ℝ q6 q2442 q2443)
   let q2445 := RankCircuits.Cash.Proof.node q2428 q2221
   let q2446 := RankCircuits.Cash.Proof.node q2292 q2417
   have q2447 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q2221 q2428) (@RankCircuits.Cash.Proof.aj ℝ q6 q2292 q2417) (@RankCircuits.Cash.Proof.aj ℝ q6 q2445 q2446)
   have q2448 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q2445 q2446) (RankCircuits.Cash.Proof.node q2442 q2443)
   have q2449 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2447 q2444 q2448
   have q2450 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q2314 q2432 q2449
   let q2452 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q27
   let q2453 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q2452
   have q2454 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2455 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2454 (@RankCircuits.Cash.Proof.azl ℝ q6 q28)
   let q2457 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q38) 1 RankCircuits.Cash.Proof.eps
   let q2458 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2457
   let q2459 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q41) 1 RankCircuits.Cash.Proof.eps
   let q2460 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q2458 q757) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2459)
   have q2461 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q41
   have q2462 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q38
   let q2463 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2459
   have q2464 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q768 (@RankCircuits.Cash.Proof.azr ℝ q6 q2458)
   have q2465 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q2459 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2466 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q2458 q757) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2459) q767 q2463 q2458 RankCircuits.Cash.Proof.z q2458 q2464 q2465
     (@RankCircuits.Cash.Proof.azr ℝ q6 q2458)
   have q2467 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q2461 q762 q2462 q39 (@RankCircuits.Cash.Proof.ajs ℝ q6 q2463 q767) q2466
   have q2468 := @RankCircuits.Cash.L.weaken ℝ _ q38 1 3 rfl (RankCircuits.Cash.L.refute _ _ q53)
   have q2470 := fun (q2456 : RankCircuits.Cash.L.D q2460 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2467 q2468 q2456
   have q2471 := @RankCircuits.Cash.L.unpackD ℝ q6 q2460 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2470)
   have q2472 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q2459) (@Eq.refl Bool true)
   have q2473 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q2457) (@Eq.refl Bool true)
   have q2474 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q756) rfl
   let q2475 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2457
   let q2476 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q756
   have q2477 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2473 q2474 (@RankCircuits.Cash.Proof.aj ℝ q6 q2475 q2476)
   let q2478 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q2459
   have q2479 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q2475 q2476) q2478
   have q2480 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2477 q2472 q2479
   have q2481 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨427504694996232486039, 0, 44642499999⟩) rfl
   have q2482 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨427504694996232486039, 0, 44642499999⟩) (⟨427504694996232486039, 0, 44642499999⟩) q35 rfl
   have q2483 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨427504694996232486039, 0, 44642499999⟩) (⟨0, 246703558011240, 17856⟩) q385 rfl
   have q2484 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2482 q2483 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2485 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q389 q2481 q2484
   have q2486 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps) q2475
   let q2487 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps) q2475
   have q2488 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2486 (@RankCircuits.Cash.Proof.aj ℝ q6 q2487 q2476)
   have q2489 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 246703558011240, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q2478
   let q2490 := RankCircuits.Cash.Proof.node q2478 (RankCircuits.Cash.Proof.leaf ⟨0, 246703558011240, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q2491 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q2487 q2476) q2490
   have q2492 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2488 q2489 q2491
   have q2493 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q2485 (RankCircuits.Cash.Proof.heqMul _ _ _ q2471 q2480) q2492
   have q2494 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q2457 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2495 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q2457 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q2496 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q28) 1 RankCircuits.Cash.Proof.eps
   have q2497 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2496)
   have q2498 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2495 q2497
   have q2499 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2462 q30 q36 q2494 q2498
   have q2500 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q2496 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q2501 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2496
   have q2502 := @RankCircuits.Cash.Proof.both ℝ _ q2475 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2496) (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ q2457) q2501 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2495 q2500 q197
   have q2503 := RankCircuits.Cash.L.negD _ _ 4 q2502 (RankCircuits.Cash.L.packD _ _ q2499)
   have q2504 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q2457) rfl
   have q2505 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q2496) (@Eq.refl Bool true)
   let q2506 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2496
   have q2507 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2504 q2505 (@RankCircuits.Cash.Proof.aj ℝ q6 q2458 q2506)
   have q2508 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q322 q2507 q2503
   have q2509 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q2458 q2506) RankCircuits.Cash.Proof.Kind.eq q2508
   have q2510 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q2457) rfl
   have q2511 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q2496) rfl
   have q2512 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q2457) q2501
   have q2513 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2510 q2511 q2512
   have q2514 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps)
   have q2515 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2495 q2514
   have q2516 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps) q2501
   have q2517 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2515 q2516
   let q2518 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps) q2501
   have q2519 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2517 (@RankCircuits.Cash.Proof.aj ℝ q6 q2518 q2476)
   have q2520 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q2518 q2476) q2490
   have q2521 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2519 q2520
   have q2522 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q2493 (RankCircuits.Cash.Proof.heqMul _ _ _ q2509 q2513) q2521
   have q2523 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨10, 0, 0⟩) rfl
   have q2524 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨10, 0, 0⟩) (⟨0, 60, 0⟩) q385 rfl
   have q2525 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q756) rfl
   have q2526 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) q968 rfl
   let q2527 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q756
   have q2528 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q2527
   have q2529 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2526 q2525 q2528
   have q2530 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q2527) (RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q2531 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2529 q2524 q2530
   have q2532 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1037 q2523 q2531
   have q2533 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨10, 0, 0⟩) (⟨0, 2487760, 17856⟩) q385 rfl
   have q2534 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) q968 rfl
   have q2535 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 2487760, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q2536 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2534 q2533 q2535
   have q2537 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q973 q2523 q2536
   have q2538 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 2487760, 17856⟩)
     (⟨0, 60, 0⟩) (⟨0, 3559180, 17856⟩) rfl
   have q2539 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q2540 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2539 (@RankCircuits.Cash.Proof.azl ℝ q6 q2527)
   have q2541 := @RankCircuits.Cash.Proof.aj ℝ q6 q2527 (RankCircuits.Cash.Proof.leaf ⟨0, 3559180, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q2542 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2540 q2538 q2541
   have q2543 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q2537 q2532 q2542
   have q2544 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q756 (⟨2, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 8, 0⟩) rfl
   let q2545 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q756
   have q2546 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2544 (@RankCircuits.Cash.Proof.aj ℝ q6 q2518 q2545)
   have q2547 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 246703558011240, 17856⟩)
     (⟨0, 3559180, 17856⟩) (⟨0, 246703561570420, 17856⟩) rfl
   have q2548 := @RankCircuits.Cash.Proof.aj ℝ q6 q2478 (RankCircuits.Cash.Proof.leaf ⟨0, 246703561570420, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q2549 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2547 q2548
   have q2550 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q2518 q2545) (RankCircuits.Cash.Proof.node q2478 (RankCircuits.Cash.Proof.leaf ⟨0, 246703561570420, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have q2551 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2546 q2549 q2550
   have q2552 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q2522 q2543 q2551
   have q2553 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q933 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2554 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q933 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2555 := @RankCircuits.Cash.Proof.left1 ℝ _ q2463 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q933) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q933) RankCircuits.Cash.Proof.z q2463 q2554 (@RankCircuits.Cash.Proof.azr ℝ q6 q2463)
   have q2556 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q935 q2461 q42 q2553 q2555
   have q2557 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q2556)
   have q2558 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q2459) rfl
   have q2559 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q933) rfl
   let q2560 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2459
   let q2561 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q933
   have q2562 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2558 q2559 (@RankCircuits.Cash.Proof.aj ℝ q6 q2560 q2561)
   have q2563 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨427504694996232486039, 0, 44642499999⟩) (⟨0, 427504694996232486039, 44642499999⟩) q35 rfl
   have q2564 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨427504694996232486039, 0, 44642499999⟩) (⟨246703561570420, 0, 17856⟩) q385 rfl
   have q2565 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2563 q2564 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2566 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q2118 q2481 q2565
   have q2567 := @RankCircuits.Cash.Proof.aj ℝ q6 q2560 (RankCircuits.Cash.Proof.leaf ⟨246703561570420, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   let q2568 := RankCircuits.Cash.Proof.node q2560 (RankCircuits.Cash.Proof.leaf ⟨246703561570420, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q2569 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2567 (@RankCircuits.Cash.Proof.aj ℝ q6 q2568 q2561)
   have q2570 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 44642499999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q2568 q2561)
   have q2571 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2569 q2570
   have q2572 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2557 q2562) q2566 q2571
   have q2573 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q756 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2574 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q756 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2575 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q756) q937 q2476 RankCircuits.Cash.Proof.z q937 q2574 (@RankCircuits.Cash.Proof.azl ℝ q6 q937)
   have q2576 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q762 q935 q45 q2573 q2575
   have q2577 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q933 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2578 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2574 q2577 q197
   have q2579 := RankCircuits.Cash.L.negD _ _ 4 q2578 (RankCircuits.Cash.L.packD _ _ q2576)
   have q2580 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q756) rfl
   have q2581 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q933) rfl
   have q2582 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2580 q2581 (@RankCircuits.Cash.Proof.aj ℝ _ q767 _)
   have q2583 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q322 q2582 q2579
   have q2584 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q767 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q933)) RankCircuits.Cash.Proof.Kind.eq q2583
   have q2585 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q756) rfl
   have q2586 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q933) rfl
   have q2587 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2585 q2586 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2588 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q2572 (RankCircuits.Cash.Proof.heqMul _ _ _ q2584 q2587) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ q2568 _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     (@RankCircuits.Cash.Proof.left1 ℝ _ q2568 q2561 _ _ q2568 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q933 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q2568)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q2568))
   have q2589 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q756 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
   have q2590 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨427504694996232486039, 0, 44642499999⟩) (⟨0, 427504694996232486039, 44642499999⟩) rfl
   have q2591 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps) q2501 (RankCircuits.Cash.Proof.leaf
     ⟨0, 427504694996232486039, 44642499999⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q2501 q2590 (@RankCircuits.Cash.Proof.azl ℝ q6 q2501)
   have q2592 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2591 q2589 (@RankCircuits.Cash.Proof.azr ℝ q6 q2501)
   have q2593 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q2459 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q2594 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 246703561570420, 17856⟩)
     (⟨246703561570420, 0, 17856⟩) rfl
   have q2595 := @RankCircuits.Cash.Proof.both ℝ _ q2478 (RankCircuits.Cash.Proof.leaf ⟨0, 246703561570420, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q2560 (RankCircuits.Cash.Proof.leaf ⟨246703561570420, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2593 q2594 q197
   have q2596 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2592 q2595 (@RankCircuits.Cash.Proof.azr ℝ q6 q2501)
   have q2597 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q2552 q2588 q2596
   have q2598 := RankCircuits.Cash.L.packD _ RankCircuits.Cash.Proof.Kind.gt q2597
   have q2599 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q2496 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2601 := fun (q2451 : RankCircuits.Cash.L.D q2453 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q30 q31 q2455 (@RankCircuits.Cash.Proof.azr ℝ _ _) _ 1 5 2 (@RankCircuits.Cash.L.topD ℝ q6 q28)
     (RankCircuits.Cash.L.packD _ _ q56) (@RankCircuits.Cash.L.negD ℝ _ q2453 _ 6 (@RankCircuits.Cash.Proof.both ℝ _ _ q2452 _ q28 _ _ _ q32 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q27 _ _ (@Eq.refl Bool true)) q197) q2451)
     (RankCircuits.Cash.L.negD _ _ 1 q2599 q2598) rfl
   have q2602 := @RankCircuits.Cash.L.unpackD ℝ q6 q2453 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q2601)
   let q2604 := RankCircuits.Cash.Proof.node q1631 (RankCircuits.Cash.Proof.node q1285 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1820))
   have q2605 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1630 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2606 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1820)
   have q2607 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1290 q2606
   have q2608 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2605 q2607 q2606
   have q2609 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1626 q1289 q1819 q335 (@RankCircuits.Cash.Proof.aj ℝ q6 q1631 q1285) q2608
   have q2610 := @RankCircuits.Cash.L.weaken ℝ _ q1652 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1672)
   have q2611 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1630 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2612 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1820 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2613 := @RankCircuits.Cash.Proof.both ℝ _ q1285 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1820) q1417 (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ q1820) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1297 q2612 q197
   have q2614 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2611 q2613 q197
   have q2616 := fun (q2603 : RankCircuits.Cash.L.D q2604 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2609 q2610 (RankCircuits.Cash.L.negD _ _ _ q2614 q2603)
   have q2617 := @RankCircuits.Cash.L.unpackD ℝ q6 q2604 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2616)
   have q2618 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1630) rfl
   have q2619 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1284) rfl
   have q2620 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1820) rfl
   let q2621 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q1284
   let q2622 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q1820
   have q2623 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2619 q2620 (@RankCircuits.Cash.Proof.aj ℝ q6 q2621 q2622)
   let q2624 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q1630
   have q2625 := @RankCircuits.Cash.Proof.aj ℝ q6 q2624 (RankCircuits.Cash.Proof.node q2621 q2622)
   have q2626 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2618 q2623 q2625
   have q2627 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1445 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2628 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1445 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2629 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1445) q1421 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1445) RankCircuits.Cash.Proof.z q1421 q2628 (@RankCircuits.Cash.Proof.azl ℝ q6 q1421)
   have q2630 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1441 q1420 q120 q2627 q2629
   have q2631 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1418 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2632 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2628 q2631 q197
   have q2633 := RankCircuits.Cash.L.negD _ _ 4 q2632 (RankCircuits.Cash.L.packD _ _ q2630)
   have q2634 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1445) rfl
   have q2635 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1418) rfl
   let q2636 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1418
   have q2637 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2634 q2635 (@RankCircuits.Cash.Proof.aj ℝ q6 q1446 q2636)
   have q2638 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q322 q2637 q2633
   have q2639 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q1446 q2636) RankCircuits.Cash.Proof.Kind.eq q2638
   have q2640 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1445) rfl
   have q2641 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1024, 0⟩) (⟨512, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1418) rfl
   let q2642 := RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ q1445
   let q2643 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 0⟩ q1418
   have q2644 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2640 q2641 (@RankCircuits.Cash.Proof.aj ℝ q6 q2642 q2643)
   let q2645 := RankCircuits.Cash.Proof.node q2622 q2643
   have q2646 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q2622 q2643) (@RankCircuits.Cash.Proof.aj ℝ q6 q2621 q2645)
   let q2647 := RankCircuits.Cash.Proof.node q2621 q2645
   have q2648 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2646 (@RankCircuits.Cash.Proof.aj ℝ q6 q2624 q2647)
   have q2649 := @RankCircuits.Cash.Proof.aj ℝ q6 q2642 (RankCircuits.Cash.Proof.node q2624 q2647)
   have q2650 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2648 q2649
   have q2651 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2617 q2626) (RankCircuits.Cash.Proof.heqMul _ _ _ q2639 q2644) q2650
   let q2652 := RankCircuits.Cash.Proof.leaf ⟨471859200, 0, 0⟩ q756
   let q2653 := RankCircuits.Cash.Proof.leaf ⟨0, 235929600, 0⟩ q933
   let q2654 := RankCircuits.Cash.Proof.node q2653 q2645
   have q2655 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q2653 q2645) (@RankCircuits.Cash.Proof.aj ℝ q6 q2621 q2654)
   let q2656 := RankCircuits.Cash.Proof.node q2621 q2654
   have q2657 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2655 (@RankCircuits.Cash.Proof.aj ℝ q6 q2624 q2656)
   let q2658 := RankCircuits.Cash.Proof.node q2624 q2656
   have q2659 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q2652 q2642) q2658
   have q2660 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q2652 q2642) q2657 q2659
   have q2661 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨471859200, 0, 0⟩) (⟨471859200, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q756) rfl
   have q2662 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨471859200, 0, 0⟩) (⟨0, 235929600, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q933) rfl
   have q2663 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2661 q2662 (@RankCircuits.Cash.Proof.aj ℝ q6 q2652 q2653)
   have q2664 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2584 q2663) q2651 q2660
   let q2665 := RankCircuits.Cash.Proof.node q2452 q2642
   have q2666 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q2452 q2642) (@RankCircuits.Cash.Proof.aj ℝ q6 q2652 q2665)
   let q2667 := RankCircuits.Cash.Proof.node q2652 q2665
   have q2668 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q2667
   have q2669 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2666 q2668
   have q2670 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q2667) q2658
   have q2671 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2669 q2670
   have q2672 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ q2602 q2664 q2671
   let q2674 := RankCircuits.Cash.Proof.node q1986 (RankCircuits.Cash.Proof.node q2345 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q666))
   have q2675 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q2344 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2676 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q666)
   have q2677 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2675 q2676
   have q2678 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1889 q2677 q2676
   have q2679 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q2341 q1886 q665 q237 (@RankCircuits.Cash.Proof.ajs ℝ q6 q2345 q1986) q2678
   have q2680 := @RankCircuits.Cash.L.weaken ℝ _ q236 1 3 rfl (RankCircuits.Cash.L.refute _ _ q244)
   have q2681 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q666 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2682 := @RankCircuits.Cash.Proof.both ℝ _ q2345 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q666) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2344) (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ q666) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2348 q2681 q197
   have q2683 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2000 q2682 q197
   have q2685 := fun (q2673 : RankCircuits.Cash.L.D q2674 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2679 q2680 (RankCircuits.Cash.L.negD _ _ _ q2683 q2673)
   have q2686 := @RankCircuits.Cash.L.unpackD ℝ q6 q2674 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2685)
   have q2687 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1853) rfl
   have q2688 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q2344) rfl
   have q2689 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q666) rfl
   let q2690 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q2344
   let q2691 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q666
   have q2692 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2688 q2689 (@RankCircuits.Cash.Proof.aj ℝ q6 q2690 q2691)
   let q2693 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q1853
   have q2694 := @RankCircuits.Cash.Proof.aj ℝ q6 q2693 (RankCircuits.Cash.Proof.node q2690 q2691)
   have q2695 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2687 q2692 q2694
   have q2696 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q2017 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2697 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q2017 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2698 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2017) q2317 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q2017) RankCircuits.Cash.Proof.z q2317 q2697 (@RankCircuits.Cash.Proof.azl ℝ q6 q2317)
   have q2699 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2022 q2319 q329 q2696 q2698
   have q2700 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2697 q2326 q197
   have q2701 := RankCircuits.Cash.L.negD _ _ 4 q2700 (RankCircuits.Cash.L.packD _ _ q2699)
   have q2702 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q2017) rfl
   have q2703 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q2316) rfl
   let q2704 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2316
   have q2705 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2702 q2703 (@RankCircuits.Cash.Proof.aj ℝ q6 q2018 q2704)
   have q2706 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q322 q2705 q2701
   have q2707 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q2018 q2704) RankCircuits.Cash.Proof.Kind.eq q2706
   have q2708 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q2017) rfl
   have q2709 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨512, 0, 0⟩) (⟨0, 256, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q2316) rfl
   let q2710 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 0⟩ q2017
   let q2711 := RankCircuits.Cash.Proof.leaf ⟨0, 256, 0⟩ q2316
   have q2712 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2708 q2709 (@RankCircuits.Cash.Proof.aj ℝ q6 q2710 q2711)
   have q2713 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1987 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2714 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1987 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2715 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q415)
   have q2716 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2714 q2715
   have q2717 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1992 q414 q222 q2713 q2716
   have q2718 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q415 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2719 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1987) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q415) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1987) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q415) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2714 q2718 q197
   have q2720 := RankCircuits.Cash.L.negD _ _ 4 q2719 (RankCircuits.Cash.L.packD _ _ q2717)
   have q2721 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1987) rfl
   have q2722 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q415) (@Eq.refl Bool true)
   let q2723 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q415
   have q2724 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2721 q2722 (@RankCircuits.Cash.Proof.aj ℝ q6 q1994 q2723)
   have q2725 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q322 q2724 q2720
   have q2726 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q1994 q2723) RankCircuits.Cash.Proof.Kind.eq q2725
   have q2727 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1987) rfl
   have q2728 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q415) rfl
   let q2729 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q1987
   have q2730 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2727 q2728 (@RankCircuits.Cash.Proof.aj ℝ q6 q2729 q419)
   have q2731 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2707 q2712) (RankCircuits.Cash.Proof.heqMul _ _ _ q2726 q2730) (@RankCircuits.Cash.Proof.both ℝ _ q2710 q2711 q2729 q419 _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q2710 q2729) (@RankCircuits.Cash.Proof.aj ℝ _ q2711 q419) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q2732 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2686 q2695) q2731 (@RankCircuits.Cash.Proof.both ℝ _ q2693 _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2693 _)
     (@RankCircuits.Cash.Proof.left1 ℝ _ q2690 q2691 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2691 _) (@RankCircuits.Cash.Proof.aj ℝ _ q2690 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q2733 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q578 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2734 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q578 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2735 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q918)
   have q2736 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2734 q2735
   have q2737 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q574 q917 q350 q2733 q2736
   have q2738 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q918 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2739 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q578) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q918) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q578) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q918) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2734 q2738 q197
   have q2740 := RankCircuits.Cash.L.negD _ _ 4 q2739 (RankCircuits.Cash.L.packD _ _ q2737)
   have q2741 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q578) rfl
   have q2742 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q918) rfl
   let q2743 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q918
   have q2744 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2741 q2742 (@RankCircuits.Cash.Proof.aj ℝ q6 q579 q2743)
   have q2745 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q322 q2744 q2740
   have q2746 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q579 q2743) RankCircuits.Cash.Proof.Kind.eq q2745
   have q2747 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q578) rfl
   have q2748 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q918) rfl
   let q2749 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q578
   let q2750 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q918
   have q2751 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2747 q2748 (@RankCircuits.Cash.Proof.aj ℝ q6 q2749 q2750)
   have q2752 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q404 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2753 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q404 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2754 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q404) q766 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q404) RankCircuits.Cash.Proof.z q766 q2753 (@RankCircuits.Cash.Proof.azl ℝ q6 q766)
   have q2755 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q400 q761 q776 q2752 q2754
   have q2756 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q759 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2757 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2753 q2756 q197
   have q2758 := RankCircuits.Cash.L.negD _ _ 4 q2757 (RankCircuits.Cash.L.packD _ _ q2755)
   have q2759 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q404) rfl
   have q2760 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q759) rfl
   let q2761 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q759
   have q2762 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2759 q2760 (@RankCircuits.Cash.Proof.aj ℝ q6 q405 q2761)
   have q2763 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q322 q2762 q2758
   have q2764 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q405 q2761) RankCircuits.Cash.Proof.Kind.eq q2763
   have q2765 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨921600, 0, 0⟩) (⟨921600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q404) rfl
   have q2766 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨921600, 0, 0⟩) (⟨0, 460800, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q759) rfl
   let q2767 := RankCircuits.Cash.Proof.leaf ⟨921600, 0, 0⟩ q404
   let q2768 := RankCircuits.Cash.Proof.leaf ⟨0, 460800, 0⟩ q759
   have q2769 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2765 q2766 (@RankCircuits.Cash.Proof.aj ℝ q6 q2767 q2768)
   have q2770 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1902 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2771 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1902 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2772 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q684)
   have q2773 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2771 q2772
   have q2774 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1907 q681 q783 q2770 q2773
   have q2775 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q684 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2776 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1902) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q684) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1902) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q684) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2771 q2775 q197
   have q2777 := RankCircuits.Cash.L.negD _ _ 4 q2776 (RankCircuits.Cash.L.packD _ _ q2774)
   have q2778 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1902) rfl
   have q2779 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q684) rfl
   let q2780 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q684
   have q2781 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2778 q2779 (@RankCircuits.Cash.Proof.aj ℝ q6 q1909 q2780)
   have q2782 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q322 q2781 q2777
   have q2783 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q1909 q2780) RankCircuits.Cash.Proof.Kind.eq q2782
   have q2784 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨14745600, 0, 0⟩) (⟨14745600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1902) rfl
   have q2785 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨14745600, 0, 0⟩) (⟨0, 7372800, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q684) rfl
   let q2786 := RankCircuits.Cash.Proof.leaf ⟨14745600, 0, 0⟩ q1902
   let q2787 := RankCircuits.Cash.Proof.leaf ⟨0, 7372800, 0⟩ q684
   have q2788 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2784 q2785 (@RankCircuits.Cash.Proof.aj ℝ q6 q2786 q2787)
   have q2789 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2764 q2769) (RankCircuits.Cash.Proof.heqMul _ _ _ q2783 q2788) (@RankCircuits.Cash.Proof.left1 ℝ _ q2767 q2768 _ _ _
     (@RankCircuits.Cash.Proof.right1 ℝ _ q2786 q2787 q2768 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2768 q2787) (@RankCircuits.Cash.Proof.aj ℝ _ q2786 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q2767 _))
   have q2790 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2746 q2751) q2789 (@RankCircuits.Cash.Proof.both ℝ _ q2749 q2750 q2767 _ _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q2749 q2767) (@RankCircuits.Cash.Proof.right1 ℝ _ q2786 _ q2750 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2750 _) (@RankCircuits.Cash.Proof.aj ℝ _ q2786 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q2791 := RankCircuits.Cash.Proof.node q2693 q2786
   let q2792 := RankCircuits.Cash.Proof.node q2729 q2710
   have q2793 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q2693 q2786) (@RankCircuits.Cash.Proof.aj ℝ q6 q2791 q2792)
   let q2794 := RankCircuits.Cash.Proof.node q2691 (RankCircuits.Cash.Proof.node q2711 q419)
   let q2795 := RankCircuits.Cash.Proof.node q2750 (RankCircuits.Cash.Proof.node q2768 q2787)
   let q2796 := RankCircuits.Cash.Proof.node q2794 q2795
   have q2797 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q2794 q2795) (@RankCircuits.Cash.Proof.aj ℝ q6 q2690 q2796)
   let q2798 := RankCircuits.Cash.Proof.node q2791 q2792
   let q2799 := RankCircuits.Cash.Proof.node q2690 q2796
   have q2800 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2793 q2797 (@RankCircuits.Cash.Proof.aj ℝ q6 q2798 q2799)
   have q2801 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q2767 q2749) (RankCircuits.Cash.Proof.node q2798 q2799)
   have q2802 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2800 q2801
   have q2803 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q2732 q2790 q2802
   have q2804 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q2767
   let q2805 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q2767
   have q2806 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2804 (@RankCircuits.Cash.Proof.aj ℝ q6 q2805 q2749)
   let q2807 := RankCircuits.Cash.Proof.node q2805 q2749
   have q2808 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2806 (@RankCircuits.Cash.Proof.aj ℝ q6 q2807 q2667)
   let q2809 := RankCircuits.Cash.Proof.node q2621 q2690
   let q2810 := RankCircuits.Cash.Proof.node q2654 q2796
   have q2811 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q2621 q2690) (@RankCircuits.Cash.Proof.aj ℝ q6 q2654 q2796) (@RankCircuits.Cash.Proof.aj ℝ q6 q2809 q2810)
   let q2812 := RankCircuits.Cash.Proof.node q2624 q2798
   let q2813 := RankCircuits.Cash.Proof.node q2809 q2810
   have q2814 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q2624 q2798) q2811 (@RankCircuits.Cash.Proof.aj ℝ q6 q2812 q2813)
   have q2815 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q2807 q2667) (RankCircuits.Cash.Proof.node q2812 q2813)
   have q2816 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2808 q2814 q2815
   have q2817 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q2672 q2803 q2816
   let q2818 := RankCircuits.Cash.Proof.node q2767 q2400
   have q2819 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q2818
   have q2820 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q2400 q2767) q2819
   let q2821 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q2818
   have q2822 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2820 (@RankCircuits.Cash.Proof.aj ℝ q6 q2821 q2382)
   have q2823 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q2821 q2382) (RankCircuits.Cash.Proof.node q2221 q2749)
   have q2824 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2822 (@RankCircuits.Cash.Proof.aj ℝ q6 q2221 q2749) q2823
   let q2825 := RankCircuits.Cash.Proof.node q2452 q2284
   have q2826 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q2284 q2452) (@RankCircuits.Cash.Proof.aj ℝ q6 q2825 q2288)
   let q2827 := RankCircuits.Cash.Proof.node q2825 q2288
   let q2828 := RankCircuits.Cash.Proof.node q2642 q2417
   have q2829 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2826 (@RankCircuits.Cash.Proof.ajs ℝ q6 q2417 q2642) (@RankCircuits.Cash.Proof.aj ℝ q6 q2827 q2828)
   let q2830 := RankCircuits.Cash.Proof.node q2827 q2828
   have q2831 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2829 (@RankCircuits.Cash.Proof.aj ℝ q6 q2652 q2830)
   have q2832 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2824 q2831 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2833 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1853 (⟨936, 0, 0⟩) (⟨0, 32, 0⟩) (⟨904, 0, 0⟩) rfl
   let q2834 := RankCircuits.Cash.Proof.leaf ⟨904, 0, 0⟩ q1853
   have q2835 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2833 (@RankCircuits.Cash.Proof.aj ℝ q6 q2834 q2786)
   let q2836 := RankCircuits.Cash.Proof.node q2834 q2786
   let q2837 := RankCircuits.Cash.Proof.node q2792 q2083
   have q2838 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2835 (@RankCircuits.Cash.Proof.ajs ℝ q6 q2083 q2792) (@RankCircuits.Cash.Proof.aj ℝ q6 q2836 q2837)
   have q2839 := @RankCircuits.Cash.Proof.aj ℝ q6 q2624 (RankCircuits.Cash.Proof.node q2836 q2837)
   have q2840 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2838 q2839
   have q2841 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q2344 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
   have q2842 := @RankCircuits.Cash.Proof.left1 ℝ _ q2336 q2359 q2690 RankCircuits.Cash.Proof.z q2336 q2841 (@RankCircuits.Cash.Proof.azr ℝ q6 q2336)
   let q2843 := RankCircuits.Cash.Proof.node q2336 q2383
   have q2844 := @RankCircuits.Cash.Proof.left0 ℝ _ q2360 q2383 q2690 q2336 q2843 q2842 (@RankCircuits.Cash.Proof.aj ℝ q6 q2336 q2383)
   have q2845 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2844 (@RankCircuits.Cash.Proof.aj ℝ q6 q2843 q2418)
   have q2846 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1284 (⟨1128, 0, 0⟩) (⟨128, 0, 0⟩) (⟨1256, 0, 0⟩) rfl
   let q2847 := RankCircuits.Cash.Proof.leaf ⟨1256, 0, 0⟩ q1284
   have q2848 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2846 (@RankCircuits.Cash.Proof.aj ℝ q6 q2307 q2847)
   have q2849 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q2307 q2847) (RankCircuits.Cash.Proof.node q2843 q2418)
   have q2850 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2848 q2845 q2849
   have q2851 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q2316 (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
   have q2852 := @RankCircuits.Cash.Proof.right0 ℝ _ q2711 q419 q2338 RankCircuits.Cash.Proof.z q419 q2851 (@RankCircuits.Cash.Proof.azl ℝ q6 q419)
   let q2853 := RankCircuits.Cash.Proof.node q2691 q419
   have q2854 := @RankCircuits.Cash.Proof.right1 ℝ _ q2691 (RankCircuits.Cash.Proof.node q2711 q419) q2338 q419 q2853 q2852 (@RankCircuits.Cash.Proof.aj ℝ q6 q2691 q419)
   have q2855 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2854 (@RankCircuits.Cash.Proof.aj ℝ q6 q2853 q2795)
   let q2856 := RankCircuits.Cash.Proof.node q2853 q2795
   have q2857 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2855 (@RankCircuits.Cash.Proof.aj ℝ q6 q2654 q2856)
   have q2858 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2850 q2857 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2859 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2840 q2858 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2860 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2832 q2859 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2861 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q2450 q2817 q2860
   have q2862 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 769508450888433581006644320303, 892849999999⟩) (⟨1, 0, 0⟩) (⟨0, 769508450888433580113794320303, 892849999999⟩) rfl
   have q2863 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 769508450888433580113794320303, 892849999999⟩ RankCircuits.Cash.Proof.eps) q2818
   have q2864 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2862 q2863
   let q2865 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 769508450888433580113794320303, 892849999999⟩ RankCircuits.Cash.Proof.eps) q2818
   have q2866 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2864 (@RankCircuits.Cash.Proof.aj ℝ q6 q2865 q2382)
   let q2867 := RankCircuits.Cash.Proof.node q2865 q2382
   have q2868 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2866 (@RankCircuits.Cash.Proof.aj ℝ q6 q2867 q1962)
   have q2869 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q2867 q1962) q1981
   have q2870 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2868 q2869
   let q2871 := RankCircuits.Cash.Proof.node q1897 q2749
   have q2872 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1897 q2749) (@RankCircuits.Cash.Proof.aj ℝ q6 q2871 q2094)
   let q2873 := RankCircuits.Cash.Proof.node q2871 q2094
   have q2874 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2872 (@RankCircuits.Cash.Proof.aj ℝ q6 q2873 q631)
   have q2875 := @RankCircuits.Cash.Proof.aj ℝ q6 q2221 (RankCircuits.Cash.Proof.node q2873 q631)
   have q2876 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2874 q2875
   have q2877 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2870 q2876 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2878 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q756 (⟨73728000, 0, 0⟩) (⟨471859200, 0, 0⟩) (⟨545587200, 0, 0⟩) rfl
   let q2879 := RankCircuits.Cash.Proof.leaf ⟨545587200, 0, 0⟩ q756
   have q2880 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2878 (@RankCircuits.Cash.Proof.aj ℝ q6 q2879 q1734)
   let q2881 := RankCircuits.Cash.Proof.node q2879 q1734
   have q2882 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2880 (@RankCircuits.Cash.Proof.aj ℝ q6 q1789 q2881)
   have q2883 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1789 q2881) q2830
   have q2884 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2882 q2883
   have q2885 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2877 q2884 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2886 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1630 (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
   have q2887 := @RankCircuits.Cash.Proof.left0 ℝ _ q1637 q1641 q2624 RankCircuits.Cash.Proof.z q1641 q2886 (@RankCircuits.Cash.Proof.azl ℝ q6 q1641)
   have q2888 := @RankCircuits.Cash.Proof.left1 ℝ _ q1476 q1704 q2624 q1641 (RankCircuits.Cash.Proof.node q1476 q1641) q2887 (@RankCircuits.Cash.Proof.aj ℝ q6 q1476 q1641)
   have q2889 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1476 q1641) q1792
   have q2890 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2888 q2889
   have q2891 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1853 (⟨0, 904, 0⟩) (⟨904, 0, 0⟩) rfl
   have q2892 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1902 (⟨0, 14745600, 0⟩) (⟨14745600, 0, 0⟩) rfl
   have q2893 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2891 q2892 q197
   have q2894 := @RankCircuits.Cash.Proof.left1 ℝ _ q1931 q2148 q2836 RankCircuits.Cash.Proof.z q1931 q2893 (@RankCircuits.Cash.Proof.azr ℝ q6 q1931)
   have q2895 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1987 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q2896 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q2017 (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
   have q2897 := @RankCircuits.Cash.Proof.both ℝ _ q2012 q2037 q2729 q2710 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2895 q2896 q197
   have q2898 := @RankCircuits.Cash.Proof.left1 ℝ _ q2041 q2042 q2792 RankCircuits.Cash.Proof.z q2041 q2897 (@RankCircuits.Cash.Proof.azr ℝ q6 q2041)
   have q2899 := @RankCircuits.Cash.Proof.left1 ℝ _ q2076 q279 q2083 RankCircuits.Cash.Proof.z q2076 q275 (@RankCircuits.Cash.Proof.azr ℝ q6 q2076)
   have q2900 := @RankCircuits.Cash.Proof.aj ℝ q6 q2076 (RankCircuits.Cash.Proof.leaf ⟨22203320538314347080674, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q2901 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2899 q2900
   let q2902 := RankCircuits.Cash.Proof.node q2076 (RankCircuits.Cash.Proof.leaf ⟨22203320538314347080674, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q2903 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2898 q2901 (@RankCircuits.Cash.Proof.aj ℝ q6 q2041 q2902)
   have q2904 := @RankCircuits.Cash.Proof.aj ℝ q6 q1931 (RankCircuits.Cash.Proof.node q2041 q2902)
   have q2905 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2894 q2903 q2904
   have q2906 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2890 q2905 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2907 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1903 (⟨14745600, 0, 0⟩) (⟨0, 14745600, 0⟩) rfl
   have q2908 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q2056 (⟨58982400, 0, 0⟩) (⟨0, 58982400, 0⟩) rfl
   have q2909 := @RankCircuits.Cash.Proof.right0 ℝ _ q2279 q2274 q2077 RankCircuits.Cash.Proof.z q2274 q2908 (@RankCircuits.Cash.Proof.azl ℝ q6 q2274)
   have q2910 := @RankCircuits.Cash.Proof.both ℝ _ q1927 q2077 q2222 q2280 RankCircuits.Cash.Proof.z q2274 q2274 q2907 q2909 (@RankCircuits.Cash.Proof.azl ℝ q6 q2274)
   have q2911 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1284 (⟨0, 1512, 0⟩) (⟨1256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
   have q2912 := @RankCircuits.Cash.Proof.both ℝ _ q2154 q2184 q2307 q2847 q2274 q1311 (RankCircuits.Cash.Proof.node q2274 q1311) q2910 q2911 (@RankCircuits.Cash.Proof.aj ℝ q6 q2274 q1311)
   have q2913 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1627 (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
   have q2914 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1988 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q2915 := @RankCircuits.Cash.Proof.left1 ℝ _ q1772 q2013 q2383 RankCircuits.Cash.Proof.z q1772 q2914 (@RankCircuits.Cash.Proof.azr ℝ q6 q1772)
   have q2916 := @RankCircuits.Cash.Proof.both ℝ _ q1638 q2187 q2336 q2383 RankCircuits.Cash.Proof.z q1772 q1772 q2913 q2915 (@RankCircuits.Cash.Proof.azl ℝ q6 q1772)
   have q2917 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q2019 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
   have q2918 := @RankCircuits.Cash.Proof.both ℝ _ q2189 q2035 q2843 q2418 q1772 RankCircuits.Cash.Proof.z q1772 q2916 q2917 (@RankCircuits.Cash.Proof.azr ℝ q6 q1772)
   have q2919 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2912 q2918 (@RankCircuits.Cash.Proof.aj ℝ _ _ q1772)
   have q2920 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1820 (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) rfl
   have q2921 := @RankCircuits.Cash.Proof.right0 ℝ _ q2622 q2643 q1830 RankCircuits.Cash.Proof.z q2643 q2920 (@RankCircuits.Cash.Proof.azl ℝ q6 q2643)
   have q2922 := @RankCircuits.Cash.Proof.right1 ℝ _ q2653 q2645 q1830 q2643 (RankCircuits.Cash.Proof.node q2653 q2643) q2921 (@RankCircuits.Cash.Proof.aj ℝ q6 q2653 q2643)
   have q2923 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q2653 q2643) q2856
   have q2924 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2922 q2923
   have q2925 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2919 q2924 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2926 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2906 q2925 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2927 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2885 q2926 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2929 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q430 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q2930 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨769508450888433580113794320303, 0, 892849999999⟩) (⟨0, 769508450888433580113794320303, 892849999999⟩) rfl
   have q2931 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q404 (⟨0, 921600, 0⟩) (⟨921600, 0, 0⟩) rfl
   have q2932 := @RankCircuits.Cash.Proof.both ℝ _ q411 q277 q2767 q2400 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2931 q2397 q197
   have q2933 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨769508450888433580113794320303, 0, 892849999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q411 q277) (RankCircuits.Cash.Proof.leaf
     ⟨0, 769508450888433580113794320303, 892849999999⟩ RankCircuits.Cash.Proof.eps) q2818 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2930 q2932 q197
   have q2934 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2933 q2929 q197
   have q2935 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q455 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q2936 := @RankCircuits.Cash.Proof.both ℝ _ q441 q462 q2867 q1962 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2934 q2935 q197
   have q2937 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q484 (⟨0, 7200, 0⟩) (⟨7200, 0, 0⟩) rfl
   have q2938 := @RankCircuits.Cash.Proof.both ℝ _ q465 q491 (RankCircuits.Cash.Proof.node q2867 q1962) q1981 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2936 q2937 q197
   have q2939 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q510 (⟨0, 29491200, 0⟩) (⟨29491200, 0, 0⟩) rfl
   have q2940 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q560 (⟨0, 900, 0⟩) (⟨900, 0, 0⟩) rfl
   have q2941 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q578 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
   have q2942 := @RankCircuits.Cash.Proof.both ℝ _ q567 q585 q1897 q2749 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2940 q2941 q197
   have q2943 := @RankCircuits.Cash.Proof.both ℝ _ q883 q207 q2871 q2094 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2942 q2091 q197
   have q2944 := @RankCircuits.Cash.Proof.both ℝ _ q886 q637 q2873 q631 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2943 q1697 q197
   have q2945 := @RankCircuits.Cash.Proof.both ℝ _ q517 q888 q2221 (RankCircuits.Cash.Proof.node q2873 q631) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2939 q2944 q197
   have q2946 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2938 q2945 q197
   have q2947 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q931 (⟨0, 235929600, 0⟩) (⟨235929600, 0, 0⟩) rfl
   have q2948 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q756 (⟨0, 545587200, 0⟩) (⟨545587200, 0, 0⟩) rfl
   have q2949 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1096 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q2950 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2948 q2949 q197
   have q2951 := @RankCircuits.Cash.Proof.both ℝ _ q949 q1572 q1789 q2881 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2947 q2950 q197
   have q2952 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2953 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1234 (⟨0, 117964800, 0⟩) (⟨117964800, 0, 0⟩) rfl
   have q2954 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2952 q2953 q197
   have q2955 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1283 (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
   have q2956 := @RankCircuits.Cash.Proof.both ℝ _ q1352 q1309 q2825 q2288 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2954 q2955 q197
   have q2957 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1445 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
   have q2958 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1457 (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
   have q2959 := @RankCircuits.Cash.Proof.both ℝ _ q1452 q1479 q2642 q2417 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2957 q2958 q197
   have q2960 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q1352 q1309) q1485 q2827 q2828 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2956 q2959 q197
   have q2961 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q949 q1572) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1352 q1309) q1485)
     (RankCircuits.Cash.Proof.node q1789 q2881) q2830 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2951 q2960 q197
   have q2962 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2946 q2961 q197
   have q2963 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q452 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
   have q2964 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1068 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q2965 := @RankCircuits.Cash.Proof.both ℝ _ q463 q1079 q1829 q1849 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2963 q2964 q197
   have q2966 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1195 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
   have q2967 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q702 (⟨3600, 0, 0⟩) (⟨0, 3600, 0⟩) rfl
   have q2968 := @RankCircuits.Cash.Proof.both ℝ _ q1205 q712 q1959 q1982 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2966 q2967 q197
   have q2969 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q507 (⟨58982400, 0, 0⟩) (⟨0, 58982400, 0⟩) rfl
   have q2970 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     (⟨0, 22203320538314347080674, 17856⟩) (⟨22203320538314347080674, 0, 17856⟩) rfl
   have q2971 := @RankCircuits.Cash.Proof.both ℝ _ q518 (RankCircuits.Cash.Proof.leaf ⟨0, 22203320538314347080674, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q2076 (RankCircuits.Cash.Proof.leaf ⟨22203320538314347080674, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2969 q2970 q197
   have q2972 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2968 q2971 q197
   have q2973 := @RankCircuits.Cash.Proof.both ℝ _ q1595 q1596 q1931 (RankCircuits.Cash.Proof.node q2041 q2902) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2965 q2972 q197
   have q2974 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1442 (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
   have q2975 := @RankCircuits.Cash.Proof.right0 ℝ _ q1476 q1641 q1483 RankCircuits.Cash.Proof.z q1641 q2974 (@RankCircuits.Cash.Proof.azl ℝ q6 q1641)
   have q2976 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1235 (⟨117964800, 0, 0⟩) (⟨0, 117964800, 0⟩) rfl
   have q2977 := @RankCircuits.Cash.Proof.right1 ℝ _ q372 q1790 q1260 RankCircuits.Cash.Proof.z q372 q2976 (@RankCircuits.Cash.Proof.azr ℝ q6 q372)
   have q2978 := @RankCircuits.Cash.Proof.both ℝ _ q1483 q1260 (RankCircuits.Cash.Proof.node q1476 q1641) q1792 q1641 q372 (RankCircuits.Cash.Proof.node q1641 q372) q2975 q2977 (@RankCircuits.Cash.Proof.aj ℝ q6 q1641 q372)
   have q2979 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.node q1641 q372)
   have q2980 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2978 q2973 q2979
   have q2981 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q933 (⟨235929600, 0, 0⟩) (⟨0, 235929600, 0⟩) rfl
   have q2982 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1418 (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
   have q2983 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2981 q2982 q197
   have q2984 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q666 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q2985 := @RankCircuits.Cash.Proof.both ℝ _ q676 q418 q2691 q419 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2984 q417 q197
   have q2986 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q918 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q2987 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q759 (⟨460800, 0, 0⟩) (⟨0, 460800, 0⟩) rfl
   have q2988 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q684 (⟨7372800, 0, 0⟩) (⟨0, 7372800, 0⟩) rfl
   have q2989 := @RankCircuits.Cash.Proof.both ℝ _ q843 q695 q2768 q2787 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2987 q2988 q197
   have q2990 := @RankCircuits.Cash.Proof.both ℝ _ q928 q852 q2750 (RankCircuits.Cash.Proof.node q2768 q2787) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2986 q2989 q197
   have q2991 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2985 q2990 q197
   have q2992 := @RankCircuits.Cash.Proof.both ℝ _ q1546 q1602 (RankCircuits.Cash.Proof.node q2653 q2643) q2856 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2983 q2991 q197
   have q2993 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1402 (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
   have q2994 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1284 (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
   have q2995 := @RankCircuits.Cash.Proof.both ℝ _ q1412 q1514 q2274 q1311 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2993 q2994 q197
   have q2996 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1225 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2997 := @RankCircuits.Cash.Proof.both ℝ _ q1516 q1226 (RankCircuits.Cash.Proof.node q2274 q1311) q1772 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2995 q2996 q197
   have q2998 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2997 q2992 q197
   have q2999 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2980 q2998 q2979
   have q3000 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2962 q2999 (@RankCircuits.Cash.Proof.azl ℝ _ _)
   have q3002 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q3003 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3002 q371 q197
   have q3005 := fun (q1 : (¬q2 ≤ q4 ^ 5000 :)) => have q194 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q193 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q199 := (RankCircuits.Cash.L.negD _ _ 1 q198
     (RankCircuits.Cash.L.packD _ _ q194) :); have q212 := (fun (q69 : RankCircuits.Cash.L.D q71 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q72 q202 q203 q208 _ _ 1 _ q69 (RankCircuits.Cash.L.refute _ _ q176)
     (RankCircuits.Cash.L.negD _ _ 2 q201 q199) (@RankCircuits.Cash.L.topD ℝ q6 q210) (@Eq.refl Bool true) :); have q284 := (fun (q63 : RankCircuits.Cash.L.D q66 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q68 _ _ _
     (RankCircuits.Cash.L.refute _ _ q212) (RankCircuits.Cash.L.refute _ _ q282) q63 rfl :); have q318 := (fun (q60 : RankCircuits.Cash.L.D q61 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q62 q308 q309 q314 _ _ 5 _ q60
     (RankCircuits.Cash.L.refute _ _ q284) (RankCircuits.Cash.L.negD _ _ 6 q307 q303) (@RankCircuits.Cash.L.topD ℝ q6 q316) (@Eq.refl Bool true) :); have q320 := (fun (q18 : RankCircuits.Cash.L.D q12 6) =>
     RankCircuits.Cash.L.Product.conflict _ _ _ q25 _ _ _ (RankCircuits.Cash.L.refute _ _ q59) q18 (RankCircuits.Cash.L.refute _ _ q318) rfl :); have q376 := (fun (q5 : RankCircuits.Cash.L.D q15 2) =>
     RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q16 q17 q370 q373 _ _ _ _ q374 (RankCircuits.Cash.L.refute _ _ q320) q369 q5 (@Eq.refl Bool true) :); have q377 := (@RankCircuits.Cash.L.unpackD ℝ q6 q15 RankCircuits.Cash.Proof.Kind.ge
     (RankCircuits.Cash.L.refute _ _ q376) :); have q598 := (fun (q596 : RankCircuits.Cash.L.D q210 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q72 q202 q203 q208 _ _ 1 _ (@RankCircuits.Cash.L.topD ℝ q6 q71)
     (RankCircuits.Cash.L.refute _ _ q176) (RankCircuits.Cash.L.negD _ _ 2 q201 q199) q596 rfl :); have q599 := (@RankCircuits.Cash.L.unpackD ℝ q6 q210 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q598) :);
     have q606 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q595 q599 q605 :); have q651 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q606 q640 q650 :);
     have q664 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q535 q651 q663 :);
     have q880 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q664 q858 q879 :);
     have q915 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q501 q880 q914 :);
     have q1608 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q915 q1553 q1607 :); have q1620 := (fun (q1618 : RankCircuits.Cash.L.D q316 2) =>
     RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q62 q308 q309 q314 _ _ 5 _ (@RankCircuits.Cash.L.topD ℝ q6 q61) (RankCircuits.Cash.L.refute _ _ q284) (RankCircuits.Cash.L.negD _ _ 6 q307 q303) q1618 rfl :);
     have q1621 := (@RankCircuits.Cash.L.unpackD ℝ q6 q316 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q1620) :); have q1622 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _
     (RankCircuits.Cash.Proof.heqMul _ _ _ q1613 q1617) q1621 (@RankCircuits.Cash.Proof.both ℝ _ q1476 _ q313 q315 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1476 q313) (@RankCircuits.Cash.Proof.aj ℝ _ _ q315)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q1760 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q1622 q1746 q1759 :);
     have q1763 := (@RankCircuits.Cash.L.weaken ℝ _ q61 1 3 rfl (RankCircuits.Cash.L.refute _ _ q318) :); have q1765 := (fun (q1761 : RankCircuits.Cash.L.D q1762 3) => RankCircuits.Cash.L.orClash _ _ _ _
     (@RankCircuits.Cash.L.prodLinked ℝ _ _ q29 q12 q61 _ q372 q313 _ q1762 q1228 q17 q62 q25 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q372) (@RankCircuits.Cash.Proof.both ℝ _ _ q1226 q372 _ q313 _ q313
     (@RankCircuits.Cash.Proof.left1 ℝ _ q313 q14 q372 _ q313 q371 (@RankCircuits.Cash.Proof.azr ℝ q6 q313)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q1225 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ q6 q313))) q1763 q1761 :);
     have q1766 := (@RankCircuits.Cash.L.unpackD ℝ q6 q1762 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1765) :); have q1798 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1766 q1774)
     (RankCircuits.Cash.Proof.heqMul _ _ _ q1786 q1791) q1797 :); have q1818 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q1760 q1798 q1817 :);
     have q2090 := (@RankCircuits.Cash.L.weaken ℝ _ q66 1 3 rfl (RankCircuits.Cash.L.refute _ _ q284) :); have q2097 := (fun (q2082 : RankCircuits.Cash.L.D q2084 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2089 q2090
     (RankCircuits.Cash.L.negD _ _ _ q2095 q2082) :); have q2098 := (@RankCircuits.Cash.L.unpackD ℝ q6 q2084 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2097) :); have q2105 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _
     (RankCircuits.Cash.Proof.heqMul _ _ _ q2072 q2081) (RankCircuits.Cash.Proof.heqMul _ _ _ q2098 q2104) (@RankCircuits.Cash.Proof.both ℝ _ q2079 _ q2094 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q2079 q2094)
     (@RankCircuits.Cash.Proof.both ℝ _ q2076 q2077 q279 q2086 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2076 q279) (@RankCircuits.Cash.Proof.aj ℝ _ q2077 q2086) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q2124 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q2105 q2123 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.left0 ℝ _ q2094 q2079 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q2094 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q2079)) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q2144 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q2054 q2124 q2143 :);
     have q2169 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q1940 q2144 q2168 :);
     have q2206 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q1818 q2169 q2205 :);
     have q2928 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q2206 q2861 q2927 :);
     have q3001 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q1608 q2928 q3000 :);
     have q3004 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q377 q3001 q3003 :); (RankCircuits.Cash.Proof.hfalse q3004 :)
   exact Classical.byContradiction q3005)

end Huge
end OAI.NumberTheory.EllipticRank.Apex
