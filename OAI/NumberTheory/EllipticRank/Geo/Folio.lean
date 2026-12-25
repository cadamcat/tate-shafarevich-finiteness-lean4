-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.FW.Board
public import OAI.NumberTheory.EllipticRank.Geo.Rise
public import OAI.Compat.Mathlib433

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW
open scoped Classical Stage Shape Rise

/-- Index for one projection (hue with glyph). -/
@[ext] structure Block where
  hue : Hue
  glyph : Glyph

def Block.Compat (a b : Block) := FW.Compat a.hue a.glyph b.hue b.glyph

theorem Block.Compat.symm {a b : Block} : a.Compat b → b.Compat a := FW.Compat.symm

/-- Projected cardinality. -/
def Block.rank (a : Block) (p : Stage) := p.width (p.full a.hue)

variable {p : Stage}

def block (s : Board p) (i : Hue) : Block := ⟨i,s.glyph i⟩

def Pending (s : Board p) (i : Hue) := s.n i < p.full i

theorem compat {s : Board p} {i j : Hue} (hi : Pending s i) (hj : Pending s j) (ne : i ≠ j) :
    (block s i).Compat (block s j) :=
  s.compat hi hj ne

def Stage.blank (p : Stage) : Board p where
  n := p.full
  le _ := le_rfl
  hit := ⟨.red, by decide,rfl⟩
  glyph _ := default
  blank _ _ := rfl
  grey := rfl
  compat h := (lt_irrefl _ h).elim

instance : Nonempty (Board p) := ⟨p.blank⟩

def encodeBoard (p : Stage) : Board p ↪ (Hue → Fin (p.spec+1) × Glyph) where
  toFun s i := (⟨s.n i,Nat.lt_succ_of_le ((s.le i).trans (p.full_hi i))⟩,s.glyph i)
  inj' := by
    intro s t e
    refine Board.ext (fun i => ?_) (fun i _ => ?_)
    · exact congrArg Fin.val (congrArg Prod.fst (congrFun e i))
    · exact congrArg Prod.snd (congrFun e i)

instance : Fintype (Board p) :=
  Fintype.ofInjective _ (encodeBoard p).injective

namespace Stage
theorem card_board (p : Stage) :
    1 ≤ (Fintype.card (Board p) : ℝ) ∧ (Fintype.card (Board p) : ℝ) ≤ (p.A:ℝ)^2 := by
  refine ⟨by exact_mod_cast Fintype.card_pos,?_⟩
  have h := Fintype.card_le_of_embedding (encodeBoard p)
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,hue_card] at h
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast (Fintype.card (Board p))
   let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q4 := @RankCircuits.Cash.L.linkOne ℝ q3 RankCircuits.Cash.L.Rules.realLaw
   let q5 : ℝ := Nat.cast (spec p)
   let q6 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
   have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q6) rfl
   have q8 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
   have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q8) rfl
   have q10 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q7 q9 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q8 rfl
   have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q3 q6) rfl
   have q13 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q11 q12 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q15 := RankCircuits.Cash.Proof.pre q5 2 RankCircuits.Cash.Proof.eps
   have q16 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
   have q17 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15))
   have q18 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q16 q14 q17
   have q19 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q13 q10 q18
   let q21 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
   let q22 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q21
   have q23 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q21
   have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q25 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q24 (@RankCircuits.Cash.Proof.azl ℝ q3 q21)
   have q26 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
   have q27 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q26
   have q28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q5) q27 (@RankCircuits.Cash.Proof.azr ℝ q3 q21)
   have q29 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q28 (@RankCircuits.Cash.Rules.natNonneg ℝ q3 (spec p))
   have q30 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl
   have q31 := RankCircuits.Cash.L.negD _ _ 1 q24 (RankCircuits.Cash.L.packD _ _ q30)
   have q33 := fun (q20 : RankCircuits.Cash.L.D q22 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q23 (RankCircuits.Cash.L.linkNeg _ _ _ q4 q24) q25 (@RankCircuits.Cash.Proof.azr ℝ _ _) 5 2 _ _
     (RankCircuits.Cash.L.packD _ _ q29) q31 q20 (@RankCircuits.Cash.L.topD ℝ _ _) rfl
   have q34 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q35 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨100000000, 0, 69314718⟩) rfl
   have q36 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q38 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
   have q39 := RankCircuits.Cash.L.log2Upper _ _ q36 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q37 q38)
   have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q8 rfl
   have q41 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q41 rfl
   have q43 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q40 q42 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q44 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q35 q43 (RankCircuits.Cash.L.packD _ _ q39)
   have q45 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q44
   have q46 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2634418381115231737, 0, 12499999⟩) rfl
   have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2634418381115231737, 0, 12499999⟩) (⟨2634418381115231737, 0, 12499999⟩) q8 rfl
   have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨2634418381115231737, 0, 12499999⟩) (⟨0, 304052982584, 0⟩) q41 rfl
   have q49 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q47 q48 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q50 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q45 q46 q49
   have q51 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 70 RankCircuits.Cash.Proof.eps))
   let q52 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 140 RankCircuits.Cash.Proof.eps)
   have q53 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q52
   have q54 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 70 70 q8
   have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
   let q56 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 70 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
   have q57 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q56 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q56 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q59 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q52) 1 RankCircuits.Cash.Proof.eps
   let q60 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q59
   have q61 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q58 (@RankCircuits.Cash.Proof.azr ℝ q3 q60)
   have q62 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q51 q53 q55 q57 q61
   have q63 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q62)
   have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q59) (@Eq.refl Bool true)
   have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q56) (@Eq.refl Bool true)
   let q66 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q56
   have q67 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q59) q66
   have q68 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q64 q65 q67
   let q70 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 500 RankCircuits.Cash.Proof.eps)
   let q71 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q70) 1 RankCircuits.Cash.Proof.eps
   let q72 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q71
   let q73 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (A p)) 1 RankCircuits.Cash.Proof.eps
   let q74 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q73
   let q75 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q74) 1 RankCircuits.Cash.Proof.eps
   let q76 := RankCircuits.Cash.Proof.node q72 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q75)
   have q77 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q70
   have q78 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q74
   have q79 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p))
   have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 1 1 q8) rfl
   have q81 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q79 q80
   have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 2 1 q8) rfl
   have q83 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q81 (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p)) q82
   have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 3 3 q8) rfl
   have q85 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q83 q84
   have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 6 1 q8) rfl
   have q87 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q85 (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p)) q86
   have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 7 7 q8) rfl
   have q89 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q87 q88
   have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 14 1 q8) rfl
   have q91 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q89 (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p)) q90
   have q92 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 15 15 q8
   have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 rfl
   have q94 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q91 q93
   have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 30 1 q8) rfl
   have q96 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q94 (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p)) q95
   have q97 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 31 31 q8
   have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
   have q99 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q96 q98
   have q100 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 62 62 q8
   have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q100 rfl
   have q102 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q99 q101
   have q103 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 124 1 q8
   have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q103 rfl
   have q105 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q102 (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p)) q104
   have q106 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 125 125 q8
   have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q106 rfl
   have q108 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q105 q107
   have q109 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 250 250 q8
   have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q109 rfl
   have q111 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q108 q110
   have q112 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (A p))
   have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q73 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q114 := @RankCircuits.Cash.Proof.aj ℝ q3 q70 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q73)
   have q115 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q111 (RankCircuits.Cash.Proof.normNeg _ _ _ q112 q113) q114
   have q116 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q115 (cast_A p)
   have q117 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q73 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q118 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q117 (@RankCircuits.Cash.Proof.azr ℝ q3 q70)
   have q119 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q75 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q120 := @RankCircuits.Cash.Proof.left1 ℝ _ q72 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q75) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q75) RankCircuits.Cash.Proof.z q72 q119 (@RankCircuits.Cash.Proof.azr ℝ q3 q72)
   have q122 := fun (q69 : RankCircuits.Cash.L.D q76 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q77 q78 q118 q120 _ _ 4 _ (@RankCircuits.Cash.L.topD ℝ q3 q70) (@RankCircuits.Cash.L.topD ℝ q3 q74)
     (RankCircuits.Cash.L.packD _ _ q116) q69 (@Eq.refl Bool true)
   have q123 := @RankCircuits.Cash.L.unpackD ℝ q3 q76 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q122)
   have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q71) (@Eq.refl Bool true)
   have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q75) (@Eq.refl Bool true)
   let q126 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q71
   let q127 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q75
   have q128 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q124 q125 (@RankCircuits.Cash.Proof.aj ℝ q3 q126 q127)
   have q129 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q63 q68) (RankCircuits.Cash.Proof.heqMul _ _ _ q123 q128) (@RankCircuits.Cash.Proof.both ℝ _ _ q66 q126 q127 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q126) (@RankCircuits.Cash.Proof.aj ℝ _ q66 q127) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q130 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 15 RankCircuits.Cash.Proof.eps)
   have q131 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q130
   let q132 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 30 RankCircuits.Cash.Proof.eps)
   have q133 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q132
   let q134 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q130) 1 RankCircuits.Cash.Proof.eps
   have q135 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q134 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q136 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q134 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q137 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q132) 1 RankCircuits.Cash.Proof.eps
   let q138 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q137
   have q139 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q136 (@RankCircuits.Cash.Proof.azr ℝ q3 q138)
   have q140 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q131 q133 q93 q135 q139
   have q141 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q140)
   have q142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q137) (@Eq.refl Bool true)
   have q143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q134) (@Eq.refl Bool true)
   let q144 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q137
   have q145 := @RankCircuits.Cash.Proof.aj ℝ q3 q144 (RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q134)
   have q146 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q142 q143 q145
   let q148 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q134
   let q149 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 14 RankCircuits.Cash.Proof.eps)
   let q150 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q149) 1 RankCircuits.Cash.Proof.eps
   let q151 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps)
   let q152 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q151) 1 RankCircuits.Cash.Proof.eps
   let q153 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q152
   let q154 := RankCircuits.Cash.Proof.node q148 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q150) q153)
   have q155 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q149
   have q156 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q151
   let q157 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q150
   let q158 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q152
   have q159 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q150 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q160 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q152 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q161 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q150) q153 q157 q158 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q159 q160 q26
   have q162 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q161 (@RankCircuits.Cash.Proof.azr ℝ q3 q148)
   have q163 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q155 q156 q131 q90 (@RankCircuits.Cash.Proof.aj ℝ q3 q157 q158) q162
   let q167 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 7 RankCircuits.Cash.Proof.eps)
   let q169 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 6 RankCircuits.Cash.Proof.eps)
   let q171 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 3 RankCircuits.Cash.Proof.eps)
   let q173 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 2 RankCircuits.Cash.Proof.eps)
   let q176 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
   let q177 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q176
   have q178 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q177
   have q179 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨16, 0, 0⟩) rfl
   have q180 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl
   have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q8 rfl
   have q182 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨5, 0, 0⟩) rfl
   have q183 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl
   have q184 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q8 rfl
   have q185 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩)
     (⟨4, 0, 0⟩) rfl
   have q186 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q8 rfl
   have q187 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨2, 0, 0⟩) rfl
   have q188 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q36 q36 q180 q180 q186 q187
   have q189 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q188 q188 q183 q183 q184 q185
   have q190 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q189 q36 q179 q180 q181 q182
   have q191 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨32, 0, 0⟩) rfl
   have q192 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q8 rfl
   have q193 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩)
     (⟨10, 0, 0⟩) rfl
   have q194 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q190 q190 q191 q191 q192 q193
   have q195 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1024, 0, 0⟩) rfl
   have q196 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q8 rfl
   have q197 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩)
     (⟨20, 0, 0⟩) rfl
   have q198 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q194 q194 q195 q195 q196 q197
   have q199 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1048576, 0, 0⟩) rfl
   have q200 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q8 rfl
   have q201 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩)
     (⟨40, 0, 0⟩) rfl
   have q202 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q198 q198 q199 q199 q200 q201
   have q203 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
   have q204 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q177 (RankCircuits.Cash.Proof.leaf
     ⟨1099511627776, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q177 q203 (@RankCircuits.Cash.Proof.azl ℝ q3 q177)
   have q205 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1099511627776, 0, 0⟩) rfl
   have q206 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q8 rfl
   have q207 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q205 q206 (RankCircuits.Cash.L.packD _ _ q30)
   have q208 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 1099511627775⟩) rfl
   have q209 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast p.n)
   have q210 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 2)
   have q211 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q210 q186
   have q212 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q211 q184
   have q213 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q212 (@RankCircuits.Cash.Proof.normNat ℝ q3 2) q181
   have q214 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q213 q192
   have q215 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q214 q196
   have q216 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q215 q200
   have q217 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
   have q218 := @RankCircuits.Cash.Proof.ajs ℝ q3 q177 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
   have q219 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q209 (RankCircuits.Cash.Proof.normNeg _ _ _ q216 q217) q218
   have q220 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q219 (lower p)
   have q221 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q176 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q222 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q203 q221 q26
   have q223 := RankCircuits.Cash.L.negD _ _ 5 q222 (RankCircuits.Cash.L.packD _ _ q220)
   have q224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q8 rfl
   have q225 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q176) rfl
   have q226 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q224 q225 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q227 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q208 q226 q223
   have q228 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q176 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
   have q229 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q24 q228 q26
   have q230 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q8 rfl
   have q231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q176) rfl
   have q232 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q177
   have q233 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q230 q231 q232
   have q234 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q205 q233 (RankCircuits.Cash.L.negD _ _ _ q229 q227)
   have q235 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨40, 0, 0⟩) rfl
   have q236 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) q41 rfl
   let q237 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q177) 1 RankCircuits.Cash.Proof.eps
   have q238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 39⟩) (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q237) (@Eq.refl Bool true)
   let q239 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q237
   have q240 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q239
   have q241 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q236 q238 q240
   have q242 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q243 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q237 (⟨0, 1, 39⟩) (⟨1, 0, 39⟩) rfl
   have q244 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q242 q243 q26
   let q245 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 39⟩ q237)
   have q246 := RankCircuits.Cash.L.negD _ _ _ q244 (@RankCircuits.Cash.L.topD ℝ q3 q245)
   have q247 := RankCircuits.Cash.L.posScaleD _ _ _ 7 q235 q241 q246
   have q248 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
   have q249 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q239 (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q239 q248 (@RankCircuits.Cash.Proof.azl ℝ q3 q239)
   have q251 := fun (q175 : RankCircuits.Cash.L.D q177 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q178 q202 q204 q249 _ _ _ _ q175 q207 q234 q247 (@Eq.refl Bool true)
   have q252 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q253 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p)) q252
   have q254 := @RankCircuits.Cash.Proof.ajs ℝ q3 q177 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps))
   have q255 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q209 q253 q254
   have q256 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q255 (cast_N p)
   have q257 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q258 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q257 q221 q26
   have q259 := RankCircuits.Cash.L.negD _ _ 4 q258 (RankCircuits.Cash.L.packD _ _ q256)
   have q260 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q176 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q261 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q252 q260 q26
   have q262 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q257 (@RankCircuits.Cash.Proof.azl ℝ q3 q177)
   have q263 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q160 (@RankCircuits.Cash.Proof.azl ℝ q3 q239)
   have q264 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q152 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q265 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q237 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q266 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q264 q265 q26
   let q267 := RankCircuits.Cash.Proof.node q158 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q237)
   have q268 := RankCircuits.Cash.L.negD _ _ _ q266 (@RankCircuits.Cash.L.topD ℝ q3 q267)
   have q270 := fun (q174 : RankCircuits.Cash.L.D q151 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q178 q156 q262 q263 _ _ 4 7 (RankCircuits.Cash.L.refute _ _ q251) q174 (RankCircuits.Cash.L.negD _ _ 4 q261 q259) q268
     (@Eq.refl Bool true)
   have q272 := fun (q172 : RankCircuits.Cash.L.D q173 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q80 _ _ _ (RankCircuits.Cash.L.refute _ _ q270) (RankCircuits.Cash.L.refute _ _ q270) q172 rfl
   have q274 := fun (q170 : RankCircuits.Cash.L.D q171 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q82 _ _ _ (RankCircuits.Cash.L.refute _ _ q272) (RankCircuits.Cash.L.refute _ _ q270) q170 rfl
   have q276 := fun (q168 : RankCircuits.Cash.L.D q169 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q84 _ _ _ (RankCircuits.Cash.L.refute _ _ q274) (RankCircuits.Cash.L.refute _ _ q274) q168 rfl
   have q278 := fun (q166 : RankCircuits.Cash.L.D q167 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q86 _ _ _ (RankCircuits.Cash.L.refute _ _ q276) (RankCircuits.Cash.L.refute _ _ q270) q166 rfl
   have q280 := fun (q165 : RankCircuits.Cash.L.D q149 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q88 _ _ _ (RankCircuits.Cash.L.refute _ _ q278) (RankCircuits.Cash.L.refute _ _ q278) q165 rfl
   have q282 := fun (q164 : RankCircuits.Cash.L.D q130 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q90 _ _ _ (RankCircuits.Cash.L.refute _ _ q280) (RankCircuits.Cash.L.refute _ _ q270) q164 rfl
   have q283 := @RankCircuits.Cash.L.weaken ℝ _ q130 1 3 rfl (RankCircuits.Cash.L.refute _ _ q282)
   have q285 := fun (q147 : RankCircuits.Cash.L.D q154 3) => RankCircuits.Cash.L.orClash _ _ _ _ q163 q283 q147
   have q286 := @RankCircuits.Cash.L.unpackD ℝ q3 q154 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q285)
   have q287 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q134) rfl
   have q288 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q150) (@Eq.refl Bool true)
   have q289 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q152) rfl
   let q290 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q150
   let q291 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q152
   have q292 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q288 q289 (@RankCircuits.Cash.Proof.aj ℝ q3 q290 q291)
   have q293 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q134) (RankCircuits.Cash.Proof.node q290 q291)
   have q294 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q287 q292 q293
   have q295 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q141 q146) (RankCircuits.Cash.Proof.heqMul _ _ _ q286 q294) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ q144 _
     (@RankCircuits.Cash.Proof.left1 ℝ _ q144 _ _ _ q144 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q134 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q144)) (@RankCircuits.Cash.Proof.aj ℝ _ q144 _))
   have q296 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q129 q295 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q144 _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q144) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q297 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q50 q296 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q298 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 8 RankCircuits.Cash.Proof.eps)
   have q299 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q298
   let q300 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 16 RankCircuits.Cash.Proof.eps)
   have q301 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q300
   have q302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 8 8 q8) rfl
   let q303 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q298) 1 RankCircuits.Cash.Proof.eps
   have q304 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q303 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q305 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q303 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q306 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q300) 1 RankCircuits.Cash.Proof.eps
   let q307 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q306
   have q308 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q305 (@RankCircuits.Cash.Proof.azr ℝ q3 q307)
   have q309 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q299 q301 q302 q304 q308
   have q310 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q309)
   have q311 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q306) (@Eq.refl Bool true)
   have q312 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q303) (@Eq.refl Bool true)
   let q313 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q306
   let q314 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q303
   have q315 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q311 q312 (@RankCircuits.Cash.Proof.aj ℝ q3 q313 q314)
   let q317 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q21) 1 RankCircuits.Cash.Proof.eps
   let q318 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q317
   let q319 := RankCircuits.Cash.Proof.node q60 q318
   have q320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 2 2 q8) rfl
   have q321 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q81 q320
   have q322 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 4 4 q8) rfl
   have q323 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q321 q322
   have q324 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q323 q302
   have q325 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 16 1 q8) rfl
   have q326 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q324 (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p)) q325
   have q327 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 17 17 q8
   have q328 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q327 rfl
   have q329 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q326 q328
   have q330 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 34 1 q8) rfl
   have q331 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q329 (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p)) q330
   have q332 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 35 35 q8
   have q333 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q332 rfl
   have q334 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q331 q333
   have q335 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q334 q55
   have q336 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q335 (@RankCircuits.Cash.Proof.normNeg ℝ _ q5 q21 _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q5) q14) (@RankCircuits.Cash.Proof.aj ℝ _ q52 _)
   have q337 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q336 (cast_spec p)
   have q338 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q339 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q338 (@RankCircuits.Cash.Proof.azr ℝ q3 q52)
   have q340 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q317 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q341 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q317
   have q342 := @RankCircuits.Cash.Proof.left1 ℝ _ q60 q318 q341 RankCircuits.Cash.Proof.z q60 q340 (@RankCircuits.Cash.Proof.azr ℝ q3 q60)
   have q344 := fun (q316 : RankCircuits.Cash.L.D q319 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q53 q23 q339 q342 _ _ 4 _ (@RankCircuits.Cash.L.topD ℝ q3 q52) (@RankCircuits.Cash.L.topD ℝ q3 q21)
     (RankCircuits.Cash.L.packD _ _ q337) q316 (@Eq.refl Bool true)
   have q345 := @RankCircuits.Cash.L.unpackD ℝ q3 q319 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q344)
   have q346 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q310 q315) q345 (@RankCircuits.Cash.Proof.left0 ℝ _ q313 q314 q319 _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q60 q318 q313 _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q313 q318) (@RankCircuits.Cash.Proof.aj ℝ _ q60 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q314))
   have q347 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl
   have q348 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q173
   let q349 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 4 RankCircuits.Cash.Proof.eps)
   have q350 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q349
   let q351 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q173) 1 RankCircuits.Cash.Proof.eps
   have q352 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q351 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q353 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q351 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q354 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q349) 1 RankCircuits.Cash.Proof.eps
   let q355 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q354
   have q356 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q353 (@RankCircuits.Cash.Proof.azl ℝ q3 q355)
   have q357 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q348 q350 q320 q352 q356
   have q358 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q354 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q359 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q353 q358 q26
   have q360 := RankCircuits.Cash.L.negD _ _ 4 q359 (RankCircuits.Cash.L.packD _ _ q357)
   have q361 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q351) (@Eq.refl Bool true)
   have q362 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q354) rfl
   let q363 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q351
   let q364 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q354
   have q365 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q361 q362 (@RankCircuits.Cash.Proof.aj ℝ q3 q363 q364)
   have q366 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q347 q365 q360
   have q367 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q363 q364) RankCircuits.Cash.Proof.Kind.eq q366
   have q368 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q351) rfl
   have q369 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨64, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q354) rfl
   let q370 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q351
   let q371 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q354
   have q372 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q368 q369 (@RankCircuits.Cash.Proof.aj ℝ q3 q370 q371)
   let q373 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 125 RankCircuits.Cash.Proof.eps)
   have q374 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q373
   let q375 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 250 RankCircuits.Cash.Proof.eps)
   have q376 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q375
   let q377 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q373) 1 RankCircuits.Cash.Proof.eps
   have q378 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q377 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q379 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q377 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q380 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q375) 1 RankCircuits.Cash.Proof.eps
   let q381 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q380
   have q382 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q379 (@RankCircuits.Cash.Proof.azl ℝ q3 q381)
   have q383 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q374 q376 q107 q378 q382
   have q384 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q380 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q385 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q377
   let q386 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q377
   let q387 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q380
   have q388 := @RankCircuits.Cash.Proof.both ℝ _ q385 q381 q386 q387 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q379 q384 q26
   have q389 := RankCircuits.Cash.L.negD _ _ 4 q388 (RankCircuits.Cash.L.packD _ _ q383)
   have q390 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q377) (@Eq.refl Bool true)
   have q391 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q380) (@Eq.refl Bool true)
   let q392 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q377
   let q393 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q380
   have q394 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q390 q391 (@RankCircuits.Cash.Proof.aj ℝ q3 q392 q393)
   have q395 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q347 q394 q389
   have q396 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q392 q393) RankCircuits.Cash.Proof.Kind.eq q395
   have q397 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q377) rfl
   have q398 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q380) rfl
   have q399 := @RankCircuits.Cash.Proof.mulL ℝ _ q392 q393 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q385 q381 (RankCircuits.Cash.Proof.node q385 q381) q397 q398 (@RankCircuits.Cash.Proof.aj ℝ q3 q385 q381)
   have q400 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q367 q372) (RankCircuits.Cash.Proof.heqMul _ _ _ q396 q399) (@RankCircuits.Cash.Proof.left1 ℝ _ q370 q371 _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ q385 q381 q371 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q371 q385) (@RankCircuits.Cash.Proof.aj ℝ _ _ q381)) (@RankCircuits.Cash.Proof.aj ℝ _ q370 _))
   have q401 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨50000000, 0, 34657358⟩) rfl
   have q402 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q403 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q404 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q402 q403
   have q405 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q36 q404)
   have q406 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q402 q242 q26
   have q407 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q8 rfl
   have q408 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q41 rfl
   have q409 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q407 q408 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q410 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q401 q409 (RankCircuits.Cash.L.negD _ _ 1 q406 q405)
   have q411 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
     (⟨50000000, 0, 34657358⟩) rfl
   have q412 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q24 q411 q26
   have q413 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q412 q410)
   have q414 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2634418381127731737, 0, 12499999⟩) rfl
   have q415 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2634418381127731737, 0, 12499999⟩) (⟨0, 2634418381127731737, 12499999⟩) q8 rfl
   have q416 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨2634418381127731737, 0, 12499999⟩) (⟨304052986972, 0, 0⟩) q41 rfl
   have q417 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q415 q416 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q418 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q413 q414 q417
   let q419 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 31 RankCircuits.Cash.Proof.eps)
   have q420 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q419
   let q421 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 62 RankCircuits.Cash.Proof.eps)
   have q422 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q421
   let q423 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q419) 1 RankCircuits.Cash.Proof.eps
   have q424 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q423 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q425 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q423 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q426 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q421) 1 RankCircuits.Cash.Proof.eps
   let q427 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q426
   have q428 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q425 (@RankCircuits.Cash.Proof.azl ℝ q3 q427)
   have q429 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q420 q422 q98 q424 q428
   have q430 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q426 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q431 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q425 q430 q26
   have q432 := RankCircuits.Cash.L.negD _ _ 4 q431 (RankCircuits.Cash.L.packD _ _ q429)
   have q433 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q423) rfl
   have q434 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q426) rfl
   have q435 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q433 q434 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q436 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q347 q435 q432
   let q437 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q423
   have q438 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q437 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q426)) RankCircuits.Cash.Proof.Kind.eq q436
   have q439 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q423) rfl
   have q440 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q426) rfl
   have q441 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q439 q440 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q442 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q418 (RankCircuits.Cash.Proof.heqMul _ _ _ q438 q441) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q443 := @RankCircuits.Cash.Proof.ajs ℝ q3 q370 (RankCircuits.Cash.Proof.leaf ⟨0, 2634418381127731737, 12499999⟩ RankCircuits.Cash.Proof.eps)
   let q444 := RankCircuits.Cash.Proof.node q371 q385
   let q445 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q423
   let q446 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨304052986972, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q445
   let q447 := RankCircuits.Cash.Proof.node q444 q446
   have q448 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q444 q446) (@RankCircuits.Cash.Proof.aj ℝ q3 q447 q381)
   let q449 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2634418381127731737, 12499999⟩ RankCircuits.Cash.Proof.eps) q370
   let q450 := RankCircuits.Cash.Proof.node q447 q381
   have q451 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q443 q448 (@RankCircuits.Cash.Proof.aj ℝ q3 q449 q450)
   let q452 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q426
   have q453 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q449 q450) q452
   have q454 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q451 q453
   have q455 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q400 q442 q454
   let q456 := RankCircuits.Cash.Proof.node q60 q370
   have q457 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 2634418381127731737, 12499999⟩ RankCircuits.Cash.Proof.eps) q456
   have q458 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q60 q370) q457
   let q459 := RankCircuits.Cash.Proof.node q313 q318
   let q460 := RankCircuits.Cash.Proof.node q459 q447
   have q461 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q459 q447) (@RankCircuits.Cash.Proof.aj ℝ q3 q460 q381)
   let q462 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2634418381127731737, 12499999⟩ RankCircuits.Cash.Proof.eps) q456
   let q463 := RankCircuits.Cash.Proof.node q460 q381
   have q464 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q458 q461 (@RankCircuits.Cash.Proof.aj ℝ q3 q462 q463)
   have q465 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q462 q463) (RankCircuits.Cash.Proof.node q452 q314)
   have q466 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q464 (@RankCircuits.Cash.Proof.ajs ℝ q3 q314 q452) q465
   have q467 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q346 q455 q466
   let q468 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 17 RankCircuits.Cash.Proof.eps)
   have q469 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q468
   let q470 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 34 RankCircuits.Cash.Proof.eps)
   have q471 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q470
   let q472 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q468) 1 RankCircuits.Cash.Proof.eps
   have q473 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q472 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q474 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q472 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q475 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q470) 1 RankCircuits.Cash.Proof.eps
   let q476 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q475
   have q477 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q474 (@RankCircuits.Cash.Proof.azr ℝ q3 q476)
   have q478 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q469 q471 q328 q473 q477
   have q479 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q478)
   have q480 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q475) (@Eq.refl Bool true)
   have q481 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q472) (@Eq.refl Bool true)
   let q482 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q475
   let q483 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q472
   have q484 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q480 q481 (@RankCircuits.Cash.Proof.aj ℝ q3 q482 q483)
   have q485 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q380 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q486 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q380 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q487 := @RankCircuits.Cash.Proof.left1 ℝ _ q72 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q380) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q380) RankCircuits.Cash.Proof.z q72 q486 (@RankCircuits.Cash.Proof.azr ℝ q3 q72)
   have q488 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q376 q77 q110 q485 q487
   have q489 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q488)
   have q490 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q71) rfl
   have q491 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q380) rfl
   let q492 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q71
   have q493 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q490 q491 (@RankCircuits.Cash.Proof.aj ℝ q3 q492 q387)
   let q495 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q171) 1 RankCircuits.Cash.Proof.eps
   let q496 := RankCircuits.Cash.Proof.node q363 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q495) q158)
   have q497 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q171
   have q498 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q351 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q499 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q495
   have q500 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q160 (@RankCircuits.Cash.Proof.azr ℝ q3 q499)
   have q501 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q498 q500 (@RankCircuits.Cash.Proof.azl ℝ q3 q499)
   have q502 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q348 q156 q497 q82 (@RankCircuits.Cash.Proof.aj ℝ q3 q363 q158) q501
   have q503 := @RankCircuits.Cash.L.weaken ℝ _ q171 1 3 rfl (RankCircuits.Cash.L.refute _ _ q274)
   have q504 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q351 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q505 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q495 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q506 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q505 q264 q26
   have q507 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q504 q506 q26
   have q509 := fun (q494 : RankCircuits.Cash.L.D q496 3) => RankCircuits.Cash.L.orClash _ _ _ _ q502 q503 (RankCircuits.Cash.L.negD _ _ _ q507 q494)
   have q510 := @RankCircuits.Cash.L.unpackD ℝ q3 q496 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q509)
   have q511 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q351) rfl
   have q512 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q495) rfl
   have q513 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q152) rfl
   have q514 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q512 q513 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q515 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q351
   let q516 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q495
   let q517 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q152
   have q518 := @RankCircuits.Cash.Proof.aj ℝ q3 q515 (RankCircuits.Cash.Proof.node q516 q517)
   have q519 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q511 q514 q518
   have q520 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q489 q493) (RankCircuits.Cash.Proof.heqMul _ _ _ q510 q519) (@RankCircuits.Cash.Proof.both ℝ _ q492 q387 q515 _ _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q492 q515) (@RankCircuits.Cash.Proof.right0 ℝ _ q516 q517 q387 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q387 q516) (@RankCircuits.Cash.Proof.aj ℝ _ _ q517)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q521 := RankCircuits.Cash.Proof.node q387 q516
   let q522 := RankCircuits.Cash.Proof.node q482 q521
   have q523 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q482 q521) (@RankCircuits.Cash.Proof.aj ℝ q3 q522 q517)
   let q524 := RankCircuits.Cash.Proof.node q515 q492
   let q525 := RankCircuits.Cash.Proof.node q522 q517
   have q526 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q523 (@RankCircuits.Cash.Proof.aj ℝ q3 q524 q525)
   have q527 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q524 q525) q483
   have q528 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q526 q527
   have q529 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q479 q484) q520 q528
   have q530 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q167
   let q531 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q167) 1 RankCircuits.Cash.Proof.eps
   have q532 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q531 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q533 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q531 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q534 := @RankCircuits.Cash.Proof.left1 ℝ _ q157 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q531) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q531) RankCircuits.Cash.Proof.z q157 q533 (@RankCircuits.Cash.Proof.azr ℝ q3 q157)
   have q535 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q530 q155 q88 q532 q534
   have q536 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q535)
   have q537 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q150) rfl
   have q538 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q531) (@Eq.refl Bool true)
   let q539 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q150
   let q540 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q531
   have q541 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q537 q538 (@RankCircuits.Cash.Proof.aj ℝ q3 q539 q540)
   have q544 := fun (q542 : RankCircuits.Cash.L.D q267 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q178 q156 q262 q263 _ _ 4 3 (@RankCircuits.Cash.L.topD ℝ q3 q177) (@RankCircuits.Cash.L.topD ℝ q3 q151)
     (RankCircuits.Cash.L.negD _ _ 4 q261 q259) (@RankCircuits.Cash.L.negD ℝ _ q267 _ 3 q266 q542) rfl
   have q545 := @RankCircuits.Cash.L.unpackD ℝ q3 q267 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q544)
   have q546 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨110, 0, 0⟩) (⟨110, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q152) rfl
   have q547 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨110, 0, 0⟩) (⟨0, 110, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q237) rfl
   have q548 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q546 q547 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q549 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q536 q541) (RankCircuits.Cash.Proof.heqMul _ _ _ q545 q548) (@RankCircuits.Cash.Proof.both ℝ _ q539 q540 _ _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q539 _) (@RankCircuits.Cash.Proof.ajs ℝ _ q540 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q550 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨4096, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨4096, 0, 0⟩ q6)
   have q551 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q550
   let q552 := RankCircuits.Cash.Proof.leaf ⟨16777216, 0, 0⟩ q15
   let q553 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨16777216, 0, 0⟩ RankCircuits.Cash.Proof.eps) q552
   let q554 := RankCircuits.Cash.Proof.leaf ⟨33554432, 0, 0⟩ q6
   let q555 := RankCircuits.Cash.Proof.node q553 q554
   have q556 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q555
   have q557 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4096, 0, 0⟩) (⟨4096, 0, 0⟩) (⟨16777216, 0, 0⟩) q8 rfl
   have q558 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4096, 0, 0⟩) (⟨4096, 0, 0⟩) (⟨16777216, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q3 q6) rfl
   have q559 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q557 q558 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q560 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4096, 0, 0⟩) (⟨4096, 0, 0⟩) (⟨16777216, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q6) rfl
   have q561 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4096, 0, 0⟩) (⟨4096, 0, 0⟩) (⟨16777216, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q8) rfl
   have q562 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q560 q561 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q552)
   have q563 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨16777216, 0, 0⟩ RankCircuits.Cash.Proof.eps) q552
   have q564 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q6 (⟨16777216, 0, 0⟩) (⟨16777216, 0, 0⟩) (⟨33554432, 0, 0⟩) rfl
   have q565 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨16777216, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨16777216, 0, 0⟩ q6) q552 (RankCircuits.Cash.Proof.leaf
     ⟨16777216, 0, 0⟩ q6) q553 q554 q555 q563 q564 (@RankCircuits.Cash.Proof.aj ℝ q3 q553 q554)
   have q566 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q559 q562 q565
   let q567 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q550) 1 RankCircuits.Cash.Proof.eps
   have q568 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q567 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q569 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q567 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q570 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q555) 1 RankCircuits.Cash.Proof.eps
   let q571 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q570
   have q572 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q569 (@RankCircuits.Cash.Proof.azr ℝ q3 q571)
   have q573 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q551 q556 q566 q568 q572
   have q574 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q573)
   have q575 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q570) (@Eq.refl Bool true)
   have q576 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q567) (@Eq.refl Bool true)
   let q577 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q570
   let q578 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q567
   have q579 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q575 q576 (@RankCircuits.Cash.Proof.aj ℝ q3 q577 q578)
   have q580 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q549 (RankCircuits.Cash.Proof.heqMul _ _ _ q574 q579) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q577 q578 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q577)
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ q578) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q581 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q152 (⟨0, 64, 0⟩) (⟨110, 0, 0⟩) (⟨46, 0, 0⟩) rfl
   let q582 := RankCircuits.Cash.Proof.leaf ⟨46, 0, 0⟩ q152
   have q583 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q581 (@RankCircuits.Cash.Proof.aj ℝ q3 q539 q582)
   let q584 := RankCircuits.Cash.Proof.node q539 q582
   have q585 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q583 (@RankCircuits.Cash.Proof.aj ℝ q3 q584 q577)
   let q586 := RankCircuits.Cash.Proof.node q584 q577
   have q587 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q585 (@RankCircuits.Cash.Proof.aj ℝ q3 q522 q586)
   let q588 := RankCircuits.Cash.Proof.node q522 q586
   have q589 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q587 (@RankCircuits.Cash.Proof.aj ℝ q3 q524 q588)
   let q590 := RankCircuits.Cash.Proof.node q578 q483
   let q591 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 110, 0⟩ q237) q540
   have q592 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q483 q578) (@RankCircuits.Cash.Proof.aj ℝ q3 q590 q591)
   have q593 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q524 q588) (RankCircuits.Cash.Proof.node q590 q591)
   have q594 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q589 q592 q593
   have q595 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q529 q580 q594
   have q596 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q351 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
   have q597 := @RankCircuits.Cash.Proof.left1 ℝ _ q60 q370 q515 RankCircuits.Cash.Proof.z q60 q596 (@RankCircuits.Cash.Proof.azr ℝ q3 q60)
   let q598 := RankCircuits.Cash.Proof.node q60 q492
   have q599 := @RankCircuits.Cash.Proof.right0 ℝ _ q515 q492 q456 q60 q598 q597 (@RankCircuits.Cash.Proof.aj ℝ q3 q60 q492)
   have q600 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 2634418381127731737, 12499999⟩ RankCircuits.Cash.Proof.eps) q598
   have q601 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q599 q600
   have q602 := @RankCircuits.Cash.Proof.right0 ℝ _ q387 q516 q381 RankCircuits.Cash.Proof.z q516 q384 (@RankCircuits.Cash.Proof.azl ℝ q3 q516)
   let q603 := RankCircuits.Cash.Proof.node q482 q516
   have q604 := @RankCircuits.Cash.Proof.right1 ℝ _ q482 q521 q381 q516 q603 q602 (@RankCircuits.Cash.Proof.aj ℝ q3 q482 q516)
   have q605 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q604 (@RankCircuits.Cash.Proof.aj ℝ q3 q603 q586)
   let q606 := RankCircuits.Cash.Proof.node q603 q586
   have q607 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q605 (@RankCircuits.Cash.Proof.aj ℝ q3 q460 q606)
   have q608 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q601 q607 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q609 := RankCircuits.Cash.Proof.node q578 q452
   have q610 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q452 q578) (@RankCircuits.Cash.Proof.aj ℝ q3 q609 q483)
   let q611 := RankCircuits.Cash.Proof.node q609 q483
   let q612 := RankCircuits.Cash.Proof.node q591 q314
   have q613 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q610 (@RankCircuits.Cash.Proof.ajs ℝ q3 q314 q591) (@RankCircuits.Cash.Proof.aj ℝ q3 q611 q612)
   have q614 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2634418381127731737, 12499999⟩ RankCircuits.Cash.Proof.eps) q598)
     (RankCircuits.Cash.Proof.node q460 q606)) (RankCircuits.Cash.Proof.node q611 q612)
   have q615 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q608 q613 q614
   have q616 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q467 q595 q615
   have q617 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨2634418381115231737, 0, 12499999⟩) (⟨0, 2634418381127731737, 12499999⟩) (⟨0, 1, 0⟩) rfl
   have q618 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q144
   have q619 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q620 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q71 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q621 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q59) q126 q60 q492 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q619 q620 q26
   have q622 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q621 (@RankCircuits.Cash.Proof.azl ℝ q3 q144)
   have q623 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q617 q622 q618
   have q624 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 304052982584, 0⟩)
     (⟨304052986972, 0, 0⟩) (⟨4388, 0, 0⟩) rfl
   have q625 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨4388, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q445
   have q626 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q624 q625
   let q627 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨4388, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q445
   have q628 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q626 (@RankCircuits.Cash.Proof.aj ℝ q3 q444 q627)
   let q629 := RankCircuits.Cash.Proof.node q444 q627
   have q630 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q628 (@RankCircuits.Cash.Proof.aj ℝ q3 q459 q629)
   have q631 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q150 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
   have q632 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q152 (⟨0, 16, 0⟩) (⟨46, 0, 0⟩) (⟨30, 0, 0⟩) rfl
   let q633 := RankCircuits.Cash.Proof.leaf ⟨30, 0, 0⟩ q152
   have q634 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q631 q632 (@RankCircuits.Cash.Proof.azl ℝ q3 q633)
   have q635 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q634 (@RankCircuits.Cash.Proof.aj ℝ q3 q633 q577)
   let q636 := RankCircuits.Cash.Proof.node q633 q577
   have q637 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q635 (@RankCircuits.Cash.Proof.aj ℝ q3 q603 q636)
   have q638 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q630 q637 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q639 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q623 q638 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q640 := RankCircuits.Cash.Proof.node q591 q127
   have q641 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q127 q591) (@RankCircuits.Cash.Proof.aj ℝ q3 q640 q314)
   let q642 := RankCircuits.Cash.Proof.node q611 q66
   let q643 := RankCircuits.Cash.Proof.node q640 q314
   have q644 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q66 q611) q641 (@RankCircuits.Cash.Proof.aj ℝ q3 q642 q643)
   let q645 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q144
   have q646 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q645 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q459 q629) (RankCircuits.Cash.Proof.node q603 q636))) (RankCircuits.Cash.Proof.node q642 q643)
   have q647 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q639 q644 q646
   have q648 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q297 q616 q647
   let q650 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q22) 1 RankCircuits.Cash.Proof.eps
   let q651 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 11⟩ q567) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 11⟩ q650))
   have q652 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q22
   have q653 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨64, 0, 0⟩) rfl
   have q654 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (⟨4096, 0, 0⟩) q8 rfl
   have q655 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩)
     (⟨12, 0, 0⟩) rfl
   have q656 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨8, 0, 0⟩) rfl
   have q657 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q8 rfl
   have q658 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩)
     (⟨6, 0, 0⟩) rfl
   have q659 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q8 rfl
   have q660 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨3, 0, 0⟩) rfl
   have q661 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q188 q36 q183 q180 q659 q660
   have q662 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q661 q661 q656 q656 q657 q658
   have q663 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q662 q662 q653 q653 q654 q655
   have q664 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4096, 0, 0⟩) (⟨4096, 0, 0⟩) q8 rfl
   have q665 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4096, 0, 0⟩) (⟨4096, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q6) rfl
   have q666 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q664 q665 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q667 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q650
   have q668 := @RankCircuits.Cash.Proof.ajs ℝ q3 q667 (RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q669 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 12, 0⟩) (⟨12, 0, 0⟩) rfl
   have q670 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q650 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q671 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q650
   have q672 := @RankCircuits.Cash.Proof.left1 ℝ _ q578 q671 q667 RankCircuits.Cash.Proof.z q578 q670 (@RankCircuits.Cash.Proof.azr ℝ q3 q578)
   have q673 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q669 q672 (@RankCircuits.Cash.Proof.azl ℝ q3 q578)
   have q674 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q652 q663 q551 q666 q668 q673
   have q675 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨4096, 0, 0⟩) rfl
   have q676 := @RankCircuits.Cash.L.weaken ℝ _ q22 1 3 rfl (RankCircuits.Cash.L.refute _ _ q33)
   have q677 := RankCircuits.Cash.L.posScaleD _ _ _ _ q675 q666 q676
   have q678 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨12, 0, 0⟩) rfl
   have q679 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨12, 0, 0⟩) (⟨0, 12, 0⟩) q41 rfl
   have q680 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 11⟩) (⟨12, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q567) rfl
   have q681 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 11⟩) (⟨12, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q650) (@Eq.refl Bool true)
   have q682 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 11⟩ q567) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 11⟩ q650) (RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ RankCircuits.Cash.Proof.eps) q578 q671
     (RankCircuits.Cash.Proof.node q578 q671) q680 q681 (@RankCircuits.Cash.Proof.aj ℝ q3 q578 q671)
   have q683 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 12, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q578 q671)
   have q684 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q679 q682 q683
   have q685 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q567 (⟨0, 1, 11⟩) (⟨1, 0, 11⟩) rfl
   have q686 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q650 (⟨1, 0, 11⟩) (⟨0, 1, 11⟩) rfl
   have q687 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 11⟩ q567) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 11⟩ q650) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 11⟩ q567) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 11⟩ q650) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q685 q686 q26
   have q688 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q242 q687 q26
   have q691 := fun (q649 : RankCircuits.Cash.L.D q651 3) => have q689 := (RankCircuits.Cash.L.posScaleD _ _ _ 3 q678 q684 (RankCircuits.Cash.L.negD _ _ _ q688 q649) :);
     (@RankCircuits.Cash.L.orClash ℝ _ q550 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 12, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q578 q671)) RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq q674 q677 q689 :)
   have q692 := @RankCircuits.Cash.L.unpackD ℝ q3 q651 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q691)
   have q693 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (⟨12, 0, 0⟩) q41 rfl
   have q694 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 11⟩) (⟨12, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q567) rfl
   have q695 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 11⟩) (⟨12, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q650) rfl
   let q696 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q567
   have q697 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q694 q695 (@RankCircuits.Cash.Proof.aj ℝ q3 q696 q667)
   have q698 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q696 q667)
   have q699 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q693 q697 q698
   let q700 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 124 RankCircuits.Cash.Proof.eps)
   have q701 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q700
   have q702 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q426 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q703 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q426 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q704 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q700) 1 RankCircuits.Cash.Proof.eps
   let q705 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q704
   have q706 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q703 (@RankCircuits.Cash.Proof.azl ℝ q3 q705)
   have q707 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q422 q701 q101 q702 q706
   have q708 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q704 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q709 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q703 q708 q26
   have q710 := RankCircuits.Cash.L.negD _ _ 4 q709 (RankCircuits.Cash.L.packD _ _ q707)
   have q711 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q426) rfl
   have q712 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q704) rfl
   have q713 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q711 q712 (@RankCircuits.Cash.Proof.aj ℝ _ q427 _)
   have q714 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q347 q713 q710
   have q715 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q427 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q704)) RankCircuits.Cash.Proof.Kind.eq q714
   have q716 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q426) rfl
   have q717 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q704) rfl
   have q718 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q716 q717 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q719 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q692 q699) (RankCircuits.Cash.Proof.heqMul _ _ _ q715 q718) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ q696 q667 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q696 _) (@RankCircuits.Cash.Proof.ajs ℝ _ q667 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q721 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q307 q158) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q472)
   have q722 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q306 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q723 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q306) q153 q307 q158 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q722 q160 q26
   have q724 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q472)
   have q725 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q723 q724
   have q726 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q301 q156 q469 q325 (@RankCircuits.Cash.Proof.aj ℝ q3 q307 q158) q725
   have q732 := fun (q730 : RankCircuits.Cash.L.D q349 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q320 _ _ _ (RankCircuits.Cash.L.refute _ _ q272) (RankCircuits.Cash.L.refute _ _ q272) q730 rfl
   have q734 := fun (q729 : RankCircuits.Cash.L.D q298 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q322 _ _ _ (RankCircuits.Cash.L.refute _ _ q732) (RankCircuits.Cash.L.refute _ _ q732) q729 rfl
   have q736 := fun (q728 : RankCircuits.Cash.L.D q300 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q302 _ _ _ (RankCircuits.Cash.L.refute _ _ q734) (RankCircuits.Cash.L.refute _ _ q734) q728 rfl
   have q738 := fun (q727 : RankCircuits.Cash.L.D q468 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q325 _ _ _ (RankCircuits.Cash.L.refute _ _ q736) (RankCircuits.Cash.L.refute _ _ q270) q727 rfl
   have q739 := @RankCircuits.Cash.L.weaken ℝ _ q468 1 3 rfl (RankCircuits.Cash.L.refute _ _ q738)
   have q740 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q472 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q741 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q306 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q742 := @RankCircuits.Cash.Proof.both ℝ _ q307 q158 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q306) q153 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q741 q264 q26
   have q743 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q742 q740 q26
   have q745 := fun (q720 : RankCircuits.Cash.L.D q721 3) => RankCircuits.Cash.L.orClash _ _ _ _ q726 q739 (RankCircuits.Cash.L.negD _ _ _ q743 q720)
   have q746 := @RankCircuits.Cash.L.unpackD ℝ q3 q721 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q745)
   have q747 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q472) rfl
   have q748 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q306) rfl
   have q749 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q152) rfl
   let q750 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q306
   let q751 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q152
   have q752 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q748 q749 (@RankCircuits.Cash.Proof.aj ℝ q3 q750 q751)
   let q753 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q472
   have q754 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q750 q751) q753
   have q755 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q752 q747 q754
   have q756 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q719 (RankCircuits.Cash.Proof.heqMul _ _ _ q746 q755) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q753 _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ q750 q751 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q750) (@RankCircuits.Cash.Proof.aj ℝ _ _ q751)) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q753 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q753)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q758 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q392 q153) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q704)
   have q759 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q160 (@RankCircuits.Cash.Proof.azr ℝ q3 q392)
   have q760 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q704 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q761 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q759 q760 (@RankCircuits.Cash.Proof.azr ℝ q3 q392)
   have q762 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q701 q156 q374 q104 (@RankCircuits.Cash.Proof.ajs ℝ q3 q705 q158) q761
   have q769 := fun (q767 : RankCircuits.Cash.L.D q132 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q93 _ _ _ (RankCircuits.Cash.L.refute _ _ q282) (RankCircuits.Cash.L.refute _ _ q282) q767 rfl
   have q771 := fun (q766 : RankCircuits.Cash.L.D q419 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q95 _ _ _ (RankCircuits.Cash.L.refute _ _ q769) (RankCircuits.Cash.L.refute _ _ q270) q766 rfl
   have q773 := fun (q765 : RankCircuits.Cash.L.D q421 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q98 _ _ _ (RankCircuits.Cash.L.refute _ _ q771) (RankCircuits.Cash.L.refute _ _ q771) q765 rfl
   have q775 := fun (q764 : RankCircuits.Cash.L.D q700 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q101 _ _ _ (RankCircuits.Cash.L.refute _ _ q773) (RankCircuits.Cash.L.refute _ _ q773) q764 rfl
   have q777 := fun (q763 : RankCircuits.Cash.L.D q373 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q104 _ _ _ (RankCircuits.Cash.L.refute _ _ q775) (RankCircuits.Cash.L.refute _ _ q270) q763 rfl
   have q778 := @RankCircuits.Cash.L.weaken ℝ _ q373 1 3 rfl (RankCircuits.Cash.L.refute _ _ q777)
   have q780 := fun (q757 : RankCircuits.Cash.L.D q758 3) => RankCircuits.Cash.L.orClash _ _ _ _ q762 q778 q757
   have q781 := @RankCircuits.Cash.L.unpackD ℝ q3 q758 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q780)
   have q782 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q704) rfl
   have q783 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q377) rfl
   have q784 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q152) rfl
   let q785 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q152
   have q786 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q783 q784 (@RankCircuits.Cash.Proof.aj ℝ q3 q386 q785)
   let q787 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q704
   have q788 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q386 q785) q787
   have q789 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q786 q782 q788
   let q791 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (A p)) 2 RankCircuits.Cash.Proof.eps
   let q792 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q791
   let q793 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q792) 1 RankCircuits.Cash.Proof.eps
   let q794 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q793
   let q795 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   let q796 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q795
   let q797 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q796) 1 RankCircuits.Cash.Proof.eps
   let q798 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q797
   have q799 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q796
   have q800 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q792
   have q802 := RankCircuits.Cash.Proof.preB (Nat.cast (A p)) _ _ _ 1 1 q8
   have q803 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q802 rfl
   have q808 := fun (q806 : RankCircuits.Cash.L.D q375 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q107 _ _ _ (RankCircuits.Cash.L.refute _ _ q777) (RankCircuits.Cash.L.refute _ _ q777) q806 rfl
   have q810 := fun (q805 : RankCircuits.Cash.L.D q70 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q110 _ _ _ (RankCircuits.Cash.L.refute _ _ q808) (RankCircuits.Cash.L.refute _ _ q808) q805 rfl
   have q812 := fun (q804 : RankCircuits.Cash.L.D q74 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q77 q78 q118 q120 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q810) q804 (RankCircuits.Cash.L.packD _ _ q116)
     (@RankCircuits.Cash.L.topD ℝ q3 q76) rfl
   have q814 := fun (q801 : RankCircuits.Cash.L.D q792 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q803 _ _ _ (RankCircuits.Cash.L.refute _ _ q812) (RankCircuits.Cash.L.refute _ _ q812) q801 rfl
   have q815 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q112) q803
   have q816 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q791 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q817 := @RankCircuits.Cash.Proof.aj ℝ q3 q796 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q791)
   have q818 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q815 q816) q817
   have q820 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q791 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q821 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q820 (@RankCircuits.Cash.Proof.azr ℝ q3 q796)
   have q822 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q793 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q823 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q797
   have q824 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q822 (@RankCircuits.Cash.Proof.azl ℝ q3 q823)
   have q825 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q793 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q826 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q797 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q827 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q825 q826 q26
   have q832 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 3⟩) rfl
   have q833 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q793) rfl
   have q834 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q797) rfl
   have q835 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q833 q834 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q838 := RankCircuits.Cash.Proof.pre q5 4 RankCircuits.Cash.Proof.eps
   let q839 := RankCircuits.Cash.Proof.leaf ⟨281474976710656, 0, 0⟩ q838
   let q840 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨281474976710656, 0, 0⟩ RankCircuits.Cash.Proof.eps) q839
   let q841 := RankCircuits.Cash.Proof.leaf ⟨1688849860263936, 0, 0⟩ q15
   let q842 := RankCircuits.Cash.Proof.node q840 q841
   let q843 := RankCircuits.Cash.Proof.pre q5 3 RankCircuits.Cash.Proof.eps
   let q844 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1125899906842624, 0, 0⟩ q843) (RankCircuits.Cash.Proof.leaf ⟨1125899906842624, 0, 0⟩ q6)
   let q845 := RankCircuits.Cash.Proof.node q842 q844
   let q846 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q845) 1 RankCircuits.Cash.Proof.eps
   have q847 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q845
   have q848 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨281474976710656, 0, 0⟩) rfl
   have q849 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨281474976710656, 0, 0⟩) (⟨1688849860263936, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q15) rfl
   have q850 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨281474976710656, 0, 0⟩) (⟨281474976710656, 0, 0⟩) q8 rfl
   have q851 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨281474976710656, 0, 0⟩) (⟨281474976710656, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q838) rfl
   have q852 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨281474976710656, 0, 0⟩ RankCircuits.Cash.Proof.eps) q839
   have q853 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q850 q851 q852
   have q854 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q853 q849 (@RankCircuits.Cash.Proof.aj ℝ q3 q840 q841)
   have q855 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨281474976710656, 0, 0⟩) (⟨1125899906842624, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q843) rfl
   have q856 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨281474976710656, 0, 0⟩) (⟨1125899906842624, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q6) rfl
   have q857 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q855 q856 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q858 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q854 q857 (@RankCircuits.Cash.Proof.aj ℝ q3 q842 q844)
   have q859 := RankCircuits.Cash.L.posScaleD _ _ _ _ q848 q858 (@RankCircuits.Cash.L.topD ℝ _ _)
   have q861 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q803)
   have q864 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 281474976710655⟩) rfl
   have q865 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1688849860263936, 0, 0⟩) (⟨1, 0, 281474976710655⟩) (⟨6, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q15) rfl
   have q866 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨281474976710656, 0, 0⟩) (⟨1, 0, 281474976710655⟩) (⟨1, 0, 0⟩) q8 rfl
   have q867 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨281474976710656, 0, 0⟩) (⟨1, 0, 281474976710655⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q838) rfl
   have q868 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q866 q867 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q869 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q838)
   have q870 := @RankCircuits.Cash.Proof.aj ℝ q3 q869 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ q15)
   have q871 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q868 q865 q870
   have q872 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1125899906842624, 0, 0⟩) (⟨1, 0, 281474976710655⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q843) rfl
   have q873 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1125899906842624, 0, 0⟩) (⟨1, 0, 281474976710655⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q6) rfl
   have q874 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q872 q873 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q875 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q869 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ q15)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q843) (RankCircuits.Cash.Proof.leaf
     ⟨4, 0, 0⟩ q6))
   have q876 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q871 q874 q875
   have q877 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 281474976710655⟩) (⟨0, 1, 281474976710655⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q795) rfl
   have q878 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q876 q877 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q879 := @RankCircuits.Cash.Rules.castNatAdd ℝ q3 (spec p) 1
   have q880 := @RankCircuits.Cash.Proof.ajs ℝ q3 q21 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q881 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q5) (@RankCircuits.Cash.Proof.normNat ℝ q3 1) q880
   have q882 := @RankCircuits.Cash.Rules.castNatMul ℝ q3 16 (16 * 16)
   have q883 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (⟨256, 0, 0⟩) q8 rfl
   have q884 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 16) (@RankCircuits.Cash.Proof.normNat ℝ q3 16) q883
   have q885 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ q3 16 16) q884
   have q886 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨256, 0, 0⟩) (⟨4096, 0, 0⟩) q8 rfl
   have q887 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 16) q885 q886
   have q888 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q879 q881) (Eq.trans q882 q887) q666
   have q889 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ _ _ _) q888
   have q890 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q889) q566
   have q891 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16777216, 0, 0⟩) (⟨16777216, 0, 0⟩) (⟨281474976710656, 0, 0⟩) q8 rfl
   have q892 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16777216, 0, 0⟩) (⟨16777216, 0, 0⟩) (⟨281474976710656, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q3 q15) rfl
   have q893 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q891 q892 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q894 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16777216, 0, 0⟩) (⟨16777216, 0, 0⟩) (⟨281474976710656, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q15) rfl
   have q895 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16777216, 0, 0⟩) (⟨16777216, 0, 0⟩) (⟨281474976710656, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 2 q8) rfl
   have q896 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q894 q895 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q839)
   have q897 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q15 (⟨281474976710656, 0, 0⟩) (⟨281474976710656, 0, 0⟩) (⟨562949953421312, 0, 0⟩) rfl
   let q898 := RankCircuits.Cash.Proof.leaf ⟨562949953421312, 0, 0⟩ q15
   have q899 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q852 q897 (@RankCircuits.Cash.Proof.aj ℝ q3 q840 q898)
   have q900 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q893 q896 q899
   have q901 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16777216, 0, 0⟩) (⟨33554432, 0, 0⟩) (⟨562949953421312, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q3 q6) rfl
   have q902 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16777216, 0, 0⟩) (⟨33554432, 0, 0⟩) (⟨562949953421312, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 1 q8) rfl
   have q903 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q901 q902 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   let q904 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨562949953421312, 0, 0⟩ q843) (RankCircuits.Cash.Proof.leaf ⟨562949953421312, 0, 0⟩ q6)
   have q905 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q840 q898) q904
   have q906 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q900 q903 q905
   have q907 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨33554432, 0, 0⟩) (⟨33554432, 0, 0⟩) (⟨1125899906842624, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q8) rfl
   have q908 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨33554432, 0, 0⟩) (⟨16777216, 0, 0⟩) (⟨562949953421312, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q6) rfl
   have q909 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨33554432, 0, 0⟩) (⟨16777216, 0, 0⟩) (⟨562949953421312, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 2 q8) rfl
   have q910 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q908 q909 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q911 := @RankCircuits.Cash.Proof.ajs ℝ q3 q904 (RankCircuits.Cash.Proof.leaf ⟨1125899906842624, 0, 0⟩ q15)
   have q912 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q910 q907 q911
   have q913 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q15 (⟨562949953421312, 0, 0⟩) (⟨1125899906842624, 0, 0⟩) (⟨1688849860263936, 0, 0⟩) rfl
   have q914 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q913 (@RankCircuits.Cash.Proof.aj ℝ q3 q840 q841)
   have q915 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q843 (⟨562949953421312, 0, 0⟩) (⟨562949953421312, 0, 0⟩) (⟨1125899906842624, 0, 0⟩) rfl
   have q916 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q6 (⟨562949953421312, 0, 0⟩) (⟨562949953421312, 0, 0⟩) (⟨1125899906842624, 0, 0⟩) rfl
   have q917 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q915 q916 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q918 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q914 q917 (@RankCircuits.Cash.Proof.aj ℝ q3 q842 q844)
   have q919 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q906 q912 q918
   have q920 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q890 q919
   have q921 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ _ _ _) q920
   have q922 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q795 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q923 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q922
   have q924 := @RankCircuits.Cash.Proof.aj ℝ q3 q845 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q795)
   have q925 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q921 q923 q924
   have q926 := @RankCircuits.Cash.Proof.sendCmp ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Fintype.card (Board p)) (((spec p + 1) * (16 * (16 * 16))) ^ 4 :) h
   have q927 := RankCircuits.Cash.Proof.certify _ _ _ _ q925 q926
   have q928 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q864 q878 (RankCircuits.Cash.L.packD _ _ q927)
   have q929 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 281474976710655⟩) (⟨281474976710656, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q795) rfl
   have q930 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q858 q929 q924
   have q931 := RankCircuits.Cash.L.posScaleD _ _ _ _ q848 q930 q928
   have q932 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q795 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q933 := @RankCircuits.Cash.Proof.left1 ℝ _ q845 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q795) q796 RankCircuits.Cash.Proof.z q845 q932 (@RankCircuits.Cash.Proof.azr ℝ q3 q845)
   let q934 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q846
   have q935 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q826 (@RankCircuits.Cash.Proof.azl ℝ q3 q934)
   have q936 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q797 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q937 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q846 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q938 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q936 q937 q26
   have q943 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q797) rfl
   have q944 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q846) rfl
   have q945 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q943 q944 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q949 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 35 RankCircuits.Cash.Proof.eps)
   have q950 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q949
   let q951 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q949) 1 RankCircuits.Cash.Proof.eps
   have q952 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q951 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q953 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q951 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q954 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q56)
   have q955 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q953 q954
   have q956 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q950 q51 q333 q952 q955
   have q957 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q956)
   have q958 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q56) rfl
   have q959 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q951) (@Eq.refl Bool true)
   let q960 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q56
   let q961 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q951
   have q962 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q958 q959 (@RankCircuits.Cash.Proof.aj ℝ q3 q960 q961)
   let q964 := RankCircuits.Cash.Proof.node q138 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q423) q158)
   have q965 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q137 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q966 := @RankCircuits.Cash.Proof.left1 ℝ _ q437 q153 q158 RankCircuits.Cash.Proof.z q437 q160 (@RankCircuits.Cash.Proof.azr ℝ q3 q437)
   have q967 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q137) (RankCircuits.Cash.Proof.node q437 q153) q138 q158 RankCircuits.Cash.Proof.z q437 q437 q965 q966 (@RankCircuits.Cash.Proof.azl ℝ q3 q437)
   have q968 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q133 q156 q420 q95 (@RankCircuits.Cash.Proof.aj ℝ q3 q138 q158) q967
   have q969 := @RankCircuits.Cash.L.weaken ℝ _ q419 1 3 rfl (RankCircuits.Cash.L.refute _ _ q771)
   have q970 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q137 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q971 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q423 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q972 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q971 q264 q26
   have q973 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q970 q972 q26
   have q975 := fun (q963 : RankCircuits.Cash.L.D q964 3) => RankCircuits.Cash.L.orClash _ _ _ _ q968 q969 (RankCircuits.Cash.L.negD _ _ _ q973 q963)
   have q976 := @RankCircuits.Cash.L.unpackD ℝ q3 q964 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q975)
   have q977 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q137) rfl
   have q978 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q423) rfl
   have q979 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q152) rfl
   have q980 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q978 q979 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q981 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q137
   let q982 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q423
   have q983 := @RankCircuits.Cash.Proof.aj ℝ q3 q981 (RankCircuits.Cash.Proof.node q982 (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q152))
   have q984 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q977 q980 q983
   have q985 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q957 q962) (RankCircuits.Cash.Proof.heqMul _ _ _ q976 q984) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q986 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q152 (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) (⟨0, 10, 0⟩) rfl
   let q987 := RankCircuits.Cash.Proof.node q386 q982
   let q988 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q152
   have q989 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q386 q982) q986 (@RankCircuits.Cash.Proof.aj ℝ q3 q987 q988)
   let q990 := RankCircuits.Cash.Proof.node q987 q988
   have q991 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q989 (@RankCircuits.Cash.Proof.aj ℝ q3 q981 q990)
   let q992 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ q793
   let q993 := RankCircuits.Cash.Proof.node q787 q992
   let q994 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ q846
   let q995 := RankCircuits.Cash.Proof.node q993 q960
   let q996 := RankCircuits.Cash.Proof.node q961 q994
   have q997 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q993 q960) (@RankCircuits.Cash.Proof.ajs ℝ q3 q994 q961) (@RankCircuits.Cash.Proof.aj ℝ q3 q995 q996)
   have q998 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q981 q990) (RankCircuits.Cash.Proof.node q995 q996)
   have q999 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q991 q997 q998
   have q1001 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q152 (⟨8, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 2, 0⟩) rfl
   have q1002 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q982
   let q1003 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q982
   have q1004 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1002 (@RankCircuits.Cash.Proof.aj ℝ q3 q386 q1003)
   let q1005 := RankCircuits.Cash.Proof.node q386 q1003
   have q1006 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1004 (@RankCircuits.Cash.Proof.aj ℝ q3 q750 q1005)
   let q1007 := RankCircuits.Cash.Proof.node q750 q1005
   have q1008 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1006 q1001 (@RankCircuits.Cash.Proof.aj ℝ q3 q1007 q785)
   have q1009 := @RankCircuits.Cash.Proof.aj ℝ q3 q981 (RankCircuits.Cash.Proof.node q1007 q785)
   have q1010 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1008 q1009
   have q1011 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q704 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   let q1012 := RankCircuits.Cash.Proof.node q992 q667
   have q1013 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1011 (@RankCircuits.Cash.Proof.ajs ℝ q3 q667 q992) (@RankCircuits.Cash.Proof.azl ℝ q3 q1012)
   have q1014 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1013 (@RankCircuits.Cash.Proof.aj ℝ q3 q1012 q960)
   let q1015 := RankCircuits.Cash.Proof.node q696 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q426)
   let q1016 := RankCircuits.Cash.Proof.node q1015 q753
   let q1017 := RankCircuits.Cash.Proof.node q1012 q960
   have q1018 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1014 (@RankCircuits.Cash.Proof.aj ℝ q3 q1016 q1017)
   have q1019 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q1016 q1017) q996
   have q1020 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1018 q1019
   have q1021 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1010 q1020 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1025 := fun (q1023 : RankCircuits.Cash.L.D q245 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q178 q202 q204 q249 _ _ _ _ (@RankCircuits.Cash.L.topD ℝ q3 q177) q207 q234
     (@RankCircuits.Cash.L.posScaleD ℝ _ _ _ _ 2 q235 q241 (@RankCircuits.Cash.L.negD ℝ _ q245 _ 1 q244 q1023)) rfl
   have q1026 := RankCircuits.Cash.L.negD _ _ _ q244 (RankCircuits.Cash.L.refute _ _ q1025)
   have q1027 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 39⟩ q237)) RankCircuits.Cash.Proof.Kind.ge q1026
   have q1028 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨4400, 0, 0⟩) rfl
   have q1029 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4400, 0, 0⟩) (⟨0, 4400, 0⟩) q41 rfl
   have q1030 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 39⟩) (⟨4400, 0, 0⟩) (⟨110, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q237) rfl
   have q1031 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1029 q1030 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1032 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1027 q1028 q1031
   have q1033 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q169
   have q1034 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q495 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1035 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q495 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1036 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q169) 1 RankCircuits.Cash.Proof.eps
   let q1037 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1036
   have q1038 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1035 (@RankCircuits.Cash.Proof.azl ℝ q3 q1037)
   have q1039 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q497 q1033 q84 q1034 q1038
   have q1040 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q1036 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1041 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1035 q1040 q26
   have q1042 := RankCircuits.Cash.L.negD _ _ 4 q1041 (RankCircuits.Cash.L.packD _ _ q1039)
   have q1043 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q495) rfl
   have q1044 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q1036) rfl
   have q1045 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1043 q1044 (@RankCircuits.Cash.Proof.aj ℝ _ q499 _)
   have q1046 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q347 q1045 q1042
   have q1047 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q499 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1036)) RankCircuits.Cash.Proof.Kind.eq q1046
   have q1048 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q495) rfl
   have q1049 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q1036) rfl
   have q1050 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1048 q1049 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q1052 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q476 q158) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q951)
   have q1053 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q475 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1054 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q475) q153 q476 q158 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1053 q160 q26
   have q1055 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q951)
   have q1056 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1054 q1055
   have q1057 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q471 q156 q950 q330 (@RankCircuits.Cash.Proof.aj ℝ q3 q476 q158) q1056
   have q1061 := fun (q1059 : RankCircuits.Cash.L.D q470 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q328 _ _ _ (RankCircuits.Cash.L.refute _ _ q738) (RankCircuits.Cash.L.refute _ _ q738) q1059 rfl
   have q1063 := fun (q1058 : RankCircuits.Cash.L.D q949 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q330 _ _ _ (RankCircuits.Cash.L.refute _ _ q1061) (RankCircuits.Cash.L.refute _ _ q270) q1058 rfl
   have q1064 := @RankCircuits.Cash.L.weaken ℝ _ q949 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1063)
   have q1065 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q951 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1066 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q475 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1067 := @RankCircuits.Cash.Proof.both ℝ _ q476 q158 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q475) q153 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1066 q264 q26
   have q1068 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1067 q1065 q26
   have q1070 := fun (q1051 : RankCircuits.Cash.L.D q1052 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1057 q1064 (RankCircuits.Cash.L.negD _ _ _ q1068 q1051)
   have q1071 := @RankCircuits.Cash.L.unpackD ℝ q3 q1052 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1070)
   have q1072 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q951) rfl
   have q1073 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q475) rfl
   have q1074 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q152) rfl
   let q1075 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q475
   let q1076 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q152
   have q1077 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1073 q1074 (@RankCircuits.Cash.Proof.aj ℝ q3 q1075 q1076)
   let q1078 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q951
   have q1079 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q1075 q1076) q1078
   have q1080 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1077 q1072 q1079
   let q1082 := RankCircuits.Cash.Proof.node q158 (RankCircuits.Cash.Proof.node q1037 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q531))
   have q1083 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q1036 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1084 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q531)
   have q1085 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1083 q1084
   have q1086 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q160 q1085 q1084
   have q1087 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1033 q156 q530 q86 (@RankCircuits.Cash.Proof.ajs ℝ q3 q1037 q158) q1086
   have q1088 := @RankCircuits.Cash.L.weaken ℝ _ q167 1 3 rfl (RankCircuits.Cash.L.refute _ _ q278)
   have q1089 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q531 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1090 := @RankCircuits.Cash.Proof.both ℝ _ q1037 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q531) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1036) (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ q531) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1040 q1089 q26
   have q1091 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q264 q1090 q26
   have q1093 := fun (q1081 : RankCircuits.Cash.L.D q1082 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1087 q1088 (RankCircuits.Cash.L.negD _ _ _ q1091 q1081)
   have q1094 := @RankCircuits.Cash.L.unpackD ℝ q3 q1082 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1093)
   have q1095 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q152) rfl
   have q1096 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q1036) rfl
   have q1097 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q531) rfl
   let q1098 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q1036
   let q1099 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q531
   have q1100 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1096 q1097 (@RankCircuits.Cash.Proof.aj ℝ q3 q1098 q1099)
   let q1101 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q152
   have q1102 := @RankCircuits.Cash.Proof.aj ℝ q3 q1101 (RankCircuits.Cash.Proof.node q1098 q1099)
   have q1103 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1095 q1100 q1102
   have q1104 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q152 (⟨4, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 28, 0⟩) rfl
   let q1105 := RankCircuits.Cash.Proof.leaf ⟨0, 28, 0⟩ q152
   have q1106 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1104 (@RankCircuits.Cash.Proof.aj ℝ q3 q1075 q1105)
   let q1107 := RankCircuits.Cash.Proof.node q1078 q1099
   have q1108 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q1078 q1099) (@RankCircuits.Cash.Proof.aj ℝ q3 q1098 q1107)
   have q1109 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q1075 q1105) (RankCircuits.Cash.Proof.node q1098 q1107)
   have q1110 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1106 q1108 q1109
   have q1111 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1071 q1080) (RankCircuits.Cash.Proof.heqMul _ _ _ q1094 q1103) q1110
   have q1112 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1047 q1050) q1111 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ q1107 _
     (@RankCircuits.Cash.Proof.right0 ℝ _ q1075 q1105 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q1075) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1105)) (@RankCircuits.Cash.Proof.right0 ℝ _ q1098 q1107 _ _ q1107
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q1036 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q1107)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1107))
   have q1113 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q1032 q1112 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q1107 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q1107) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q1114 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q75 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1115 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q75 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1116 := @RankCircuits.Cash.Proof.left1 ℝ _ q794 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q75) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q75) RankCircuits.Cash.Proof.z q794 q1115 (@RankCircuits.Cash.Proof.azr ℝ q3 q794)
   have q1117 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q78 q800 q803 q1114 q1116
   have q1118 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1117)
   have q1119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q793) rfl
   have q1120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q75) rfl
   let q1121 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ q793
   let q1122 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q75
   have q1123 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1119 q1120 (@RankCircuits.Cash.Proof.aj ℝ q3 q1121 q1122)
   have q1124 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q1113 (RankCircuits.Cash.Proof.heqMul _ _ _ q1118 q1123) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.right1 ℝ _ q1121 q1122 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q1122) (@RankCircuits.Cash.Proof.aj ℝ _ q1121 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q1125 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q354 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1126 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q354 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1127 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q303)
   have q1128 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1126 q1127
   have q1129 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q350 q299 q322 q1125 q1128
   have q1130 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q303 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1131 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q354) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q303) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q354) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q303) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1126 q1130 q26
   have q1132 := RankCircuits.Cash.L.negD _ _ 4 q1131 (RankCircuits.Cash.L.packD _ _ q1129)
   have q1133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q354) rfl
   have q1134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q303) rfl
   let q1135 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q303
   have q1136 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1133 q1134 (@RankCircuits.Cash.Proof.aj ℝ q3 q355 q1135)
   have q1137 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q347 q1136 q1132
   have q1138 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q355 q1135) RankCircuits.Cash.Proof.Kind.eq q1137
   have q1139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q354) rfl
   have q1140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨32, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q303) rfl
   let q1141 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q354
   let q1142 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q303
   have q1143 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1139 q1140 (@RankCircuits.Cash.Proof.aj ℝ q3 q1141 q1142)
   have q1144 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q570 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1145 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q570 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1146 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q570) q934 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q570) RankCircuits.Cash.Proof.z q934 q1145 (@RankCircuits.Cash.Proof.azl ℝ q3 q934)
   have q1147 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q556 q847 q919 q1144 q1146
   have q1148 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q846 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1149 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1145 q1148 q26
   have q1150 := RankCircuits.Cash.L.negD _ _ 4 q1149 (RankCircuits.Cash.L.packD _ _ q1147)
   have q1151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q570) rfl
   have q1152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q846) rfl
   let q1153 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q846
   have q1154 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1151 q1152 (@RankCircuits.Cash.Proof.aj ℝ q3 q571 q1153)
   have q1155 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q347 q1154 q1150
   have q1156 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q571 q1153) RankCircuits.Cash.Proof.Kind.eq q1155
   have q1157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q570) rfl
   have q1158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (⟨0, 1, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q846) rfl
   let q1159 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q570
   let q1160 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ q846
   have q1161 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1157 q1158 (@RankCircuits.Cash.Proof.aj ℝ q3 q1159 q1160)
   have q1162 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1138 q1143) (RankCircuits.Cash.Proof.heqMul _ _ _ q1156 q1161) (@RankCircuits.Cash.Proof.both ℝ _ q1141 q1142 q1159 q1160 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q1141 q1159) (@RankCircuits.Cash.Proof.aj ℝ _ q1142 q1160) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q1163 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 4400, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1141
   let q1164 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q495
   let q1165 := RankCircuits.Cash.Proof.node q1075 q1164
   let q1166 := RankCircuits.Cash.Proof.node q1105 q1159
   have q1167 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q1105 q1159) (@RankCircuits.Cash.Proof.aj ℝ q3 q1165 q1166)
   let q1168 := RankCircuits.Cash.Proof.node q1141 (RankCircuits.Cash.Proof.leaf ⟨0, 4400, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   let q1169 := RankCircuits.Cash.Proof.node q1165 q1166
   have q1170 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1163 q1167 (@RankCircuits.Cash.Proof.aj ℝ q3 q1168 q1169)
   let q1171 := RankCircuits.Cash.Proof.leaf ⟨110, 0, 0⟩ q237
   let q1172 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1171 q1107) q1122
   let q1173 := RankCircuits.Cash.Proof.node q1142 q1160
   let q1174 := RankCircuits.Cash.Proof.node q1172 q1173
   have q1175 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q1172 q1173) (@RankCircuits.Cash.Proof.aj ℝ q3 q1121 q1174)
   have q1176 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q1168 q1169) (RankCircuits.Cash.Proof.node q1121 q1174)
   have q1177 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1170 q1175 q1176
   have q1178 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q1124 q1162 q1177
   have q1179 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨12, 0, 0⟩) (⟨0, 4400, 0⟩)
     (⟨0, 4388, 0⟩) rfl
   have q1180 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 4388, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q982
   have q1181 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1179 q1180
   let q1182 := RankCircuits.Cash.Proof.node q1141 q386
   let q1183 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 4388, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q982
   have q1184 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q386 q1141) q1181 (@RankCircuits.Cash.Proof.aj ℝ q3 q1182 q1183)
   let q1185 := RankCircuits.Cash.Proof.node q1182 q1183
   have q1186 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1184 (@RankCircuits.Cash.Proof.aj ℝ q3 q750 q1185)
   have q1187 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q152 (⟨0, 2, 0⟩) (⟨0, 28, 0⟩) (⟨0, 30, 0⟩) rfl
   let q1188 := RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ q152
   have q1189 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1187 (@RankCircuits.Cash.Proof.aj ℝ q3 q1188 q1159)
   let q1190 := RankCircuits.Cash.Proof.node q1188 q1159
   have q1191 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1189 (@RankCircuits.Cash.Proof.aj ℝ q3 q1165 q1190)
   let q1192 := RankCircuits.Cash.Proof.node q750 q1185
   let q1193 := RankCircuits.Cash.Proof.node q1165 q1190
   have q1194 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1186 q1191 (@RankCircuits.Cash.Proof.aj ℝ q3 q1192 q1193)
   have q1195 := @RankCircuits.Cash.Proof.aj ℝ q3 q981 (RankCircuits.Cash.Proof.node q1192 q1193)
   have q1196 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1194 q1195
   have q1197 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q793 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
   have q1198 := @RankCircuits.Cash.Proof.left0 ℝ _ q992 q667 q1121 RankCircuits.Cash.Proof.z q667 q1197 (@RankCircuits.Cash.Proof.azl ℝ q3 q667)
   have q1199 := @RankCircuits.Cash.Proof.left0 ℝ _ q1012 q960 q1121 q667 (RankCircuits.Cash.Proof.node q667 q960) q1198 (@RankCircuits.Cash.Proof.aj ℝ q3 q667 q960)
   have q1200 := @RankCircuits.Cash.Proof.aj ℝ q3 q1016 (RankCircuits.Cash.Proof.node q667 q960)
   have q1201 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1199 q1200
   have q1202 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q951 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q1203 := @RankCircuits.Cash.Proof.right0 ℝ _ q1078 q1099 q961 RankCircuits.Cash.Proof.z q1099 q1202 (@RankCircuits.Cash.Proof.azl ℝ q3 q1099)
   let q1204 := RankCircuits.Cash.Proof.node q1171 q1099
   have q1205 := @RankCircuits.Cash.Proof.right1 ℝ _ q1171 q1107 q961 q1099 q1204 q1203 (@RankCircuits.Cash.Proof.aj ℝ q3 q1171 q1099)
   have q1206 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1205 (@RankCircuits.Cash.Proof.aj ℝ q3 q1204 q1122)
   have q1207 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q846 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
   have q1208 := @RankCircuits.Cash.Proof.right1 ℝ _ q1142 q1160 q994 RankCircuits.Cash.Proof.z q1142 q1207 (@RankCircuits.Cash.Proof.azr ℝ q3 q1142)
   have q1209 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q1204 q1122) q1142
   have q1210 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1206 q1208 q1209
   have q1211 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1201 q1210 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1212 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1196 q1211 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1214 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q137 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q1215 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q1216 := @RankCircuits.Cash.Proof.left1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q144 q981 RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q1214 q1215
   have q1217 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q306 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
   have q1218 := @RankCircuits.Cash.Proof.left0 ℝ _ q313 q318 q750 RankCircuits.Cash.Proof.z q318 q1217 (@RankCircuits.Cash.Proof.azl ℝ q3 q318)
   have q1219 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q354 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q1220 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1219 q379 q26
   have q1221 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4388, 0, 0⟩) (⟨0, 4388, 0⟩) rfl
   have q1222 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q423 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
   have q1223 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1221 q1222 q26
   have q1224 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1220 q1223 q26
   have q1225 := @RankCircuits.Cash.Proof.both ℝ _ q459 q629 q750 q1185 q318 RankCircuits.Cash.Proof.z q318 q1218 q1224 (@RankCircuits.Cash.Proof.azr ℝ q3 q318)
   have q1226 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q475 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q1227 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q495 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
   have q1228 := @RankCircuits.Cash.Proof.both ℝ _ q482 q516 q1075 q1164 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1226 q1227 q26
   have q1229 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q152 (⟨30, 0, 0⟩) (⟨0, 30, 0⟩) rfl
   have q1230 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q570 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q1231 := @RankCircuits.Cash.Proof.both ℝ _ q633 q577 q1188 q1159 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1229 q1230 q26
   have q1232 := @RankCircuits.Cash.Proof.both ℝ _ q603 q636 q1165 q1190 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1228 q1231 q26
   have q1233 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q459 q629) (RankCircuits.Cash.Proof.node q603 q636) q1192 q1193 q318 RankCircuits.Cash.Proof.z q318 q1225 q1232 (@RankCircuits.Cash.Proof.azr ℝ q3 q318)
   have q1234 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q318
   have q1235 := @RankCircuits.Cash.Proof.both ℝ _ q645 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q459 q629) (RankCircuits.Cash.Proof.node q603 q636)) q981 (RankCircuits.Cash.Proof.node q1192 q1193)
     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q318 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q318) q1216 q1233 q1234
   have q1236 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q472 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q1237 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q567 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1238 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q426 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q1239 := @RankCircuits.Cash.Proof.both ℝ _ q578 q452 q696 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q426) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1237 q1238 q26
   have q1240 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1239 q1236 q26
   have q1241 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q56 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q1242 := @RankCircuits.Cash.Proof.right1 ℝ _ q667 q960 q66 RankCircuits.Cash.Proof.z q667 q1241 (@RankCircuits.Cash.Proof.azr ℝ q3 q667)
   have q1243 := @RankCircuits.Cash.Proof.both ℝ _ q611 q66 q1016 (RankCircuits.Cash.Proof.node q667 q960) RankCircuits.Cash.Proof.z q667 q667 q1240 q1242 (@RankCircuits.Cash.Proof.azl ℝ q3 q667)
   have q1244 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q75 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q1245 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q237 (⟨0, 110, 0⟩) (⟨110, 0, 0⟩) rfl
   have q1246 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q531 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q1247 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 110, 0⟩ q237) q540 q1171 q1099 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1245 q1246 q26
   have q1248 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1247 q1244 q26
   have q1249 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q303 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
   have q1250 := @RankCircuits.Cash.Proof.both ℝ _ q640 q314 (RankCircuits.Cash.Proof.node q1204 q1122) q1142 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1248 q1249 q26
   have q1251 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1243 q1250 (@RankCircuits.Cash.Proof.azr ℝ q3 q667)
   have q1252 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1235 q1251 (@RankCircuits.Cash.Proof.aj ℝ _ _ q667)
   have q1255 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1256 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1255 q340 q26
   have q1257 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q650 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1258 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q318) q667 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q341) q671 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1256 q1257 q26
   have q1259 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1255 q1257 q26
   have q1260 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q152 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1261 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q152 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1262 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1261 (@RankCircuits.Cash.Proof.azr ℝ q3 q363)
   have q1263 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q156 q348 q80 q1260 q1262
   have q1264 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1263)
   have q1265 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨64, 0, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q152) rfl
   have q1266 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q368 q1265 (@RankCircuits.Cash.Proof.aj ℝ _ q370 _)
   have q1267 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1264 q1266) (RankCircuits.Cash.Proof.heqMul _ _ _ q123 q128) (@RankCircuits.Cash.Proof.right0 ℝ _ q126 q127 _ _ _
     (@RankCircuits.Cash.Proof.left0 ℝ _ q370 _ q126 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q370 q126) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q127))
   let q1268 := RankCircuits.Cash.Proof.node q370 q126
   have q1269 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q152 (⟨0, 128, 0⟩) (⟨0, 16, 0⟩) (⟨0, 144, 0⟩) rfl
   let q1270 := RankCircuits.Cash.Proof.leaf ⟨0, 144, 0⟩ q152
   have q1271 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1269 (@RankCircuits.Cash.Proof.aj ℝ q3 q290 q1270)
   let q1272 := RankCircuits.Cash.Proof.node q1268 q144
   let q1273 := RankCircuits.Cash.Proof.node q290 q1270
   have q1274 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q1268 q144) q1271 (@RankCircuits.Cash.Proof.aj ℝ q3 q1272 q1273)
   have q1275 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q1272 q1273) q127
   have q1276 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1274 q1275
   have q1277 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1267 q295 q1276
   have q1278 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨5997589521629201137, 0, 12499999⟩) rfl
   have q1279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5997589521629201137, 0, 12499999⟩) (⟨5997589521629201137, 0, 12499999⟩) q8 rfl
   have q1280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨5997589521629201137, 0, 12499999⟩) (⟨0, 692215403384, 0⟩) q41 rfl
   have q1281 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1279 q1280 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1282 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q45 q1278 q1281
   have q1283 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨5997589521629201137, 0, 12499999⟩ RankCircuits.Cash.Proof.eps) q1272
   have q1284 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 692215403384, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1273
   let q1285 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨5997589521629201137, 0, 12499999⟩ RankCircuits.Cash.Proof.eps) q1272
   let q1286 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 692215403384, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1273
   have q1287 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1283 q1284 (@RankCircuits.Cash.Proof.aj ℝ q3 q1285 q1286)
   have q1288 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q1285 q1286) q127
   have q1289 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1287 q1288
   have q1290 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q1282 q1277 q1289
   have q1291 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨5997589521641701137, 0, 12499999⟩) rfl
   have q1292 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5997589521641701137, 0, 12499999⟩) (⟨0, 5997589521641701137, 12499999⟩) q8 rfl
   have q1293 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨5997589521641701137, 0, 12499999⟩) (⟨692215413372, 0, 0⟩) q41 rfl
   have q1294 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1292 q1293 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1295 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q413 q1291 q1294
   have q1296 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨692215413372, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q445
   let q1297 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨692215413372, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q445
   have q1298 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 5997589521641701137, 12499999⟩ RankCircuits.Cash.Proof.eps) q1297
   have q1299 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1296 q1298
   have q1300 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 5997589521641701137, 12499999⟩ RankCircuits.Cash.Proof.eps) q1297) q452
   have q1301 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1299 q1300
   have q1302 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q1295 (RankCircuits.Cash.Proof.heqMul _ _ _ q438 q441) q1301
   let q1303 := RankCircuits.Cash.Proof.node q385 q1297
   have q1304 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q385 q1297) (@RankCircuits.Cash.Proof.aj ℝ q3 q1303 q381)
   let q1305 := RankCircuits.Cash.Proof.node q1303 q381
   have q1306 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 5997589521641701137, 12499999⟩ RankCircuits.Cash.Proof.eps) q1305
   have q1307 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1304 q1306
   have q1308 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 5997589521641701137, 12499999⟩ RankCircuits.Cash.Proof.eps) q1305) q452
   have q1309 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1307 q1308
   have q1310 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q396 q399) q1302 q1309
   have q1311 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨250, 0, 0⟩) (⟨250, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q152) rfl
   have q1312 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨250, 0, 0⟩) (⟨0, 250, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q237) rfl
   have q1313 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1311 q1312 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q1314 := RankCircuits.Cash.Proof.leaf ⟨250, 0, 0⟩ q152
   let q1315 := RankCircuits.Cash.Proof.leaf ⟨0, 250, 0⟩ q237
   let q1316 := RankCircuits.Cash.Proof.node q1315 q540
   have q1317 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q539 q1314) q1316
   have q1318 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q539 q1314) (@RankCircuits.Cash.Proof.ajs ℝ q3 q540 q1315) q1317
   have q1319 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q536 q541) (RankCircuits.Cash.Proof.heqMul _ _ _ q545 q1313) q1318
   have q1320 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1319 (RankCircuits.Cash.Proof.heqMul _ _ _ q574 q579) (@RankCircuits.Cash.Proof.both ℝ _ _ q1316 q577 q578 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q577)
     (@RankCircuits.Cash.Proof.ajs ℝ _ q1316 q578) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q1321 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q152 (⟨0, 64, 0⟩) (⟨250, 0, 0⟩) (⟨186, 0, 0⟩) rfl
   let q1322 := RankCircuits.Cash.Proof.leaf ⟨186, 0, 0⟩ q152
   have q1323 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1321 (@RankCircuits.Cash.Proof.aj ℝ q3 q539 q1322)
   let q1324 := RankCircuits.Cash.Proof.node q539 q1322
   have q1325 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1323 (@RankCircuits.Cash.Proof.aj ℝ q3 q1324 q577)
   let q1326 := RankCircuits.Cash.Proof.node q1324 q577
   have q1327 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1325 (@RankCircuits.Cash.Proof.aj ℝ q3 q521 q1326)
   let q1328 := RankCircuits.Cash.Proof.node q521 q1326
   have q1329 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1327 (@RankCircuits.Cash.Proof.aj ℝ q3 q524 q1328)
   have q1330 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q524 q1328) (RankCircuits.Cash.Proof.node q578 q1316)
   have q1331 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1329 q1330
   have q1332 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q520 q1320 q1331
   have q1333 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 5997589521641701137, 12499999⟩ RankCircuits.Cash.Proof.eps) q524
   let q1334 := RankCircuits.Cash.Proof.node q516 q1326
   have q1335 := @RankCircuits.Cash.Proof.right0 ℝ _ q521 q1326 q381 q516 q1334 q602 (@RankCircuits.Cash.Proof.aj ℝ q3 q516 q1326)
   have q1336 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1335 (@RankCircuits.Cash.Proof.aj ℝ q3 q1303 q1334)
   let q1337 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 5997589521641701137, 12499999⟩ RankCircuits.Cash.Proof.eps) q524
   let q1338 := RankCircuits.Cash.Proof.node q1303 q1334
   have q1339 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1333 q1336 (@RankCircuits.Cash.Proof.aj ℝ q3 q1337 q1338)
   have q1340 := @RankCircuits.Cash.Proof.right0 ℝ _ q578 q1316 q452 q609 (RankCircuits.Cash.Proof.node q609 q1316) (@RankCircuits.Cash.Proof.ajs ℝ q3 q452 q578) (@RankCircuits.Cash.Proof.aj ℝ q3 q609 q1316)
   have q1341 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q1337 q1338) (RankCircuits.Cash.Proof.node q609 q1316)
   have q1342 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1339 q1340 q1341
   have q1343 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q1310 q1332 q1342
   have q1344 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨5997589521629201137, 0, 12499999⟩) (⟨0, 5997589521641701137, 12499999⟩) (⟨0, 1, 0⟩) rfl
   have q1345 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q596 q620 q26
   have q1346 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1345 (@RankCircuits.Cash.Proof.azl ℝ q3 q144)
   have q1347 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1344 q1346 q618
   have q1348 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q152 (⟨0, 144, 0⟩) (⟨186, 0, 0⟩) (⟨42, 0, 0⟩) rfl
   have q1349 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q631 q1348 (@RankCircuits.Cash.Proof.azl ℝ _ _)
   let q1350 := RankCircuits.Cash.Proof.leaf ⟨42, 0, 0⟩ q152
   have q1351 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1349 (@RankCircuits.Cash.Proof.aj ℝ q3 q1350 q577)
   let q1352 := RankCircuits.Cash.Proof.node q1350 q577
   have q1353 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1351 (@RankCircuits.Cash.Proof.aj ℝ q3 q516 q1352)
   have q1354 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 692215403384, 0⟩)
     (⟨692215413372, 0, 0⟩) (⟨9988, 0, 0⟩) rfl
   have q1355 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨9988, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q445
   have q1356 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1354 q1355
   let q1357 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨9988, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q445
   have q1358 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1356 (@RankCircuits.Cash.Proof.aj ℝ q3 q385 q1357)
   let q1359 := RankCircuits.Cash.Proof.node q385 q1357
   let q1360 := RankCircuits.Cash.Proof.node q516 q1352
   have q1361 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1358 q1353 (@RankCircuits.Cash.Proof.aj ℝ q3 q1359 q1360)
   let q1362 := RankCircuits.Cash.Proof.node q1359 q1360
   have q1363 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1347 q1361 (@RankCircuits.Cash.Proof.aj ℝ q3 q645 q1362)
   let q1364 := RankCircuits.Cash.Proof.node q1316 q127
   have q1365 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q127 q1316) (@RankCircuits.Cash.Proof.aj ℝ q3 q609 q1364)
   have q1366 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q645 q1362) (RankCircuits.Cash.Proof.node q609 q1364)
   have q1367 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1363 q1365 q1366
   have q1368 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q1290 q1343 q1367
   let q1369 := RankCircuits.Cash.Proof.node q1005 q988
   have q1370 := @RankCircuits.Cash.Proof.right0 ℝ _ q987 q988 (RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1005 q1369 q1004 (@RankCircuits.Cash.Proof.aj ℝ q3 q1005 q988)
   have q1371 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1370 (@RankCircuits.Cash.Proof.aj ℝ q3 q981 q1369)
   let q1372 := RankCircuits.Cash.Proof.node q1015 q1012
   have q1373 := @RankCircuits.Cash.Proof.left1 ℝ _ q1015 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q704) q667) q993 q1012 q1372 q1013 (@RankCircuits.Cash.Proof.aj ℝ q3 q1015 q1012)
   have q1374 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1373 (@RankCircuits.Cash.Proof.aj ℝ q3 q1372 q994)
   have q1375 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q981 q1369) (RankCircuits.Cash.Proof.node q1372 q994)
   have q1376 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1371 q1374 q1375
   have q1378 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1047 q1050) (RankCircuits.Cash.Proof.heqMul _ _ _ q1094 q1103) (@RankCircuits.Cash.Proof.both ℝ _ q1164 _ q1101 _ _ q1099 _
     (@RankCircuits.Cash.Proof.aj ℝ _ q1164 q1101) (@RankCircuits.Cash.Proof.right0 ℝ _ q1098 q1099 _ _ q1099 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q1036 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ q3 q1099))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q1099))
   have q1379 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨10000, 0, 0⟩) rfl
   have q1380 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) q41 rfl
   have q1381 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 39⟩) (⟨10000, 0, 0⟩) (⟨250, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q237) rfl
   have q1382 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1380 q1381 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1383 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1027 q1379 q1382
   let q1384 := RankCircuits.Cash.Proof.node q1164 q1101
   have q1385 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 10000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1384
   let q1386 := RankCircuits.Cash.Proof.leaf ⟨250, 0, 0⟩ q237
   let q1387 := RankCircuits.Cash.Proof.node q1386 q1099
   have q1388 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 10000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1384) q1387
   have q1389 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1385 (@RankCircuits.Cash.Proof.aj ℝ q3 q1386 q1099) q1388
   have q1390 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q1383 q1378 q1389
   have q1391 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q1390 (RankCircuits.Cash.Proof.heqMul _ _ _ q1118 q1123) (@RankCircuits.Cash.Proof.left1 ℝ _ _ q1387 _ _ _
     (@RankCircuits.Cash.Proof.right1 ℝ _ q1121 q1122 q1387 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1387 q1122) (@RankCircuits.Cash.Proof.aj ℝ _ q1121 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q1392 := RankCircuits.Cash.Proof.node q1101 q1159
   have q1393 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q1101 q1159) (@RankCircuits.Cash.Proof.aj ℝ q3 q1164 q1392)
   let q1394 := RankCircuits.Cash.Proof.node q1164 q1392
   have q1395 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 10000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1394
   have q1396 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1393 q1395
   let q1397 := RankCircuits.Cash.Proof.node q1387 q1122
   let q1398 := RankCircuits.Cash.Proof.node q1397 q1160
   have q1399 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q1397 q1160) (@RankCircuits.Cash.Proof.aj ℝ q3 q1121 q1398)
   have q1400 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 10000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1394) (RankCircuits.Cash.Proof.node q1121 q1398)
   have q1401 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1396 q1399 q1400
   have q1402 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q1391 (RankCircuits.Cash.Proof.heqMul _ _ _ q1156 q1161) q1401
   have q1403 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨12, 0, 0⟩) (⟨0, 10000, 0⟩)
     (⟨0, 9988, 0⟩) rfl
   have q1404 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 9988, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q982
   have q1405 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1403 q1404
   let q1406 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 9988, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q982
   have q1407 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1405 (@RankCircuits.Cash.Proof.aj ℝ q3 q386 q1406)
   have q1408 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q152 (⟨0, 10, 0⟩) (⟨0, 32, 0⟩) (⟨0, 42, 0⟩) rfl
   let q1409 := RankCircuits.Cash.Proof.leaf ⟨0, 42, 0⟩ q152
   have q1410 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1408 (@RankCircuits.Cash.Proof.aj ℝ q3 q1409 q1159)
   let q1411 := RankCircuits.Cash.Proof.node q1409 q1159
   have q1412 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1410 (@RankCircuits.Cash.Proof.aj ℝ q3 q1164 q1411)
   let q1413 := RankCircuits.Cash.Proof.node q386 q1406
   let q1414 := RankCircuits.Cash.Proof.node q1164 q1411
   have q1415 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1407 q1412 (@RankCircuits.Cash.Proof.aj ℝ q3 q1413 q1414)
   let q1416 := RankCircuits.Cash.Proof.node q1413 q1414
   have q1417 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1415 (@RankCircuits.Cash.Proof.aj ℝ q3 q981 q1416)
   have q1418 := @RankCircuits.Cash.Proof.right1 ℝ _ q1397 q1160 q994 RankCircuits.Cash.Proof.z q1397 q1207 (@RankCircuits.Cash.Proof.azr ℝ q3 q1397)
   let q1419 := RankCircuits.Cash.Proof.node q1015 q667
   have q1420 := @RankCircuits.Cash.Proof.left1 ℝ _ q1015 q1012 q1121 q667 q1419 q1198 (@RankCircuits.Cash.Proof.aj ℝ q3 q1015 q667)
   have q1421 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1420 q1418 (@RankCircuits.Cash.Proof.aj ℝ q3 q1419 q1397)
   have q1422 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q981 q1416) (RankCircuits.Cash.Proof.node q1419 q1397)
   have q1423 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1417 q1421 q1422
   have q1425 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨9988, 0, 0⟩) (⟨0, 9988, 0⟩) rfl
   have q1426 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1425 q1222 q26
   have q1427 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q379 q1426 q26
   have q1428 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q152 (⟨42, 0, 0⟩) (⟨0, 42, 0⟩) rfl
   have q1429 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1428 q1230 q26
   have q1430 := @RankCircuits.Cash.Proof.both ℝ _ q516 q1352 q1164 q1411 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1227 q1429 q26
   have q1431 := @RankCircuits.Cash.Proof.both ℝ _ q1359 q1360 q1413 q1414 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1427 q1430 q26
   have q1432 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1216 q1431 q1215
   have q1433 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1239 (@RankCircuits.Cash.Proof.azl ℝ q3 q667)
   have q1434 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q237 (⟨0, 250, 0⟩) (⟨250, 0, 0⟩) rfl
   have q1435 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1434 q1246 q26
   have q1436 := @RankCircuits.Cash.Proof.both ℝ _ q1316 q127 q1387 q1122 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1435 q1244 q26
   have q1437 := @RankCircuits.Cash.Proof.both ℝ _ q609 q1364 q1419 q1397 q667 RankCircuits.Cash.Proof.z q667 q1433 q1436 (@RankCircuits.Cash.Proof.azr ℝ q3 q667)
   have q1438 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q667
   have q1439 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1432 q1437 q1438
   have q1442 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1255 (@RankCircuits.Cash.Proof.azl ℝ q3 q667)
   have q1443 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q341 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q341 q24
     (@RankCircuits.Cash.Proof.azl ℝ q3 q341)
   have q1444 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q341) q671 (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q667 q341 RankCircuits.Cash.Proof.z q341 q1443 q670 (@RankCircuits.Cash.Proof.azr ℝ q3 q341)
   have q1445 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q24 q670 q26
   have q1446 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q21 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q21 q1255
     (@RankCircuits.Cash.Proof.azl ℝ q3 q21)
   have q1447 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1448 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q24 q1447 q26
   have q1449 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q15))
   have q1451 := fun (q1 : (¬q2 ≤ Nat.cast (A p) ^ 2 :)) => have q819 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q818 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q829 := (fun
     (q790 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q794 q798) 5) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q799 q800 q821 q824 _ _ 1 6 (@RankCircuits.Cash.L.topD ℝ q3 q796) (RankCircuits.Cash.L.refute _ _ q814)
     (RankCircuits.Cash.L.packD _ _ q819) (RankCircuits.Cash.L.negD _ _ _ q827 q790) (@Eq.refl Bool true) :); have q830 := (RankCircuits.Cash.L.negD _ _ _ q827 (RankCircuits.Cash.L.refute _ _ q829) :);
     have q831 := (@RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q793) q823) RankCircuits.Cash.Proof.Kind.gt q830 :);
     have q836 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q831 q832 q835 :); have q863 := (fun (q860 : RankCircuits.Cash.L.D q796 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q799 q800 q821 q824 _ 5 1 7 q860 q861
     (RankCircuits.Cash.L.packD _ _ q819) (@RankCircuits.Cash.L.negD ℝ _ _ _ 7 q827 (@RankCircuits.Cash.L.topD ℝ _ _)) rfl :); have q940 := (fun (q837 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q823 (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q846)) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q847 q799 q933 q935 _ _ _ 2 q859 (RankCircuits.Cash.L.refute _ _ q863) q931 (RankCircuits.Cash.L.negD _ _ _ q938 q837) (@Eq.refl Bool true) :);
     have q941 := (RankCircuits.Cash.L.negD _ _ _ q938 (RankCircuits.Cash.L.refute _ _ q940) :); have q942 := (@RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q798 q934) RankCircuits.Cash.Proof.Kind.ge q941 :);
     have q946 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q942 q832 q945 :); have q947 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q836 q946
     (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q797 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q948 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q781 q789) q947 (@RankCircuits.Cash.Proof.left1 ℝ _ _ q787 _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ q787 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q787 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q1000 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q948 q985 q999 :);
     have q1022 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q756 q1000 q1021 :);
     have q1213 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q1022 q1178 q1212 :);
     have q1253 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q648 q1213 q1252 :); have q1254 := (RankCircuits.Cash.L.packD _ RankCircuits.Cash.Proof.Kind.gt q1253 :);
     have q1377 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q719 (@RankCircuits.Cash.Proof.hadd ℝ _ _ _ _ _ _ q948 (RankCircuits.Cash.Proof.heqMul _ _ _ q976 q984)
     (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q991 (@RankCircuits.Cash.Proof.aj ℝ _ _ _))) q1376 :);
     have q1424 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q1377 q1402 q1423 :);
     have q1440 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q1368 q1424 q1439 :); have q1441 := (RankCircuits.Cash.L.packD _ RankCircuits.Cash.Proof.Kind.gt q1440 :);
     (RankCircuits.Cash.L.Triangle.conflict _ _ _ _ _ _ _ _ _ _ _ q880 q652 q23 q4 q1442 q1444 q1445 q1446 q19 _ _ _ 2 2 7 (RankCircuits.Cash.L.refute _ _ q33) (@RankCircuits.Cash.L.topD ℝ q3 q21) q34
        (RankCircuits.Cash.L.negD _ _ 1 q1258 q1254) (RankCircuits.Cash.L.negD _ _ 1 q1259 q1441) (RankCircuits.Cash.L.negD _ _ _ q1448 q1449) (@Eq.refl Bool true) :)
   exact Classical.byContradiction q1451)
end Stage

/-- Gate channel: block and bit. -/
@[ext] structure PortID where
  block : Block
  bit : ℕ

/-- Global edge (one-bit step context). -/
@[ext] structure Step (p : Stage) where
  s : Board p
  i : Hue
  active : Pending s i

namespace Step
variable (f : Step p)

def t := f.s.push f.i 1
def a := block f.s f.i

def r : Rise p :=
  ⟨f.s.toShape, f.t.toShape,f.i,f.s.push_move _ _ f.active⟩

/-- Context-independent step ID (block and count). -/
def id : PortID := ⟨f.a,f.r.bit⟩

@[simp] theorem src : f.r.src = f.s.toShape := rfl
@[simp] theorem dst : f.r.dst = f.t.toShape := rfl
@[simp] theorem hue : f.r.hue = f.i := rfl

def encode (p : Stage) : Step p ↪ Board p × Hue :=
  ⟨fun f => (f.s,f.i), fun _ _ e => Step.ext (congrArg Prod.fst e) (congrArg Prod.snd e)⟩

instance : Fintype (Step p) := Fintype.ofInjective _ (encode p).injective

end Step

namespace Stage
theorem card_step (p : Stage) :
    (Fintype.card (Step p) : ℝ) ≤ (p.A:ℝ)^3 := by
  have h := Fintype.card_le_of_embedding (Step.encode p)
  rw [Fintype.card_prod,hue_card] at h
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast (A p)
   let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q5 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Fintype.card (Board p))) 1 RankCircuits.Cash.Proof.eps
   let q6 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5
   let q7 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q6) 1 RankCircuits.Cash.Proof.eps
   let q8 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
   let q9 := RankCircuits.Cash.Proof.pre q2 2 RankCircuits.Cash.Proof.eps
   let q10 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9)) 1 RankCircuits.Cash.Proof.eps
   let q11 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   let q12 := RankCircuits.Cash.Proof.node q8 q11
   have q13 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q6
   have q15 := @RankCircuits.Cash.L.linkOne ℝ q4 RankCircuits.Cash.L.Rules.realLaw
   have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q17 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q16 (@RankCircuits.Cash.Proof.azl ℝ q4 q6)
   have q18 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
   have q19 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast (Fintype.card (Board p)))
   have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q21 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q20
   have q22 := @RankCircuits.Cash.Proof.ajs ℝ q4 q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q23 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q19 q21 q22
   have q24 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q23 (And.left (card_board p))
   have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q26 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
   have q27 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q16 q25 q26
   have q28 := RankCircuits.Cash.L.negD _ _ 5 q27 (RankCircuits.Cash.L.packD _ _ q24)
   have q29 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q30 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q20 q29 q26
   have q32 := fun (q14 : RankCircuits.Cash.L.D q6 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q13 q15 q17 (@RankCircuits.Cash.Proof.azr ℝ q4 q8) _ 1 5 _ q14 (RankCircuits.Cash.L.packD _ _ q18)
     (RankCircuits.Cash.L.negD _ _ 6 q30 q28) (@RankCircuits.Cash.L.topD ℝ q4 q8) rfl
   have q33 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
   have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q33) rfl
   have q35 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q34
   have q36 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q35 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q6 _ q19 q25) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q37 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q36 (And.right (card_board p))
   have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q39 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q29 q38 q26
   have q40 := RankCircuits.Cash.L.negD _ _ 5 q39 (RankCircuits.Cash.L.packD _ _ q37)
   have q42 := fun (q3 : RankCircuits.Cash.L.D q12 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q13 (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.Proof.left1 ℝ _ q6 _ _ _ q6
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q6)) (@RankCircuits.Cash.Proof.left1 ℝ _ q8 q11 _ _ q8 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q10 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q8)) _ _ 6 _
     (RankCircuits.Cash.L.refute _ _ q32) (@RankCircuits.Cash.L.topD ℝ _ _) q40 q3 rfl
   have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q44 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q45 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q43 q44 q26
   have q46 := RankCircuits.Cash.L.negD _ _ _ q45 (RankCircuits.Cash.L.refute _ _ q42)
   let q47 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7
   let q48 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   have q49 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q47 q48) RankCircuits.Cash.Proof.Kind.ge q46
   have q50 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
   have q51 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q53 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
   have q54 := RankCircuits.Cash.L.log2Upper _ _ q51 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q52 q53)
   have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q33 rfl
   have q56 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q56 rfl
   have q58 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q55 q57 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q59 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q50 q58 (RankCircuits.Cash.L.packD _ _ q54)
   have q60 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q59
   have q61 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨24020248738570842879, 0, 24999999⟩) rfl
   have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨24020248738570842879, 0, 24999999⟩) (⟨24020248738570842879, 0, 24999999⟩) q33 rfl
   have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨24020248738570842879, 0, 24999999⟩) (⟨0, 1386155730564, 0⟩) q56 rfl
   have q64 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q62 q63 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q65 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q60 q61 q64
   let q67 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 3 RankCircuits.Cash.Proof.eps)
   let q68 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q67) 1 RankCircuits.Cash.Proof.eps
   let q69 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q68
   let q70 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 2 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
   let q71 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps)
   let q72 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q71) 1 RankCircuits.Cash.Proof.eps
   let q73 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q72
   let q74 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q69 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q70)) q73
   have q75 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 2 RankCircuits.Cash.Proof.eps))
   have q76 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q71
   have q77 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q67
   have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 2 1 q33) rfl
   let q79 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q70
   let q80 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q72
   have q81 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q82 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q83 := @RankCircuits.Cash.Proof.left1 ℝ _ q69 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q70) q79 RankCircuits.Cash.Proof.z q69 q82 (@RankCircuits.Cash.Proof.azr ℝ q4 q69)
   have q84 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q83 q81 (@RankCircuits.Cash.Proof.azr ℝ q4 q69)
   have q85 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q75 q76 q77 q78 (@RankCircuits.Cash.Proof.aj ℝ q4 q79 q80) q84
   have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 3 3 q33) rfl
   let q89 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 6 RankCircuits.Cash.Proof.eps)
   have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 6 1 q33) rfl
   let q92 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 7 RankCircuits.Cash.Proof.eps)
   have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 7 7 q33) rfl
   let q95 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 14 RankCircuits.Cash.Proof.eps)
   have q96 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 14 1 q33
   have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q96 rfl
   let q99 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 15 RankCircuits.Cash.Proof.eps)
   have q100 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 15 15 q33
   have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q100 rfl
   let q103 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 30 RankCircuits.Cash.Proof.eps)
   have q104 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 30 1 q33
   have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 rfl
   let q107 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 31 RankCircuits.Cash.Proof.eps)
   have q108 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 31 31 q33
   have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q108 rfl
   let q111 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 62 RankCircuits.Cash.Proof.eps)
   have q112 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 62 62 q33
   have q113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q112 rfl
   have q114 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q109)
   let q116 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 124 RankCircuits.Cash.Proof.eps)
   have q117 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 124 1 q33
   have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q117 rfl
   let q120 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 125 RankCircuits.Cash.Proof.eps)
   have q121 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 125 125 q33
   have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q121 rfl
   let q124 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 250 RankCircuits.Cash.Proof.eps)
   have q125 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 250 250 q33
   have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q125 rfl
   have q127 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q122)
   let q129 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 500 RankCircuits.Cash.Proof.eps)
   have q130 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q129
   let q132 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   let q133 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q132
   have q134 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q26
   have q135 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q134 (@RankCircuits.Cash.Proof.azr ℝ q4 q133)
   have q136 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q135 (@RankCircuits.Cash.Rules.natNonneg ℝ q4 (A p))
   have q138 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q44 (@RankCircuits.Cash.Proof.azr ℝ q4 q8)
   have q140 := fun (q137 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9) 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q13 (@RankCircuits.Cash.L.linkAtom ℝ _ _ _)
     (@RankCircuits.Cash.Proof.left1 ℝ _ q6 _ _ _ q6 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q6)) q138 _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q32) q137 q40 (@RankCircuits.Cash.L.topD ℝ q4 q12) rfl
   have q142 := fun (q131 : RankCircuits.Cash.L.D q133 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q34 _ 5 _ q131 (RankCircuits.Cash.L.packD _ _ q136) (RankCircuits.Cash.L.refute _ _ q140) rfl
   have q143 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 (N p))
   have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 1 1 q33) rfl
   have q145 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q143 q144
   have q146 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q145 (@RankCircuits.Cash.Proof.normAtom ℝ q4 (N p)) q78
   have q147 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q146 q87
   have q148 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q147 (@RankCircuits.Cash.Proof.normAtom ℝ q4 (N p)) q90
   have q149 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q148 q93
   have q150 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q149 (@RankCircuits.Cash.Proof.normAtom ℝ q4 (N p)) q97
   have q151 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q150 q101
   have q152 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q151 (@RankCircuits.Cash.Proof.normAtom ℝ q4 (N p)) q105
   have q153 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q152 q109
   have q154 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q153 q113
   have q155 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q154 (@RankCircuits.Cash.Proof.normAtom ℝ q4 (N p)) q118
   have q156 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q155 q122
   have q157 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q156 q126
   have q158 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q132 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q159 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q158
   have q160 := @RankCircuits.Cash.Proof.aj ℝ q4 q129 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q132)
   have q161 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q157 q159 q160
   have q162 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q161 (cast_A p)
   have q163 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q133
   have q164 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q132 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q165 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q164 (@RankCircuits.Cash.Proof.azr ℝ q4 q129)
   let q166 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q133) 1 RankCircuits.Cash.Proof.eps
   have q167 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q166 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q168 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q129) 1 RankCircuits.Cash.Proof.eps
   let q169 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q168
   have q170 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q167 (@RankCircuits.Cash.Proof.azr ℝ q4 q169)
   let q171 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q166
   let q172 := RankCircuits.Cash.Proof.node q169 q171
   have q174 := fun (q128 : RankCircuits.Cash.L.D q129 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q130 q163 q165 q170 _ _ 4 _ q128 (RankCircuits.Cash.L.refute _ _ q142) (RankCircuits.Cash.L.packD _ _ q162)
     (@RankCircuits.Cash.L.topD ℝ q4 q172) (@Eq.refl Bool true)
   have q176 := fun (q123 : RankCircuits.Cash.L.D q124 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q126 _ 5 _ q123 q127 (RankCircuits.Cash.L.refute _ _ q174) rfl
   have q178 := fun (q119 : RankCircuits.Cash.L.D q120 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q122 _ _ _ q119 (@RankCircuits.Cash.L.topD ℝ q4 q120) (RankCircuits.Cash.L.refute _ _ q176) rfl
   have q180 := fun (q115 : RankCircuits.Cash.L.D q116 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q118 _ _ _ q115 (@RankCircuits.Cash.L.topD ℝ q4 q71) (RankCircuits.Cash.L.refute _ _ q178) rfl
   have q181 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q113)
   have q182 := RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q180) q181
   have q184 := fun (q110 : RankCircuits.Cash.L.D q111 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q113 _ 5 _ q110 q114 q182 rfl
   have q186 := fun (q106 : RankCircuits.Cash.L.D q107 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q109 _ _ _ q106 (@RankCircuits.Cash.L.topD ℝ q4 q107) (RankCircuits.Cash.L.refute _ _ q184) rfl
   have q188 := fun (q102 : RankCircuits.Cash.L.D q103 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q105 _ _ _ q102 (@RankCircuits.Cash.L.topD ℝ q4 q71) (RankCircuits.Cash.L.refute _ _ q186) rfl
   have q189 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q101)
   have q190 := RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q188) q189
   have q192 := fun (q98 : RankCircuits.Cash.L.D q99 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q101 _ _ _ q98 (@RankCircuits.Cash.L.topD ℝ q4 q99) q190 rfl
   have q194 := fun (q94 : RankCircuits.Cash.L.D q95 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q97 _ _ _ q94 (@RankCircuits.Cash.L.topD ℝ q4 q71) (RankCircuits.Cash.L.refute _ _ q192) rfl
   have q195 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q93)
   have q196 := RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q194) q195
   have q198 := fun (q91 : RankCircuits.Cash.L.D q92 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q93 _ _ _ q91 (@RankCircuits.Cash.L.topD ℝ q4 q92) q196 rfl
   have q200 := fun (q88 : RankCircuits.Cash.L.D q89 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q90 _ _ _ q88 (@RankCircuits.Cash.L.topD ℝ q4 q71) (RankCircuits.Cash.L.refute _ _ q198) rfl
   have q201 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q87)
   have q202 := RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q200) q201
   have q204 := fun (q86 : RankCircuits.Cash.L.D q67 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q87 _ _ _ q86 (@RankCircuits.Cash.L.topD ℝ q4 q67) q202 rfl
   have q206 := fun (q66 : RankCircuits.Cash.L.D q74 3) => RankCircuits.Cash.L.orClash _ _ _ _ q85 (RankCircuits.Cash.L.refute _ _ q204) q66
   have q207 := @RankCircuits.Cash.L.unpackD ℝ q4 q74 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q206)
   have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q72) rfl
   have q209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q68) (@Eq.refl Bool true)
   have q210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q70) (@Eq.refl Bool true)
   let q211 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q68
   let q212 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q70
   have q213 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q209 q210 (@RankCircuits.Cash.Proof.aj ℝ q4 q211 q212)
   have q214 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q211 q212) (RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q72)
   have q215 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q213 q208 q214
   let q217 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
   let q218 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q217
   let q219 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q218) 1 RankCircuits.Cash.Proof.eps
   let q220 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q219
   let q221 := RankCircuits.Cash.Proof.node q220 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q222 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q218
   have q223 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨16, 0, 0⟩) rfl
   have q224 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
   have q225 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q33 rfl
   have q226 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨5, 0, 0⟩) rfl
   have q227 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl
   have q228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q33 rfl
   have q229 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩)
     (⟨4, 0, 0⟩) rfl
   have q230 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q33 rfl
   have q231 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨2, 0, 0⟩) rfl
   have q232 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q51 q51 q224 q224 q230 q231
   have q233 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q232 q232 q227 q227 q228 q229
   have q234 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q233 q51 q223 q224 q225 q226
   have q235 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨32, 0, 0⟩) rfl
   have q236 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q33 rfl
   have q237 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩)
     (⟨10, 0, 0⟩) rfl
   have q238 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q234 q234 q235 q235 q236 q237
   have q239 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1024, 0, 0⟩) rfl
   have q240 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q33 rfl
   have q241 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩)
     (⟨20, 0, 0⟩) rfl
   have q242 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q238 q238 q239 q239 q240 q241
   have q243 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1048576, 0, 0⟩) rfl
   have q244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q33 rfl
   have q245 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩)
     (⟨40, 0, 0⟩) rfl
   have q246 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q242 q242 q243 q243 q244 q245
   have q247 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
   have q248 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q218 (RankCircuits.Cash.Proof.leaf
     ⟨1099511627776, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q218 q247 (@RankCircuits.Cash.Proof.azl ℝ q4 q218)
   have q249 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1099511627776, 0, 0⟩) rfl
   have q250 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q33 rfl
   have q251 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q249 q250 (RankCircuits.Cash.L.packD _ _ q18)
   have q252 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1099511627775⟩) rfl
   have q253 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast p.n)
   have q254 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2)
   have q255 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q254 q230
   have q256 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q255 q228
   have q257 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q256 (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q225
   have q258 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q257 q236
   have q259 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q258 q240
   have q260 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q259 q244
   have q261 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
   have q262 := @RankCircuits.Cash.Proof.ajs ℝ q4 q218 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
   have q263 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q253 (RankCircuits.Cash.Proof.normNeg _ _ _ q260 q261) q262
   have q264 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q263 (lower p)
   have q265 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q217 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q266 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q247 q265 q26
   have q267 := RankCircuits.Cash.L.negD _ _ 5 q266 (RankCircuits.Cash.L.packD _ _ q264)
   have q268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q33 rfl
   have q269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q217) rfl
   have q270 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q268 q269 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q271 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q252 q270 q267
   have q272 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q217 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
   have q273 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q20 q272 q26
   have q274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q33 rfl
   have q275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q217) rfl
   have q276 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q218
   have q277 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q274 q275 q276
   have q278 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q249 q277 (RankCircuits.Cash.L.negD _ _ _ q273 q271)
   have q279 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
   have q280 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q279 (@RankCircuits.Cash.Proof.azr ℝ q4 q220)
   have q282 := fun (q216 : RankCircuits.Cash.L.D q221 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q222 q246 q248 q280 _ _ _ _ (@RankCircuits.Cash.L.topD ℝ q4 q218) q251 q278 q216 (@Eq.refl Bool true)
   have q283 := @RankCircuits.Cash.L.unpackD ℝ q4 q221 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q282)
   have q284 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨500, 0, 0⟩) rfl
   have q285 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨500, 0, 0⟩) (⟨500, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q219) (@Eq.refl Bool true)
   have q286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 40, 0⟩) (⟨500, 0, 0⟩) (⟨0, 20000, 0⟩) q56 rfl
   let q287 := RankCircuits.Cash.Proof.leaf ⟨500, 0, 0⟩ q219
   have q288 := @RankCircuits.Cash.Proof.aj ℝ q4 q287 (RankCircuits.Cash.Proof.leaf ⟨0, 20000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q289 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q285 q286 q288
   have q290 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q283 q284 q289
   have q291 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q207 q215) q290 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ q211 q212 q287 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q211 q287) (@RankCircuits.Cash.Proof.ajs ℝ _ q212 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q293 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q107) 1 RankCircuits.Cash.Proof.eps
   let q294 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q293
   let q295 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q103) 1 RankCircuits.Cash.Proof.eps
   let q296 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q294 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q295)) q73
   have q297 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q103
   have q298 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q107
   let q299 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q295
   have q300 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q295 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q301 := @RankCircuits.Cash.Proof.left1 ℝ _ q294 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q295) q299 RankCircuits.Cash.Proof.z q294 q300 (@RankCircuits.Cash.Proof.azr ℝ q4 q294)
   have q302 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q301 q81 (@RankCircuits.Cash.Proof.azr ℝ q4 q294)
   have q303 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q297 q76 q298 q105 (@RankCircuits.Cash.Proof.aj ℝ q4 q299 q80) q302
   have q305 := fun (q292 : RankCircuits.Cash.L.D q296 3) => RankCircuits.Cash.L.orClash _ _ _ _ q303 (RankCircuits.Cash.L.refute _ _ q186) q292
   have q306 := @RankCircuits.Cash.L.unpackD ℝ q4 q296 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q305)
   have q307 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q72) rfl
   have q308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q293) (@Eq.refl Bool true)
   have q309 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q295) (@Eq.refl Bool true)
   let q310 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q293
   let q311 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q295
   have q312 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q308 q309 (@RankCircuits.Cash.Proof.aj ℝ q4 q310 q311)
   let q313 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q72
   have q314 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q310 q311) q313
   have q315 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q312 q307 q314
   have q316 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q99
   let q317 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q99) 1 RankCircuits.Cash.Proof.eps
   have q318 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q317 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q319 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q317 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q320 := @RankCircuits.Cash.Proof.left1 ℝ _ q299 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q317) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q317) RankCircuits.Cash.Proof.z q299 q319 (@RankCircuits.Cash.Proof.azr ℝ q4 q299)
   have q321 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q316 q297 q101 q318 q320
   have q322 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q321)
   have q323 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q295) rfl
   have q324 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q317) (@Eq.refl Bool true)
   let q325 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q317
   have q326 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q295) q325
   have q327 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q323 q324 q326
   have q328 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q295 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
   have q329 := @RankCircuits.Cash.Proof.left1 ℝ _ q310 q311 (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q295) RankCircuits.Cash.Proof.z q310 q328 (@RankCircuits.Cash.Proof.azr ℝ q4 q310)
   have q330 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q329 (@RankCircuits.Cash.Proof.aj ℝ q4 q310 q325)
   have q331 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q310 q325) q313
   have q332 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q330 q331
   have q333 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q306 q315) (RankCircuits.Cash.Proof.heqMul _ _ _ q322 q327) q332
   have q334 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q72 (⟨0, 128, 0⟩) (⟨0, 16, 0⟩) (⟨0, 144, 0⟩) rfl
   let q335 := RankCircuits.Cash.Proof.node q211 q287
   let q336 := RankCircuits.Cash.Proof.node q325 q212
   have q337 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 20000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q336
   have q338 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q212 q325) q337
   let q339 := RankCircuits.Cash.Proof.node q335 q310
   let q340 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 20000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q336
   have q341 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q335 q310) q338 (@RankCircuits.Cash.Proof.aj ℝ q4 q339 q340)
   let q342 := RankCircuits.Cash.Proof.leaf ⟨0, 144, 0⟩ q72
   have q343 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q339 q340) q342
   have q344 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q341 q334 q343
   have q345 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q291 q333 q344
   have q346 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨24020248738570842879, 0, 24999999⟩ RankCircuits.Cash.Proof.eps) q339
   have q347 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1386155730564, 0⟩)
     (⟨0, 20000, 0⟩) (⟨0, 1386155750564, 0⟩) rfl
   have q348 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1386155750564, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q336
   have q349 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q347 q348
   let q350 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨24020248738570842879, 0, 24999999⟩ RankCircuits.Cash.Proof.eps) q339
   let q351 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1386155750564, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q336
   have q352 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q346 q349 (@RankCircuits.Cash.Proof.aj ℝ q4 q350 q351)
   have q353 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q350 q351) q342
   have q354 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q352 q353
   have q355 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q65 q345 q354
   let q357 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Fintype.card (Step p))) 1 RankCircuits.Cash.Proof.eps
   let q358 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q357
   let q359 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q358) 1 RankCircuits.Cash.Proof.eps
   let q360 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q359
   let q361 := RankCircuits.Cash.Proof.pre q2 3 RankCircuits.Cash.Proof.eps
   let q362 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q361
   let q363 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q362) 1 RankCircuits.Cash.Proof.eps
   let q364 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q363
   let q365 := RankCircuits.Cash.Proof.node q360 q364
   have q366 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q358
   have q367 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q362
   have q369 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q33) rfl
   have q371 := fun (q368 : RankCircuits.Cash.L.D q362 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q369 _ _ _ (RankCircuits.Cash.L.refute _ _ q140) (RankCircuits.Cash.L.refute _ _ q142) q368 rfl
   have q372 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast (Fintype.card (Step p)))
   have q373 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q361 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q374 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q2 2 _ q133 q362 q35 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q369) q373
   have q375 := @RankCircuits.Cash.Proof.aj ℝ q4 q358 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q361)
   have q376 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q372 q374 q375
   have q378 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q361 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q379 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q378 (@RankCircuits.Cash.Proof.azr ℝ q4 q358)
   have q380 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q363 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q381 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q363
   have q382 := @RankCircuits.Cash.Proof.left1 ℝ _ q360 q364 q381 RankCircuits.Cash.Proof.z q360 q380 (@RankCircuits.Cash.Proof.azr ℝ q4 q360)
   have q386 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q120
   have q387 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q124
   let q388 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q120) 1 RankCircuits.Cash.Proof.eps
   have q389 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q388 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q390 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q388 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q391 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q124) 1 RankCircuits.Cash.Proof.eps
   let q392 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q391
   have q393 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q390 (@RankCircuits.Cash.Proof.azr ℝ q4 q392)
   have q394 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q386 q387 q122 q389 q393
   have q395 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q394)
   have q396 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q391) (@Eq.refl Bool true)
   have q397 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q388) (@Eq.refl Bool true)
   let q398 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q388
   have q399 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q391) q398
   have q400 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q396 q397 q399
   have q401 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
   have q402 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q403 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q404 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q402 q403
   have q405 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q51 q404)
   have q406 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q407 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q402 q406 q26
   have q408 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q33 rfl
   have q409 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q56 rfl
   have q410 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q408 q409 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q411 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q401 q410 (RankCircuits.Cash.L.negD _ _ 1 q407 q405)
   have q412 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
     (⟨50000000, 0, 34657358⟩) rfl
   have q413 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q20 q412 q26
   have q414 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q413 q411)
   have q415 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨24020248738570842879, 0, 24999999⟩) (⟨0, 24020248738570842879, 24999999⟩) q33 rfl
   have q416 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨24020248738570842879, 0, 24999999⟩) (⟨1386155750562, 0, 0⟩) q56 rfl
   have q417 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q415 q416 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q418 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q414 q61 q417
   have q419 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl
   have q420 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q111
   have q421 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q293 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q422 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q293 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q423 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q111) 1 RankCircuits.Cash.Proof.eps
   let q424 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q423
   have q425 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q422 (@RankCircuits.Cash.Proof.azl ℝ q4 q424)
   have q426 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q298 q420 q109 q421 q425
   have q427 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q423 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q428 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q422 q427 q26
   have q429 := RankCircuits.Cash.L.negD _ _ 4 q428 (RankCircuits.Cash.L.packD _ _ q426)
   have q430 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q293) rfl
   have q431 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q423) rfl
   let q432 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q423
   have q433 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q430 q431 (@RankCircuits.Cash.Proof.aj ℝ q4 q294 q432)
   have q434 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q419 q433 q429
   have q435 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q294 q432) RankCircuits.Cash.Proof.Kind.eq q434
   have q436 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q293) rfl
   have q437 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q423) rfl
   let q438 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q293
   let q439 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q423
   have q440 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q436 q437 (@RankCircuits.Cash.Proof.aj ℝ q4 q438 q439)
   have q441 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q418 (RankCircuits.Cash.Proof.heqMul _ _ _ q435 q440) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q438 q439 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q438)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q439) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q442 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q395 q400) q441 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q398 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q398))
   have q444 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q391 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q445 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q391 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q446 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q391
   have q447 := @RankCircuits.Cash.Proof.left0 ℝ _ q446 q169 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q391) RankCircuits.Cash.Proof.z q169 q445 (@RankCircuits.Cash.Proof.azl ℝ q4 q169)
   have q448 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q387 q130 q126 q444 q447
   have q449 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q168 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q450 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q445 q449 q26
   have q451 := RankCircuits.Cash.L.negD _ _ 4 q450 (RankCircuits.Cash.L.packD _ _ q448)
   have q452 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q391) rfl
   have q453 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q168) rfl
   let q454 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q168
   have q455 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q452 q453 (@RankCircuits.Cash.Proof.aj ℝ q4 q392 q454)
   have q456 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q419 q455 q451
   have q457 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q392 q454) RankCircuits.Cash.Proof.Kind.eq q456
   have q458 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q391) rfl
   have q459 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q168) rfl
   have q460 := @RankCircuits.Cash.Proof.mulL ℝ _ q392 q454 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q446 q169 (RankCircuits.Cash.Proof.node q446 q169) q458 q459 (@RankCircuits.Cash.Proof.aj ℝ q4 q446 q169)
   have q461 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q89
   have q462 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q68 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q463 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q68 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q464 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q89) 1 RankCircuits.Cash.Proof.eps
   let q465 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q464
   have q466 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q463 (@RankCircuits.Cash.Proof.azl ℝ q4 q465)
   have q467 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q77 q461 q87 q462 q466
   have q468 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q464 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q469 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q463 q468 q26
   have q470 := RankCircuits.Cash.L.negD _ _ 4 q469 (RankCircuits.Cash.L.packD _ _ q467)
   have q471 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q68) rfl
   have q472 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q464) rfl
   let q473 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q464
   have q474 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q471 q472 (@RankCircuits.Cash.Proof.aj ℝ q4 q69 q473)
   have q475 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q419 q474 q470
   have q476 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q69 q473) RankCircuits.Cash.Proof.Kind.eq q475
   have q477 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q68) rfl
   have q478 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 128, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q464) rfl
   let q479 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q68
   let q480 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q464
   have q481 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q477 q478 (@RankCircuits.Cash.Proof.aj ℝ q4 q479 q480)
   have q482 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q457 q460) (RankCircuits.Cash.Proof.heqMul _ _ _ q476 q481) (@RankCircuits.Cash.Proof.right1 ℝ _ q479 q480 _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ q446 q169 q480 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q169 q480) (@RankCircuits.Cash.Proof.aj ℝ _ q446 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q479 _))
   let q484 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q317
   let q485 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q95) 1 RankCircuits.Cash.Proof.eps
   let q486 := RankCircuits.Cash.Proof.node q484 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q485) q73)
   have q487 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q95
   let q488 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q485
   have q489 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q485 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q490 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q489 q81 q26
   have q491 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q490 (@RankCircuits.Cash.Proof.azr ℝ q4 q484)
   have q492 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q487 q76 q316 q97 (@RankCircuits.Cash.Proof.aj ℝ q4 q488 q80) q491
   have q494 := fun (q483 : RankCircuits.Cash.L.D q486 3) => RankCircuits.Cash.L.orClash _ _ _ _ q492 (RankCircuits.Cash.L.refute _ _ q192) q483
   have q495 := @RankCircuits.Cash.L.unpackD ℝ q4 q486 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q494)
   have q496 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q317) rfl
   have q497 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q485) rfl
   have q498 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q72) rfl
   have q499 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q497 q498 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q500 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q317
   let q501 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q485
   have q502 := @RankCircuits.Cash.Proof.aj ℝ q4 q500 (RankCircuits.Cash.Proof.node q501 (RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q72))
   have q503 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q496 q499 q502
   have q504 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q72 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q505 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q72 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q506 := @RankCircuits.Cash.Proof.left1 ℝ _ q79 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q72) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q72) RankCircuits.Cash.Proof.z q79 q505 (@RankCircuits.Cash.Proof.azr ℝ q4 q79)
   have q507 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q76 q75 q144 q504 q506
   have q508 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q507)
   have q509 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q70) rfl
   have q510 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨128, 0, 0⟩) (⟨0, 256, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q72) rfl
   let q511 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q70
   have q512 := @RankCircuits.Cash.Proof.aj ℝ q4 q511 (RankCircuits.Cash.Proof.leaf ⟨0, 256, 0⟩ q72)
   have q513 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q509 q510 q512
   have q514 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q72 (⟨0, 32, 0⟩) (⟨0, 256, 0⟩) (⟨0, 288, 0⟩) rfl
   let q515 := RankCircuits.Cash.Proof.leaf ⟨0, 288, 0⟩ q72
   have q516 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q514 (@RankCircuits.Cash.Proof.aj ℝ q4 q501 q515)
   let q517 := RankCircuits.Cash.Proof.node q500 q511
   let q518 := RankCircuits.Cash.Proof.node q501 q515
   have q519 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q500 q511) q516 (@RankCircuits.Cash.Proof.aj ℝ q4 q517 q518)
   have q520 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q495 q503) (RankCircuits.Cash.Proof.heqMul _ _ _ q508 q513) q519
   let q522 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q5
   let q523 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q522) 1 RankCircuits.Cash.Proof.eps
   let q524 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q523
   have q525 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q522
   have q526 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q5) rfl
   have q527 := RankCircuits.Cash.L.posScaleD _ _ _ _ q227 q526 (@RankCircuits.Cash.L.topD ℝ q4 q6)
   have q531 := fun (q529 : RankCircuits.Cash.L.D q362 2) => RankCircuits.Cash.L.Product.conflict _ _ _ q369 5 5 _ (@RankCircuits.Cash.L.packD ℝ _ _ _ (@RankCircuits.Cash.Proof.hsq ℝ _ q133 _ q34))
     (RankCircuits.Cash.L.packD _ _ q136) q529 rfl
   have q534 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 3⟩) rfl
   have q535 := @RankCircuits.Cash.Rules.castNatMul ℝ q4 (Fintype.card (Board p)) 4
   have q536 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q19 (@RankCircuits.Cash.Proof.normNat ℝ q4 4) q526
   have q537 := @Eq.trans ℝ (Nat.cast (Fintype.card (Board p) * 4)) (Nat.cast (Fintype.card (Board p)) * Nat.cast 4) q522 q535 q536
   have q538 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q357 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q539 := @RankCircuits.Cash.Proof.aj ℝ q4 q522 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q357)
   have q540 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q537 (RankCircuits.Cash.Proof.normNeg _ _ _ q372 q538) q539
   have q541 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Fintype.card (Step p)) (Fintype.card (Board p) * 4) h
   have q542 := RankCircuits.Cash.Proof.certify _ _ _ _ q540 q541
   have q543 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q5) rfl
   have q544 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q357) rfl
   have q545 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q543 q544 (@RankCircuits.Cash.Proof.aj ℝ _ q6 _)
   have q546 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q534 q545 (RankCircuits.Cash.L.packD _ _ q542)
   have q547 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q357) rfl
   have q548 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q526 q547 q539
   have q549 := RankCircuits.Cash.L.posScaleD _ _ _ _ q227 q548 q546
   have q550 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q357 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q551 := @RankCircuits.Cash.Proof.left1 ℝ _ q522 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q357) q358 RankCircuits.Cash.Proof.z q522 q550 (@RankCircuits.Cash.Proof.azr ℝ q4 q522)
   have q552 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q359 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q553 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q523
   have q554 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q552 (@RankCircuits.Cash.Proof.azl ℝ q4 q553)
   have q555 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q359 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q556 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q523 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q557 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q555 q556 q26
   let q561 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q359
   let q564 := RankCircuits.Cash.Proof.node q169 q480
   let q565 := RankCircuits.Cash.Proof.node q517 q553
   let q566 := RankCircuits.Cash.Proof.node q561 q446
   let q567 := RankCircuits.Cash.Proof.node q564 q565
   have q568 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q446 q561) (@RankCircuits.Cash.Proof.aj ℝ q4 q564 q565) (@RankCircuits.Cash.Proof.aj ℝ q4 q566 q567)
   let q569 := RankCircuits.Cash.Proof.node q566 q567
   have q570 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q568 (@RankCircuits.Cash.Proof.aj ℝ q4 q479 q569)
   have q571 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q479 q569) q518
   have q572 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q570 q571
   have q574 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q391 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   let q575 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1386155750562, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q439
   have q576 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q574 (@RankCircuits.Cash.Proof.azl ℝ q4 q575)
   have q577 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q555 q576 (@RankCircuits.Cash.Proof.azl ℝ q4 q575)
   have q578 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q577 (@RankCircuits.Cash.Proof.aj ℝ q4 q575 q567)
   let q579 := RankCircuits.Cash.Proof.node q479 q438
   have q580 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 24020248738570842879, 24999999⟩ RankCircuits.Cash.Proof.eps) q579
   have q581 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q438 q479) q580
   let q582 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 24020248738570842879, 24999999⟩ RankCircuits.Cash.Proof.eps) q579
   let q583 := RankCircuits.Cash.Proof.node q575 q567
   have q584 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q581 q578 (@RankCircuits.Cash.Proof.aj ℝ q4 q582 q583)
   let q585 := RankCircuits.Cash.Proof.node q398 q364
   have q586 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q582 q583) (RankCircuits.Cash.Proof.node q585 q518)
   have q587 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q584 (@RankCircuits.Cash.Proof.aj ℝ q4 q585 q518) q586
   have q589 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨24020248738570842879, 0, 24999999⟩) (⟨0, 24020248738570842879, 24999999⟩) rfl
   have q590 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q68 (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) rfl
   have q591 := @RankCircuits.Cash.Proof.left0 ℝ _ q211 q287 q479 RankCircuits.Cash.Proof.z q287 q590 (@RankCircuits.Cash.Proof.azl ℝ q4 q287)
   have q592 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q293 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
   have q593 := @RankCircuits.Cash.Proof.both ℝ _ q335 q310 q479 q438 q287 RankCircuits.Cash.Proof.z q287 q591 q592 (@RankCircuits.Cash.Proof.azr ℝ q4 q287)
   have q594 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨24020248738570842879, 0, 24999999⟩ RankCircuits.Cash.Proof.eps) q339 (RankCircuits.Cash.Proof.leaf
     ⟨0, 24020248738570842879, 24999999⟩ RankCircuits.Cash.Proof.eps) q579 RankCircuits.Cash.Proof.z q287 q287 q589 q593 (@RankCircuits.Cash.Proof.azl ℝ q4 q287)
   have q595 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q317 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q596 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q70 (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
   have q597 := @RankCircuits.Cash.Proof.both ℝ _ q325 q212 q500 q511 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q595 q596 q26
   have q598 := @RankCircuits.Cash.Proof.right0 ℝ _ q517 q553 q336 RankCircuits.Cash.Proof.z q553 q597 (@RankCircuits.Cash.Proof.azl ℝ q4 q553)
   let q599 := RankCircuits.Cash.Proof.node q564 q553
   have q600 := @RankCircuits.Cash.Proof.right1 ℝ _ q564 q565 q336 q553 q599 q598 (@RankCircuits.Cash.Proof.aj ℝ q4 q564 q553)
   have q601 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1386155750564, 0⟩)
     (⟨1386155750562, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q602 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q439
   have q603 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q601 q602
   let q604 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q439
   have q605 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q603 q600 (@RankCircuits.Cash.Proof.aj ℝ q4 q604 q599)
   have q606 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q594 q605 (@RankCircuits.Cash.Proof.aj ℝ _ q287 _)
   have q607 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q72 (⟨0, 144, 0⟩) (⟨0, 288, 0⟩) (⟨0, 432, 0⟩) rfl
   let q608 := RankCircuits.Cash.Proof.leaf ⟨0, 432, 0⟩ q72
   have q609 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q607 (@RankCircuits.Cash.Proof.aj ℝ q4 q501 q608)
   let q610 := RankCircuits.Cash.Proof.node q501 q608
   have q611 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q609 (@RankCircuits.Cash.Proof.aj ℝ q4 q585 q610)
   have q612 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q287 (RankCircuits.Cash.Proof.node q604 q599)) (RankCircuits.Cash.Proof.node q585 q610)
   have q613 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q606 q611 q612
   let q616 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q523)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q7)
   have q617 := @RankCircuits.Cash.Proof.ajs ℝ q4 q8 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q618 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q619 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q620 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q619 (@RankCircuits.Cash.Proof.azl ℝ q4 q553)
   have q621 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q620 q618 (@RankCircuits.Cash.Proof.azr ℝ q4 q553)
   have q622 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q13 q232 q525 q526 q617 q621
   have q623 := @RankCircuits.Cash.L.weaken ℝ _ q6 1 3 rfl (RankCircuits.Cash.L.refute _ _ q32)
   have q624 := RankCircuits.Cash.L.posScaleD _ _ _ _ q227 q526 q623
   have q625 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q7) rfl
   have q626 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q56 rfl
   have q627 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q523) rfl
   have q628 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q626 q627 (@RankCircuits.Cash.Proof.aj ℝ _ _ q553)
   have q629 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q553) q47
   have q630 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q628 q625 q629
   have q631 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q632 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q523 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q633 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q406 q632 q26
   have q634 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q633 q631 q26
   have q637 := fun (q615 : RankCircuits.Cash.L.D q616 3) => have q635 := (RankCircuits.Cash.L.posScaleD _ _ _ 3 q224 q630 (RankCircuits.Cash.L.negD _ _ _ q634 q615) :); (RankCircuits.Cash.L.orClash _ _ _ _ q622 q624 q635 :)
   have q638 := @RankCircuits.Cash.L.unpackD ℝ q4 q616 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q637)
   have q639 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q7) rfl
   have q640 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q56 rfl
   have q641 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q523) rfl
   have q642 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q640 q641 (@RankCircuits.Cash.Proof.aj ℝ _ _ q524)
   have q643 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q524) q8
   have q644 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q642 q639 q643
   have q645 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q116
   have q646 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q423 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q647 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q423 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q648 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q116) 1 RankCircuits.Cash.Proof.eps
   let q649 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q648
   have q650 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q647 (@RankCircuits.Cash.Proof.azl ℝ q4 q649)
   have q651 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q420 q645 q113 q646 q650
   have q652 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q648 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q653 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q647 q652 q26
   have q654 := RankCircuits.Cash.L.negD _ _ 4 q653 (RankCircuits.Cash.L.packD _ _ q651)
   have q655 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q423) rfl
   have q656 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q648) rfl
   have q657 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q655 q656 (@RankCircuits.Cash.Proof.aj ℝ _ q424 _)
   have q658 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q419 q657 q654
   have q659 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q424 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q648)) RankCircuits.Cash.Proof.Kind.eq q658
   have q660 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q423) rfl
   have q661 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q648) rfl
   have q662 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q660 q661 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q663 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q638 q644) (RankCircuits.Cash.Proof.heqMul _ _ _ q659 q662) (@RankCircuits.Cash.Proof.both ℝ _ _ q8 _ _ _ _ _
     (@RankCircuits.Cash.Proof.left0 ℝ _ _ q524 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q524)) (@RankCircuits.Cash.Proof.aj ℝ _ q8 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q665 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q649 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q388)) q80
   have q666 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q648 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q667 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q388
   have q668 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q666 (@RankCircuits.Cash.Proof.azl ℝ q4 q667)
   have q669 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q668 q81 (@RankCircuits.Cash.Proof.azr ℝ q4 q667)
   have q670 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q645 q76 q386 q118 (@RankCircuits.Cash.Proof.aj ℝ q4 q649 q80) q669
   have q671 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q672 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q388 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q673 := @RankCircuits.Cash.Proof.both ℝ _ q649 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q388) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q648) q667 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q652 q672 q26
   have q674 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q673 q671 q26
   have q676 := fun (q664 : RankCircuits.Cash.L.D q665 3) => RankCircuits.Cash.L.orClash _ _ _ _ q670 (RankCircuits.Cash.L.refute _ _ q178) (RankCircuits.Cash.L.negD _ _ _ q674 q664)
   have q677 := @RankCircuits.Cash.L.unpackD ℝ q4 q665 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q676)
   have q678 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q72) rfl
   have q679 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q648) rfl
   have q680 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q388) rfl
   let q681 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q648
   let q682 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q388
   have q683 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q679 q680 (@RankCircuits.Cash.Proof.aj ℝ q4 q681 q682)
   let q684 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q72
   have q685 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q681 q682) q684
   have q686 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q683 q678 q685
   let q688 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q166
   let q689 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q48 q364) q688
   have q690 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) q163 q367 q369 (@RankCircuits.Cash.Proof.aj ℝ q4 q48 q688) (@RankCircuits.Cash.Proof.both ℝ _ _ q171 q48 q688 q381 _ q381
     (@RankCircuits.Cash.Proof.left0 ℝ _ q11 q381 q48 _ q381 q44 (@RankCircuits.Cash.Proof.azl ℝ _ q381)) q167 (@RankCircuits.Cash.Proof.azr ℝ _ q381))
   have q691 := @RankCircuits.Cash.L.weaken ℝ _ q362 1 3 rfl (RankCircuits.Cash.L.refute _ _ q371)
   have q692 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q693 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q692 q380 q26
   have q694 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q166 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q695 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q48 q364) q688 (RankCircuits.Cash.Proof.node q11 q381) q171 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q693 q694 q26
   have q697 := fun (q687 : RankCircuits.Cash.L.D q689 3) => RankCircuits.Cash.L.orClash _ _ _ _ q690 q691 (RankCircuits.Cash.L.negD _ _ _ q695 q687)
   have q698 := @RankCircuits.Cash.L.unpackD ℝ q4 q689 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q697)
   have q699 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q166) rfl
   have q700 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q10) rfl
   have q701 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q363) (@Eq.refl Bool true)
   have q702 := @RankCircuits.Cash.Proof.mulL ℝ _ q48 q364 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q11 q381 (RankCircuits.Cash.Proof.node q11 q381) q700 q701 (@RankCircuits.Cash.Proof.aj ℝ q4 q11 q381)
   have q703 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q11 q381) q171
   have q704 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q702 q699 q703
   let q705 := RankCircuits.Cash.Proof.node q682 q11
   have q706 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q682 q11) (@RankCircuits.Cash.Proof.aj ℝ q4 q705 q381)
   let q707 := RankCircuits.Cash.Proof.node q705 q381
   have q708 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q706 (@RankCircuits.Cash.Proof.aj ℝ q4 q681 q707)
   let q709 := RankCircuits.Cash.Proof.node q171 q684
   have q710 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q681 q707) q709
   have q711 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q708 (@RankCircuits.Cash.Proof.ajs ℝ q4 q684 q171) q710
   have q712 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q677 q686) (RankCircuits.Cash.Proof.heqMul _ _ _ q698 q704) q711
   have q713 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q648 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q714 := @RankCircuits.Cash.Proof.left1 ℝ _ q8 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q648) q681 RankCircuits.Cash.Proof.z q8 q713 (@RankCircuits.Cash.Proof.azr ℝ q4 q8)
   have q715 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q714 (@RankCircuits.Cash.Proof.aj ℝ q4 q8 q707)
   let q716 := RankCircuits.Cash.Proof.node q8 q707
   have q717 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q715 (@RankCircuits.Cash.Proof.aj ℝ q4 q716 q709)
   let q718 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q423)
   have q719 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q718 q524) (RankCircuits.Cash.Proof.node q716 q709)
   have q720 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q717 q719
   have q721 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q663 q712 q720
   let q723 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q92) 1 RankCircuits.Cash.Proof.eps
   let q724 := RankCircuits.Cash.Proof.node q465 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q723) q80)
   have q725 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q92
   have q726 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q464 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q727 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q723
   have q728 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q81 (@RankCircuits.Cash.Proof.azr ℝ q4 q727)
   have q729 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q726 q728 (@RankCircuits.Cash.Proof.azl ℝ q4 q727)
   have q730 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q461 q76 q725 q90 (@RankCircuits.Cash.Proof.aj ℝ q4 q465 q80) q729
   have q731 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q723 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q732 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q731 q671 q26
   have q733 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q468 q732 q26
   have q735 := fun (q722 : RankCircuits.Cash.L.D q724 3) => RankCircuits.Cash.L.orClash _ _ _ _ q730 (RankCircuits.Cash.L.refute _ _ q198) (RankCircuits.Cash.L.negD _ _ _ q733 q722)
   have q736 := @RankCircuits.Cash.L.unpackD ℝ q4 q724 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q735)
   have q737 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q464) rfl
   have q738 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q723) rfl
   have q739 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q72) rfl
   have q740 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q738 q739 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q741 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q464
   let q742 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q72
   have q743 := @RankCircuits.Cash.Proof.aj ℝ q4 q741 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q723) q742)
   have q744 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q737 q740 q743
   have q745 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q723 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q746 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q723 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q747 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q723) q488 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q723) RankCircuits.Cash.Proof.z q488 q746 (@RankCircuits.Cash.Proof.azl ℝ q4 q488)
   have q748 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q725 q487 q93 q745 q747
   have q749 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q485 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q750 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q746 q749 q26
   have q751 := RankCircuits.Cash.L.negD _ _ 4 q750 (RankCircuits.Cash.L.packD _ _ q748)
   have q752 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q723) rfl
   have q753 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q485) rfl
   have q754 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q752 q753 (@RankCircuits.Cash.Proof.aj ℝ _ q727 _)
   have q755 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q419 q754 q751
   have q756 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q727 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q485)) RankCircuits.Cash.Proof.Kind.eq q755
   have q757 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q723) rfl
   have q758 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q485) rfl
   have q759 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q757 q758 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q760 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q723 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
   let q761 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q485
   have q762 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q760 (@RankCircuits.Cash.Proof.azl ℝ q4 q761)
   have q763 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q762 (@RankCircuits.Cash.Proof.aj ℝ q4 q761 q742)
   have q764 := @RankCircuits.Cash.Proof.aj ℝ q4 q741 (RankCircuits.Cash.Proof.node q761 q742)
   have q765 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q763 q764
   have q766 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q736 q744) (RankCircuits.Cash.Proof.heqMul _ _ _ q756 q759) q765
   have q769 := fun (q767 : RankCircuits.Cash.L.D q172 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q130 q163 q165 q170 _ _ 4 _ (@RankCircuits.Cash.L.topD ℝ q4 q129) (@RankCircuits.Cash.L.topD ℝ q4 q133)
     (RankCircuits.Cash.L.packD _ _ q162) q767 rfl
   have q770 := @RankCircuits.Cash.L.unpackD ℝ q4 q172 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q769)
   have q771 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q168) rfl
   have q772 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q166) rfl
   have q773 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q771 q772 (@RankCircuits.Cash.Proof.aj ℝ _ _ q688)
   have q774 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q766 (RankCircuits.Cash.Proof.heqMul _ _ _ q770 q773) (@RankCircuits.Cash.Proof.both ℝ _ q741 _ _ q688 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q741 _)
     (@RankCircuits.Cash.Proof.left0 ℝ _ q761 q742 q688 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q761 q688) (@RankCircuits.Cash.Proof.aj ℝ _ _ q742)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q776 := RankCircuits.Cash.Proof.node q220 q73
   have q777 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q778 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q777 (@RankCircuits.Cash.Proof.azl ℝ q4 q218)
   have q779 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q81 (@RankCircuits.Cash.Proof.azr ℝ q4 q220)
   have q780 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q781 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 (N p)) q780
   have q782 := @RankCircuits.Cash.Proof.ajs ℝ q4 q218 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps))
   have q783 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q253 q781 q782
   have q784 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q783 (cast_N p)
   have q785 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q777 q265 q26
   have q786 := RankCircuits.Cash.L.negD _ _ 4 q785 (RankCircuits.Cash.L.packD _ _ q784)
   have q787 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q217 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q788 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q780 q787 q26
   have q790 := fun (q775 : RankCircuits.Cash.L.D q776 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q222 q76 q778 q779 _ _ 4 _ (@RankCircuits.Cash.L.topD ℝ q4 q218) (@RankCircuits.Cash.L.topD ℝ q4 q71)
     (RankCircuits.Cash.L.negD _ _ 4 q788 q786) q775 (@Eq.refl Bool true)
   have q791 := @RankCircuits.Cash.L.unpackD ℝ q4 q776 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q790)
   have q792 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 500, 0⟩) (⟨0, 500, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q219) rfl
   have q793 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 500, 0⟩) (⟨500, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q72) rfl
   let q794 := RankCircuits.Cash.Proof.leaf ⟨0, 500, 0⟩ q219
   have q795 := @RankCircuits.Cash.Proof.aj ℝ q4 q794 (RankCircuits.Cash.Proof.leaf ⟨500, 0, 0⟩ q72)
   have q796 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q792 q793 q795
   let q797 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q168) q741
   have q798 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q72 (⟨0, 64, 0⟩) (⟨500, 0, 0⟩) (⟨436, 0, 0⟩) rfl
   let q799 := RankCircuits.Cash.Proof.node q761 q688
   let q800 := RankCircuits.Cash.Proof.leaf ⟨436, 0, 0⟩ q72
   have q801 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q798 (@RankCircuits.Cash.Proof.aj ℝ q4 q799 q800)
   have q802 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q794 q797) (RankCircuits.Cash.Proof.node q799 q800)
   have q803 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q797 q794) q801 q802
   have q804 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q774 (RankCircuits.Cash.Proof.heqMul _ _ _ q791 q796) q803
   have q805 := @RankCircuits.Cash.Proof.right1 ℝ _ q761 q688 q171 RankCircuits.Cash.Proof.z q761 q167 (@RankCircuits.Cash.Proof.azr ℝ q4 q761)
   have q806 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q72 (⟨0, 4, 0⟩) (⟨436, 0, 0⟩) (⟨432, 0, 0⟩) rfl
   let q807 := RankCircuits.Cash.Proof.leaf ⟨432, 0, 0⟩ q72
   have q808 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q805 q806 (@RankCircuits.Cash.Proof.aj ℝ q4 q761 q807)
   let q809 := RankCircuits.Cash.Proof.node q761 q807
   have q810 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q808 (@RankCircuits.Cash.Proof.aj ℝ q4 q716 q809)
   let q811 := RankCircuits.Cash.Proof.node q797 q524
   have q812 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q524 q797) (@RankCircuits.Cash.Proof.aj ℝ q4 q718 q811)
   let q813 := RankCircuits.Cash.Proof.node q718 q811
   have q814 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q812 (@RankCircuits.Cash.Proof.aj ℝ q4 q794 q813)
   have q815 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q794 q813) (RankCircuits.Cash.Proof.node q716 q809)
   have q816 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q814 q810 q815
   have q817 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q721 q804 q816
   have q818 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q219 (⟨500, 0, 0⟩) (⟨0, 500, 0⟩) rfl
   have q819 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q523 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q820 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q464 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
   have q821 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q449 q820 q26
   have q822 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q821 q819 q26
   have q823 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q423 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q824 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q619 q823 q26
   have q825 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q824 q822 q26
   have q826 := @RankCircuits.Cash.Proof.both ℝ _ q287 (RankCircuits.Cash.Proof.node q604 q599) q794 q813 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q818 q825 q26
   have q827 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q388 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q828 := @RankCircuits.Cash.Proof.right0 ℝ _ q682 q11 q398 RankCircuits.Cash.Proof.z q11 q827 (@RankCircuits.Cash.Proof.azl ℝ q4 q11)
   have q829 := @RankCircuits.Cash.Proof.both ℝ _ q398 q364 q705 q381 q11 RankCircuits.Cash.Proof.z q11 q828 q380 (@RankCircuits.Cash.Proof.azr ℝ q4 q11)
   have q830 := @RankCircuits.Cash.Proof.right1 ℝ _ q8 q707 q585 q11 q12 q829 (@RankCircuits.Cash.Proof.aj ℝ q4 q8 q11)
   have q831 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q485 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q832 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q72 (⟨0, 432, 0⟩) (⟨432, 0, 0⟩) rfl
   have q833 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q831 q832 q26
   have q834 := @RankCircuits.Cash.Proof.both ℝ _ q585 q610 q716 q809 q12 RankCircuits.Cash.Proof.z q12 q830 q833 (@RankCircuits.Cash.Proof.azr ℝ q4 q12)
   have q835 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q826 q834 (@RankCircuits.Cash.Proof.azl ℝ q4 q12)
   have q837 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q618 q692 q26
   have q839 := fun (q1 : (¬Nat.cast (Fintype.card (Step p)) ≤ q2 ^ 3 :)) => have q377 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q376 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q384 := (fun
     (q356 : RankCircuits.Cash.L.D q365 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q366 q367 q379 q382 _ _ 1 _ (@RankCircuits.Cash.L.topD ℝ q4 q358) (RankCircuits.Cash.L.refute _ _ q371)
     (RankCircuits.Cash.L.packD _ _ q377) q356 (@Eq.refl Bool true) :); have q385 := (@RankCircuits.Cash.L.unpackD ℝ q4 q365 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q384) :);
     have q443 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q385 q442 (@RankCircuits.Cash.Proof.both ℝ _ q360 q364 _ q398 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q360 _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q360 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.ajs ℝ _ q364 q398) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q533 := (fun (q528 : RankCircuits.Cash.L.D q358 6) =>
     RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q366 q367 q379 q382 _ _ 1 _ q528 (RankCircuits.Cash.L.refute _ _ q531) (RankCircuits.Cash.L.packD _ _ q377) (@RankCircuits.Cash.L.topD ℝ q4 q365) rfl :); have q559 := (fun
     (q521 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q360 q524) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q525 q366 q551 q554 _ _ _ 2 q527 (RankCircuits.Cash.L.refute _ _ q533) q549
     (RankCircuits.Cash.L.negD _ _ _ q557 q521) (@Eq.refl Bool true) :); have q560 := (RankCircuits.Cash.L.negD _ _ _ q557 (RankCircuits.Cash.L.refute _ _ q559) :); have q562 := (@RankCircuits.Cash.L.unpackD ℝ q4
     (RankCircuits.Cash.Proof.node q561 q553) RankCircuits.Cash.Proof.Kind.ge q560 :); have q563 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q520 q562 (@RankCircuits.Cash.Proof.left0 ℝ _ q517 q518 _ _ _
     (@RankCircuits.Cash.Proof.right1 ℝ _ q561 q553 q517 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q517 q553) (@RankCircuits.Cash.Proof.aj ℝ _ q561 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q518)) :);
     have q573 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q482 q563 q572 :);
     have q588 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q443 q573 q587 :);
     have q614 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q355 q588 q613 :);
     have q836 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q614 q817 q835 :); have q838 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q49 q836 q837 :);
     (RankCircuits.Cash.Proof.hfalse q838 :)
   exact Classical.byContradiction q839)

theorem width_mono (p : Stage) : Monotone p.width := by
  intro a b h
  unfold width
  gcongr

theorem width_pos (p : Stage) (k) : 0 < p.width k := pow_pos (by decide) _

end Stage

theorem push_pending {s : Board p} {i j} (k) (ne : i ≠ j) :
    Pending (s.push j k) i ↔ Pending s i := by
  simp [Pending,ne]

theorem push_block (s : Board p) {i j} (k) (ne : i ≠ j) :
    block (s.push j k) i = block s i := by
  rw [block,s.push_glyph_off j k i ne]
  rfl

namespace Step

variable (f : Step p)

/-- Step in parallel context (used with `j` pending). -/
def slide (j) (ne : f.i ≠ j) : Step p :=
  ⟨f.s.push j 1,f.i,(push_pending 1 ne).mpr f.active⟩

theorem slide_id (j ne) : (f.slide j ne).id = f.id :=
  PortID.ext (push_block f.s 1 ne) (f.s.push_off j 1 f.i ne)

theorem slide_t (j ne) : (f.slide j ne).t = f.t.push j 1 :=
  f.s.push_comm j 1 f.i 1

end Step
end OAI.NumberTheory.EllipticRank.Geo
