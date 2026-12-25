-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Flux.Rich
public import OAI.NumberTheory.EllipticRank.Gate.Cast

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank
open Gems

theorem Gems.Shape.finite_code (g : Grid) (h : ∀ c, 0 < g.mass c) (x : ℝ) :
    Finite {a : Shape.Code g // a.shape.vol ≤ x} := by
  classical
  let := Fintype.ofFinite g.C
  let m := (∑ c, (g.mass c)⁻¹) + 1
  have hm : 0 ≤ m := add_nonneg (Finset.sum_nonneg fun c _ => inv_nonneg.mpr (h c).le) zero_le_one
  have hm' (c : g.C) : 1 ≤ g.mass c * m := by
    rw [← div_le_iff₀' (h c), one_div]
    apply le_add_of_le_of_nonneg _ zero_le_one
    exact Finset.single_le_sum (fun c _ => inv_nonneg.mpr (h c).le) (Finset.mem_univ c)
  obtain ⟨N, hN⟩ := exists_nat_gt (x * m)
  have H (a : Shape.Code g) (ha : a.shape.vol ≤ x) : a.n < N := by
    have h₁ : (a.n : ℝ) ≤ a.shape.vol * m := by
      change _ ≤ (∑ᶠ i, g.mass (a.cell i)) * m
      rw [finsum_eq_sum_of_fintype, Finset.sum_mul]
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hm' (a.cell i))
    exact_mod_cast lt_of_le_of_lt (h₁.trans (mul_le_mul_of_nonneg_right ha hm)) hN
  let p : (Σ i : Fin N, Fin i.val → g.C) → Shape.Code g :=
    fun z => ⟨z.1, z.2⟩
  exact Finite.of_injective (fun a => (⟨⟨a.val.n, H a.val a.property⟩, a.val.cell⟩ :
    Σ i : Fin N, Fin i.val → g.C)) (fun _ _ e => Subtype.ext (congrArg p e))

namespace Inv.Roll

open scoped BigOperators

/-- Dyadic rolls; total bit width `bits+1` (includes fair bit). -/
def dyadic (bits : ℕ) : Roll where
  Ω := Fin (2^bits) × Bool
  bit := Prod.snd
  fair f := by
    simp [Finset.expect, Fintype.sum_prod_type, NNRat.smul_def]
    field_simp
    ring

@[simp] theorem card_dyadic (bits : ℕ) :
    Fintype.card (dyadic bits).Ω = 2^(bits+1) := by
  change Fintype.card (Fin _ × Bool) = _
  simp [pow_succ]

end Inv.Roll

namespace Gate

namespace Stage

variable (t : Stage)

abbrev SmallCode := {a : Shape.Code (t.g .one) // a.shape.vol ≤ t.I.M}

instance : Finite (SmallCode t) :=
  Shape.finite_code _ (fun c => div_pos (mul_pos (t.ω_pos c) t.width_pos) t.W_pos) _

/-- Broad script lines. -/
def Line (U : Type) (roll : Inv.Roll) :=
  Σ (n : Fin (t.I.M+1)) (_ : Fin n.val → Option U)
    (src : t.SmallCode) (dst : roll.Ω → t.SmallCode),
     (j : roll.Ω) →
       (src.val.shape.prod (.pi fun _ : Fin n.val => t.Pair .one)).Hom (dst j).val.shape

variable {t} {U : Type} {roll : Inv.Roll}

local instance {R A B : Type} [Semiring R] [AddCommMonoid A] [AddCommMonoid B]
    [Module R A] [Module R B] [Finite A] [Finite B] : Finite (A →ₗ[R] B) :=
  Finite.of_injective _ DFunLike.coe_injective

set_option synthInstance.maxSize 4096 in
instance [Finite U] : Finite (t.Line U roll) := by unfold Line; infer_instance

abbrev Line.demand (l : t.Line U roll) : Demand t U roll where
  src := l.2.2.1.1.shape
  dst i := (l.2.2.2.1 i).1.shape
  noise := .ofFamily l.2.1
  test := l.2.2.2.2
  src_le := l.2.2.1.2
  dst_le i := (l.2.2.2.1 i).2
  noise_le := by
    change Fintype.card (Fin l.1.val) ≤ _
    simpa using Nat.le_of_lt_succ l.1.isLt

end Stage

namespace Script

variable (t : Script)

/-- Covers all lines, including all needed normalized demands
  with noise eligibility `Eligible` (see `rich`). -/
def Broad : Prop :=
  ∀ l : t.toStage.Line t.U t.roll, ∃ j : t.J, t.demand j = l.demand

def Eligible (k : t.Key) : Prop := ∃ u, k = .mark (.mask u)

private abbrev req (r : Shard) (d : Demand t.toStage t.U t.roll) : Inv.Coupon (t.cat r) t.roll where
  src := t.adjust r d.src
  fog := .pi fun _ : d.noise.I => t.Pair r
  noise := SlotList.wrap (t.cat r) (d.noise.map fun u => Key.mark (.mask u))
  dst i := t.adjust r (d.dst i)
  test := d.test
  S := 0

open Inv.Palette

theorem rich (b : t.Broad) {r : Shard} {x : Cast t r} {m : x.Meets} {E : (x.palette m).Extra}
    (h : ∀ j, RichAt E (t.request r j 0)) : Rich E t.Eligible := by
  intro src dst n ks
  dsimp only
  intro hs _ hd hn he
  choose u hu using he
  have : ks = fun i => Key.mark (.mask (u i)) := funext hu
  subst ks
  intro test
  have hG : (t.I.G : ℝ) ≤ t.I.M := by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := t.I
                                       let q3 : ℝ := Nat.cast q2.G
                                       let q4 : ℝ := Nat.cast q2.M
                                       let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                       let q7 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                                       let q8 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                       let q9 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q8) 1 RankCircuits.Cash.Proof.eps
                                       let q10 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                       let q11 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                                       let q12 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                       let q13 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q12) 1 RankCircuits.Cash.Proof.eps
                                       let q14 := RankCircuits.Cash.Proof.node q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
                                       have q15 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q12
                                       have q16 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q8
                                       let q19 := RankCircuits.Cash.Proof.pre q3 64 RankCircuits.Cash.Proof.eps
                                       let q20 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19
                                       let q22 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 32 RankCircuits.Cash.Proof.eps)
                                       let q24 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 16 RankCircuits.Cash.Proof.eps)
                                       let q26 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 8 RankCircuits.Cash.Proof.eps)
                                       let q28 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 4 RankCircuits.Cash.Proof.eps)
                                       let q30 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 2 RankCircuits.Cash.Proof.eps)
                                       have q32 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                       have q33 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl
                                       have q34 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl
                                       have q35 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
                                       have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q35 rfl
                                       have q37 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                         (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                       have q38 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.L.linkAtom ℝ _ _ _)
                                         (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.epsL ℝ _ _) rfl)
                                         (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q32 q33 q34 q36 q37
                                       have q39 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨8, 0, 0⟩) rfl
                                       have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q35 rfl
                                       have q41 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                         (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                       have q42 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q38 q38 q39 q39 q40 q41
                                       have q43 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨125, 0, 0⟩) rfl
                                       have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨125, 0, 0⟩) (⟨125, 0, 0⟩) (⟨15625, 0, 0⟩) q35 rfl
                                       have q45 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                         (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                       have q46 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                       have q47 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨25, 0, 0⟩) rfl
                                       have q48 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨5, 0, 0⟩) rfl
                                       have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨5, 0, 0⟩) (⟨125, 0, 0⟩) q35 rfl
                                       have q50 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                         (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                       have q51 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.L.linkAtom ℝ _ _ _)
                                         (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q35 rfl)
                                         (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q46 q47 q48 q49 q50
                                       have q52 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q51 q51 q43 q43 q44 q45
                                       have q53 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨64, 0, 0⟩) rfl
                                       have q54 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨15625, 0, 0⟩) rfl
                                       have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q35 rfl
                                       have q56 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q42 q52 q53 q54 q55 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q57 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                       have q58 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q57 (@RankCircuits.Cash.Proof.azl ℝ q6 q12)
                                       have q59 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1000000, 0, 0⟩) rfl
                                       have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) q35 rfl
                                       have q61 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl
                                       have q62 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q59 q60 (RankCircuits.Cash.L.packD _ _ q61)
                                       have q63 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 999999⟩) rfl
                                       have q64 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 10)
                                       have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q35 rfl
                                       have q66 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q64 q65
                                       have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q35 rfl
                                       have q68 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q66 (@RankCircuits.Cash.Proof.normNat ℝ q6 10) q67
                                       have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q35 rfl
                                       have q70 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q68 q69
                                       have q71 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                       have q72 := @RankCircuits.Cash.Proof.ajs ℝ q6 q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps)
                                       have q73 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q70 q71) q72
                                       have q74 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q73 (Dial.G_large t.toDial)
                                       have q75 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q76 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
                                       have q77 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps) q12 (RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q57 q75 q76
                                       have q78 := RankCircuits.Cash.L.negD _ _ 5 q77 (RankCircuits.Cash.L.packD _ _ q74)
                                       have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q35 rfl
                                       have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q11) (@Eq.refl Bool true)
                                       have q81 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ q11)
                                       have q82 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q79 q80 q81
                                       have q83 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q63 q82 q78
                                       have q84 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q85 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q11 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                       have q86 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ q11) (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ q11) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q84 q85 q76
                                       have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) q35 rfl
                                       have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q11) rfl
                                       have q89 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps) q12
                                       have q90 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ q11) (RankCircuits.Cash.Proof.leaf
                                         ⟨1000000, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps) q12 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps) q12) q87 q88 q89
                                       have q91 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q59 q90 (RankCircuits.Cash.L.negD _ _ _ q86 q83)
                                       have q92 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨6, 0, 0⟩) rfl
                                       have q93 := @RankCircuits.Cash.Proof.epsR ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) q93 rfl
                                       have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q13) rfl
                                       have q96 := @RankCircuits.Cash.Proof.epsR ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) q96 rfl
                                       have q98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q95 q97 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       let q99 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                                       have q100 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q99 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                         (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                       have q101 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q94 q98 q100
                                       have q102 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q103 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q13 (⟨0, 1, 5⟩) (⟨1, 0, 5⟩) rfl
                                       have q104 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q105 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q103 q104 q76
                                       have q106 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q102 q105 q76
                                       let q107 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ q13) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                         (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                       have q108 := RankCircuits.Cash.L.negD _ _ _ q106 (@RankCircuits.Cash.L.topD ℝ q6 q107)
                                       have q109 := RankCircuits.Cash.L.posScaleD _ _ _ 7 q92 q101 q108
                                       have q111 := fun (q31 : RankCircuits.Cash.L.D q12 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q15 q56 q58 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                         (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ _))
                                         (@RankCircuits.Cash.Proof.azl ℝ _ _)) _ _ _ _ q31 q62 q91 q109 rfl
                                       have q113 := fun (q29 : RankCircuits.Cash.L.D q30 6) => RankCircuits.Cash.L.Product.conflict _ _ _ (@RankCircuits.Cash.Proof.mLeaf ℝ _ q11 q11 _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q3 _ _ _ 1 1
                                         (@RankCircuits.Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (RankCircuits.Cash.L.refute _ _ q111) (RankCircuits.Cash.L.refute _ _ q111) q29 rfl
                                       have q115 := fun (q27 : RankCircuits.Cash.L.D q28 6) => RankCircuits.Cash.L.Product.conflict _ _ _ (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q3 _ _ _ 2 2
                                         (@RankCircuits.Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (RankCircuits.Cash.L.refute _ _ q113) (RankCircuits.Cash.L.refute _ _ q113) q27 rfl
                                       have q117 := fun (q25 : RankCircuits.Cash.L.D q26 6) => RankCircuits.Cash.L.Product.conflict _ _ _ (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q3 _ _ _ 4 4
                                         (@RankCircuits.Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (RankCircuits.Cash.L.refute _ _ q115) (RankCircuits.Cash.L.refute _ _ q115) q25 rfl
                                       have q119 := fun (q23 : RankCircuits.Cash.L.D q24 6) => RankCircuits.Cash.L.Product.conflict _ _ _ (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q3 _ _ _ 8 8
                                         (@RankCircuits.Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (RankCircuits.Cash.L.refute _ _ q117) (RankCircuits.Cash.L.refute _ _ q117) q23 rfl
                                       have q121 := fun (q21 : RankCircuits.Cash.L.D q22 6) => RankCircuits.Cash.L.Product.conflict _ _ _ (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q3 _ _ _ 16 16
                                         (@RankCircuits.Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (RankCircuits.Cash.L.refute _ _ q119) (RankCircuits.Cash.L.refute _ _ q119) q21 rfl
                                       have q123 := fun (q18 : RankCircuits.Cash.L.D q20 6) => RankCircuits.Cash.L.Product.conflict _ _ _ (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ q19 _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q3 _ _ _ 32 32
                                         (@RankCircuits.Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (RankCircuits.Cash.L.refute _ _ q121) (RankCircuits.Cash.L.refute _ _ q121) q18 rfl
                                       have q124 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3)
                                       have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q35) rfl
                                       have q126 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q124 q125
                                       have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q35) rfl
                                       have q128 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q126 q127
                                       have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 4 q35) rfl
                                       have q130 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q128 q129
                                       have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 8 8 q35) rfl
                                       have q132 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q130 q131
                                       have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 16 16 q35) rfl
                                       have q134 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q132 q133
                                       have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 32 32 q35) rfl
                                       have q136 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q134 q135
                                       have q137 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q138 := @RankCircuits.Cash.Proof.normNeg ℝ _ (q3 ^ 64 :) q20 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q19) q136 q137
                                       have q139 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q138 (@RankCircuits.Cash.Proof.ajs ℝ _ q8 _)
                                       have q140 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q139 (Inv.Scale.G_le q2)
                                       have q141 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q142 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q143 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q19) q8 q20 (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ q7) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q141 q142 q76
                                       have q144 := RankCircuits.Cash.L.negD _ _ 5 q143 (RankCircuits.Cash.L.packD _ _ q140)
                                       have q145 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q20
                                       have q146 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q147 := @RankCircuits.Cash.Proof.left1 ℝ _ q20 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7) q8 RankCircuits.Cash.Proof.z q20 q146 (@RankCircuits.Cash.Proof.azr ℝ q6 q20)
                                       have q148 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q149 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q20) 1 RankCircuits.Cash.Proof.eps
                                       let q150 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q149
                                       have q151 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q148 (@RankCircuits.Cash.Proof.azr ℝ q6 q150)
                                       let q152 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                       let q153 := RankCircuits.Cash.Proof.node q150 q152
                                       have q155 := fun (q17 : RankCircuits.Cash.L.D q8 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q145 q16 q147 q151 _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q123) q17 q144
                                         (@RankCircuits.Cash.L.topD ℝ q6 q153) (@Eq.refl Bool true)
                                       have q157 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q146 (@RankCircuits.Cash.Proof.azr ℝ q6 q12)
                                       have q158 := @RankCircuits.Cash.Proof.left0 ℝ _ q152 q99 q10 RankCircuits.Cash.Proof.z q99 q148 (@RankCircuits.Cash.Proof.azl ℝ q6 q99)
                                       have q159 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q160 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q161 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q159 q160 q76
                                       have q166 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
                                       have q167 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q168 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                       have q169 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q167 q168
                                       have q170 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q32 q169)
                                       have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q35 rfl
                                       have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q93 rfl
                                       have q173 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q171 q172 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q174 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q166 q173 q170
                                       have q175 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                                         (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q174
                                       have q176 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨62843391954714606285897, 0, 1041662499999⟩) rfl
                                       have q177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨62843391954714606285897, 0, 1041662499999⟩) (⟨62843391954714606285897, 0, 1041662499999⟩) q35 rfl
                                       have q178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨62843391954714606285897, 0, 1041662499999⟩) (⟨0, 7253107895275704, 83332⟩) q93 rfl
                                       have q179 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q177 q178 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q180 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q175 q176 q179
                                       have q181 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q22
                                       let q182 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q22) 1 RankCircuits.Cash.Proof.eps
                                       have q183 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q182 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q184 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q182 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q185 := @RankCircuits.Cash.Proof.left1 ℝ _ q150 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q182) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q182) RankCircuits.Cash.Proof.z q150 q184
                                         (@RankCircuits.Cash.Proof.azr ℝ q6 q150)
                                       have q186 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q181 q145 q135 q183 q185
                                       have q187 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q186)
                                       have q188 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q180 q187 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q150 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q150)
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q189 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q30
                                       have q190 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q13 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q191 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q13 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q192 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q30) 1 RankCircuits.Cash.Proof.eps
                                       let q193 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q192
                                       have q194 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q191 (@RankCircuits.Cash.Proof.azr ℝ q6 q193)
                                       have q195 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q15 q189 q125 q190 q194
                                       have q196 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q195)
                                       have q197 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q192) (@Eq.refl Bool true)
                                       have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32, 0, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q13) rfl
                                       let q199 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q192
                                       let q200 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q13
                                       have q201 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q197 q198 (@RankCircuits.Cash.Proof.aj ℝ q6 q199 q200)
                                       have q202 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
                                       have q203 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                       have q204 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                       have q205 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q203 q204
                                       have q206 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q32 q205)
                                       have q207 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q203 q102 q76
                                       have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q35 rfl
                                       have q209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q93 rfl
                                       have q210 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q208 q209 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q211 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q202 q210 (RankCircuits.Cash.L.negD _ _ 1 q207 q206)
                                       have q212 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                       have q213 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q84 q212 q76
                                       have q214 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                                         (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                                         (RankCircuits.Cash.L.negD _ _ _ q213 q211)
                                       have q215 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨62843391954714606285897, 0, 1041662499999⟩) (⟨0, 62843391954714606285897, 1041662499999⟩) q35 rfl
                                       have q216 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨62843391954714606285897, 0, 1041662499999⟩) (⟨7253107999915932, 0, 83332⟩) q93 rfl
                                       have q217 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q215 q216 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q218 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q214 q176 q217
                                       have q219 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q196 q201) q218 (@RankCircuits.Cash.Proof.left0 ℝ _ q199 q200 _ _ _
                                         (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q199 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q199 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q200))
                                       have q220 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q24
                                       let q221 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q24) 1 RankCircuits.Cash.Proof.eps
                                       have q222 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q221 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q223 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q221 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q224 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q182)
                                       have q225 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q223 q224
                                       have q226 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q220 q181 q133 q222 q225
                                       have q227 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q226)
                                       have q228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q182) (@Eq.refl Bool true)
                                       have q229 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q221) (@Eq.refl Bool true)
                                       let q230 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q221
                                       have q231 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q182) q230
                                       have q232 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q228 q229 q231
                                       have q233 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q28
                                       have q234 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q26
                                       let q235 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q28) 1 RankCircuits.Cash.Proof.eps
                                       have q236 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q235 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q237 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q235 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q238 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q26) 1 RankCircuits.Cash.Proof.eps
                                       let q239 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q238
                                       have q240 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q237 (@RankCircuits.Cash.Proof.azr ℝ q6 q239)
                                       have q241 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q233 q234 q129 q236 q240
                                       have q242 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q241)
                                       have q243 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q238) (@Eq.refl Bool true)
                                       have q244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q235) (@Eq.refl Bool true)
                                       let q245 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q238
                                       let q246 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q235
                                       have q247 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q243 q244 (@RankCircuits.Cash.Proof.aj ℝ q6 q245 q246)
                                       have q248 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q227 q232) (RankCircuits.Cash.Proof.heqMul _ _ _ q242 q247)
                                         (@RankCircuits.Cash.Proof.both ℝ _ _ q230 q245 q246 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q245) (@RankCircuits.Cash.Proof.ajs ℝ _ q230 q246) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q249 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q219 q248 (@RankCircuits.Cash.Proof.both ℝ _ _ q200 _ _ _ _ _
                                         (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.right0 ℝ _ q246 q230 q200 _ _
                                         (@RankCircuits.Cash.Proof.ajs ℝ _ q200 q246) (@RankCircuits.Cash.Proof.aj ℝ _ _ q230)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q250 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨62843391954714606285897, 0, 1041662499999⟩) (⟨0, 62843391954714606285897, 1041662499999⟩) rfl
                                       have q251 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨62843391954714606285897, 0, 1041662499999⟩ RankCircuits.Cash.Proof.eps) q150 (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 62843391954714606285897, 1041662499999⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q150 q250 (@RankCircuits.Cash.Proof.azl ℝ q6 q150)
                                       have q252 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 7253107895275704, 83332⟩) (⟨7253107999915932, 0, 83332⟩) (⟨104640228, 0, 83332⟩) rfl
                                       have q253 := @RankCircuits.Cash.Proof.aj ℝ q6 q199 (RankCircuits.Cash.Proof.leaf ⟨104640228, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                       have q254 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q252 q253
                                       have q255 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q182) q245 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q182) RankCircuits.Cash.Proof.z q245 q184
                                         (@RankCircuits.Cash.Proof.azl ℝ q6 q245)
                                       let q256 := RankCircuits.Cash.Proof.node q199 (RankCircuits.Cash.Proof.leaf ⟨104640228, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                       have q257 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q254 q255 (@RankCircuits.Cash.Proof.aj ℝ q6 q256 q245)
                                       let q258 := RankCircuits.Cash.Proof.node q256 q245
                                       have q259 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q251 q257 (@RankCircuits.Cash.Proof.aj ℝ q6 q150 q258)
                                       have q260 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q150 q258) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q246 q200) q230)
                                       have q261 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q259 q260
                                       have q262 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q188 q249 q261
                                       have q263 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl
                                       have q264 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q192 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q265 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q192 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q266 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q235)
                                       have q267 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q265 q266
                                       have q268 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q189 q233 q127 q264 q267
                                       have q269 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q235 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q270 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q192) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q235) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q192)
                                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q235) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q265 q269 q76
                                       have q271 := RankCircuits.Cash.L.negD _ _ 4 q270 (RankCircuits.Cash.L.packD _ _ q268)
                                       have q272 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q192) rfl
                                       have q273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q235) rfl
                                       let q274 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q235
                                       have q275 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q272 q273 (@RankCircuits.Cash.Proof.aj ℝ q6 q193 q274)
                                       have q276 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q263 q275 q271
                                       have q277 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q193 q274) RankCircuits.Cash.Proof.Kind.eq q276
                                       have q278 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q192) rfl
                                       have q279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q235) rfl
                                       let q280 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q192
                                       let q281 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q235
                                       have q282 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q278 q279 (@RankCircuits.Cash.Proof.aj ℝ q6 q280 q281)
                                       have q285 := fun (q283 : RankCircuits.Cash.L.D q153 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q145 q16 q147 q151 _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q123)
                                         (@RankCircuits.Cash.L.topD ℝ q6 q8) q144 q283 rfl
                                       have q286 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q149 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q287 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q286 q148 q76
                                       have q288 := RankCircuits.Cash.L.negD _ _ _ q287 (RankCircuits.Cash.L.refute _ _ q285)
                                       let q289 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q149
                                       have q290 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q289 q10) RankCircuits.Cash.Proof.Kind.ge q288
                                       have q292 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                       have q293 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                       have q294 := @RankCircuits.Cash.Proof.left1 ℝ _ q99 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q99 q293 (@RankCircuits.Cash.Proof.azr ℝ q6 q99)
                                       have q295 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q292 q294 (@RankCircuits.Cash.Proof.azl ℝ q6 q99)
                                       have q298 := fun (q291 : RankCircuits.Cash.L.D q107 1) => have q296 := (RankCircuits.Cash.L.posScaleD _ _ _ 2 q92 q101 (@RankCircuits.Cash.L.negD ℝ _ q107 _ 1 q106 q291) :);
                                         (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q15 q56 q58 q295 _ _ _ _ (@RankCircuits.Cash.L.topD ℝ q6 q12) q62 q91 q296 (@Eq.refl Bool true) :)
                                       have q299 := RankCircuits.Cash.L.negD _ _ _ q106 (RankCircuits.Cash.L.refute _ _ q298)
                                       have q300 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q13) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                         (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) RankCircuits.Cash.Proof.Kind.ge q299
                                       have q301 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨378, 0, 0⟩) rfl
                                       have q302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨378, 0, 0⟩) (⟨0, 378, 0⟩) q93 rfl
                                       have q303 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨378, 0, 0⟩) (⟨63, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q13) rfl
                                       have q304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨378, 0, 0⟩) (⟨0, 378, 0⟩) q96 rfl
                                       have q305 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q303 q304 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       let q306 := RankCircuits.Cash.Proof.leaf ⟨63, 0, 0⟩ q13
                                       have q307 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 378, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q306 (RankCircuits.Cash.Proof.leaf ⟨0, 378, 0⟩ (RankCircuits.Cash.Proof.pre
                                         (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                       have q308 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q302 q305 q307
                                       have q309 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q300 q301 q308
                                       have q310 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q290 q309 (@RankCircuits.Cash.Proof.both ℝ _ q289 q10 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q289 _)
                                         (@RankCircuits.Cash.Proof.right0 ℝ _ q306 _ q10 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q10 q306) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q311 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q277 q282) q310 (@RankCircuits.Cash.Proof.both ℝ _ q280 q281 _ _ _ _ _
                                         (@RankCircuits.Cash.Proof.right1 ℝ _ q289 _ q280 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q280 _) (@RankCircuits.Cash.Proof.aj ℝ _ q289 _)) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ q281 _ _
                                         (@RankCircuits.Cash.Proof.aj ℝ _ q281 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q312 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 193492⟩) rfl
                                       have q313 := @RankCircuits.Cash.Proof.epsL ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       have q314 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193493, 0, 0⟩) q313 rfl
                                       have q315 := @RankCircuits.Cash.Proof.epsL ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       have q316 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q315 rfl
                                       have q317 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 193493, 0⟩) (⟨193493, 0, 0⟩) rfl
                                       have q318 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨83333, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                       have q319 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q317 q318
                                       have q320 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q32 q46 q34 q48 q314 q316 q319 (@Eq.refl Bool true)
                                       have q321 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨83333, 0, 0⟩) (⟨0, 83333, 0⟩) rfl
                                       have q322 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q317 q321 q76
                                       have q323 := RankCircuits.Cash.L.negD _ _ 1 q322 (RankCircuits.Cash.L.packD _ _ q320)
                                       have q324 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 193492⟩) (⟨1, 0, 0⟩) q93 rfl
                                       have q325 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 0⟩) (⟨1, 0, 193492⟩) (⟨0, 83333, 193492⟩) q96 rfl
                                       have q326 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q324 q325 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q327 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q312 q326 q323
                                       have q328 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 83333, 193492⟩) (⟨83333, 0, 193492⟩) rfl
                                       have q329 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q102 q328 q76
                                       have q330 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨83333, 0, 193492⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                         (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q329 q327)
                                       have q331 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨73140354, 0, 83332⟩) rfl
                                       have q332 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨73140354, 0, 83332⟩) (⟨0, 73140354, 83332⟩) q93 rfl
                                       have q333 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 193492⟩) (⟨73140354, 0, 83332⟩) (⟨378, 0, 0⟩) q96 rfl
                                       have q334 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q332 q333 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q335 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q330 q331 q334
                                       have q336 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q238 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q337 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q238 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q338 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q221)
                                       have q339 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q337 q338
                                       have q340 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q234 q220 q131 q336 q339
                                       have q341 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q221 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q342 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q238) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q221) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q238)
                                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q221) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q337 q341 q76
                                       have q343 := RankCircuits.Cash.L.negD _ _ 4 q342 (RankCircuits.Cash.L.packD _ _ q340)
                                       have q344 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q238) rfl
                                       have q345 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q221) rfl
                                       let q346 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q221
                                       have q347 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q344 q345 (@RankCircuits.Cash.Proof.aj ℝ q6 q239 q346)
                                       have q348 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q263 q347 q343
                                       have q349 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q239 q346) RankCircuits.Cash.Proof.Kind.eq q348
                                       have q350 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q238) rfl
                                       have q351 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q221) rfl
                                       let q352 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q238
                                       let q353 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q221
                                       have q354 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q350 q351 (@RankCircuits.Cash.Proof.aj ℝ q6 q352 q353)
                                       have q355 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q335 (RankCircuits.Cash.Proof.heqMul _ _ _ q349 q354) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q352 q353 _ _ _
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ q352) (@RankCircuits.Cash.Proof.aj ℝ _ _ q353) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q356 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 378, 0⟩) (⟨0, 73140354, 83332⟩) (⟨0, 104640228, 83332⟩) rfl
                                       have q357 := @RankCircuits.Cash.Proof.aj ℝ q6 q280 (RankCircuits.Cash.Proof.leaf ⟨0, 104640228, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                       have q358 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q356 q357
                                       let q359 := RankCircuits.Cash.Proof.node q280 (RankCircuits.Cash.Proof.leaf ⟨0, 104640228, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                       have q360 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q358 (@RankCircuits.Cash.Proof.aj ℝ q6 q359 q352)
                                       let q361 := RankCircuits.Cash.Proof.node q359 q352
                                       have q362 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q360 (@RankCircuits.Cash.Proof.aj ℝ q6 q289 q361)
                                       have q363 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 378, 0⟩) (⟨378, 0, 0⟩) rfl
                                       have q364 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨378, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q353 (RankCircuits.Cash.Proof.leaf ⟨0, 378, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                         (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q353 q363 (@RankCircuits.Cash.Proof.azl ℝ q6 q353)
                                       let q365 := RankCircuits.Cash.Proof.node q281 (RankCircuits.Cash.Proof.node q10 q306)
                                       have q366 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q364 (@RankCircuits.Cash.Proof.aj ℝ q6 q365 q353)
                                       have q367 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q289 q361) (RankCircuits.Cash.Proof.node q365 q353)
                                       have q368 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q362 q366 q367
                                       have q369 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q311 q355 q368
                                       have q370 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q238 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                       have q371 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q192 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                       have q372 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨104640228, 0, 83332⟩) (⟨0, 104640228, 83332⟩) rfl
                                       have q373 := @RankCircuits.Cash.Proof.both ℝ _ q199 (RankCircuits.Cash.Proof.leaf ⟨104640228, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q280 (RankCircuits.Cash.Proof.leaf ⟨0, 104640228, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                         (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q371 q372 q76
                                       have q374 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q373 q370 q76
                                       have q375 := @RankCircuits.Cash.Proof.both ℝ _ q150 q258 q289 q361 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q286 q374 q76
                                       have q376 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q221 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                       have q377 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q235 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                                       have q378 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q13 (⟨0, 64, 0⟩) (⟨63, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q379 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q378 (@RankCircuits.Cash.Proof.aj ℝ _ q10 _)
                                       have q380 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q377 q379 (@RankCircuits.Cash.Proof.azl ℝ q6 q14)
                                       have q381 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q380 q376 (@RankCircuits.Cash.Proof.azr ℝ q6 q14)
                                       have q382 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q375 q381 (@RankCircuits.Cash.Proof.azl ℝ q6 q14)
                                       have q383 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q262 q369 q382
                                       have q385 := fun (q1 : ¬q3 ≤ q4) => have q156 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q3 q4 q12 _ _
                                         (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) (@RankCircuits.Cash.Proof.normNeg ℝ _ q4 q8 _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q142) (@RankCircuits.Cash.Proof.aj ℝ _ q12 _))
                                         (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q163 := (fun (q5 : RankCircuits.Cash.L.D q14 5) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q15 q16 q157 q158 _ _ 1 6
                                         (@RankCircuits.Cash.L.topD ℝ q6 q12) (RankCircuits.Cash.L.refute _ _ q155) (RankCircuits.Cash.L.packD _ _ q156) (RankCircuits.Cash.L.negD _ _ _ q161 q5) (@Eq.refl Bool true) :);
                                         have q164 := (RankCircuits.Cash.L.negD _ _ _ q161 (RankCircuits.Cash.L.refute _ _ q163) :); have q165 := (@RankCircuits.Cash.L.unpackD ℝ q6
                                         (RankCircuits.Cash.Proof.node q152 q99) RankCircuits.Cash.Proof.Kind.gt q164 :); have q384 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q165 q383
                                         (@RankCircuits.Cash.Proof.both ℝ _ q152 q99 q10 _ _ _ _ q148 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q13 _ _ (@Eq.refl Bool true)) q76) :); (RankCircuits.Cash.Proof.hfalse q384 :)
                                       exact Classical.byContradiction q385)
  have gn : n ≤ t.I.M := hn.trans (by exact_mod_cast hG)
  let l : t.toStage.Line t.U t.roll := ⟨⟨n, Nat.lt_succ_of_le gn⟩, u,
    ⟨⟨src.n, src.cell⟩, hs.trans hG⟩,
    (fun i => ⟨⟨(dst i).n, (dst i).cell⟩, (hd i).trans hG⟩), test⟩
  obtain ⟨j,hj⟩ := b l
  change RichAt E (req t r l.demand)
  rw [← hj]
  exact h j

end Script
end Gate
end OAI.NumberTheory.EllipticRank
