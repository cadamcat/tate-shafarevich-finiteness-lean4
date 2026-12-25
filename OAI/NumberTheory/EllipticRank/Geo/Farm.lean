-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Geo.Beam

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

open Rise
namespace Step
variable (f : Step p)

variable (b : Batch p)

/-- Slots with given lane data and location condition. -/
def farm (s : Board p) (k : ℕ) (a : f.Strand) (w : ℝ) (P : Point p.e.d → Prop) : Set (Slot p) :=
  {x | b.Owns x ∧ x.node.s = s ∧ f.digit x.node = k ∧ f.strand x.node = a ∧ P (x.node.loc w)}

variable {s : Board p} {n : ℕ} (c : Cylinder s f.a n (pool f.s f.i))

def seat (a : f.Strand) (k : Fin n) (g : Grid s) : Slot p :=
  stageSlot b (Node.run s ((f.chart c).symm (a.1,k)) a.2 g)

theorem seat_inj (a k) : Function.Injective (f.seat b c a k) := by
  intro g g' h
  simp [seat,stageSlot,Node.run] at h
  exact h

theorem seat_in (a : f.Strand) (k : Fin n) {w} {P : Point p.e.d → Prop} {g : Grid s}
    (h : P (knots w g)) : f.seat b c a k g ∈ f.farm b s k.val a w P :=
  ⟨rfl,rfl,f.read_chart c _,Prod.ext (f.pass_chart c _) rfl,h⟩

include c in
theorem farm_card (k : Fin n) (a w P) :
    (Nat.card (f.farm b s k.val a w P) : ℝ) =
      (s.gridN:ℝ)^p.e.d * freq (fun g : Grid s => P (knots w g)) := by
  let domain := {g : Grid s // P (knots w g)}
  let fn (g : domain) : f.farm b s k.val a w P := ⟨_,f.seat_in b c a k g.property⟩
  have inj : Function.Injective fn := fun _ _ h =>
    Subtype.ext (f.seat_inj b c a k (congrArg Subtype.val h))
  have sur : Function.Surjective fn := by
    have make (x : Node p) (hx : x.s = s) (hd : f.digit x = k.val) (ha : f.strand x = a)
        (hp : P (x.loc w)) : ∃ g : domain, (fn g).val = stageSlot b x := by
      rcases x with ⟨t,l,z,g⟩
      change t = s at hx
      subst t
      have cl : f.chart c l = (a.1,k) := by
        apply Prod.ext
        · rw [chart_pass]
          exact congrArg Prod.fst ha
        apply Fin.ext
        rw [chart_read]
        exact hd
      have ez : a.2 = z := congrArg Prod.snd ha.symm
      refine ⟨⟨g,hp⟩, ?_⟩
      change f.seat b c a k g = _
      rw [seat, ←cl, Equiv.symm_apply_apply,ez]
    rintro ⟨x,own,hx,hd,ha,hp⟩
    obtain ⟨g,e⟩ := make x.node hx hd ha hp
    exact ⟨g,Subtype.ext (e.trans own.symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective fn ⟨inj,sur⟩),
    Nat.card_eq_fintype_card]
  have e := card_mul_freq (fun g : Grid s => P (knots w g))
  rw [card_pad,Nat.cast_pow] at e
  exact e.symm

include c in
theorem farm_weight (k : Fin n) (a w P) :
    p.stock.weight (f.farm b s k.val a w P) =
      freq (fun g : Grid s => P (knots w g)) *
        (s.total b.1.1 ^ p.e.d / s.level b.1.1 ^ (p.e.d+8)) := by
  have value (x) (h : x ∈ f.farm b s k.val a w P) :
      (p.stock.place x).payload =
        s.width b.1.1 ^ p.e.d / s.level b.1.1 ^ (p.e.d+8) := by
    rw [h.1.booth]
    simp only [Cell.payload,Shape.booth,Rect.vol,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,h.2.1]
  rw [Stock.weight_const _ value,f.farm_card b c,Shape.width,div_pow]
  field_simp [show (s.gridN:ℝ) ≠ 0 by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := s.toShape
                                       let q3 : ℝ := Nat.cast (Shape.gridN q2)
                                       let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                       let q5 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.mesh p) 1 RankCircuits.Cash.Proof.eps)
                                       have q6 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q5
                                       let q8 := (Stage.e p).s
                                       let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q8 500 RankCircuits.Cash.Proof.eps)
                                       have q10 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                       have q11 := RankCircuits.Cash.Proof.preB q8 _ _ _ 250 250 q10
                                       have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
                                       have q14 := RankCircuits.Cash.Proof.preB q8 _ _ _ 125 125 q10
                                       have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                                       have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 124 1 q10) rfl
                                       have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 62 62 q10) rfl
                                       have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 31 31 q10) rfl
                                       have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 30 1 q10) rfl
                                       have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 15 15 q10) rfl
                                       have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 14 1 q10) rfl
                                       have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 7 7 q10) rfl
                                       have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 6 1 q10) rfl
                                       have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 3 3 q10) rfl
                                       have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 2 1 q10) rfl
                                       have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 1 1 q10) rfl
                                       have q38 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q8 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q8)
                                         (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (Stage.s_rule p))
                                       have q40 := fun (q36 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q8 2 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q37 1 1 _ (RankCircuits.Cash.L.packD _ _ q38) (RankCircuits.Cash.L.packD _ _ q38) q36 rfl
                                       have q42 := fun (q34 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q8 3 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q35 _ 1 _ (RankCircuits.Cash.L.refute _ _ q40) (RankCircuits.Cash.L.packD _ _ q38) q34 rfl
                                       have q44 := fun (q32 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q8 6 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q33 _ _ _ (RankCircuits.Cash.L.refute _ _ q42) (RankCircuits.Cash.L.refute _ _ q42) q32 rfl
                                       have q46 := fun (q30 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q8 7 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q31 _ 1 _ (RankCircuits.Cash.L.refute _ _ q44) (RankCircuits.Cash.L.packD _ _ q38) q30 rfl
                                       have q48 := fun (q28 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q8 14 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q29 _ _ _ (RankCircuits.Cash.L.refute _ _ q46) (RankCircuits.Cash.L.refute _ _ q46) q28 rfl
                                       have q50 := fun (q26 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q8 15 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q27 _ 1 _ (RankCircuits.Cash.L.refute _ _ q48) (RankCircuits.Cash.L.packD _ _ q38) q26 rfl
                                       have q52 := fun (q24 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q8 30 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q25 _ _ _ (RankCircuits.Cash.L.refute _ _ q50) (RankCircuits.Cash.L.refute _ _ q50) q24 rfl
                                       have q54 := fun (q22 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q8 31 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q23 _ 1 _ (RankCircuits.Cash.L.refute _ _ q52) (RankCircuits.Cash.L.packD _ _ q38) q22 rfl
                                       have q56 := fun (q20 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q8 62 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q21 _ _ _ (RankCircuits.Cash.L.refute _ _ q54) (RankCircuits.Cash.L.refute _ _ q54) q20 rfl
                                       have q58 := fun (q18 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q8 124 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q19 _ _ _ (RankCircuits.Cash.L.refute _ _ q56) (RankCircuits.Cash.L.refute _ _ q56) q18 rfl
                                       have q60 := fun (q16 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q8 125 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q17 _ 1 _ (RankCircuits.Cash.L.refute _ _ q58) (RankCircuits.Cash.L.packD _ _ q38) q16 rfl
                                       have q62 := fun (q13 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q8 250 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q15 _ _ _ (RankCircuits.Cash.L.refute _ _ q60) (RankCircuits.Cash.L.refute _ _ q60) q13 rfl
                                       have q64 := fun (q7 : RankCircuits.Cash.L.D q9 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q12 _ _ _ (RankCircuits.Cash.L.refute _ _ q62) (RankCircuits.Cash.L.refute _ _ q62) q7 rfl
                                       let q67 := RankCircuits.Cash.Proof.pre (Shape.P q2) 1 RankCircuits.Cash.Proof.eps
                                       let q68 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q67
                                       have q69 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q68
                                       have q70 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 3, 1⟩) (⟨3, 0, 1⟩) rfl
                                       have q71 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 3, 1⟩ RankCircuits.Cash.Proof.eps) q68 (RankCircuits.Cash.Proof.leaf
                                         ⟨3, 0, 1⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q68 q70 (@RankCircuits.Cash.Proof.azl ℝ q4 q68)
                                       have q72 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨3, 0, 1⟩) rfl
                                       have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) (⟨3, 0, 1⟩) q10 rfl
                                       have q74 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
                                       have q75 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q72 q73 (RankCircuits.Cash.L.packD _ _ q74)
                                       have q76 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 2⟩) rfl
                                       have q77 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Shape.P q2)
                                       have q78 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                       have q79 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                       have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q10 rfl
                                       have q81 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q80
                                       have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 1⟩) (⟨3, 0, 1⟩) q10 rfl
                                       have q83 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 3) q81 q82
                                       have q84 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 3 2) q83
                                       have q85 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
                                       have q86 := @RankCircuits.Cash.Proof.ajs ℝ q4 q68 (RankCircuits.Cash.Proof.leaf ⟨0, 3, 1⟩ RankCircuits.Cash.Proof.eps)
                                       have q87 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q77 (RankCircuits.Cash.Proof.normNeg _ _ _ q84 q85) q86
                                       have q88 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q87 (And.left (@Shape.P_rule p q2))
                                       have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q90 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                       have q91 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q70 q89 q90
                                       have q92 := RankCircuits.Cash.L.negD _ _ 5 q91 (RankCircuits.Cash.L.packD _ _ q88)
                                       have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 1⟩) (⟨2, 0, 2⟩) (⟨1, 0, 0⟩) q10 rfl
                                       have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 2⟩) (⟨0, 2, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q67) rfl
                                       have q95 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q93 q94 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q96 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q76 q95 q92
                                       have q97 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q98 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q67 (⟨0, 2, 2⟩) (⟨2, 0, 2⟩) rfl
                                       have q99 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q97 q98 q90
                                       have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) q10 rfl
                                       have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 2⟩) (⟨3, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q67) rfl
                                       have q102 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 3, 1⟩ RankCircuits.Cash.Proof.eps) q68
                                       have q103 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q100 q101 q102
                                       have q104 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q72 q103 (RankCircuits.Cash.L.negD _ _ _ q99 q96)
                                       have q105 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                       have q106 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                       have q107 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
                                       have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 1⟩) (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) q10 rfl
                                       have q109 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q110 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                       have q111 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q109 q110
                                       have q112 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q105 q106 q72 q107 q108 q111
                                       have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q114 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q115 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q113 q114 q90
                                       let q116 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q68) 1 RankCircuits.Cash.Proof.eps)
                                       have q117 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q115 (@RankCircuits.Cash.Proof.azr ℝ q4 q116)
                                       have q118 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.node q116 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                         (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                         (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))))
                                       have q120 := fun (q66 : RankCircuits.Cash.L.D q68 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q69 q112 q71 q117 _ _ _ _ q66 q75 q104 q118 (@Eq.refl Bool true)
                                       let q122 := RankCircuits.Cash.Proof.pre (Stage.mesh p) 1 q67
                                       let q123 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q122
                                       let q124 := Stage.mesh p * Shape.P q2
                                       have q125 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q4 q124)
                                       let q127 := q124⁻¹
                                       let q128 := RankCircuits.Cash.Proof.pre q127 1 RankCircuits.Cash.Proof.eps
                                       have q129 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q128 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q130 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q127) q129
                                       have q131 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q128)
                                       have q132 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q130 q131
                                       let q135 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q128
                                       let q137 := Shape.B q2
                                       let q138 := RankCircuits.Cash.Proof.pre q137 1 RankCircuits.Cash.Proof.eps
                                       have q139 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q137 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q137)
                                         (RankCircuits.Cash.Proof.normNeg _ _ _ q84 q85) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) (And.left (@Shape.B_rule p q2))
                                       have q140 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q138 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q141 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q70 q140 q90
                                       have q142 := RankCircuits.Cash.L.negD _ _ 5 q141 (RankCircuits.Cash.L.packD _ _ q139)
                                       have q143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 2⟩) (⟨0, 2, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q138) rfl
                                       have q144 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q93 q143 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q145 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q76 q144 q142
                                       have q146 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q138 (⟨0, 2, 2⟩) (⟨2, 0, 2⟩) rfl
                                       have q147 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q97 q146 q90
                                       have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 2⟩) (⟨3, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q138) rfl
                                       have q149 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q100 q148 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q150 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q72 q149 (RankCircuits.Cash.L.negD _ _ _ q147 q145)
                                       have q152 := fun (q136 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q138) 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) q112
                                         (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q70 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q115 (@RankCircuits.Cash.Proof.azr ℝ _ _)) _ _ _ _ q136 q75 q150
                                         (@RankCircuits.Cash.L.topD ℝ _ _) rfl
                                       let q154 := RankCircuits.Cash.Proof.pre q137 1 q128
                                       let q155 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q154
                                       let q156 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                                       have q157 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q156 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q158 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q156 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q159 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q158
                                       let q160 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q156
                                       have q161 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q159 (@RankCircuits.Cash.Proof.azl ℝ q4 q160)
                                       have q164 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl
                                       have q165 := RankCircuits.Cash.Proof.preL q137 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q128)
                                       have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q165 rfl
                                       have q167 := @RankCircuits.Cash.Proof.normMul ℝ _ q137 q127 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q138) q135 q155 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q137)
                                         (@RankCircuits.Cash.Proof.normAtom ℝ q4 q127) q166
                                       have q168 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 q137 q124) q167
                                       have q169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q154) (@Eq.refl Bool true)
                                       let q170 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q154
                                       have q171 := @RankCircuits.Cash.Proof.normMul ℝ _ 2 (q137 / q124) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q155 q170 (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q168 q169
                                       have q172 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q171 q159 (@RankCircuits.Cash.Proof.aj ℝ q4 q170 q160)
                                       have q173 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q172 (And.right (@Shape.grid_rule p q2))
                                       have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q154) (@Eq.refl Bool true)
                                       have q175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q156) rfl
                                       have q176 := @RankCircuits.Cash.Proof.aj ℝ q4 q155 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q156)
                                       have q177 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q174 q175 q176
                                       have q178 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q164 q177 (RankCircuits.Cash.L.packD _ _ q173)
                                       have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q154) rfl
                                       have q180 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q156) rfl
                                       have q181 := @RankCircuits.Cash.Proof.mulL ℝ _ q155 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q156) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q170 q160
                                         (RankCircuits.Cash.Proof.node q170 q160) q179 q180 (@RankCircuits.Cash.Proof.aj ℝ q4 q170 q160)
                                       have q182 := RankCircuits.Cash.L.posScaleD _ _ _ _ q107 q181 q178
                                       have q183 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q170
                                       let q184 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q156
                                       have q185 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q184
                                       have q186 := @RankCircuits.Cash.Proof.left1 ℝ _ q170 q160 q184 RankCircuits.Cash.Proof.z q170 q157 (@RankCircuits.Cash.Proof.azr ℝ q4 q170)
                                       let q187 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q184) 1 RankCircuits.Cash.Proof.eps
                                       have q188 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q187 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q189 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q170) 1 RankCircuits.Cash.Proof.eps)
                                       have q190 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q188 (@RankCircuits.Cash.Proof.azr ℝ q4 q189)
                                       have q192 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.node q189 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q187))
                                       have q196 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q154 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                       have q197 := @RankCircuits.Cash.Rules.div_rule ℝ q4 (q137 / q124) 2
                                       have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q154) rfl
                                       let q199 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q154
                                       have q200 := @RankCircuits.Cash.Proof.normMul ℝ _ (q137 / q124) ((2)⁻¹) q155 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) q199 q168 q81 q198
                                       have q201 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q197 q200) q196
                                       have q202 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q201 (@RankCircuits.Cash.Proof.ajs ℝ _ q184 _)
                                       have q203 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q202 (And.left (@Shape.grid_rule p q2))
                                       have q204 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q154 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                       have q205 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q154) q184 q199 q160 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q204 q158 q90
                                       have q206 := RankCircuits.Cash.L.negD _ _ 5 q205 (RankCircuits.Cash.L.packD _ _ q203)
                                       have q207 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q154) rfl
                                       have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q156) rfl
                                       have q209 := @RankCircuits.Cash.Proof.aj ℝ q4 q155 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q156)
                                       have q210 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q207 q208 q209
                                       have q211 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q107 q210 q206
                                       have q212 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q156) rfl
                                       have q213 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q198 q212 (@RankCircuits.Cash.Proof.aj ℝ q4 q199 q160)
                                       have q214 := RankCircuits.Cash.L.posScaleD _ _ _ _ q164 q213 q211
                                       have q215 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q199
                                       have q216 := @RankCircuits.Cash.Proof.left1 ℝ _ q199 q160 q184 RankCircuits.Cash.Proof.z q199 q157 (@RankCircuits.Cash.Proof.azr ℝ q4 q199)
                                       let q217 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q199) 1 RankCircuits.Cash.Proof.eps
                                       have q218 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q217)
                                       have q219 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q188 q218
                                       have q221 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q187 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q222 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q217 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q223 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q187) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q217) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q187)
                                         (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q217) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q221 q222 q90
                                       have q224 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q187) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q217))
                                       have q234 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Stage.mesh p)
                                       have q235 := RankCircuits.Cash.Proof.preL (Stage.mesh p) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q67)
                                       have q236 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q235 rfl
                                       have q237 := @RankCircuits.Cash.Proof.normMul ℝ _ (Stage.mesh p) (Shape.P q2) q5 q68 q123 q234 q77 q236
                                       have q238 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q90
                                       have q239 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q237 q238 (@RankCircuits.Cash.Proof.azr ℝ q4 q123)
                                       have q247 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q127) q238 (@RankCircuits.Cash.Proof.azr ℝ q4 q135)
                                       have q255 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q122 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q256 := @RankCircuits.Cash.Proof.normNeg ℝ _ q124 q123 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q122) q237 q255
                                       have q257 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q122)
                                       have q258 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q256 q257
                                       have q266 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q8 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q8 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q8)) q37)
                                         (@RankCircuits.Cash.Proof.normAtom ℝ q4 q8) q35
                                       have q267 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q266 q33
                                       have q268 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q267 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q8) q31
                                       have q269 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q268 q29
                                       have q270 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q269 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q8) q27
                                       have q271 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q270 q25
                                       have q272 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q271 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q8) q23
                                       have q273 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q272 q21
                                       have q274 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q273 q19
                                       have q275 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q274 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q8) q17
                                       have q276 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q275 q15
                                       have q277 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q276 q12
                                       have q278 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Stage.mesh p) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q279 := @RankCircuits.Cash.Proof.aj ℝ q4 q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.mesh p) 1 RankCircuits.Cash.Proof.eps))
                                       have q280 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q277 (RankCircuits.Cash.Proof.normNeg _ _ _ q234 q278) q279
                                       have q281 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q280 (Stage.mesh_eq p)
                                       have q282 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q9
                                       have q283 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Stage.mesh p) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q284 := @RankCircuits.Cash.Proof.left1 ℝ _ q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                         (Stage.mesh p) 1 RankCircuits.Cash.Proof.eps)) q5 RankCircuits.Cash.Proof.z q9 q283 (@RankCircuits.Cash.Proof.azr ℝ q4 q9)
                                       let q285 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q5) 1 RankCircuits.Cash.Proof.eps
                                       have q286 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q285 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q287 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q9) 1 RankCircuits.Cash.Proof.eps)
                                       have q288 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q286 (@RankCircuits.Cash.Proof.azr ℝ q4 q287)
                                       have q289 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.node q287 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q285))
                                       have q291 := fun (q1 : ¬q3 ≠ 0) => have q162 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q161 (Classical.byContradiction q1) :);
                                         have q163 := (RankCircuits.Cash.L.negD _ _ 4 q157 (RankCircuits.Cash.L.packD _ _ q162) :); have q194 := (fun (q153 : RankCircuits.Cash.L.D q155 2) =>
                                         have q191 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q107 q179 q153 :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q183 q185 q186 q190 _ 4 _ _ q191 q163 q182 q192 (@Eq.refl Bool true) :) :);
                                         have q226 := (fun (q195 : RankCircuits.Cash.L.D q155 1) => have q220 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q164 q198 q195 :);
                                         (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q215 q185 q216 q219 _ 4 _ 7 q220 q163 q214 (RankCircuits.Cash.L.negD _ _ _ q223 q224) (@Eq.refl Bool true) :) :);
                                         have q227 := (RankCircuits.Cash.L.intersect _ _ _ (RankCircuits.Cash.L.refute _ _ q194) (RankCircuits.Cash.L.refute _ _ q226) :); have q229 := (fun (q134 : RankCircuits.Cash.L.D q135 3) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q166 _ _ _ (RankCircuits.Cash.L.refute _ _ q152) q134 q227 (@Eq.refl Bool true) :); have q230 := (@RankCircuits.Cash.L.weaken ℝ _ q135 4 5 rfl
                                         (RankCircuits.Cash.L.refute _ _ q229) :); have q232 := (fun (q126 : q127 < 0) => have q133 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q132 q126 :);
                                         have q231 := (RankCircuits.Cash.L.intersect _ 1 6 (RankCircuits.Cash.L.packD _ _ q133) (RankCircuits.Cash.L.negD _ _ _ q129 q230) :); (RankCircuits.Cash.L.botD _ q231 :) :); have q244 := (fun
                                         (q121 : RankCircuits.Cash.L.D q123 2) => have q242 := (fun (q233 : 0 ≤ q124) => have q240 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q239 q233 :);
                                         have q241 := (RankCircuits.Cash.L.intersect _ 5 _ (RankCircuits.Cash.L.packD _ _ q240) q121 :); (RankCircuits.Cash.L.botD _ q241 :) :); (Or.elim (And.left (And.right
                                         (And.right q125))) q232 q242 :) :); have q251 := (fun (q249 : RankCircuits.Cash.L.D q135 1) => RankCircuits.Cash.L.Product.conflict _ _ _ q166 _ _ _ (RankCircuits.Cash.L.refute _ _ q152) q249
                                         (RankCircuits.Cash.L.refute _ _ q226) rfl :); have q253 := (fun (q246 : 0 < q127) => have q248 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q247 q246 :);
                                         have q252 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q248) (RankCircuits.Cash.L.refute _ _ q251) :); (RankCircuits.Cash.L.botD _ q252 :) :); have q262 := (fun
                                         (q245 : RankCircuits.Cash.L.D q123 1) => have q261 := (fun (q254 : q124 ≤ 0) => have q259 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q258 q254 :);
                                         have q260 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q259) (@RankCircuits.Cash.L.negD ℝ _ q123 _ 1 q255 q245) :); (RankCircuits.Cash.L.botD _ q260 :) :); (Or.elim
                                         (And.left (And.right q125)) q253 q261 :) :); have q263 := (RankCircuits.Cash.L.intersect _ _ _ (RankCircuits.Cash.L.refute _ _ q244) (RankCircuits.Cash.L.refute _ _ q262) :); have q265 := (fun
                                         (q65 : RankCircuits.Cash.L.D q5 3) => RankCircuits.Cash.L.Product.conflict _ _ _ (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preL ℝ _ _ _ _ _ 1
                                         (@RankCircuits.Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ q65 (RankCircuits.Cash.L.refute _ _ q120) q263 rfl :);
                                         (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q282 q6 q284 q288 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q64) (RankCircuits.Cash.L.refute _ _ q265) (RankCircuits.Cash.L.packD _ _ q281) q289
                                            (@Eq.refl Bool true) :)
                                       exact Classical.byContradiction q291)]

include c in
/-- Coverage of a nominal box core using cells centered within the box. -/
theorem farm_cover (k : Fin n) (a : f.Strand)
    {w scale d : ℝ} {u q : Point p.e.d}
    (ht : s.total b.1.1 = scale*w) (hw : 0 < w) (hscale : 0 < scale)
    (hle : w / s.gridN ≤ p.e.margin*d)
    (hu : ∀ i, |u i| + d/2 ≤ w/2)
    (hq : Inside ((1-p.e.margin)*d) u (fun i => (q i-s.level b.1.1)/scale)) :
    ∃ x ∈ f.farm b s k.val a w (Inside d u),
      (p.stock.place x).tag = s.paint ∧ (p.stock.place x).box.Mem q := by
  let y i := (q i-s.level b.1.1)/scale
  have small (i) : |y i| ≤ w/2 := by
    have hm : 0 ≤ p.e.margin * d := le_trans (by positivity) hle
    have hy : |y i-u i| ≤ (1-p.e.margin)*d/2 := hq i
    (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let qq5 := Shape.level s.toShape b.1.fst
     let qq6 := (q i - qq5) / scale
     let qq7 := |qq6|
     have qq8 := @RankCircuits.Cash.Proof.normAtom ℝ qq4 (scale⁻¹)
     let qq9 := RankCircuits.Cash.Proof.pre scale⁻¹ 1 RankCircuits.Cash.Proof.eps
     have qq10 := RankCircuits.Cash.Proof.preL (q i) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq9)
     have qq11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq10 rfl
     have qq12 := RankCircuits.Cash.Proof.preL qq5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq9)
     have qq13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq12 rfl
     let qq14 := RankCircuits.Cash.Proof.pre qq5 1 qq9
     let qq15 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq14
     let qq16 := RankCircuits.Cash.Proof.pre (q i) 1 qq9
     let qq17 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq16
     have qq18 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq13 qq11 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq15 qq17)
     have qq19 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ qq5 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ qq5 _ _
       (@RankCircuits.Cash.Proof.normAtom ℝ _ qq5) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) qq8 qq18
     have qq20 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ scale) qq19
     let qq21 := |qq6|
     let qq22 := RankCircuits.Cash.Proof.pre qq21 1 RankCircuits.Cash.Proof.eps
     have qq23 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq24 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq21) qq23
     let qq25 := RankCircuits.Cash.Proof.node qq17 qq15
     let qq26 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq22
     have qq27 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq20 qq24 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq25 qq26)
     have qq29 := fun (qq3 : qq7 = qq6) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq27 qq3
     have qq31 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq32 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq33 := @RankCircuits.Cash.Proof.azl ℝ qq4 RankCircuits.Cash.Proof.z
     have qq34 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq31 qq32 qq33
     let qq35 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq16) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq14)
     have qq36 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ qq20 qq34) qq24 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq35 qq26)
     have qq38 := fun (qq30 : qq7 = -qq6) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq36 qq30
     have qq39 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ qq4 qq6)
     have qq41 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ qq4 (u i))
     let qq42 := RankCircuits.Cash.Proof.pre (u i) 1 RankCircuits.Cash.Proof.eps
     have qq43 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq44 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 (u i)) qq43
     let qq45 := RankCircuits.Cash.Proof.pre |u i| 1 RankCircuits.Cash.Proof.eps
     let qq46 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq42
     have qq47 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq45) qq46
     have qq48 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 (|u i|)) qq44 qq47
     have qq49 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq48 (And.left qq41)
     let qq50 := Env.margin (Stage.e p)
     let qq51 := RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps
     have qq52 := RankCircuits.Cash.Proof.preL qq50 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq51)
     have qq53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq52 rfl
     have qq54 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq50) (@RankCircuits.Cash.Proof.normAtom ℝ qq4 d) qq53
     have qq55 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq4) qq33
     have qq56 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq54 qq55 (@RankCircuits.Cash.Proof.azr ℝ _ _)
     have qq57 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq56 hm
     have qq58 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1⟩) rfl
     let qq59 := RankCircuits.Cash.Proof.pre qq50 1 qq51
     have qq60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq59) rfl
     have qq61 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq57 qq58 qq60
     have qq62 := @RankCircuits.Cash.Proof.epsL ℝ qq4 RankCircuits.Cash.Proof.eps
     have qq63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq62 rfl
     have qq64 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 2) qq63
     have qq65 := @RankCircuits.Cash.Proof.epsR ℝ qq4 (RankCircuits.Cash.Proof.pre w 1 RankCircuits.Cash.Proof.eps)
     have qq66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq65 rfl
     have qq67 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 w) qq64 qq66
     have qq68 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq4 w 2) qq67
     have qq69 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 (RankCircuits.Cash.Proof.pre w 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have qq70 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq21) (RankCircuits.Cash.Proof.normNeg _ _ _ qq68 qq69) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have qq73 := @RankCircuits.Cash.Rules.div_rule ℝ qq4 ((1 - qq50) * d) 2
     have qq74 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 (RankCircuits.Cash.Proof.pre qq50 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq75 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq50) qq74
     have qq76 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre qq50 1 RankCircuits.Cash.Proof.eps))
     have qq77 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq4) qq75 qq76
     have qq78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq51) rfl
     have qq79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq52 rfl
     have qq80 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq78 qq79 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have qq81 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq77 (@RankCircuits.Cash.Proof.normAtom ℝ qq4 d) qq80
     have qq82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq59) rfl
     have qq83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq51) rfl
     have qq84 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq82 qq83 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have qq85 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq81 qq64 qq84
     have qq86 := @RankCircuits.Cash.Proof.normAtom ℝ qq4 (|y i - u i|)
     let qq87 := RankCircuits.Cash.Proof.pre |y i - u i| 1 RankCircuits.Cash.Proof.eps
     have qq88 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq87 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq89 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq59
     have qq90 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.node qq89 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq51)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq87)
     have qq91 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans qq73 qq85) (RankCircuits.Cash.Proof.normNeg _ _ _ qq86 qq88) qq90
     have qq92 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq91 hy
     have qq93 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq51 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have qq94 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq95 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq93 qq94 qq33
     have qq96 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 (|u i|)) (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.div_rule ℝ _ d _)
       (@RankCircuits.Cash.Proof.normMul ℝ _ d _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 d) qq64 qq83)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) qq95
     have qq97 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq68 qq96 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have qq98 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq97 (hu i)
     have qq99 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq20 qq44 (@RankCircuits.Cash.Proof.left0 ℝ _ qq17 qq15 qq46 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ qq17 qq46) (@RankCircuits.Cash.Proof.aj ℝ _ _ qq15))
     have qq100 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq101 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq100 qq31 qq33
     have qq102 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq101 qq32 qq33
     have qq103 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq86 (RankCircuits.Cash.Proof.normNeg _ _ _ qq99 qq102) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have qq104 := @RankCircuits.Cash.Rules.abs_rule ℝ qq4 (y i - u i)
     have qq105 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq103 (And.left (And.right qq104))
     have qq106 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq98 qq105 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     let qq107 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq87
     let qq108 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq42
     have qq109 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq31 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq108)
     let qq110 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ (RankCircuits.Cash.Proof.pre w 1 RankCircuits.Cash.Proof.eps)
     let qq111 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq45
     let qq112 := RankCircuits.Cash.Proof.node qq110 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq51) qq111)
     have qq113 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq32 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq112)
     have qq114 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq109 qq113 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq108 qq112)
     let qq115 := RankCircuits.Cash.Proof.node qq107 qq26
     have qq116 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq115 (RankCircuits.Cash.Proof.node qq108 qq112)
     have qq117 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq26 qq107) qq114 qq116
     have qq119 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq93 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq111)
     have qq120 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq119 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq110 qq111)
     let qq121 := RankCircuits.Cash.Proof.node qq110 qq111
     have qq122 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq120 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq89 qq121)
     let qq123 := RankCircuits.Cash.Proof.node qq89 qq121
     have qq124 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq122 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq108 qq123)
     have qq125 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq87 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq126 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq125 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq26)
     have qq127 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq26 (RankCircuits.Cash.Proof.node qq108 qq123)
     have qq128 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq126 qq124 qq127
     have qq130 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq59 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have qq131 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 (RankCircuits.Cash.Proof.pre w 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have qq132 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq131 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq111)
     have qq133 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq130 qq132 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq111)
     have qq134 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq133 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq108 qq111)
     have qq135 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq23 qq134 (@RankCircuits.Cash.Proof.azl ℝ _ _)
     have qq137 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq100 qq94 qq33
     have qq141 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ qq108 _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 (|u i|))
       (@RankCircuits.Cash.Proof.normNeg ℝ _ _ qq46 qq108 qq44 qq100) (@RankCircuits.Cash.Proof.ajs ℝ _ _ qq108)) (And.left (And.right qq41))
     have qq142 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq143 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq144 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq43 qq143 qq33
     have qq145 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq144 qq142 qq33
     have qq146 := RankCircuits.Cash.Proof.normNeg _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ qq99 qq102) qq145
     have qq147 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq86 qq146 (@RankCircuits.Cash.Proof.aj ℝ _ qq107 _)
     have qq148 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq147 (And.left (And.right (And.right qq104)))
     have qq149 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq98 qq148 (@RankCircuits.Cash.Proof.right1 ℝ _ qq107 _ qq112 _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ qq15 qq112 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ qq112 qq15)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ qq107 _))
     have qq150 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq143 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq46)
     have qq151 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq142 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq112)
     have qq152 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq150 qq151 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq46 qq112)
     have qq153 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq115 (RankCircuits.Cash.Proof.node qq46 qq112)
     have qq154 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq26 qq107) qq152 qq153
     have qq158 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq43 qq94 qq33
     have qq162 := fun (qq1 : ¬|y i| ≤ w / 2) => have qq71 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq70 (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :);
       have qq72 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq61 qq71 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
       have qq139 := (fun (qq40 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node qq26 qq25)) =>
       have qq118 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq40 qq106 qq117 :); have qq129 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq92 qq118 qq128 :);
       have qq136 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq72 qq129 qq135 :);
       have qq138 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq49 qq136 qq137 :); (RankCircuits.Cash.Proof.hfalse qq138 :) :); have qq160 := (fun
       (qq140 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node qq26 qq35)) => have qq155 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq140 qq149 qq154 :);
       have qq156 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq92 qq155 (@RankCircuits.Cash.Proof.both ℝ _ _ _ qq115 _ qq26 _ _ qq126 (@RankCircuits.Cash.Proof.right1 ℝ _ qq46 qq112 _ qq123 _ qq122
       (@RankCircuits.Cash.Proof.aj ℝ _ qq46 qq123)) (@RankCircuits.Cash.Proof.aj ℝ _ qq26 _)) :); have qq157 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq72 qq156
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ qq26 _ _ _ _ qq23 (@RankCircuits.Cash.Proof.right1 ℝ _ qq46 qq123 _ qq111 _ qq133 (@RankCircuits.Cash.Proof.aj ℝ _ qq46 qq111)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
       have qq159 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq141 qq157 qq158 :); (RankCircuits.Cash.Proof.hfalse qq159 :) :); (Or.elim (Or.imp qq29 qq38 (And.right (And.right qq39))) qq139 qq160 :)
     exact Classical.byContradiction qq162)
  choose g hg using fun i => Apex.knot_cover hw (NeZero.pos s.gridN) (small i)
  have inG : Inside d u (knots w g) := by
    intro i
    have hy : |y i-u i| ≤ (1-p.e.margin)*d/2 := hq i
    change |Apex.knot w (g i)-u i| ≤ d/2
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 := Apex.knot w (g i)
     let qq3 := qq2 - u i
     let qq4 := |qq3|
     have qq5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq7 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let qq8 := RankCircuits.Cash.Proof.pre (u i) 1 RankCircuits.Cash.Proof.eps
     have qq9 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq10 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 (u i)) qq9
     have qq11 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq2) qq10 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     let qq12 := RankCircuits.Cash.Proof.pre qq4 1 RankCircuits.Cash.Proof.eps
     have qq13 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq14 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq4) qq13
     let qq15 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq8
     let qq16 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq12
     let qq17 := RankCircuits.Cash.Proof.node qq15 qq16
     let qq18 := RankCircuits.Cash.Proof.pre qq2 1 RankCircuits.Cash.Proof.eps
     let qq19 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq18
     have qq20 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq15 qq16) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq17 qq19)
     have qq21 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq11 qq14 qq20
     have qq23 := fun (qq6 : |qq3| = qq3) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq21 qq6
     have qq25 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq26 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq27 := @RankCircuits.Cash.Proof.azl ℝ qq7 RankCircuits.Cash.Proof.z
     have qq28 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq25 qq26 qq27
     let qq29 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq8
     let qq30 := RankCircuits.Cash.Proof.node qq29 qq16
     let qq31 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq18
     have qq32 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq29 qq16) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq30 qq31)
     have qq33 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ qq11 qq28) qq14 qq32
     have qq35 := fun (qq24 : |qq3| = -qq3) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq33 qq24
     have qq36 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ qq7 qq3)
     let qq38 := y i - u i
     have qq39 := @RankCircuits.Cash.Proof.normAtom ℝ qq7 (scale⁻¹)
     have qq40 := @RankCircuits.Cash.Proof.epsL ℝ qq7 (RankCircuits.Cash.Proof.pre scale⁻¹ 1 RankCircuits.Cash.Proof.eps)
     have qq41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL (q i) _ _ _ 1 qq40) rfl
     have qq42 := RankCircuits.Cash.Proof.preL (Shape.level s.toShape b.1.fst) _ _ _ 1 qq40
     have qq43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq42 rfl
     let qq44 := RankCircuits.Cash.Proof.pre (Shape.level s.toShape b.1.fst) 1 (RankCircuits.Cash.Proof.pre scale⁻¹ 1 RankCircuits.Cash.Proof.eps)
     let qq45 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq44
     let qq46 := RankCircuits.Cash.Proof.pre (q i) 1 (RankCircuits.Cash.Proof.pre scale⁻¹ 1 RankCircuits.Cash.Proof.eps)
     let qq47 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq46
     have qq48 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq43 qq41 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq45 qq47)
     have qq49 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) qq39 qq48
     have qq50 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ scale) qq49
     have qq51 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq50 qq10 (@RankCircuits.Cash.Proof.left0 ℝ _ qq45 qq47 qq15 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ qq45 qq15) (@RankCircuits.Cash.Proof.aj ℝ _ _ qq47))
     have qq52 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq53 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let qq54 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq44
     have qq55 := @RankCircuits.Cash.Proof.both ℝ _ qq45 qq15 qq54 qq29 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq53 qq25 qq27
     have qq56 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq55 qq52 qq27
     have qq57 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 (|qq38|)) (RankCircuits.Cash.Proof.normNeg _ _ _ qq51 qq56) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have qq58 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ qq7 qq38)
     have qq59 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq57 (And.left qq58)
     let qq60 := y i - qq2
     have qq61 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq2) qq26
     have qq62 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq50 qq61 (@RankCircuits.Cash.Proof.left1 ℝ _ qq45 qq47 qq31 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ qq47 qq31) (@RankCircuits.Cash.Proof.aj ℝ _ qq45 _))
     have qq63 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq64 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq63 qq52 qq27
     have qq65 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq53 qq64 qq27
     have qq66 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq67 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq68 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq26 qq67 qq27
     have qq69 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq66 qq68 qq27
     have qq70 := RankCircuits.Cash.Proof.normNeg _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ qq62 qq65) qq69
     have qq71 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 (|qq60|)) qq70 (@RankCircuits.Cash.Proof.right1 ℝ _ qq45 _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ qq31 qq47 _ _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ _ qq47) (@RankCircuits.Cash.Proof.aj ℝ _ qq31 _)) (@RankCircuits.Cash.Proof.aj ℝ _ qq45 _))
     have qq72 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ qq7 qq60)
     have qq73 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq71 (And.left (And.right qq72))
     have qq74 := @RankCircuits.Cash.Proof.epsL ℝ qq7 RankCircuits.Cash.Proof.eps
     have qq75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq74 rfl
     have qq76 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq7 2) qq75
     let qq77 := RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps
     have qq78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq77) rfl
     have qq79 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 d) qq76 qq78
     have qq80 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq7 d 2) qq79
     have qq81 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq77 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have qq82 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq4) (RankCircuits.Cash.Proof.normNeg _ _ _ qq80 qq81) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let qq84 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq12
     let qq85 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq77
     let qq86 := RankCircuits.Cash.Proof.pre |qq60| 1 RankCircuits.Cash.Proof.eps
     let qq87 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq86
     let qq88 := RankCircuits.Cash.Proof.node qq85 qq47
     have qq89 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq47 qq85) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq87 qq88)
     let qq90 := RankCircuits.Cash.Proof.node qq87 qq88
     have qq91 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq89 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq31 qq90)
     have qq92 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq45 qq84) (RankCircuits.Cash.Proof.node qq31 qq90)
     have qq93 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq45 qq84) qq91 qq92
     have qq95 := @RankCircuits.Cash.Rules.div_rule ℝ qq7 ((1 - Env.margin (Stage.e p)) * d) 2
     have qq96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq77) rfl
     have qq97 := @RankCircuits.Cash.Proof.epsR ℝ qq7 (RankCircuits.Cash.Proof.pre (Env.margin (Stage.e p)) 1 RankCircuits.Cash.Proof.eps)
     have qq98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR d _ _ _ 1 qq97) rfl
     have qq99 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq96 qq98 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have qq100 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.normAtom ℝ qq7 d) qq99
     let qq101 := RankCircuits.Cash.Proof.pre d 1 (RankCircuits.Cash.Proof.pre (Env.margin (Stage.e p)) 1 RankCircuits.Cash.Proof.eps)
     have qq102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq101) rfl
     have qq103 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq102 qq78 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have qq104 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq100 qq76 qq103
     have qq105 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 (RankCircuits.Cash.Proof.pre |qq38| 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq106 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 (|qq38|)) qq105
     let qq107 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq101
     let qq108 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre |qq38| 1 RankCircuits.Cash.Proof.eps)
     let qq109 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq77
     have qq110 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq107 qq108) qq109
     have qq111 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq107 qq108) qq110
     have qq112 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans qq95 qq104) qq106 qq111
     have qq113 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq112 hy
     let qq114 : ℝ := Nat.cast (Shape.gridN s.toShape)
     let qq115 := qq114⁻¹
     have qq116 := @RankCircuits.Cash.Proof.epsL ℝ qq7 (RankCircuits.Cash.Proof.pre qq115 1 RankCircuits.Cash.Proof.eps)
     have qq117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL w _ _ _ 1 qq116) (@Eq.refl Bool true)
     have qq118 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 w) (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq115) qq117
     have qq119 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq7 w qq114) qq118
     let qq120 := RankCircuits.Cash.Proof.pre w 1 (RankCircuits.Cash.Proof.pre qq115 1 RankCircuits.Cash.Proof.eps)
     have qq121 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq120 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq122 := RankCircuits.Cash.Proof.normNeg _ _ _ qq119 qq121
     have qq123 := @RankCircuits.Cash.Proof.normAtom ℝ qq7 (Env.margin (Stage.e p))
     have qq124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR d _ _ _ 1 qq97) rfl
     have qq125 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq123 (@RankCircuits.Cash.Proof.normAtom ℝ qq7 d) qq124
     have qq126 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq101) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq120)
     have qq127 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq125 qq122 qq126
     have qq128 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq127 hle
     have qq129 := @RankCircuits.Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl
     have qq130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq101) rfl
     have qq131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq120) (@Eq.refl Bool true)
     have qq132 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq101) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq120)
     have qq133 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq130 qq131 qq132
     have qq134 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq128 qq129 qq133
     have qq135 := @RankCircuits.Cash.Rules.div_rule ℝ qq7 (w / qq114) 2
     have qq136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq120) rfl
     have qq137 := @RankCircuits.Cash.Proof.normMul ℝ _ (w / qq114) ((2)⁻¹) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq120) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 1⟩ qq120) qq119 qq76 qq136
     have qq138 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq139 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq86
     have qq140 := @RankCircuits.Cash.Proof.normNeg ℝ _ (|qq60|) qq87 qq139 (@RankCircuits.Cash.Proof.normAtom ℝ qq7 (|qq60|)) qq138
     have qq141 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq120) qq139
     have qq142 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans qq135 qq137) qq140 qq141
     have qq143 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq142 (hg i)
     have qq144 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq134 qq143 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ qq139 _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ qq139 _ _ qq139
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq120 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ qq139)) (@RankCircuits.Cash.Proof.aj ℝ _ _ qq139))
     have qq146 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq101 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     let qq147 := RankCircuits.Cash.Proof.node qq108 qq19
     have qq148 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq146 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq108 qq19) (@RankCircuits.Cash.Proof.azl ℝ qq7 qq147)
     let qq149 := RankCircuits.Cash.Proof.node qq139 qq109
     have qq150 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq148 (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq109 qq139) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq147 qq149)
     have qq151 := @RankCircuits.Cash.Proof.aj ℝ qq7 qq17 (RankCircuits.Cash.Proof.node qq147 qq149)
     have qq152 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq150 qq151
     have qq154 := @RankCircuits.Cash.Proof.right1 ℝ _ qq108 qq19 qq31 RankCircuits.Cash.Proof.z qq108 qq63 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq108)
     have qq155 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq77 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have qq156 := @RankCircuits.Cash.Proof.left0 ℝ _ qq85 qq47 qq109 RankCircuits.Cash.Proof.z qq47 qq155 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq47)
     have qq157 := @RankCircuits.Cash.Proof.both ℝ _ qq87 qq88 qq139 qq109 RankCircuits.Cash.Proof.z qq47 qq47 qq138 qq156 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq47)
     have qq158 := @RankCircuits.Cash.Proof.both ℝ _ qq31 qq90 qq147 qq149 qq108 qq47 (RankCircuits.Cash.Proof.node qq108 qq47) qq154 qq157 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq108 qq47)
     have qq159 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq13 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq15)
     have qq160 := @RankCircuits.Cash.Proof.left1 ℝ _ qq45 qq84 qq17 qq15 (RankCircuits.Cash.Proof.node qq45 qq15) qq159 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq45 qq15)
     have qq161 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq45 qq15) (RankCircuits.Cash.Proof.node qq108 qq47)
     have qq162 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq160 qq158 qq161
     have qq167 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 (|qq38|)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ qq51 qq56)
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ qq47 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ qq54 qq29 qq45 qq15 _ _ _ qq66 qq9 qq27) qq67 qq27)) (@RankCircuits.Cash.Proof.right1 ℝ _ _ qq47 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ qq47)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have qq168 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq167 (And.left (And.right qq58))
     have qq169 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 (|qq60|)) (RankCircuits.Cash.Proof.normNeg _ _ _ qq62 qq65) (@RankCircuits.Cash.Proof.right1 ℝ _ qq54 _ qq87 _ _
       (@RankCircuits.Cash.Proof.right1 ℝ _ qq19 _ qq87 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ qq87 _) (@RankCircuits.Cash.Proof.aj ℝ _ qq19 _)) (@RankCircuits.Cash.Proof.aj ℝ _ qq54 _))
     have qq170 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq169 (And.left qq72)
     let qq171 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq46
     let qq172 := RankCircuits.Cash.Proof.node qq85 qq171
     have qq173 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq171 qq85) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq87 qq172)
     let qq174 := RankCircuits.Cash.Proof.node qq87 qq172
     have qq175 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq173 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq19 qq174)
     have qq176 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq54 qq84) (RankCircuits.Cash.Proof.node qq19 qq174)
     have qq177 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq54 qq84) qq175 qq176
     let qq180 := RankCircuits.Cash.Proof.node qq108 qq31
     have qq181 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq146 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq108 qq31) (@RankCircuits.Cash.Proof.azl ℝ qq7 qq180)
     have qq182 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq181 (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq109 qq139) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq180 qq149)
     have qq183 := @RankCircuits.Cash.Proof.aj ℝ qq7 qq30 (RankCircuits.Cash.Proof.node qq180 qq149)
     have qq184 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq182 qq183
     have qq186 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq26 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq108)
     have qq187 := @RankCircuits.Cash.Proof.left0 ℝ _ qq85 qq171 qq109 RankCircuits.Cash.Proof.z qq171 qq155 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq171)
     have qq188 := @RankCircuits.Cash.Proof.both ℝ _ qq87 qq172 qq139 qq109 RankCircuits.Cash.Proof.z qq171 qq171 qq138 qq187 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq171)
     have qq189 := @RankCircuits.Cash.Proof.both ℝ _ qq19 qq174 qq180 qq149 qq108 qq171 (RankCircuits.Cash.Proof.node qq108 qq171) qq186 qq188 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq108 qq171)
     have qq190 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq13 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq29)
     have qq191 := @RankCircuits.Cash.Proof.left1 ℝ _ qq54 qq84 qq30 qq29 (RankCircuits.Cash.Proof.node qq54 qq29) qq190 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq54 qq29)
     have qq192 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq54 qq29) (RankCircuits.Cash.Proof.node qq108 qq171)
     have qq193 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq191 qq189 qq192
     have qq198 := fun (qq1 : ¬qq4 ≤ d / 2) => have qq83 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq82 (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :);
       have qq94 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq73 qq83 qq93 :); have qq165 := (fun (qq37 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node qq17 qq19)) =>
       have qq145 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq144 qq37 (@RankCircuits.Cash.Proof.right1 ℝ _ qq17 qq19 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ qq139 qq19 _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ _ qq19) (@RankCircuits.Cash.Proof.aj ℝ _ _ qq139)) (@RankCircuits.Cash.Proof.aj ℝ _ qq17 _)) :);
       have qq153 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq113 qq145 qq152 :);
       have qq163 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq94 qq153 qq162 :); have qq164 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq59 qq163
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ qq54 qq29 qq45 qq15 _ _ _ qq66 qq9 qq27) (@RankCircuits.Cash.Proof.both ℝ _ _ _ qq108 qq47 _ _ _ qq105 qq67 qq27) qq27) :);
       (RankCircuits.Cash.Proof.hfalse qq164 :) :); have qq178 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq170 qq83 qq177 :); have qq196 := (fun (qq166 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq
       (RankCircuits.Cash.Proof.node qq30 qq31)) => have qq179 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq144 qq166 (@RankCircuits.Cash.Proof.right1 ℝ _ qq30 qq31 _ _ _
       (@RankCircuits.Cash.Proof.left0 ℝ _ _ qq139 qq31 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ qq31) (@RankCircuits.Cash.Proof.aj ℝ _ _ qq139)) (@RankCircuits.Cash.Proof.aj ℝ _ qq30 _)) :);
       have qq185 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq113 qq179 qq184 :);
       have qq194 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq178 qq185 qq193 :); have qq195 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq168 qq194
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ qq55 (@RankCircuits.Cash.Proof.both ℝ _ _ qq47 qq108 qq171 _ _ _ qq105 qq52 qq27) qq27) :); (RankCircuits.Cash.Proof.hfalse qq195 :) :);
       (Or.elim (Or.imp qq23 qq35 (And.right (And.right qq36))) qq165 qq196 :)
     exact Classical.byContradiction qq198)
  refine ⟨_, f.seat_in b c a k inG,rfl,fun i => ?_⟩
  change |q i - s.center b.1.1 g i| ≤ s.width b.1.1/2
  rw [Shape.center,Shape.width,ht,knot_mul,mul_div_assoc,mul_div_assoc]
  have eq : q i - s.level b.1.1 = scale*y i := by
    exact (mul_div_cancel₀ _ hscale.ne').symm
  rw [←sub_sub,eq,←mul_sub,abs_mul,abs_of_pos hscale]
  exact mul_le_mul_of_nonneg_left (hg i) hscale.le

end Step
end OAI.NumberTheory.EllipticRank.Geo
