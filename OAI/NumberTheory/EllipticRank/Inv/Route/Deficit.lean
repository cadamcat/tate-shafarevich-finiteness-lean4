-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Inv.Route.Cargo

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

variable (P)

/-- Maximum-height choice under `Cap` (not imposing honesty). -/
def credit : P.Heights :=
  fun t =>
    let a := (P.s.G : ℝ)^3 * t.shape.vol
    match t.view with
    | .inl k => min a (P.cost (.key k))
    | .inr _ => a

theorem cap : P.Cap P.credit where
  nn t := by
    have nn : 0 ≤ (P.s.G : ℝ)^3 * t.shape.vol := by (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 : ℝ := Nat.cast P.s.G
                                                     let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                     have q4 := @RankCircuits.Cash.Proof.certify _ q3 RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                                       (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@Shape.vol_nonneg P.g
                                                       (Catalog.Tok.shape t))
                                                     have q5 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                     have q6 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q5
                                                     have q7 := Grains.Proof.lower _ _ _ q6 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                     have q8 := Grains.Proof.lower _ _ _ q7 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                     have q9 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                     have q10 := Grains.Proof.pre_pos _ 3 _ (Grains.Proof.lower _ _ _ q8 q9) Grains.Proof.eps_pos
                                                     have q11 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                                     have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q11) rfl
                                                     have q13 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q12
                                                     have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q11) rfl
                                                     have q15 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q13 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q14
                                                     have q16 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Shape.vol (Catalog.Tok.shape t))
                                                     have q17 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (Shape.vol (Catalog.Tok.shape t)) 1 RankCircuits.Cash.Proof.eps)
                                                     have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 3 q17) rfl
                                                     have q19 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q15 q16 q18
                                                     have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre q2 3 (RankCircuits.Cash.Proof.pre (Shape.vol (Catalog.Tok.shape t)) 1 RankCircuits.Cash.Proof.eps))
                                                       (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q21 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q19 q20) (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                                     have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 3 q17) rfl
                                                     have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Shape.vol (Catalog.Tok.shape t)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q27 := fun (q1 : (¬0 ≤ q2 ^ 3 * Shape.vol (Catalog.Tok.shape t) :)) => have q22 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q21
                                                       (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q24 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q10 rfl) q22 q23 :);
                                                       have q26 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q4 q24 q25 :); (RankCircuits.Cash.Proof.hfalse q26 :)
                                                     exact Classical.byContradiction q27)
    dsimp only [credit]
    split
    · exact le_min nn (P.cost_nn _)
    · exact nn
  le t := by
    dsimp only [credit]
    split
    · exact min_le_left ..
    · exact le_rfl
  offer _ := min_le_right ..

variable {P}

/-- Either general emergency credit or direct primitive offer. -/
theorem credit_cases (t : P.C.Tok) :
    P.credit t = (P.s.G : ℝ)^3 * t.shape.vol ∨
    ∃ k, t = .seed k ∧ P.credit t = P.cost (.key k) := by
  induction t using Catalog.Tok.induction with
  | child => exact .inl rfl
  | seed k =>
    dsimp [credit]
    rcases min_choice ((P.s.G : ℝ)^3 * (Catalog.Tok.seed k).shape.vol) (P.cost (.key k)) with e|e
    · exact .inl e
    · exact .inr ⟨_,rfl,e⟩

theorem dot_credit (a : P.Cargo) :
    dot P.credit a ≤ (P.s.G : ℝ)^3 * volume a := by
  rw [volume,← dot_mul]
  exact dot_le fun _ _ => P.cap.le _

open scoped Classical

/-- Put height at credit on deficits and zero on surpluses. -/
private theorem cover (a b : P.Cargo) :
    ∃ h, P.Cap h ∧ dot P.credit (a-b) = dot h a - dot h b := by
  let h t := if t ∈ a-b then P.credit t else 0
  have le t : h t ≤ P.credit t := by unfold h; split; exact le_rfl; exact P.cap.nn _
  refine ⟨h,⟨?_,fun t => (le t).trans (P.cap.le _),
    fun k => (le _).trans (P.cap.offer k)⟩,?_⟩
  · intro t; unfold h; split; exact P.cap.nn _; exact le_rfl
  have x : dot h (a-b) = dot P.credit (a-b) := dot_congr (fun _ m => if_pos m)
  have y : dot h (b-a) = 0 :=
    (dot_congr (g := fun _ => 0) (fun _ m => if_neg (fun n =>
      lt_asymm (Multiset.mem_sub.mp m) (Multiset.mem_sub.mp n)))).trans
      (by rw [dot_const,smul_zero])
  have e : a - b + b = b - a + a := by
    ext
    rw [Multiset.count_add,Multiset.count_add,Multiset.count_sub,Multiset.count_sub]
    omega
  rw [eq_sub_iff_add_eq,← x,← map_add,e,map_add,y,zero_add]

namespace Book.Play

variable {B : P.Book} (r : B.Play)

/-- Cargo crediting outputs with discount, clearing denominators by `l`. -/
def out : P.Cargo :=
  P.s.l • r.unload false + (P.s.l - 1) • r.unload true

/-- Positive part, in multiplicities, of scaled demand minus discounted outputs. -/
def deficit : P.Cargo := P.s.l • r.demand - r.out

theorem covered : P.s.l • r.demand ≤ r.deficit + r.out :=
  le_tsub_add

theorem deficit_le : r.deficit ≤ P.s.l • r.demand :=
  tsub_le_self

/-- Credit cost of plugging deficit, per basket. -/
def burden := dot P.credit r.deficit / P.s.l

theorem deficit_price :
    dot P.credit r.deficit = P.s.l * r.burden := by unfold burden; (set_option backward.isDefEq.respectTransparency false in
                                                                    let q2 := DFunLike.coe (dot (credit P)) (deficit r)
                                                                    let q3 : ℝ := Nat.cast P.s.l
                                                                    let q4 := q3 * (q2 / q3)
                                                                    let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                    have q7 := @RankCircuits.Cash.Proof.epsL ℝ q6 (RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps)
                                                                    have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q7) rfl
                                                                    have q9 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q3⁻¹)) q8
                                                                    have q10 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 q2 q3) q9
                                                                    have q11 := @RankCircuits.Cash.Proof.epsL ℝ q6 (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps))
                                                                    have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 1 q11) (@Eq.refl Bool true)
                                                                    have q13 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q10 q12
                                                                    let q14 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                                                    have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q16 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q15
                                                                    let q17 := RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps))
                                                                    have q18 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
                                                                    have q19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q13 q16 q18
                                                                    have q20 := fun (q5 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q2 q4) => RankCircuits.Cash.Proof.certify _ _ _ _ q19 q5
                                                                    have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q23 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
                                                                    have q24 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q13 q22) q23
                                                                    have q25 := fun (q21 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q4 q2) => RankCircuits.Cash.Proof.certify _ _ _ _ q24 q21
                                                                    have q28 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                    have q29 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q28
                                                                    have q30 := Grains.Proof.lower _ _ _ q29 (@Grains.Proof.head _ q3 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                    have q31 := Grains.Proof.pre_pos _ 1 _ q30 Grains.Proof.eps_pos
                                                                    have q32 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q14)
                                                                    have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q32 rfl
                                                                    have q34 := @RankCircuits.Cash.Proof.epsR ℝ q6 (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps))
                                                                    have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q34) (@Eq.refl Bool true)
                                                                    have q36 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 q14)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                      (RankCircuits.Cash.Proof.pre q3 2 (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps))))
                                                                    have q37 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q33 q35 q36
                                                                    have q39 := @RankCircuits.Cash.Proof.epsR ℝ q6 (RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps)
                                                                    have q40 := RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q39)
                                                                    have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q40 (@Eq.refl Bool true)
                                                                    have q42 := @RankCircuits.Cash.Proof.epsL ℝ q6 (RankCircuits.Cash.Proof.pre q3 1 q14)
                                                                    have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q42 (@Eq.refl Bool true)
                                                                    have q44 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 q14)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                      (RankCircuits.Cash.Proof.pre q3 2 (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps))))
                                                                    have q45 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q43 q41 q44
                                                                    have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 1 q7) rfl
                                                                    have q47 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1
                                                                      (RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                    have q48 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q3⁻¹)) (Grains.Proof.pos
                                                                      (⟨1, 0, 0⟩) _ q31 rfl) q46 q47
                                                                    have q50 := fun (q27 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
                                                                      (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17))) => have q38 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q27 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q31 rfl) q37 :);
                                                                      have q49 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q38 (RankCircuits.Cash.Proof.heqMul _ _ _ q48 q45)
                                                                      (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _
                                                                      (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q49 :)
                                                                    have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
                                                                    have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q34) rfl
                                                                    have q54 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q52 q53 q44
                                                                    have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q42 rfl
                                                                    have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
                                                                    have q58 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q56 q57 q36
                                                                    have q59 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
                                                                    have q60 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre q3 1 q14) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q61 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre q3 2 (RankCircuits.Cash.Proof.pre q2 1
                                                                      (RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    have q62 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q60 q61 q59
                                                                    have q64 := fun (q51 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14)
                                                                      (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17))) => have q55 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q51 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q31 rfl) q54 :);
                                                                      have q63 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q55 (RankCircuits.Cash.Proof.heqMul _ _ _ q48 q58) q62 :);
                                                                      (RankCircuits.Cash.Proof.hfalse q63 :)
                                                                    have q65 := fun (q1 : ¬q2 = q4) => have q26 := (Or.imp q20 q25 (RankCircuits.Cash.Proof.neCases _ _ _ q1) :); (Or.elim q26 q50 q64 :)
                                                                    exact Classical.byContradiction q65)

/-- Can use burden for basket debt when invoking threat. -/
theorem priced : ∃ h, P.Cap h ∧ r.debts h = r.burden := by
  obtain ⟨h,hc,e⟩ := cover (P.s.l • r.demand) r.out
  refine ⟨h,hc,?_⟩
  rw [r.debts_eq,burden,deficit,e,out]
  simp only [map_add,map_nsmul,nsmul_eq_mul,Nat.cast_sub (show 1 ≤ P.s.l by (set_option backward.isDefEq.respectTransparency false in
                                                                             have q2 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                             have q3 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q2
                                                                             have q4 := Grains.Proof.lower _ _ _ q3 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                             have q5 := Grains.Proof.pre_pos _ 1 _ q4 Grains.Proof.eps_pos
                                                                             let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                             have q7 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Nat.cast P.s.l)
                                                                             have q8 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q7 (@RankCircuits.Cash.Proof.normOne ℝ q6) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                             have q9 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                             have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (Nat.cast P.s.l) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                             have q11 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
                                                                             have q12 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q9 q10 q11
                                                                             have q13 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast P.s.l) RankCircuits.Cash.Proof.eps) _ _ q8 q12
                                                                             have q14 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast P.s.l) 1 RankCircuits.Cash.Proof.eps))
                                                                             have q15 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 1) q13 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q9 q14)
                                                                             have q17 := @RankCircuits.Cash.Proof.epsR ℝ q6 (RankCircuits.Cash.Proof.pre (Nat.cast P.s.l) 1 RankCircuits.Cash.Proof.eps)
                                                                             have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q17 rfl
                                                                             have q20 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                                                             have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                             have q23 := fun (q1 : ¬1 ≤ P.s.l) => have q16 := (@RankCircuits.Cash.Proof.sendGap ℝ q6 ℕ (RankCircuits.Cash.embeddingNat ℝ) P.s.l 1 rfl
                                                                               (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q19 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q5 rfl)
                                                                               (RankCircuits.Cash.Proof.certify _ _ _ _ q15 q16) q18 :); have q22 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q19 q20 q21 :);
                                                                               (RankCircuits.Cash.Proof.hfalse q22 :)
                                                                             exact Classical.byContradiction q23))]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := DFunLike.coe (dot h) (demand r)
   let q3 := DFunLike.coe (dot h) (unload r false)
   let q4 := DFunLike.coe (dot h) (unload r true)
   let q5 := (1 - Scale.disc P.s) * q4
   let q6 := q2 - (q3 + q5)
   let q7 : ℝ := Nat.cast P.s.l
   let q8 := (Nat.cast P.s.l * q2 - (Nat.cast P.s.l * q3 + (Nat.cast P.s.l - Nat.cast 1) * q4)) / q7
   let q10 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q11 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   have q12 := RankCircuits.Cash.Proof.preL q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q11)
   have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 (@Eq.refl Bool true)
   have q14 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q7) (@RankCircuits.Cash.Proof.normAtom ℝ q10 q2) q13
   let q15 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   have q16 := RankCircuits.Cash.Proof.preL q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q15)
   have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 (@Eq.refl Bool true)
   have q18 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q7) (@RankCircuits.Cash.Proof.normAtom ℝ q10 q3) q17
   let q19 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
   have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q19) (@Eq.refl Bool true)
   have q21 := RankCircuits.Cash.Proof.preL q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q19)
   have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
   let q23 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q19
   let q24 := RankCircuits.Cash.Proof.pre q7 1 q19
   let q25 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24
   have q26 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q20 q22 (@RankCircuits.Cash.Proof.ajs ℝ q10 q23 q25)
   have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q10 1) q27
   have q29 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q7) q28 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q30 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q29 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q4) q26
   have q31 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q18 q30 (@RankCircuits.Cash.Proof.right1 ℝ _ q25 q23 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q23) (@RankCircuits.Cash.Proof.aj ℝ _ q25 _))
   have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q33 := @RankCircuits.Cash.Proof.azl ℝ q10 RankCircuits.Cash.Proof.z
   have q34 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q35 := RankCircuits.Cash.Proof.pre q7 1 q15
   have q36 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q37 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q36 q34 q33
   have q38 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q32 q37 q33
   have q39 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q14 (RankCircuits.Cash.Proof.normNeg _ _ _ q31 q38) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q40 := q7⁻¹
   let q41 := RankCircuits.Cash.Proof.pre q40 1 RankCircuits.Cash.Proof.eps
   have q42 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q41)
   have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q7 _ _ _ 1 q42) (@Eq.refl Bool true)
   have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q7 q19 q41 _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q40 q19 _ q19 1 (@RankCircuits.Cash.Proof.epsR ℝ _ q19))) rfl
   have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q7 q15 q41 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q3 _ q41 q41 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q41))) rfl
   have q46 := RankCircuits.Cash.Proof.preR q40 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q19)
   have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
   let q48 := RankCircuits.Cash.Proof.pre q3 1 q41
   let q49 := RankCircuits.Cash.Proof.pre q7 1 q48
   let q50 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q49
   let q51 := RankCircuits.Cash.Proof.pre q40 1 q19
   have q52 := @RankCircuits.Cash.Proof.aj ℝ q10 q50 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q51)
   have q53 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q45 q47 q52
   have q54 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q44 q53 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q55 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q43 q54 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q56 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q39 (@RankCircuits.Cash.Proof.invOther ℝ _ q7 q7 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q7) (@RankCircuits.Cash.Proof.normAtom ℝ q10 q7)
     (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q55
   have q57 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ q7) q56
   have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q59 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q40) q58
   have q60 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q41)
   have q61 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q10) q59 q60
   have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q19) rfl
   have q63 := RankCircuits.Cash.Proof.preL q40 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q19)
   have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q63 rfl
   let q65 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19
   have q66 := @RankCircuits.Cash.Proof.ajs ℝ q10 q65 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q51)
   have q67 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q62 q64 q66
   have q68 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q61 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q4) q67
   have q69 := RankCircuits.Cash.Proof.normAdd _ q5 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q3) q68 (@RankCircuits.Cash.Proof.right0 ℝ _ _ q65 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q65))
   have q70 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q71 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q72 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q73 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15
   let q74 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q15
   have q75 := @RankCircuits.Cash.Proof.both ℝ _ q73 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q51) q74 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q51) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q71 q72 q33
   have q76 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q75 q70 q33
   have q77 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q69 q76) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q78 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q79 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q80 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q81 := @RankCircuits.Cash.Proof.both ℝ _ q74 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q51) q73 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q51) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q79 q80 q33
   have q82 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q81 q34 q33
   have q83 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q78 q82 q33
   have q84 := @RankCircuits.Cash.Proof.left1 ℝ _ q50 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q51) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q51) RankCircuits.Cash.Proof.z q50 q80 (@RankCircuits.Cash.Proof.azr ℝ q10 q50)
   have q85 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q84 (@RankCircuits.Cash.Proof.aj ℝ q10 q73 q50)
   let q86 := RankCircuits.Cash.Proof.pre q7 1 q51
   let q87 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q86
   let q88 := RankCircuits.Cash.Proof.node q73 q50
   let q89 := RankCircuits.Cash.Proof.node q87 q65
   have q90 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q85 (@RankCircuits.Cash.Proof.aj ℝ q10 q87 q65) (@RankCircuits.Cash.Proof.aj ℝ q10 q88 q89)
   let q91 := RankCircuits.Cash.Proof.pre q2 1 q41
   let q92 := RankCircuits.Cash.Proof.pre q7 1 q91
   let q93 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q92
   let q94 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11
   let q95 := RankCircuits.Cash.Proof.node q94 q93
   let q96 := RankCircuits.Cash.Proof.node q88 q89
   have q97 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q10 q93 q94) q90 (@RankCircuits.Cash.Proof.aj ℝ q10 q95 q96)
   have q98 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q57 (RankCircuits.Cash.Proof.normNeg _ _ _ q77 q83) q97
   have q99 := fun (q9 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q6 q8) => RankCircuits.Cash.Proof.certify _ _ _ _ q98 q9
   have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q102 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q103 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q104 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q103 q80 q33
   have q105 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q104 q102 q33
   have q106 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q101 q105 q33
   let q107 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q49
   have q108 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q80 (@RankCircuits.Cash.Proof.azr ℝ q10 q107)
   have q109 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q108 (@RankCircuits.Cash.Proof.aj ℝ q10 q74 q107)
   let q110 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q86
   let q111 := RankCircuits.Cash.Proof.node q74 q107
   let q112 := RankCircuits.Cash.Proof.node q110 q23
   have q113 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q109 (@RankCircuits.Cash.Proof.ajs ℝ q10 q23 q110) (@RankCircuits.Cash.Proof.aj ℝ q10 q111 q112)
   let q114 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11
   let q115 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q92
   let q116 := RankCircuits.Cash.Proof.node q114 q115
   let q117 := RankCircuits.Cash.Proof.node q111 q112
   have q118 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q10 q114 q115) q113 (@RankCircuits.Cash.Proof.aj ℝ q10 q116 q117)
   have q119 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q77 (RankCircuits.Cash.Proof.normNeg _ _ _ q57 q106) q118
   have q121 := fun (q100 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q8 q6) => RankCircuits.Cash.Proof.certify _ _ _ _ q119 q100
   have q124 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q125 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q124
   have q126 := Grains.Proof.lower _ _ _ q125 (@Grains.Proof.head _ q7 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q127 := Grains.Proof.pre_pos _ 1 _ q126 Grains.Proof.eps_pos
   have q128 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q11 RankCircuits.Cash.Proof.eps q11 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q11)
   have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q128 (@Eq.refl Bool true)
   have q130 := @RankCircuits.Cash.Proof.preB ℝ _ q7 q91 RankCircuits.Cash.Proof.eps q91 1 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q91)
   have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q130 (@Eq.refl Bool true)
   let q132 := RankCircuits.Cash.Proof.pre q7 1 q11
   let q133 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q132
   let q134 := RankCircuits.Cash.Proof.pre q7 2 q91
   let q135 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q134
   have q136 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q129 q131 (@RankCircuits.Cash.Proof.aj ℝ q10 q133 q135)
   have q137 := RankCircuits.Cash.Proof.preR q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q15)
   have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q137 rfl
   have q139 := @RankCircuits.Cash.Proof.preB ℝ _ q7 q48 RankCircuits.Cash.Proof.eps q48 1 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q48)
   have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q139 (@Eq.refl Bool true)
   let q141 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q35
   let q142 := RankCircuits.Cash.Proof.pre q7 2 q48
   let q143 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q142
   have q144 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q138 q140 (@RankCircuits.Cash.Proof.ajs ℝ q10 q141 q143)
   have q145 := RankCircuits.Cash.Proof.preR q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q19)
   have q146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q145 rfl
   have q147 := @RankCircuits.Cash.Proof.preB ℝ _ q7 q51 RankCircuits.Cash.Proof.eps q51 1 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q51)
   have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q147 (@Eq.refl Bool true)
   let q149 := RankCircuits.Cash.Proof.pre q7 2 q51
   let q150 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q149
   have q151 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q148 q146 (@RankCircuits.Cash.Proof.aj ℝ q10 q150 q25)
   have q152 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q144 q151 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q153 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q136 q152 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q132) (@Eq.refl Bool true)
   have q156 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q41)
   have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q156) (@Eq.refl Bool true)
   let q158 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q132
   let q159 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q134
   have q160 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q155 q157 (@RankCircuits.Cash.Proof.aj ℝ q10 q158 q159)
   have q161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q35) (@Eq.refl Bool true)
   have q162 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q41)
   have q163 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q162) rfl
   let q164 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q35
   let q165 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q142
   have q166 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q161 q163 (@RankCircuits.Cash.Proof.ajs ℝ q10 q164 q165)
   have q167 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q24) (@Eq.refl Bool true)
   have q168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q63) rfl
   let q169 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q24
   let q170 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q149
   have q171 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q167 q168 (@RankCircuits.Cash.Proof.ajs ℝ q10 q169 q170)
   let q172 := RankCircuits.Cash.Proof.node q170 q169
   let q173 := RankCircuits.Cash.Proof.node q165 q164
   have q174 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q171 q166 (@RankCircuits.Cash.Proof.aj ℝ q10 q172 q173)
   have q175 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q160 q174 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q176 := RankCircuits.Cash.Proof.preL q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q41)
   have q177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q176 rfl
   have q178 := @RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 1 q41)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q179 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q7) (@RankCircuits.Cash.Proof.normAtom ℝ q10 q40) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q127 rfl) q177 q178
   have q180 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q132 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q181 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q134 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q182 := @RankCircuits.Cash.Proof.both ℝ _ q133 q135 q158 q159 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q180 q181 q33
   have q183 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q149 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q184 := @RankCircuits.Cash.Proof.both ℝ _ q150 q25 q170 q169 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q183 q32 q33
   have q185 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q142 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q186 := @RankCircuits.Cash.Proof.both ℝ _ q143 q141 q165 q164 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q185 q36 q33
   let q187 := RankCircuits.Cash.Proof.node q150 q25
   let q188 := RankCircuits.Cash.Proof.node q143 q141
   have q189 := @RankCircuits.Cash.Proof.both ℝ _ q187 q188 q172 q173 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q184 q186 q33
   have q190 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q182 q189 q33
   have q192 := fun (q123 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.node q95 q96)) => have q154 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q123 (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ q127 rfl) q153 :); have q191 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q154 (RankCircuits.Cash.Proof.heqMul _ _ _ q179 q175) q190 :); (RankCircuits.Cash.Proof.hfalse q191 :)
   have q194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q128 rfl
   have q195 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q130 rfl
   have q196 := @RankCircuits.Cash.Proof.mulL ℝ _ q114 q115 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps)) q158 q159 (RankCircuits.Cash.Proof.node q158 q159) q194 q195
     (@RankCircuits.Cash.Proof.aj ℝ q10 q158 q159)
   have q197 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q137 rfl
   have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q139 rfl
   have q199 := @RankCircuits.Cash.Proof.mulL ℝ _ q74 q107 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps)) q164 q165 q173 q197 q198 (@RankCircuits.Cash.Proof.ajs ℝ q10 q164 q165)
   have q200 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q147 rfl
   have q201 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q145 rfl
   have q202 := @RankCircuits.Cash.Proof.mulL ℝ _ q110 q23 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps)) q170 q169 q172 q200 q201 (@RankCircuits.Cash.Proof.aj ℝ q10 q170 q169)
   have q203 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q199 q202 (@RankCircuits.Cash.Proof.ajs ℝ q10 q173 q172)
   have q204 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q158 q159) (RankCircuits.Cash.Proof.node q172 q173)
   have q205 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q196 q203 q204
   have q207 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q132) rfl
   have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q156) rfl
   have q209 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q207 q208 (@RankCircuits.Cash.Proof.aj ℝ q10 q133 q135)
   have q210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q24) rfl
   have q211 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q63) rfl
   have q212 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q210 q211 (@RankCircuits.Cash.Proof.ajs ℝ q10 q25 q150)
   have q213 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q35) rfl
   have q214 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q162) rfl
   have q215 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q213 q214 (@RankCircuits.Cash.Proof.ajs ℝ q10 q141 q143)
   have q216 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q212 q215 (@RankCircuits.Cash.Proof.aj ℝ q10 q187 q188)
   have q217 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q133 q135) (RankCircuits.Cash.Proof.node q187 q188)
   have q218 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q209 q216 q217
   have q219 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q132 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q220 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q134 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q221 := @RankCircuits.Cash.Proof.both ℝ _ q158 q159 q133 q135 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q219 q220 q33
   have q222 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q149 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q223 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q224 := @RankCircuits.Cash.Proof.both ℝ _ q170 q169 q150 q25 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q222 q223 q33
   have q225 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q142 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q226 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q227 := @RankCircuits.Cash.Proof.both ℝ _ q165 q164 q143 q141 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q225 q226 q33
   have q228 := @RankCircuits.Cash.Proof.both ℝ _ q172 q173 q187 q188 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q224 q227 q33
   have q229 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q158 q159) (RankCircuits.Cash.Proof.node q172 q173) (RankCircuits.Cash.Proof.node q133 q135)
     (RankCircuits.Cash.Proof.node q187 q188) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q221 q228 q33
   have q231 := fun (q193 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.node q116 q117)) => have q206 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q193 (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ q127 rfl) q205 :); have q230 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q206 (RankCircuits.Cash.Proof.heqMul _ _ _ q179 q218) q229 :); (RankCircuits.Cash.Proof.hfalse q230 :)
   have q232 := fun (q1 : ¬q6 = q8) => have q122 := (Or.imp q99 q121 (RankCircuits.Cash.Proof.neCases _ _ _ q1) :); (Or.elim q122 q192 q231 :)
   exact Classical.byContradiction q232)

theorem burden_nn : 0 ≤ r.burden :=
  div_nonneg (dot_nn (fun _ _ => P.cap.nn _)) (Nat.cast_nonneg _)

end Book.Play
end OAI.NumberTheory.EllipticRank.Inv.Palette
