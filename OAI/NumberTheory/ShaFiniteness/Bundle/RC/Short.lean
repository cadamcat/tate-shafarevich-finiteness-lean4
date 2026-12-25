-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Budget
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.HotBasic
public import OAI.NumberTheory.RankCircuits.Square.WC.Shrink

/-!
# A shrink at finite depth supported on finitely many primes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.HeckeWeil.AR Stage Tower WC
set_option synthInstance.maxSize 4096

variable {G : Scale}
  {κ : HX.Sig G} {C : HX G κ}
  {κH : HX.Sig G} {H : HX G κH}
  {t : Roof G} {R : Curve C H t}
  {K : Type} [Field K] [NumberField K]
  {wt : FinPlace K → ℝ}

variable [H.Rolls] {V : Venue K R} {W : WC wt} {P : RCPortal V W}
variable {X : C.Obj} {X' X₀ : HPrime → H.Obj}
variable {a : R.Bundle X X'} {a₀ : R.Bundle X X₀}
variable {i : ∀ p, X₀ p ⟶ₕ X' p} {s : Scale}

namespace RC

structure ShortShrink (a : R.Bundle X X') (a₀ : R.Bundle X X₀)
    (i : ∀ p, X₀ p ⟶ₕ X' p) : Prop extends a.Shrink a₀ i ⊥ where
  brief (p : Nat.Primes) : Brief (i (std p)).range
  support : ∃ ps : Finset Nat.Primes,
    ∀ p ∈ t.pays, (∀ q ∈ ps, p ≠ (std q)) → (i p).range = ⊤

namespace ShortShrink

theorem mk' (h : a.Shrink a₀ i s)
    (br : ∀ p : Nat.Primes, Brief (i (std p)).range)
    (ps : Finset Nat.Primes)
    (supp : ∀ p ∈ t.pays, (∀ q ∈ ps, p ≠ (std q)) → (i p).range = ⊤) :
    ShortShrink a a₀ i :=
  ⟨h.mono bot_le,br,ps,supp⟩

variable (h : ShortShrink a a₀ i)
include h

def ps (h : ShortShrink a a₀ i) := h.support.choose

theorem off {p : Nat.Primes} (pay : (std p) ∈ t.pays) (hp : p ∉ h.ps) :
    (i (std p)).range = ⊤ :=
  h.support.choose_spec _ pay fun _ hq e => hp ((std_injective e).symm ▸ hq)

theorem pole : a₀.pole a (HX.Hom.id X) ≤ₐ[2] (0 : G.R) := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := Curve.Bundle.pole a₀ a (Hom.id X)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.two q6
   let q8 := Tropic.Step.cost q6 2
   let q9 := Tropic.Step.one q6
   let q11 := q3 - 0
   let q12 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q11) (@Scale.R.val G 0)
   let q13 := Tropic.Op.sub q6 q12 (Tropic.Step.zero q6)
   let q14 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q3) (@Scale.R.val G 0)
   let q15 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q9) (Tropic.fork q6 2 (fun h => 2) fun h => q14)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q12) fun h =>
     q13) (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 q12 q14) fun h => Tropic.Step.zero q6)) }
   have q16 := Tropic.spot_intro q6 q15 6 (Tropic.Op.sub q6 q12 q14) 11 rfl rfl
   have q17 := Tropic.Lin.radd _ _ _ _ q16 _ _ (Tropic.spot_intro q6 q15 3 q14 11 rfl rfl) _ _ (Tropic.spot_intro q6 q15 4 q12 11 rfl rfl) (Tropic.Op.subRow q6 q12 q14)
   have q18 := Tropic.spot_intro q6 q15 7 (Tropic.Step.zero q6) 11 rfl rfl
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q15 5 q13 11 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro q6 q15 4 q12 11 rfl rfl) (Tropic.Op.subRow q6 q12 (Tropic.Step.zero q6))
   have q20 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzNeg _ _ _ q19)
   have q21 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
   have q22 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q20) (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q18 q21)
   have q29 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v ⊥) q9 q14) (@Iff.refl _) (Curve.Bundle.Shrink.pole_zero (toShrink h))
   have q31 := Tropic.Lin.ofGood _ _ false q12 false _ _ q18 rfl
   have q35 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1))) 11 rfl rfl
   have q51 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q15 1 q9 11 rfl rfl)
   have q52 := Tropic.Mag.ofUnit _ _ (Scale.v ⊥) _ (Tropic.Mag.negUnit _ _ _ q51)
   have q55 := fun (q53 : Tropic.Good q6 false false q8) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q53)
   have q60 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))))) 11 rfl rfl
   have q63 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q51)
   have q66 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q15 2 2 11 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q9 11 rfl rfl) _ _ (Tropic.Op.castRow q6 2)
   have q67 := Tropic.Lin.ofZero q6 q15 true 2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))))
     (Tropic.Lin.rzNeg _ _ _ q66)
   have q70 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 2)
   have q72 := fun (q65 : ¬Tropic.Cmp q6 q7 2 q9) => have q68 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q15 1 q9 11 rfl rfl) q65 :); have q69 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 1))) q68 2 :); (Tropic.Lin.finish _ _ _ _ true _ (Tropic.spot_intro q6 q15 2 2 11 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q67 _ q69) 0 (@Tropic.checked q6 q15 _ 11 rfl rfl) q70 :)
   have q75 := fun (q73 : Tropic.Good q6 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 2) (Tropic.Step.of_zero _ _ true q73)
   have q76 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 2 2 11 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q9 11 rfl rfl) (Classical.byContradiction q72) q75 (Tropic.Mag.rootMark q6 q7)
   have q82 := fun (q1 : ¬AlmostLE 2 q3 0) => have q27 := (fun (q26 : ¬Grow 2 1 (max q11 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q28 := (@Iff.mp _ (Tropic.Cmp q6 2 q9 q12) (@RTrop.grow G _ _ _)
     (Classical.byContradiction q27) :); have q30 := (Tropic.Step.cmp_link _ _ _ _ q28 (Tropic.Step.cmp_z _ _ _ _ q29) :); have q37 := (fun (q25 : ¬Tropic.Cmp q6 q7 q12 q13) => have q32 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q6 q15 5 q13 11 rfl rfl) q25 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 7)) q31 (Tropic.Pack.spot (Nat.pow 11 5)) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q6 q15 _ q12 _ (Tropic.Lin.rzNeg _ _ _ q19)) _ q33 :); (Tropic.Lin.finish q6 q15 false q12 false (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q6 q15 4 q12 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot
     (Nat.pow 11 5)))) q34 0 q35 q30 :) :); have q40 := (fun (q24 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q12 q14)) => have q38 := (Tropic.Op.maxComp q6 q14 (Tropic.Step.zero q6) q24 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q37) q30 q38 :) :); have q41 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q40) :); have q46 := (fun (q43 : Tropic.Good q6 true true q13) => have q44 := (Tropic.Step.sign_zero _ q13
     (Tropic.Op.maxY q6 q14 (Tropic.Step.zero q6)) q43 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q30 q44 :) :); have q48 := (fun (q10 : ¬Tropic.Promo q6 true q13 q14) => have q23 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q15 3 q14 11 rfl rfl) q10 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))
     (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q16 q41) :); (Tropic.Lin.finish q6 q15 true q13 true (Tropic.Pack.spot (Nat.pow 11 5)) (@Tropic.spot_intro q6 _ 5 q13 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q42) 0 (@Tropic.checked q6 q15 _ 11 rfl rfl) q46 :) :); have q49 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48) :);
     have q50 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q30 :); have q62 := (fun (q4 : Tropic.Cmp q6 q7 q8 q9) => have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q8 11 rfl rfl) _ _
     (Tropic.spot_intro q6 q15 1 q9 11 rfl rfl) q4 q55 (Tropic.Mag.twoMark q6 (Scale.v ⊥)) :); have q57 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q8 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q52 _ q56)
     (@Tropic.checked q6 q15 _ 11 rfl rfl) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q15 4 q12 11 rfl rfl) q28 (Tropic.Step.cmp_z _ _ _ _ q29) q57 :);
     have q59 := (Tropic.Mag.plus _ _ _ _ q58 _ (@Tropic.Mag.plus q6 q15 _ _ (@Tropic.Mag.weak q6 q15 _ q7 q12 _ (Tropic.spot_intro q6 q15 4 q12 11 rfl rfl) q13 _ (Tropic.spot_intro q6 q15 5 q13 11 rfl rfl)
     (Classical.byContradiction q37) q30 (Tropic.Mag.twoMark q6 (Scale.v ⊥))) _ (@Tropic.Mag.weak q6 q15 _ q7 q13 _ (Tropic.spot_intro q6 q15 5 q13 11 rfl rfl) q14 _ (Tropic.spot_intro q6 q15 3 q14 11 rfl rfl) q49 q50 (Tropic.Mag.twoMark q6
     (Scale.v ⊥)))) :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 3 q14 11 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q9 11 rfl rfl) q29 (Tropic.Step.cmp_link _ q7 _ _ q49 q50) _ q59 q60 :);
     (Tropic.Mag.finish _ _ q61 :) :); have q64 := (Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q15 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q6 q15 2 2 11 rfl rfl) (Tropic.Step.cost_ub _ _ q62) q55 (Tropic.Mag.rootMark q6 q7) :);
     have q77 := (Tropic.Mag.plus _ _ _ _ q63 _ (Tropic.Mag.plus _ _ _ _ q64 _ q76) :); have q78 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q8 11 rfl rfl) _ q77 (@Tropic.checked q6 q15 _ 11 rfl rfl) :);
     have q79 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q8 11 rfl rfl) q78 :); have q80 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q7 _ q51) _ q79 :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) q62 (Tropic.Step.cmp_z _ _ _ _ q29) _ q80 (@Tropic.checked q6 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q81 :)
   exact Classical.byContradiction q82)

section
variable [C.Compact] [R.Graded]

theorem d_le (U : X.Sub) : a₀.d U ≤ₐ[2] a.d U := by
  have t := a₀.grade a (HX.Hom.id X) U ⊥
  rw [HX.Hom.id_stop,HX.Hom.id_pass,inf_bot_eq,sup_bot_eq,a.d_bot,a₀.d_bot] at t
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _ _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := Curve.Bundle.d a₀ U
   let q4 := Curve.Bundle.d a U
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.two q7
   let q9 := Tropic.Step.cost q7 2
   let q10 := Tropic.Step.one q7
   let q12 := q3 - q4
   let q13 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q12) (@Scale.R.val G 0)
   let q14 := Tropic.Op.sub q7 q13 (Tropic.Step.zero q7)
   have q15 := Tropic.Op.subRow q7 (Scale.R.val q3) (Scale.R.val q4)
   let q16 := Scale.R.val q3 - Scale.R.val q4
   let q17 := Tropic.Op.sub q7 q13 q16
   let q18 := @Tropic.Basis.mk q7 (nat_lit 33) (@Tropic.fork q7 (nat_lit 8) (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q10) (Tropic.fork q7 2 (fun h => 2) fun h => Scale.R.val (Curve.Bundle.pole a₀ a
     (Hom.id X)) - 0)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q13) fun h => q16) (Tropic.fork q7 6 (fun h => q14) (Tropic.fork q7 7 (fun h => Scale.R.val q4) fun h => Scale.R.val q3)))) (@Tropic.fork q7 (nat_lit 12) (@Tropic.fork q7
     (nat_lit 10) (Tropic.fork q7 9 (fun h => q17) fun h => Tropic.Step.zero q7) (@Tropic.fork q7 (nat_lit 11) (fun (x40 : ℕ) => @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q3)
     (@Scale.R.val G 0)) (fun (x40 : ℕ) => @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val q4)))) (@Tropic.fork q7 (nat_lit 14) (@Tropic.fork q7 (nat_lit 13) (fun h =>
     Scale.R.val (Curve.Bundle.pole a₀ a (Hom.id X))) (fun (x40 : ℕ) => @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
     (@Scale.R.val G 0) (Scale.R.val q4)) (Scale.R.val (Curve.Bundle.pole a₀ a (Hom.id X))))) (@Tropic.fork q7 (nat_lit 15) (fun (x40 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q3) (@Scale.R.val G 0)) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val q4)) (Scale.R.val (Curve.Bundle.pole a₀ a (Hom.id X))))) (@Tropic.fork q7 (nat_lit 16) (fun (x40 : ℕ) => @Tropic.Op.sub q7 (@max (NSA.Obj.El (fixed ℝ)) _
     (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q3) (@Scale.R.val G 0)) (@HAdd.hAdd (NSA.Obj.El
     (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val q4)) (Scale.R.val (Curve.Bundle.pole a₀ a (Hom.id X))))) 0)
     (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q3) (@Scale.R.val G 0)) (@HAdd.hAdd (NSA.Obj.El
     (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val q4)) (Scale.R.val (Curve.Bundle.pole a₀ a (Hom.id X))))))
     (fun (x40 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q3)
     (@Scale.R.val G 0)) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val q4)) (Scale.R.val
     (Curve.Bundle.pole a₀ a (Hom.id X))))) 0))))))
   have q19 := Tropic.spot_intro q7 q18 7 (Scale.R.val q4) 33 rfl rfl
   have q20 := Tropic.spot_intro q7 q18 8 (Scale.R.val q3) 33 rfl rfl
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q18 5 q16 33 rfl rfl) _ _ q19 _ _ q20 q15
   have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q18 9 q17 33 rfl rfl) _ _ (Tropic.spot_intro q7 q18 5 q16 33 rfl rfl) _ _ (Tropic.spot_intro q7 q18 4 q13 33 rfl rfl) (Tropic.Op.subRow q7 q13 q16)
   have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ q22
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 q14 _ (@Tropic.spot_intro q7 q18 6 q14 33 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 10 _ 33 rfl rfl) q13 _ (Tropic.spot_intro q7 q18 4 q13 33 rfl rfl)
     (@Tropic.Op.subRow q7 q13 _))) _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 _ _ q20 _ _ (@Tropic.spot_intro q7 q18 10 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 11 _ 33 rfl rfl) rfl))
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 16 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 15 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 17 _ 33 rfl rfl)
     (@Tropic.Op.subRow q7 _ _))) _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 3 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 10 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 13 _ 33 rfl rfl) (@Tropic.Op.subRow q7 _ _))
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 15 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 14 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 11 _ 33 rfl rfl)
     (@Tropic.Op.subRow q7 _ _)) _ q25
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q18 _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 10 _ 33 rfl rfl) _ _ q19 _ _ (@Tropic.spot_intro q7 q18 12 _ 33 rfl rfl) rfl) _ (@Tropic.Lin.radd q7 q18 _ _
     (@Tropic.spot_intro q7 q18 12 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 13 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 14 _ 33 rfl rfl) rfl)) _ q26
   have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q23 _ q24) _ q27
   have q30 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 q14 _ (@Tropic.spot_intro q7 q18 6 q14 33 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 10 _ 33 rfl rfl) q13 _
     (Tropic.spot_intro q7 q18 4 q13 33 rfl rfl) (@Tropic.Op.subRow q7 q13 _)))
   have q31 := Tropic.spot_intro q7 q18 10 (Tropic.Step.zero q7) 33 rfl rfl
   have q32 := Tropic.Lin.ofGood _ _ false q13 false _ _ q31 rfl
   have q39 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v ⊥) q10 (Scale.R.val (Curve.Bundle.pole a₀ a (Hom.id X)) - 0)) (@Iff.refl _) (Curve.Bundle.Shrink.pole_zero (toShrink h))
   have q51 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q18 1 q10 33 rfl rfl)
   have q52 := Tropic.Mag.ofUnit _ _ (Scale.v qi1.h) _ (Tropic.Mag.negUnit _ _ _ q51)
   have q56 := fun (q54 : Tropic.Good q7 false false q9) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q54)
   have q72 := Tropic.Lin.ofZero _ _ false q16 _ (@Tropic.Lin.rzPlus q7 q18 _ (@Tropic.Lin.rzNeg q7 q18 _ q22) _ (@Tropic.Lin.radd q7 q18 q14 _ (Tropic.spot_intro q7 q18 6 q14 33 rfl rfl) _ _ q31 q13 _
     (Tropic.spot_intro q7 q18 4 q13 33 rfl rfl) (@Tropic.Op.subRow q7 q13 _)))
   have q73 := Tropic.Lin.plus _ _ _ _ _ q72 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Lin.ofGood _ _ false q16 true _ _ q31 rfl)
   have q90 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q18 2 2 33 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q10 33 rfl rfl) _ _ (Tropic.Op.castRow q7 2)
   have q91 := Tropic.Lin.ofZero q7 q18 true 2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 1)) 2))))
     (Tropic.Lin.rzNeg _ _ _ q90)
   have q94 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q7 2)
   have q96 := fun (q89 : ¬Tropic.Cmp q7 q8 2 q10) => have q92 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q18 1 q10 33 rfl rfl) q89 :); have q93 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 1))) q92 2 :); (Tropic.Lin.finish q7 q18 true 2 true (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.spot_intro q7 q18 2 2 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                   (Nat.pow 33 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 1)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))) 2))
                                   (Tropic.Lin.plus _ _ _ _ _ q91 _ q93) 0 (@Tropic.checked q7 q18 _ 33 rfl rfl) q94 :)
   have q99 := fun (q97 : Tropic.Good q7 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q7 2) (Tropic.Step.of_zero _ _ true q97)
   have q100 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 2 2 33 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q10 33 rfl rfl) (Classical.byContradiction q96) q99 (Tropic.Mag.twoMark q7 (Scale.v qi1.h))
   have q108 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q7 q18 16 _ 33 rfl rfl) (@Tropic.Op.maxX q7 _ _)
   have q121 := Tropic.Mag.ofUnit _ _ (Scale.v ⊥) _ (Tropic.Mag.negUnit _ _ _ q51)
   have q123 := Tropic.checked q7 q18 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 0)))))) 33 rfl rfl
   have q128 := Tropic.spot_intro q7 q18 3 (Scale.R.val (Curve.Bundle.pole a₀ a (Hom.id X)) - 0) 33 rfl rfl
   have q129 := Tropic.checked q7 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))))) 33 rfl rfl
   have q132 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q51)
   have q138 := fun (q1 : ¬AlmostLE 2 q3 q4) => have q37 := (fun (q36 : ¬Grow 2 1 (max q12 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q36) :); have q38 := (@Iff.mp _ (Tropic.Cmp q7 2 q10 q13) (@RTrop.grow G _ _ _)
     (Classical.byContradiction q37) :); have q40 := (Tropic.Step.cmp_link _ _ _ _ q38 (Tropic.Step.cmp_z _ _ _ _ q39) :); have q42 := (fun (q29 : ¬Tropic.Good q7 false false q17) => have q33 := (Tropic.Op.maxComp q7 q16
     (Tropic.Step.zero q7) q29 :); have q34 := (Tropic.Lin.ofGood _ _ false q13 false _ _ (Tropic.spot_intro q7 q18 6 q14 33 rfl rfl) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 10)) q32 (Tropic.Pack.spot
     (Nat.pow 33 6)) q34 :); (Tropic.Lin.finish q7 q18 false q13 false (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.spot_intro q7 q18 4 q13 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot (Nat.pow 33 6)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q35) 0
     (@Tropic.checked q7 q18 _ 33 rfl rfl) q40 :) :); have q43 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q42) :); have q44 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q7 q18 9 q17 33 rfl rfl) q43 :);
     have q45 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q28) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) q44 :); have q49 := (fun (q47 : Tropic.Good q7 false false q14) =>
     Tropic.Lin.finish q7 q18 false q13 false (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.spot_intro q7 q18 4 q13 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6))
     (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot (Nat.pow 33 6)))) (@Tropic.Lin.plus q7 q18 _ q13 _ q30 _
     (@Tropic.Lin.plus q7 q18 _ q13 _ q32 _ (@Tropic.Lin.ofGood q7 q18 _ q13 _ q14 _ (Tropic.spot_intro q7 q18 6 q14 33 rfl rfl) q47))) 0 (@Tropic.checked q7 q18 _ 33 rfl rfl) q40 :); have q64 := (fun (q62 : Tropic.Cmp q7 q8 q13 q17) =>
     Tropic.Step.cmp_link _ _ _ _ q62 q40 (Classical.byContradiction q42) :); have q65 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q18 9 q17 33 rfl rfl) q64 :); have q69 := (fun (q60 : ¬Tropic.Cmp q7 q8 q13 q16) =>
     have q61 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q18 5 q16 33 rfl rfl) q60 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 5)) q61 (Tropic.Pack.spot (Nat.pow 33 9)) q65 :);
     have q67 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q18 _ q13 _ (@Tropic.Lin.rzNeg q7 q18 _ q22)) _ q66 :); (Tropic.Lin.finish q7 q18 false q13 false (Tropic.Pack.spot (Nat.pow 33 4))
     (Tropic.spot_intro q7 q18 4 q13 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 9)))) q67 0 (@Tropic.checked q7 q18 _ 33 rfl rfl) q40 :) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q18 4 q13 33 rfl rfl) _ _ (Tropic.spot_intro q7 q18 5 q16 33 rfl rfl) (Classical.byContradiction q69) q40 (Tropic.Mag.twoMark q7 (Scale.v qi1.h)) :); have q75 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q69) q40 :); have q77 := (fun (q74 : Tropic.Cmp q7 q8 q16 q17) => Tropic.Step.cmp_link _ _ _ _ q74 q75 (Classical.byContradiction q42) :); have q78 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q7 q18 9 q17 33 rfl rfl) q77 :); have q82 := (fun (q71 : ¬Tropic.Cmp q7 q8 q16 q14) => have q79 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q18 6 q14 33 rfl rfl) q71 :);
     have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 9)) q78 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))) q79 :); (Tropic.Lin.finish q7 q18 false q16 true (Tropic.Pack.spot (Nat.pow 33 5))
     (Tropic.spot_intro q7 q18 5 q16 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))) (Tropic.Lin.plus _ _ _ _ _ q73 _ q80) 0 (@Tropic.checked q7 q18 _ 33 rfl rfl) q75 :) :);
     have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 5 q16 33 rfl rfl) _ _ (Tropic.spot_intro q7 q18 6 q14 33 rfl rfl) (Classical.byContradiction q82) q75 (Tropic.Mag.twoMark q7 (Scale.v qi1.h)) :); have q106 := (fun
     (q46 : @Tropic.Promo q7 true q14 (@max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
     (Scale.R.val q3) (@Scale.R.val G 0)) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0)
     (Scale.R.val q4)) (Scale.R.val (Curve.Bundle.pole a₀ a (Hom.id X))))) 0)) => have q50 := (Tropic.Step.cmp_link _ q8 _ _ (@Tropic.Step.promo_cmp q7 q14 _ _ q46) q49 :); have q84 := (Tropic.Mag.plus _ _ _ _ q83 _
     (@Tropic.Mag.weak q7 q18 _ q8 q14 _ (Tropic.spot_intro q7 q18 6 q14 33 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 17 _ 33 rfl rfl) (@Tropic.Step.promo_cmp q7 q14 _ _ q46) q49 (Tropic.Mag.twoMark q7 (Scale.v qi1.h))) :); have q87 := (fun
     (q53 : Tropic.Cmp q7 q8 q9 q10) => have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q9 33 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q10 33 rfl rfl) q53 q56 (Tropic.Mag.twoMark q7 (Scale.v qi1.h)) :);
     have q58 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q9 33 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q52 _ q57) (@Tropic.checked q7 q18 _ 33 rfl rfl) :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q18 1 q10 33 rfl rfl) _ _ (Tropic.spot_intro q7 q18 4 q13 33 rfl rfl) q38 (Tropic.Step.cmp_z _ _ _ _ q39) q58 :); have q85 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q59 _ q70) _ q84 :);
     have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q18 17 _ 33 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q10 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) t) q50 _ q85 (@Tropic.checked q7 q18 _ 33 rfl rfl) :);
     (Tropic.Mag.finish _ _ q86 :) :); have q88 := (Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q18 0 q9 33 rfl rfl) _ _ (Tropic.spot_intro q7 q18 2 2 33 rfl rfl) (Tropic.Step.cost_ub _ _ q87) q56 (Tropic.Mag.twoMark q7
     (Scale.v qi1.h)) :); have q101 := (Tropic.Mag.plus _ _ _ _ q52 _ (Tropic.Mag.plus _ _ _ _ q88 _ q100) :); have q102 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q9 33 rfl rfl) _ q101
     (@Tropic.checked q7 q18 _ 33 rfl rfl) :); have q103 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 1 q10 33 rfl rfl) _ _ (Tropic.spot_intro q7 q18 4 q13 33 rfl rfl) q38 (Tropic.Step.cmp_z _ _ _ _ q39) q102 :);
     have q104 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q103 _ q70) _ q84 :); have q105 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q18 17 _ 33 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q10 33 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) t) q50 _ q104 (@Tropic.checked q7 q18 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q105 :) :); have q107 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q7 q18 17 _ 33 rfl rfl) q106 :); have q117 := (fun
     (q112 : Tropic.Good q7 true true q14) => have q113 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxY q7 q16 (Tropic.Step.zero q7)) q112 :); have q114 := (Tropic.Lin.ofGood _ _ false q13 false _ _
     (Tropic.spot_intro q7 q18 6 q14 33 rfl rfl) q113 :); have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 10)) q32 (Tropic.Pack.spot (Nat.pow 33 6)) q114 :); (Tropic.Lin.finish q7 q18 false q13 false (Tropic.Pack.spot
     (Nat.pow 33 4)) (Tropic.spot_intro q7 q18 4 q13 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot (Nat.pow 33 6)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q115) 0 (@Tropic.checked q7 q18 _ 33 rfl rfl) q40 :) :); have q119 := (fun
     (q11 : ¬Tropic.Promo q7 true q14 (Scale.R.val (Curve.Bundle.pole a₀ a (Hom.id X)) - 0)) => have q109 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q7 q18 3 _ 33 rfl rfl) q11 :); have q110 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 33 16)) q108 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) q109 :); have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))) q107 _ q110 :);
     (Tropic.Lin.finish q7 q18 true q14 true (Tropic.Pack.spot (Nat.pow 33 6)) (@Tropic.spot_intro q7 _ 6 q14 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9))
     (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 10)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.Pack.spot
     (Nat.pow 33 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 13)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 3)))))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q111) 0 (@Tropic.checked q7 q18 _ 33 rfl rfl) q117 :) :); have q120 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q119) :);
     have q126 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 4 q13 33 rfl rfl) _ _ (Tropic.spot_intro q7 q18 5 q16 33 rfl rfl) (Classical.byContradiction q69) q40 (Tropic.Mag.twoMark q7 (Scale.v ⊥)) :); have q131 := (fun
     (q5 : Tropic.Cmp q7 q8 q9 q10) => have q122 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q9 33 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q10 33 rfl rfl) q5 q56 (Tropic.Mag.twoMark q7 (Scale.v ⊥)) :);
     have q124 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q9 33 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q121 _ q122) q123 :); have q125 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 1 q10 33 rfl rfl) _ _
     (Tropic.spot_intro q7 q18 4 q13 33 rfl rfl) q38 (Tropic.Step.cmp_z _ _ _ _ q39) q124 :); have q127 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q125 _ q126) _ (@Tropic.Mag.plus q7 q18 _ _ (@Tropic.Mag.weak q7 q18 _ q8 q16 _
     (Tropic.spot_intro q7 q18 5 q16 33 rfl rfl) q14 _ (Tropic.spot_intro q7 q18 6 q14 33 rfl rfl) (Classical.byContradiction q82) q75 (Tropic.Mag.twoMark q7 (Scale.v ⊥))) _ (@Tropic.Mag.weak q7 q18 _ q8 q14 _
     (Tropic.spot_intro q7 q18 6 q14 33 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 3 _ 33 rfl rfl) q120 q49 (Tropic.Mag.twoMark q7 (Scale.v ⊥)))) :); have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _ q128 _ _
     (Tropic.spot_intro q7 q18 1 q10 33 rfl rfl) q39 (Tropic.Step.cmp_link _ q8 _ _ q120 q49) _ q127 q129 :); (Tropic.Mag.finish _ _ q130 :) :); have q133 := (Tropic.Mag.plus _ _ _ _ q132 _ (@Tropic.Mag.plus q7 q18 q8 _
     (@Tropic.Mag.weak q7 q18 q8 q8 q9 _ (Tropic.spot_intro q7 q18 0 q9 33 rfl rfl) _ _ (Tropic.spot_intro q7 q18 2 2 33 rfl rfl) (@Tropic.Step.cost_ub q7 _ q131) q56 (@Tropic.Mag.rootMark q7 q8)) _ (@Tropic.Mag.weak q7 q18 q8 q8 _ _
     (Tropic.spot_intro q7 q18 2 2 33 rfl rfl) q10 _ (Tropic.spot_intro q7 q18 1 q10 33 rfl rfl) (Classical.byContradiction q96) q99 (@Tropic.Mag.rootMark q7 q8))) :); have q134 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q7 q18 0 q9 33 rfl rfl) _ q133 (@Tropic.checked q7 q18 _ 33 rfl rfl) :); have q135 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q9 33 rfl rfl) q134 :); have q136 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.ofUnit _ _ q8 _ q51) _ q135 :); have q137 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ _ 0 _ 33 rfl rfl) q131 (Tropic.Step.cmp_z _ _ _ _ q39) _ q136
     (@Tropic.checked q7 q18 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q137 :)
   exact Classical.byContradiction q138)

theorem le_d (U : X.Sub) : a.d U - a.fee i ⊤ ≤ₐ[2] a₀.d U := by
  have t := a₀.grade a (HX.Hom.id X) ⊤ U
  rw [HX.Hom.id_stop,HX.Hom.id_pass,top_inf_eq,top_sup_eq,a.d_top,a₀.d_top] at t
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _ _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := Curve.Bundle.d a U - Curve.Bundle.fee a i ⊤
   let q4 := Curve.Bundle.d a₀ U
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := q3 - q4
   let q9 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q8) (@Scale.R.val G 0)
   let q10 := Tropic.Op.sub q7 q9 (Tropic.Step.zero q7)
   let q11 := Tropic.Step.cost q7 2
   let q12 := Tropic.Step.one q7
   let q13 := Scale.R.val q3 - Scale.R.val q4
   let q14 := Tropic.Op.sub q7 q9 q13
   let q15 : (Tropic.Basis q7) := { base := 43, env := Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q11) (Tropic.fork q7 1 (fun h => q12) fun h => Scale.R.val (Curve.Bundle.vol a₀) - (Scale.R.val
                                      (Curve.Bundle.vol a) - Scale.R.val (Curve.Bundle.fee a i ⊤)))) (Tropic.fork q7 3 (fun h => q9) (Tropic.fork q7 4 (fun h => q13) fun h => q10))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => 2)
                                      (Tropic.fork q7 7 (fun h => Scale.R.val (Curve.Bundle.d a U) - Scale.R.val (Curve.Bundle.fee a i ⊤)) fun h => Scale.R.val (Curve.Bundle.fee a i ⊤))) (Tropic.fork q7 9 (fun h => Scale.R.val
                                      (Curve.Bundle.d a U)) (Tropic.fork q7 10 (fun h => Scale.R.val q4) fun h => q14)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h => Tropic.Step.zero q7) (Tropic.fork q7 13 (fun h =>
     Scale.R.val (Curve.Bundle.vol a₀)) fun h => Scale.R.val (Curve.Bundle.vol a₀) + Scale.R.val (Curve.Bundle.d a U))) (Tropic.fork q7 15 (fun h => Scale.R.val (Curve.Bundle.vol a)) (Tropic.fork q7 16 (fun h => Scale.R.val q4 + Scale.R.val
     (Curve.Bundle.vol a)) fun h => Scale.R.val (Curve.Bundle.pole a₀ a (Hom.id X))))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => Scale.R.val q4 + Scale.R.val (Curve.Bundle.vol a) + Scale.R.val (Curve.Bundle.pole a₀ a (Hom.id X)))
     (Tropic.fork q7 19 (fun h => Scale.R.val (Curve.Bundle.vol a₀) + Scale.R.val (Curve.Bundle.d a U) - (Scale.R.val q4 + Scale.R.val (Curve.Bundle.vol a) + Scale.R.val (Curve.Bundle.pole a₀ a (Hom.id X)))) fun h => Tropic.Op.sub q7 (max
     (Scale.R.val (Curve.Bundle.vol a₀) + Scale.R.val (Curve.Bundle.d a U) - (Scale.R.val q4 + Scale.R.val (Curve.Bundle.vol a) + Scale.R.val (Curve.Bundle.pole a₀ a (Hom.id X)))) 0) (Scale.R.val (Curve.Bundle.vol a₀) + Scale.R.val
     (Curve.Bundle.d a U) - (Scale.R.val q4 + Scale.R.val (Curve.Bundle.vol a) + Scale.R.val (Curve.Bundle.pole a₀ a (Hom.id X)))))) (Tropic.fork q7 21 (fun h => max (Scale.R.val (Curve.Bundle.vol a₀) + Scale.R.val
     (Curve.Bundle.d a U) - (Scale.R.val q4 + Scale.R.val (Curve.Bundle.vol a) + Scale.R.val (Curve.Bundle.pole a₀ a (Hom.id X)))) 0) (Tropic.fork q7 22 (fun h => Scale.R.val (Curve.Bundle.pole a₀ a (Hom.id X)) - 0) fun h => Scale.R.val
     (Curve.Bundle.vol a) - Scale.R.val (Curve.Bundle.fee a i ⊤))))) }
   have q16 := Tropic.spot_intro q7 q15 10 (Scale.R.val q4) 43 rfl rfl
   have q17 := Tropic.spot_intro q7 q15 7 (Scale.R.val (Curve.Bundle.d a U) - Scale.R.val (Curve.Bundle.fee a i ⊤)) 43 rfl rfl
   have q18 := Tropic.Op.subRow q7 (Scale.R.val (Curve.Bundle.d a U) - Scale.R.val (Curve.Bundle.fee a i ⊤)) (Scale.R.val q4)
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q15 4 q13 43 rfl rfl) _ _ q16 _ _ q17 q18
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q15 11 q14 43 rfl rfl) _ _ (Tropic.spot_intro q7 q15 4 q13 43 rfl rfl) _ _ (Tropic.spot_intro q7 q15 3 q9 43 rfl rfl) (Tropic.Op.subRow q7 q9 q13)
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q20
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 7 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 8 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 9 _ 43 rfl rfl)
     (@Tropic.Op.subRow q7 _ _))) _ q21
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 13 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 9 _ 43 rfl rfl) _ _
     (@Tropic.spot_intro q7 q15 14 _ 43 rfl rfl) rfl)) _ (@Tropic.Lin.radd q7 q15 _ _ q16 _ _ (@Tropic.spot_intro q7 q15 15 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 16 _ 43 rfl rfl) rfl)
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 q10 _ (@Tropic.spot_intro q7 q15 5 q10 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 12 _ 43 rfl rfl) q9 _ (Tropic.spot_intro q7 q15 3 q9 43 rfl rfl)
     (@Tropic.Op.subRow q7 q9 _))) _ q23
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 19 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 18 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 14 _ 43 rfl rfl) (@Tropic.Op.subRow q7 _ _)) _
     (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 20 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 19 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 21 _ 43 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 16 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 17 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 18 _ 43 rfl rfl) rfl) _ q25
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 23 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 8 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 15 _ 43 rfl rfl) (@Tropic.Op.subRow q7 _ _)) _
     (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 2 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 23 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 13 _ 43 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 22 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 12 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 17 _ 43 rfl rfl)
     (@Tropic.Op.subRow q7 _ _)) _ q27
   have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q22 _ q24) _ (Tropic.Lin.rzPlus _ _ _ q26 _ q28)
   have q31 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 q10 _ (@Tropic.spot_intro q7 q15 5 q10 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 12 _ 43 rfl rfl) q9 _
     (Tropic.spot_intro q7 q15 3 q9 43 rfl rfl) (@Tropic.Op.subRow q7 q9 _)))
   have q32 := Tropic.spot_intro q7 q15 12 (Tropic.Step.zero q7) 43 rfl rfl
   have q39 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v ⊥) q12 (Scale.R.val (Curve.Bundle.vol a₀) - (Scale.R.val (Curve.Bundle.vol a) - Scale.R.val (Curve.Bundle.fee a i ⊤)))) (@Iff.refl _) (Curve.Bundle.Shrink.volume (toShrink h))
   let q49 := Tropic.Step.two q7
   have q51 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q15 1 q12 43 rfl rfl)
   have q52 := Tropic.Mag.ofUnit _ _ (Scale.v qi1.h) _ (Tropic.Mag.negUnit _ _ _ q51)
   have q56 := fun (q54 : Tropic.Good q7 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q54)
   have q72 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzPlus q7 q15 _ (@Tropic.Lin.rzNeg q7 q15 _ q20) _ (@Tropic.Lin.radd q7 q15 q10 _ (Tropic.spot_intro q7 q15 5 q10 43 rfl rfl) _ _ q32 q9 _
     (Tropic.spot_intro q7 q15 3 q9 43 rfl rfl) (@Tropic.Op.subRow q7 q9 _)))
   have q73 := Tropic.Lin.plus _ _ _ _ _ q72 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Lin.ofGood _ _ false q13 true _ _ q32 rfl)
   have q90 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q15 6 2 43 rfl rfl) _ _ (Tropic.spot_intro q7 q15 1 q12 43 rfl rfl) _ _ (Tropic.Op.castRow q7 2)
   have q91 := Tropic.Lin.ofZero q7 q15 true 2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 1)) 2))))
     (Tropic.Lin.rzNeg _ _ _ q90)
   have q94 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q7 2)
   have q96 := fun (q89 : ¬Tropic.Cmp q7 q49 2 q12) => have q92 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q15 1 q12 43 rfl rfl) q89 :); have q93 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 1))) q92 2 :); (Tropic.Lin.finish q7 q15 true 2 true (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.spot_intro q7 q15 6 2 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                   (Nat.pow 43 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 1)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))) 2))
                                   (Tropic.Lin.plus _ _ _ _ _ q91 _ q93) 0 (@Tropic.checked q7 q15 _ 43 rfl rfl) q94 :)
   have q99 := fun (q97 : Tropic.Good q7 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q7 2) (Tropic.Step.of_zero _ _ true q97)
   have q100 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 6 2 43 rfl rfl) _ _ (Tropic.spot_intro q7 q15 1 q12 43 rfl rfl) (Classical.byContradiction q96) q99 (Tropic.Mag.twoMark q7 (Scale.v qi1.h))
   have q111 := Tropic.Mag.ofUnit _ _ (Scale.v ⊥) _ (Tropic.Mag.negUnit _ _ _ q51)
   have q113 := Tropic.Mag.ofUnit _ _ q49 _ (Tropic.Mag.negUnit _ _ _ q51)
   have q119 := fun (q112 : ¬Tropic.Cmp q7 q49 q11 q12) => have q114 := (Tropic.Mag.plus _ _ _ _ q113 _ (@Tropic.Mag.plus q7 q15 q49 _ (@Tropic.Mag.weak q7 q15 q49 q49 q11 _ (Tropic.spot_intro q7 q15 0 q11 43 rfl rfl) _ _
     (Tropic.spot_intro q7 q15 6 2 43 rfl rfl) (@Tropic.Step.cost_ub q7 _ q112) q56 (@Tropic.Mag.rootMark q7 q49)) _ (@Tropic.Mag.weak q7 q15 q49 q49 _ _ (Tropic.spot_intro q7 q15 6 2 43 rfl rfl) q12 _
     (Tropic.spot_intro q7 q15 1 q12 43 rfl rfl) (Classical.byContradiction q96) q99 (@Tropic.Mag.rootMark q7 q49))) :); have q115 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q15 0 q11 43 rfl rfl) _ q114
     (@Tropic.checked q7 q15 _ 43 rfl rfl) :); have q116 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q7 q15 0 q11 43 rfl rfl) q115 :); have q117 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q49 _ q51) _ q116 :);
     have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q15 1 q12 43 rfl rfl) _ _ (Tropic.spot_intro q7 q15 0 q11 43 rfl rfl) q112 (Tropic.Step.cmp_z _ _ _ _ q39) _ q117 (@Tropic.checked q7 q15 _ 43 rfl rfl) :);
     (Tropic.Mag.finish _ _ q118 :)
   have q120 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q7 q15 1 q12 43 rfl rfl) (Classical.byContradiction q119) q56 (Tropic.Mag.twoMark q7 (Scale.v ⊥))
   have q121 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q15 0 q11 43 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q111 _ q120) (@Tropic.checked q7 q15 _ 43 rfl rfl)
   have q129 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q7 q15 20 _ 43 rfl rfl) (@Tropic.Op.maxX q7 _ _)
   have q141 := Tropic.spot_intro q7 q15 2 (Scale.R.val (Curve.Bundle.vol a₀) - (Scale.R.val (Curve.Bundle.vol a) - Scale.R.val (Curve.Bundle.fee a i ⊤))) 43 rfl rfl
   have q142 := Tropic.checked q7 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))))))) 43 rfl rfl
   have q144 := fun (q1 : ¬AlmostLE 2 q3 q4) => have q37 := (fun (q36 : ¬Grow 2 1 (max q8 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q36) :); have q38 := (@Iff.mp _ (Tropic.Cmp q7 2 q12 q9) (@RTrop.grow G _ _ _)
     (Classical.byContradiction q37) :); have q40 := (Tropic.Step.cmp_link _ _ _ _ q38 (Tropic.Step.cmp_z _ _ _ _ q39) :); have q42 := (fun (q30 : ¬Tropic.Good q7 false false q14) => have q33 := (Tropic.Op.maxComp q7 q13
     (Tropic.Step.zero q7) q30 :); have q34 := (Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q7 q15 5 q10 43 rfl rfl) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 12))
     (Tropic.Lin.ofGood _ _ false q9 false _ _ q32 rfl) (Tropic.Pack.spot (Nat.pow 43 5)) q34 :); (Tropic.Lin.finish q7 q15 false q9 false (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.spot_intro q7 q15 3 q9 43 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12))
     (Tropic.Pack.spot (Nat.pow 43 5)))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q35) 0 (@Tropic.checked q7 q15 _ 43 rfl rfl) q40 :) :); have q43 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q42) :);
     have q44 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q7 q15 11 q14 43 rfl rfl) q43 :); have q48 := (fun (q46 : Tropic.Good q7 false false q10) => Tropic.Lin.finish q7 q15 false q9 false (Tropic.Pack.spot (Nat.pow 43 3))
     (Tropic.spot_intro q7 q15 3 q9 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.spot (Nat.pow 43 5)))) (@Tropic.Lin.plus q7 q15 _ q9 _ q31 _ (@Tropic.Lin.plus q7 q15 _ q9 _ (Tropic.Lin.ofGood _ _ false q9 false _ _ q32 rfl) _
     (@Tropic.Lin.ofGood q7 q15 _ q9 _ q10 _ (Tropic.spot_intro q7 q15 5 q10 43 rfl rfl) q46))) 0 (@Tropic.checked q7 q15 _ 43 rfl rfl) q40 :); have q64 := (fun (q62 : Tropic.Cmp q7 q49 q9 q14) => Tropic.Step.cmp_link _ _ _ _ q62 q40
     (Classical.byContradiction q42) :); have q65 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q15 11 q14 43 rfl rfl) q64 :); have q69 := (fun (q60 : ¬Tropic.Cmp q7 q49 q9 q13) =>
     have q61 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q15 4 q13 43 rfl rfl) q60 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 4)) q61 (Tropic.Pack.spot (Nat.pow 43 11)) q65 :);
     have q67 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q15 _ q9 _ (@Tropic.Lin.rzNeg q7 q15 _ q20)) _ q66 :); (Tropic.Lin.finish q7 q15 false q9 false (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.spot_intro q7 q15 3 q9 43 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 4)) (Tropic.Pack.spot (Nat.pow 43 11)))) q67 0 (@Tropic.checked q7 q15 _ 43 rfl rfl) q40 :) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 3 q9 43 rfl rfl) _ _
     (Tropic.spot_intro q7 q15 4 q13 43 rfl rfl) (Classical.byContradiction q69) q40 (Tropic.Mag.twoMark q7 (Scale.v qi1.h)) :); have q75 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q69) q40 :); have q77 := (fun
     (q74 : Tropic.Cmp q7 q49 q13 q14) => Tropic.Step.cmp_link _ _ _ _ q74 q75 (Classical.byContradiction q42) :); have q78 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q15 11 q14 43 rfl rfl) q77 :); have q82 := (fun
     (q71 : ¬Tropic.Cmp q7 q49 q13 q10) => have q79 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q15 5 q10 43 rfl rfl) q71 :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 11)) q78
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))) q79 :); (Tropic.Lin.finish q7 q15 false q13 true (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.spot_intro q7 q15 4 q13 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 5)) (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 5))))) (Tropic.Lin.plus _ _ _ _ _ q73 _ q80) 0 (@Tropic.checked q7 q15 _ 43 rfl rfl) q75 :) :); have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 4 q13 43 rfl rfl) _ _
     (Tropic.spot_intro q7 q15 5 q10 43 rfl rfl) (Classical.byContradiction q82) q75 (Tropic.Mag.twoMark q7 (Scale.v qi1.h)) :); have q106 := (fun (q45 : Tropic.Promo q7 true q10 (max (Scale.R.val (Curve.Bundle.vol a₀) + Scale.R.val
     (Curve.Bundle.d a U) - (Scale.R.val q4 + Scale.R.val (Curve.Bundle.vol a) + Scale.R.val (Curve.Bundle.pole a₀ a (Hom.id X)))) 0)) => have q50 := (Tropic.Step.cmp_link _ q49 _ _ (@Tropic.Step.promo_cmp q7 q10 _ _ q45) q48 :);
     have q84 := (Tropic.Mag.plus _ _ _ _ q83 _ (@Tropic.Mag.weak q7 q15 _ q49 q10 _ (Tropic.spot_intro q7 q15 5 q10 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 21 _ 43 rfl rfl) (@Tropic.Step.promo_cmp q7 q10 _ _ q45) q48
     (Tropic.Mag.twoMark q7 (Scale.v qi1.h))) :); have q87 := (fun (q53 : Tropic.Cmp q7 q49 q11 q12) => have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 0 q11 43 rfl rfl) _ _
     (Tropic.spot_intro q7 q15 1 q12 43 rfl rfl) q53 q56 (Tropic.Mag.twoMark q7 (Scale.v qi1.h)) :); have q58 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q15 0 q11 43 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q52 _ q57)
     (@Tropic.checked q7 q15 _ 43 rfl rfl) :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 1 q12 43 rfl rfl) _ _ (Tropic.spot_intro q7 q15 3 q9 43 rfl rfl) q38 (Tropic.Step.cmp_z _ _ _ _ q39) q58 :);
     have q85 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q59 _ q70) _ q84 :); have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q15 21 _ 43 rfl rfl) _ _ (Tropic.spot_intro q7 q15 1 q12 43 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) t) q50 _ q85 (@Tropic.checked q7 q15 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q86 :) :); have q88 := (Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q7 q15 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q7 q15 6 2 43 rfl rfl)
     (Tropic.Step.cost_ub _ _ q87) q56 (Tropic.Mag.twoMark q7 (Scale.v qi1.h)) :); have q101 := (Tropic.Mag.plus _ _ _ _ q52 _ (Tropic.Mag.plus _ _ _ _ q88 _ q100) :); have q102 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q7 q15 0 q11 43 rfl rfl) _ q101 (@Tropic.checked q7 q15 _ 43 rfl rfl) :); have q103 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 1 q12 43 rfl rfl) _ _ (Tropic.spot_intro q7 q15 3 q9 43 rfl rfl) q38
     (Tropic.Step.cmp_z _ _ _ _ q39) q102 :); have q104 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q103 _ q70) _ q84 :); have q105 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q15 21 _ 43 rfl rfl) _ _
     (Tropic.spot_intro q7 q15 1 q12 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) t) q50 _ q104 (@Tropic.checked q7 q15 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q105 :) :); have q107 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro q7 q15 21 _ 43 rfl rfl) q106 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11))) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 21))) q107 :);
     have q109 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q29) _ q108 :); have q122 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 1 q12 43 rfl rfl) _ _ (Tropic.spot_intro q7 q15 3 q9 43 rfl rfl) q38
     (Tropic.Step.cmp_z _ _ _ _ q39) q121 :); have q123 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 3 q9 43 rfl rfl) _ _ (Tropic.spot_intro q7 q15 4 q13 43 rfl rfl) (Classical.byContradiction q69) q40 (Tropic.Mag.twoMark q7
     (Scale.v ⊥)) :); have q126 := (fun (q110 : Tropic.Promo q7 true q10 (Scale.R.val (Curve.Bundle.pole a₀ a (Hom.id X)) - 0)) => have q124 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q122 _ q123) _ (@Tropic.Mag.plus q7 q15 _ _
     (@Tropic.Mag.weak q7 q15 _ q49 q13 _ (Tropic.spot_intro q7 q15 4 q13 43 rfl rfl) q10 _ (Tropic.spot_intro q7 q15 5 q10 43 rfl rfl) (Classical.byContradiction q82) q75 (Tropic.Mag.twoMark q7 (Scale.v ⊥))) _
     (@Tropic.Mag.weak q7 q15 _ q49 q10 _ (Tropic.spot_intro q7 q15 5 q10 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 22 _ 43 rfl rfl) (@Tropic.Step.promo_cmp q7 q10 _ _ q110) q48 (Tropic.Mag.twoMark q7 (Scale.v ⊥)))) :);
     have q125 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q15 22 _ 43 rfl rfl) _ _ (Tropic.spot_intro q7 q15 1 q12 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Curve.Bundle.Shrink.pole_zero G κ C κH H qi1 R X X' X₀ a a₀ i _
     (toShrink h))) (@Tropic.Step.cmp_link q7 q49 q10 _ (@Tropic.Step.promo_cmp q7 q10 _ _ q110) q48) _ q124 (@Tropic.checked q7 q15 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q125 :) :); have q127 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro q7 q15 22 _ 43 rfl rfl) q126 :); have q136 := (fun (q131 : Tropic.Good q7 true true q10) => have q132 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q7 q13 (Tropic.Step.zero q7)) q131 :);
     have q133 := (Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q7 q15 5 q10 43 rfl rfl) q132 :); have q134 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Lin.ofGood _ _ false q9 false _ _ q32 rfl)
     (Tropic.Pack.spot (Nat.pow 43 5)) q133 :); (Tropic.Lin.finish q7 q15 false q9 false (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.spot_intro q7 q15 3 q9 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.spot (Nat.pow 43 5))))
     (Tropic.Lin.plus _ _ _ _ _ q31 _ q134) 0 (@Tropic.checked q7 q15 _ 43 rfl rfl) q40 :) :); have q138 := (fun (q5 : ¬Tropic.Promo q7 false q10 (Scale.R.val (Curve.Bundle.vol a₀) - (Scale.R.val (Curve.Bundle.vol a) - Scale.R.val
     (Curve.Bundle.fee a i ⊤)))) => have q128 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22))) q127 (Tropic.Pack.spot (Nat.pow 43 2)) (@Tropic.Lin.ofNotPromo q7 q15 q10 _ _ _
     (@Tropic.spot_intro q7 q15 2 _ 43 rfl rfl) q5) :); have q130 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 20)) q129 _ q128 :); (Tropic.Lin.finish q7 q15 true q10 true (Tropic.Pack.spot (Nat.pow 43 5))
     (@Tropic.spot_intro q7 _ 5 q10 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7))
     (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.Pack.spot (Nat.pow 43 10)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3)))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Pack.spot
     (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 16)) (Tropic.Pack.spot (Nat.pow 43 17)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 19)) (Tropic.Pack.spot (Nat.pow 43 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 20)) (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 21))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 22)) (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 23))
     (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.spot (Nat.pow 43 23))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 13))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 21))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 20))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22))) (Tropic.Pack.spot (Nat.pow 43 2))))) (Tropic.Lin.plus _ _ _ _ _ q109 _ q130) 0 (@Tropic.checked q7 q15 _ 43 rfl rfl) q136 :) :);
     have q139 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q138) :); have q140 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q122 _ q123) _ (@Tropic.Mag.plus q7 q15 _ _ (@Tropic.Mag.weak q7 q15 _ q49 q13 _
     (Tropic.spot_intro q7 q15 4 q13 43 rfl rfl) q10 _ (Tropic.spot_intro q7 q15 5 q10 43 rfl rfl) (Classical.byContradiction q82) q75 (Tropic.Mag.twoMark q7 (Scale.v ⊥))) _ (@Tropic.Mag.weak q7 q15 _ q49 q10 _
     (Tropic.spot_intro q7 q15 5 q10 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 2 _ 43 rfl rfl) q139 q48 (Tropic.Mag.twoMark q7 (Scale.v ⊥)))) :); have q143 := (Tropic.Mag.forceOut _ _ _ _ _ _ q141 _ _
     (Tropic.spot_intro q7 q15 1 q12 43 rfl rfl) q39 (Tropic.Step.cmp_link _ q49 _ _ q139 q48) _ q140 q142 :); (Tropic.Mag.finish _ _ q143 :)
   exact Classical.byContradiction q144)
end

variable [R.Sound]

theorem st_fee {loc : ∀ v, Tower (W.motion v)}
    (k : ∀ v, (P.hot v).Link (X' (std v.1)) (loc v)) :
    HasSt (a.fee i ⊤)
      (∑ v ∈ branches K h.ps,
        wt v * gap (k v).base ((k v).lat (i (std v.1)).range)) := by
  have e : a.fee i ⊤ =
      ∑ p ∈ h.ps, (a.red (std p) ⊤).leak (i (std p)).range := by
    refine sumOn_eq (h.toShrink.legal_wear_p ⊤) std_injective h.ps (fun p _ => P.pays p) ?_
    intro p hp hs
    rw [Curve.Bundle.wear, h.support.choose_spec p hp hs]
    exact HX.Obj.Sub.leak_eq_zero.mpr le_top
  rw [e]
  refine V.st_sum_leak P.weight h.ps (fun p => a.red (std p) ⊤) (fun p => (i (std p)).range) ?_
  intro v _
  rw [a.red_top (V.has v.1)]
  exact (k v).lat_st brief_top (h.brief v.1)


theorem fee_bound [R.IsFree] (P : RCPortal V W) (d : X.dim ≼ 1) :
    a.fee i ⊤ ≼ 1 := by
  have bar (p : Nat.Primes) : Bar (G.res t.bar) (X' (std p)) :=
    ⟨_,a.free (V.has p),d⟩
  exact (h.st_fee (fun v => (P.hot v).root _ (bar v.1))).bdd

end ShortShrink

variable [C.Compact] [R.Graded] [R.IsFree]

theorem Fits.larger (hf : Fits a₀) (P : RCPortal V W) (h : ShortShrink a a₀ i) : Fits a := by
  obtain ⟨c,hc,k⟩ := hf.upper
  have b := h.fee_bound P hf.dim
  refine ⟨hf.dim,?_,c + a.fee i ⊤,by (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      let q3 := c + Curve.Bundle.fee a i ⊤
                                      have q5 := @Scale.instIsStrictOrderedRingR G
                                      let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
                                      let q7 := Tropic.Step.one q6
                                      have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                      let q11 := Tropic.Step.two q6
                                      have q12 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => Curve.Bundle.fee a i ⊤) fun h => c) }) 3 c 7 rfl rfl
                                      have q13 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => Curve.Bundle.fee a i ⊤) fun h => c) }) 2
                                        (Curve.Bundle.fee a i ⊤) 7 rfl rfl
                                      have q14 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => Curve.Bundle.fee a i ⊤) fun h => c) }) 1 q3 7 rfl rfl
                                      have q15 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 (@Eq.refl (Scale.R G) q3)
                                      have q16 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzNeg _ _ _ q15)
                                      have q25 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => Curve.Bundle.fee a i ⊤) fun h => c) }) 0 q7 7 rfl rfl
                                      have q28 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => Curve.Bundle.fee a i ⊤) fun h => c) }) (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                      have q30 := fun (q1 : ¬Grow 2 q3 1) => have q20 := (fun (q17 : Tropic.Cmp q6 q11 q3 c) => have q18 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q11 q11 c _ q12 q7 _
                                        (@Tropic.spot_intro q6 _ 0 q7 7 rfl rfl) hc (@Tropic.Step.cmp_link q6 q11 q3 c q17 (@Tropic.Step.cmp_z q6 q11 q3 q7 q1)) (@Tropic.Mag.rootMark q6 q11)) _
                                        (@Tropic.Mag.weak q6 _ q11 q11 q3 _ q14 c _ q12 q17 (@Tropic.Step.cmp_z q6 q11 q3 q7 q1) (@Tropic.Mag.rootMark q6 q11)) :); have q19 := (Tropic.Mag.forceOut _ _ _ q11 _ _
                                        (@Tropic.spot_intro q6 _ 0 q7 7 rfl rfl) _ _ q14 q1 q9 _ q18 (@Tropic.checked q6 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q19 :) :); have q23 := (fun (q10 : ¬Tropic.Cmp q6 q11 q3
                                        (Curve.Bundle.fee a i ⊤)) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q20) (Tropic.Pack.spot (Nat.pow 7 2))
                                        (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q10) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q16 _ q21) 0
                                        (@Tropic.checked q6 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q6 q11 q3 q7 q1) :) :); have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) (Tropic.Step.cmp_z q6 q11 q3 q7 q1) :);
                                        have q26 := (Tropic.Mag.weak _ _ _ q11 _ _ q13 _ _ q25 b q24 (Tropic.Mag.rootMark q6 q11) :); have q27 := (Tropic.Mag.plus _ _ _ _ q26 _ (@Tropic.Mag.weak q6 _ q11 q11 q3 _ q14 _ _ q13
                                        (Classical.byContradiction q23) (Tropic.Step.cmp_z q6 q11 q3 q7 q1) (Tropic.Mag.rootMark q6 q11)) :); have q29 := (Tropic.Mag.forceOut _ _ _ q11 _ _ q25 _ _ q14 q1 q9 _ q27 q28 :);
                                        (Tropic.Mag.finish _ _ q29 :)
                                      exact Classical.byContradiction q30),fun U => ?_⟩
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _ _
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Scale.R.val (Curve.Bundle.vol a)
     have q8 := Curve.Bundle.Shrink.volume (ShortShrink.toShrink h)
     have q9 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v ⊥) (Tropic.Step.one q5) (Scale.R.val (Curve.Bundle.vol a₀) - (q6 - Scale.R.val (Curve.Bundle.fee a i ⊤)))) (@Iff.refl _) q8
     let q11 := Tropic.Step.two q5
     have q12 := Tropic.Op.subRow q5 q6 (Scale.R.val (Curve.Bundle.fee a i ⊤))
     have q13 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.R.val (Curve.Bundle.vol a₀) - (q6 - Scale.R.val
                                           (Curve.Bundle.fee a i ⊤)))) (Tropic.fork q5 3 (fun h => q6 - Scale.R.val (Curve.Bundle.fee a i ⊤)) (Tropic.fork q5 4 (fun h => Scale.R.val (Curve.Bundle.fee a i ⊤)) fun h => Scale.R.val
       (Curve.Bundle.vol a₀))) }) 3 (q6 - Scale.R.val (Curve.Bundle.fee a i ⊤)) 11 rfl rfl
     have q14 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.R.val (Curve.Bundle.vol a₀) - (q6 - Scale.R.val
                                           (Curve.Bundle.fee a i ⊤)))) (Tropic.fork q5 3 (fun h => q6 - Scale.R.val (Curve.Bundle.fee a i ⊤)) (Tropic.fork q5 4 (fun h => Scale.R.val (Curve.Bundle.fee a i ⊤)) fun h => Scale.R.val
       (Curve.Bundle.vol a₀))) }) 4 (Scale.R.val (Curve.Bundle.fee a i ⊤)) 11 rfl rfl
     have q15 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.R.val (Curve.Bundle.vol a₀) - (q6 - Scale.R.val
                                           (Curve.Bundle.fee a i ⊤)))) (Tropic.fork q5 3 (fun h => q6 - Scale.R.val (Curve.Bundle.fee a i ⊤)) (Tropic.fork q5 4 (fun h => Scale.R.val (Curve.Bundle.fee a i ⊤)) fun h => Scale.R.val
       (Curve.Bundle.vol a₀))) }) 1 q6 11 rfl rfl
     have q16 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q12)
     have q17 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 11 rfl rfl) _ _ q13 _ _ (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _)
     have q18 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
     have q21 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.R.val (Curve.Bundle.vol a₀) - (q6 - Scale.R.val
                                           (Curve.Bundle.fee a i ⊤)))) (Tropic.fork q5 3 (fun h => q6 - Scale.R.val (Curve.Bundle.fee a i ⊤)) (Tropic.fork q5 4 (fun h => Scale.R.val (Curve.Bundle.fee a i ⊤)) fun h => Scale.R.val
       (Curve.Bundle.vol a₀))) }) 5 (Scale.R.val (Curve.Bundle.vol a₀)) 11 rfl rfl
     have q22 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.R.val (Curve.Bundle.vol a₀) - (q6 - Scale.R.val
                                           (Curve.Bundle.fee a i ⊤)))) (Tropic.fork q5 3 (fun h => q6 - Scale.R.val (Curve.Bundle.fee a i ⊤)) (Tropic.fork q5 4 (fun h => Scale.R.val (Curve.Bundle.fee a i ⊤)) fun h => Scale.R.val
       (Curve.Bundle.vol a₀))) }) 0 (Tropic.Step.one q5) 11 rfl rfl
     have q23 := @Iff.mp _ (Tropic.Cmp q5 2 (Scale.R.val (Curve.Bundle.vol a₀)) (Tropic.Step.one q5)) (@RTrop.grow G 2 (Curve.Bundle.vol a₀) 1) (vol hf)
     have q31 := @Iff.mp _ (Tropic.Cmp q5 2 (Scale.R.val (Curve.Bundle.fee a i ⊤)) (Tropic.Step.one q5)) (@RTrop.grow G 2 (Curve.Bundle.fee a i ⊤) 1) b
     have q36 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.R.val (Curve.Bundle.vol a₀) - (q6 - Scale.R.val
                                           (Curve.Bundle.fee a i ⊤)))) (Tropic.fork q5 3 (fun h => q6 - Scale.R.val (Curve.Bundle.fee a i ⊤)) (Tropic.fork q5 4 (fun h => Scale.R.val (Curve.Bundle.fee a i ⊤)) fun h => Scale.R.val
       (Curve.Bundle.vol a₀))) }) 2 (Scale.R.val (Curve.Bundle.vol a₀) - (q6 - Scale.R.val (Curve.Bundle.fee a i ⊤))) 11 rfl rfl
     have q43 := fun (q1 : ¬Grow 2 (Curve.Bundle.vol a) 1) => have q7 := (fun (q3 : Tropic.Cmp q5 2 q6 (Tropic.Step.one q5)) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q3) :); have q27 := (fun (q19 : Tropic.Cmp q5 q11 q6 (Scale.R.val
       (Curve.Bundle.vol a₀))) => have q20 := (Tropic.Step.cmp_link _ _ _ _ q19 (Tropic.Step.cmp_z _ _ _ _ q7) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ q22 q23 q20 (Tropic.Mag.rootMark q5 2) :);
       have q25 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ q21 q19 (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q5 2) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 11 rfl rfl) _ _ q15 q7
       (Tropic.Step.cmp_z _ _ _ _ q9) _ (Tropic.Mag.plus _ _ _ _ q24 _ q25) (@Tropic.checked q5 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q26 :) :); have q28 := (Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.spot (Nat.pow 11 5))
       (Tropic.Lin.ofSmall _ _ false _ false _ _ q21 q27) :); have q35 := (fun (q29 : Tropic.Cmp q5 q11 q6 (Scale.R.val (Curve.Bundle.fee a i ⊤))) => have q30 := (Tropic.Step.cmp_link _ _ _ _ q29 (Tropic.Step.cmp_z _ _ _ _ q7) :);
       have q32 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q22 q31 q30 (Tropic.Mag.rootMark q5 2) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ q14 q29 (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q5 2) :);
       have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q15 q7 (Tropic.Step.cmp_z _ _ _ _ q9) _ (Tropic.Mag.plus _ _ _ _ q32 _ q33) (@Tropic.checked q5 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q34 :) :); have q39 := (fun
       (q10 : ¬Tropic.Cmp q5 q11 q6 (Scale.R.val (Curve.Bundle.vol a₀) - (q6 - Scale.R.val (Curve.Bundle.fee a i ⊤)))) => have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4))
       (Tropic.Lin.ofSmall _ _ false _ false _ _ q14 q35) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q36 q10) :); (Tropic.Lin.finish q5
       ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.R.val (Curve.Bundle.vol a₀) - (q6 - Scale.R.val (Curve.Bundle.fee a i ⊤)))) (Tropic.fork q5 3
       (fun h => q6 - Scale.R.val (Curve.Bundle.fee a i ⊤)) (Tropic.fork q5 4 (fun h => Scale.R.val (Curve.Bundle.fee a i ⊤)) fun h => Scale.R.val (Curve.Bundle.vol a₀))) }) false q6 false (Tropic.Pack.spot (Nat.pow 11 1))
       (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.spot
       (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q37) 0 (@Tropic.checked q5 _ _ 11 rfl rfl)
       (Tropic.Step.cmp_z _ _ _ _ q7) :) :); have q40 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) (Tropic.Step.cmp_z _ _ _ _ q7) :); have q41 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.strong _ _ 2 _ _ _ q36 _ _ q22 q9 q40) _ (@Tropic.Mag.weak q5 _ _ q11 q6 _ q15 _ _ q36 (Classical.byContradiction q39) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q5 2)) :);
       have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q7 (Tropic.Step.cmp_z _ _ _ _ q9) _ q41 (@Tropic.checked q5 _ _ 11 rfl rfl) :);
       (Tropic.Mag.finish _ _ q42 :)
     exact Classical.byContradiction q43)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q4 := @Scale.instIsStrictOrderedRingR G
   let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
   let q6 := Curve.Bundle.d a U - (c + Curve.Bundle.fee a i ⊤)
   let q7 := max q6 0
   let q8 := Tropic.Op.sub q5 q7 (Tropic.Step.zero q5)
   let q9 := Tropic.Step.one q5
   let q10 : (Tropic.Basis q5) := { base := 35, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => max (Curve.Bundle.d a U - Curve.Bundle.fee a i ⊤ - Curve.Bundle.d a₀ U) 0) fun h => q9)
                                      (Tropic.fork q5 2 (fun h => q7) fun h => q8)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => c) fun h => Curve.Bundle.fee a i ⊤) (Tropic.fork q5 6 (fun h => c + Curve.Bundle.fee a i ⊤) (Tropic.fork q5 7
                                      (fun h => q6) fun h => Curve.Bundle.d a U)))) (Tropic.fork q5 12 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q7 q6) fun h => Tropic.Step.zero q5) (Tropic.fork q5 11 (fun h =>
     Curve.Bundle.d a₀ U - c) fun h => Curve.Bundle.d a₀ U)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => Tropic.Op.sub q5 (max (Curve.Bundle.d a₀ U - c) 0) (Curve.Bundle.d a₀ U - c)) fun h => max (Curve.Bundle.d a₀ U - c) 0)
     (Tropic.fork q5 15 (fun h => Curve.Bundle.d a U - Curve.Bundle.fee a i ⊤) (Tropic.fork q5 16 (fun h => Curve.Bundle.d a U - Curve.Bundle.fee a i ⊤ - Curve.Bundle.d a₀ U) fun h => Tropic.Op.sub q5 (max
     (Curve.Bundle.d a U - Curve.Bundle.fee a i ⊤ - Curve.Bundle.d a₀ U) 0) (Curve.Bundle.d a U - Curve.Bundle.fee a i ⊤ - Curve.Bundle.d a₀ U))))) }
   have q11 := Tropic.spot_intro q5 q10 5 (Curve.Bundle.fee a i ⊤) 35 rfl rfl
   have q12 := Tropic.spot_intro q5 q10 6 (c + Curve.Bundle.fee a i ⊤) 35 rfl rfl
   have q13 := @Eq.refl (Scale.R G) (c + Curve.Bundle.fee a i ⊤)
   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q10 4 c 35 rfl rfl) _ _ q11 _ _ q12 q13
   have q15 := Tropic.spot_intro q5 q10 8 (Curve.Bundle.d a U) 35 rfl rfl
   have q16 := Tropic.Op.subRow q5 (Curve.Bundle.d a U) (c + Curve.Bundle.fee a i ⊤)
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q10 7 q6 35 rfl rfl) _ _ q12 _ _ q15 q16
   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (Tropic.Lin.rzNeg _ _ _ q17)
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 9 _ 35 rfl rfl) q6 _ (Tropic.spot_intro q5 q10 7 q6 35 rfl rfl) q7 _ (@Tropic.spot_intro q5 q10 2 q7 35 rfl rfl) (@Tropic.Op.subRow q5 q7 q6)) _
     (@Tropic.Lin.rzNeg q5 q10 _ (@Tropic.Lin.radd q5 q10 q8 _ (@Tropic.spot_intro q5 q10 3 q8 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 10 _ 35 rfl rfl) q7 _ (@Tropic.spot_intro q5 q10 2 q7 35 rfl rfl) (@Tropic.Op.subRow q5 q7 _)))
   have q20 := Tropic.spot_intro q5 q10 11 (Curve.Bundle.d a₀ U - c) 35 rfl rfl
   have q21 := Tropic.spot_intro q5 q10 12 (Curve.Bundle.d a₀ U) 35 rfl rfl
   have q22 := Tropic.Lin.radd _ _ _ _ q20 _ _ (Tropic.spot_intro q5 q10 4 c 35 rfl rfl) _ _ q21 (Tropic.Op.subRow q5 (Curve.Bundle.d a₀ U) c)
   have q23 := Tropic.Lin.rzPlus _ _ _ q22 _ (@Tropic.Lin.rzNeg q5 q10 _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 13 _ 35 rfl rfl) _ _ q20 _ _ (@Tropic.spot_intro q5 q10 14 _ 35 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 16 _ 35 rfl rfl) _ _ q21 _ _ (@Tropic.spot_intro q5 q10 15 _ 35 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.rzNeg q5 q10 _
     (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 17 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 16 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 0 _ 35 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 15 _ 35 rfl rfl) _ _ q11 _ _ q15 (@Tropic.Op.subRow q5 _ _)) _ q24
   have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19) _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25)
   have q27 := Tropic.spot_intro q5 q10 10 (Tropic.Step.zero q5) 35 rfl rfl
   have q28 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) (Tropic.Step.zero q5))
   let q31 := Tropic.Step.two q5
   have q32 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzNeg q5 q10 _ (@Tropic.Lin.radd q5 q10 q8 _ (@Tropic.spot_intro q5 q10 3 q8 35 rfl rfl) _ _ q27 q7 _ (Tropic.spot_intro q5 q10 2 q7 35 rfl rfl) (@Tropic.Op.subRow q5 q7 _)))
   have q34 := Tropic.Lin.ofGood _ _ false q7 false _ _ q27 rfl
   have q49 := @Iff.mp _ (¬Tropic.Cmp q5 q31 q9 (max (Curve.Bundle.d a₀ U - c) 0)) (@Iff.refl _) (k U)
   have q55 := Tropic.Op.maxX q5 (Curve.Bundle.d a₀ U - c) (Tropic.Step.zero q5)
   have q56 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q5 q10 13 _ 35 rfl rfl) q55
   have q59 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q5 q10 17 _ 35 rfl rfl) (@Tropic.Op.maxX q5 _ _)
   have q71 := Tropic.spot_intro q5 q10 0 (max (Curve.Bundle.d a U - Curve.Bundle.fee a i ⊤ - Curve.Bundle.d a₀ U) 0) 35 rfl rfl
   have q72 := @ShortShrink.le_d _ _ _ _ _ _ _ _ _ _ _ _ _ _ h qi2 qi3 U
   have q73 := @Iff.mp _ (¬Tropic.Cmp q5 q31 q9 (max (Curve.Bundle.d a U - Curve.Bundle.fee a i ⊤ - Curve.Bundle.d a₀ U) 0)) (@Iff.refl _) q72
   have q74 := Tropic.checked q5 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))))) 35 rfl rfl
   have q76 := fun (q1 : ¬AlmostLE 2 (Curve.Bundle.d a U) (c + Curve.Bundle.fee a i ⊤)) => have q37 := (fun (q36 : ¬Tropic.Cmp q5 q31 q9 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q36) :); have q38 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q37) (@Tropic.Step.cmp_z q5 q31 q9 _ (@Iff.mp _ _ (@Iff.refl _) (@ShortShrink.le_d G κ C κH H t R _ X X' X₀ a a₀ i h qi2 qi3 U))) :); have q40 := (fun (q30 : ¬Tropic.Cmp q5 q31 q7 q8) =>
     have q33 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q10 3 q8 35 rfl rfl) q30 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 10)) q34 (Tropic.Pack.spot (Nat.pow 35 3)) q33 :);
     (Tropic.Lin.finish q5 q10 false q7 false (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q5 q10 2 q7 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3))
     (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q35) 0
     (@Tropic.checked q5 q10 _ 35 rfl rfl) q38 :) :); have q43 := (fun (q29 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q7 q6)) => have q41 := (Tropic.Op.maxComp q5 q6 (Tropic.Step.zero q5) q29 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q40) q38 q41 :) :); have q44 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q43) :); have q45 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q5 q10 9 _ 35 rfl rfl) q44 :);
     have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q27 q28) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q8 _ q26) _ q46 :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q10 1 q9 35 rfl rfl) _ _ (Tropic.spot_intro q5 q10 2 q7 35 rfl rfl) (Classical.byContradiction q37)
     (@Tropic.Step.cmp_z q5 q31 q9 _ (@Iff.mp _ _ (@Iff.refl _) (@ShortShrink.le_d G κ C κH H t R _ X X' X₀ a a₀ i h qi2 qi3 U))) (Tropic.Mag.rootMark q5 q31) :); have q53 := (fun (q48 : Tropic.Promo q5 true q8 (max
     (Curve.Bundle.d a₀ U - c) 0)) => have q51 := (Tropic.Mag.plus _ _ _ _ q50 _ (@Tropic.Mag.plus q5 q10 q31 _ (@Tropic.Mag.weak q5 q10 q31 q31 q7 _ (Tropic.spot_intro q5 q10 2 q7 35 rfl rfl) q8 _ (Tropic.spot_intro q5 q10 3 q8 35 rfl rfl)
     (Classical.byContradiction q40) q38 (Tropic.Mag.rootMark q5 q31)) _ (@Tropic.Mag.weak q5 q10 q31 q31 q8 _ (Tropic.spot_intro q5 q10 3 q8 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 14 _ 35 rfl rfl) (@Tropic.Step.promo_cmp q5 q8 _ _ q48)
     (@Tropic.Step.cmp_link q5 q31 q7 q8 (Classical.byContradiction q40) q38) (Tropic.Mag.rootMark q5 q31))) :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q10 14 _ 35 rfl rfl) _ _
     (Tropic.spot_intro q5 q10 1 q9 35 rfl rfl) q49 (@Tropic.Step.cmp_link q5 q31 q8 _ (@Tropic.Step.promo_cmp q5 q8 _ _ q48) (@Tropic.Step.cmp_link q5 q31 q7 q8 (Classical.byContradiction q40) q38)) _ q51
     (@Tropic.checked q5 q10 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q52 :) :); have q54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q10 14 _ 35 rfl rfl) q53 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 14))) q54 (Tropic.Pack.spot (Nat.pow 35 13)) q56 :); have q65 := (fun (q62 : Tropic.Good q5 true true q8) => have q63 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q5 q6 (Tropic.Step.zero q5)) q62 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q38 q63 :) :); have q67 := (fun (q3 : ¬Tropic.Promo q5 true q8 (max (Curve.Bundle.d a U - Curve.Bundle.fee a i ⊤ - Curve.Bundle.d a₀ U) 0)) =>
     have q58 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q10 0 _ 35 rfl rfl) q3 :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) q58 (Tropic.Pack.spot (Nat.pow 35 17)) q59 :);
     have q61 := (Tropic.Lin.plus _ _ _ _ _ q47 _ (Tropic.Lin.plus _ _ _ _ _ q57 _ q60) :); (Tropic.Lin.finish q5 q10 true q8 true (Tropic.Pack.spot (Nat.pow 35 3)) (@Tropic.spot_intro q5 _ 3 q8 35 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3))
     (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 14)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 17))
     (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.spot (Nat.pow 35 17))))) q61 0
     (@Tropic.checked q5 q10 _ 35 rfl rfl) q65 :) :); have q68 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q67) :); have q69 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q38 :);
     have q70 := (Tropic.Mag.plus _ _ _ _ q50 _ (@Tropic.Mag.plus q5 q10 q31 _ (@Tropic.Mag.weak q5 q10 q31 q31 q7 _ (Tropic.spot_intro q5 q10 2 q7 35 rfl rfl) q8 _ (Tropic.spot_intro q5 q10 3 q8 35 rfl rfl)
     (Classical.byContradiction q40) q38 (Tropic.Mag.rootMark q5 q31)) _ (@Tropic.Mag.weak q5 q10 q31 q31 q8 _ (Tropic.spot_intro q5 q10 3 q8 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 0 _ 35 rfl rfl) q68 q69
     (Tropic.Mag.rootMark q5 q31))) :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ q71 _ _ (Tropic.spot_intro q5 q10 1 q9 35 rfl rfl) q73 (Tropic.Step.cmp_link _ q31 _ _ q68 q69) _ q70 q74 :); (Tropic.Mag.finish _ _ q75 :)
   exact Classical.byContradiction q76)

theorem Fits.smaller (hf : Fits a) (P : RCPortal V W) (h : ShortShrink a a₀ i) : Fits a₀ := by
  obtain ⟨c,hc,k⟩ := hf.upper
  refine ⟨hf.dim,?_,c,hc,fun U => (h.d_le U).trans (k U)⟩
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 _ qi4 qi5
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Scale.R.val (Curve.Bundle.vol a₀)
   have q8 := Curve.Bundle.Shrink.volume (ShortShrink.toShrink h)
   have q9 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v ⊥) (Tropic.Step.one q5) (q6 - (Scale.R.val (Curve.Bundle.vol a) - Scale.R.val (Curve.Bundle.fee a i ⊤)))) (@Iff.refl _) q8
   let q11 := Tropic.Step.two q5
   have q12 := Tropic.Op.subRow q5 (Scale.R.val (Curve.Bundle.vol a)) (Scale.R.val (Curve.Bundle.fee a i ⊤))
   have q13 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q6) fun h => q6 - (Scale.R.val (Curve.Bundle.vol a) - Scale.R.val
                                         (Curve.Bundle.fee a i ⊤)))) (Tropic.fork q5 3 (fun h => Scale.R.val (Curve.Bundle.vol a) - Scale.R.val (Curve.Bundle.fee a i ⊤)) (Tropic.fork q5 4 (fun h => Scale.R.val (Curve.Bundle.fee a i ⊤))
     fun h => Scale.R.val (Curve.Bundle.vol a))) }) 3 (Scale.R.val (Curve.Bundle.vol a) - Scale.R.val (Curve.Bundle.fee a i ⊤)) 11 rfl rfl
   have q14 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q6) fun h => q6 - (Scale.R.val (Curve.Bundle.vol a) - Scale.R.val
                                         (Curve.Bundle.fee a i ⊤)))) (Tropic.fork q5 3 (fun h => Scale.R.val (Curve.Bundle.vol a) - Scale.R.val (Curve.Bundle.fee a i ⊤)) (Tropic.fork q5 4 (fun h => Scale.R.val (Curve.Bundle.fee a i ⊤))
     fun h => Scale.R.val (Curve.Bundle.vol a))) }) 4 (Scale.R.val (Curve.Bundle.fee a i ⊤)) 11 rfl rfl
   have q15 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q6) fun h => q6 - (Scale.R.val (Curve.Bundle.vol a) - Scale.R.val
                                         (Curve.Bundle.fee a i ⊤)))) (Tropic.fork q5 3 (fun h => Scale.R.val (Curve.Bundle.vol a) - Scale.R.val (Curve.Bundle.fee a i ⊤)) (Tropic.fork q5 4 (fun h => Scale.R.val (Curve.Bundle.fee a i ⊤))
     fun h => Scale.R.val (Curve.Bundle.vol a))) }) 5 (Scale.R.val (Curve.Bundle.vol a)) 11 rfl rfl
   have q16 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 11 rfl rfl) _ _ q13 q6 _ (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) (@Tropic.Op.subRow q5 q6 _))
   have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q12) _ q16
   have q20 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q6) fun h => q6 - (Scale.R.val (Curve.Bundle.vol a) - Scale.R.val
                                         (Curve.Bundle.fee a i ⊤)))) (Tropic.fork q5 3 (fun h => Scale.R.val (Curve.Bundle.vol a) - Scale.R.val (Curve.Bundle.fee a i ⊤)) (Tropic.fork q5 4 (fun h => Scale.R.val (Curve.Bundle.fee a i ⊤))
     fun h => Scale.R.val (Curve.Bundle.vol a))) }) 0 (Tropic.Step.one q5) 11 rfl rfl
   have q21 := @Iff.mp _ (Tropic.Cmp q5 2 (Scale.R.val (Curve.Bundle.vol a)) (Tropic.Step.one q5)) (@RTrop.grow G 2 (Curve.Bundle.vol a) 1) (vol hf)
   have q24 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q6) fun h => q6 - (Scale.R.val (Curve.Bundle.vol a) - Scale.R.val
                                         (Curve.Bundle.fee a i ⊤)))) (Tropic.fork q5 3 (fun h => Scale.R.val (Curve.Bundle.vol a) - Scale.R.val (Curve.Bundle.fee a i ⊤)) (Tropic.fork q5 4 (fun h => Scale.R.val (Curve.Bundle.fee a i ⊤))
     fun h => Scale.R.val (Curve.Bundle.vol a))) }) 1 q6 11 rfl rfl
   have q25 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q6) fun h => q6 - (Scale.R.val (Curve.Bundle.vol a) - Scale.R.val
                                      (Curve.Bundle.fee a i ⊤)))) (Tropic.fork q5 3 (fun h => Scale.R.val (Curve.Bundle.vol a) - Scale.R.val (Curve.Bundle.fee a i ⊤)) (Tropic.fork q5 4 (fun h => Scale.R.val (Curve.Bundle.fee a i ⊤))
     fun h => Scale.R.val (Curve.Bundle.vol a))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
   have q31 := @ShortShrink.fee_bound _ _ _ _ _ _ _ _ _ qi2 wt _ V W _ _ _ _ _ _ h (@Curve.Graded.toSound _ _ _ _ _ _ _ qi4) qi5 P (dim hf)
   have q32 := @Iff.mp _ (Tropic.Cmp q5 2 (Scale.R.val (Curve.Bundle.fee a i ⊤)) (Tropic.Step.one q5)) (@RTrop.grow G 2 (Curve.Bundle.fee a i ⊤) 1) q31
   have q37 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q6) fun h => q6 - (Scale.R.val (Curve.Bundle.vol a) - Scale.R.val
                                         (Curve.Bundle.fee a i ⊤)))) (Tropic.fork q5 3 (fun h => Scale.R.val (Curve.Bundle.vol a) - Scale.R.val (Curve.Bundle.fee a i ⊤)) (Tropic.fork q5 4 (fun h => Scale.R.val (Curve.Bundle.fee a i ⊤))
     fun h => Scale.R.val (Curve.Bundle.vol a))) }) 2 (q6 - (Scale.R.val (Curve.Bundle.vol a) - Scale.R.val (Curve.Bundle.fee a i ⊤))) 11 rfl rfl
   have q44 := fun (q1 : ¬Grow 2 (Curve.Bundle.vol a₀) 1) => have q7 := (fun (q3 : Tropic.Cmp q5 2 q6 (Tropic.Step.one q5)) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q3) :); have q27 := (fun (q18 : Tropic.Cmp q5 q11 q6 (Scale.R.val
     (Curve.Bundle.vol a))) => have q19 := (Tropic.Step.cmp_link _ _ _ _ q18 (Tropic.Step.cmp_z _ _ _ _ q7) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ q20 q21 q19 (Tropic.Mag.rootMark q5 2) :);
     have q23 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) _ _ q15 q18 (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q5 2) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ q24 q7
     (Tropic.Step.cmp_z _ _ _ _ q9) _ (Tropic.Mag.plus _ _ _ _ q22 _ q23) q25 :); (Tropic.Mag.finish _ _ q26 :) :); have q28 := (Tropic.Lin.plus q5
     ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q6) fun h => q6 - (Scale.R.val (Curve.Bundle.vol a) - Scale.R.val (Curve.Bundle.fee a i ⊤)))) (Tropic.fork q5 3
     (fun h => Scale.R.val (Curve.Bundle.vol a) - Scale.R.val (Curve.Bundle.fee a i ⊤)) (Tropic.fork q5 4 (fun h => Scale.R.val (Curve.Bundle.fee a i ⊤)) fun h => Scale.R.val (Curve.Bundle.vol a))) }) false q6 (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) (Tropic.Lin.ofZero _ _ false q6 _ q17) (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q15 q27) :);
     have q36 := (fun (q29 : Tropic.Cmp q5 q11 q6 (Scale.R.val (Curve.Bundle.fee a i ⊤))) => have q30 := (Tropic.Step.cmp_link _ _ _ _ q29 (Tropic.Step.cmp_z _ _ _ _ q7) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q20 q32 q30
     (Tropic.Mag.rootMark q5 2) :); have q34 := (Tropic.Mag.plus _ _ _ _ q33 _ (@Tropic.Mag.weak q5 _ _ q11 q6 _ q24 _ _ q14 q29 (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q5 2)) :);
     have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ q24 q7 (Tropic.Step.cmp_z _ _ _ _ q9) _ q34 (@Tropic.checked q5 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q35 :) :); have q40 := (fun (q10 : ¬Tropic.Cmp q5 q11 q6 (q6 - (Scale.R.val
     (Curve.Bundle.vol a) - Scale.R.val (Curve.Bundle.fee a i ⊤)))) => have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q14 q36) (Tropic.Pack.spot
     (Nat.pow 11 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q37 q10) :); (Tropic.Lin.finish q5
     ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q6) fun h => q6 - (Scale.R.val (Curve.Bundle.vol a) - Scale.R.val (Curve.Bundle.fee a i ⊤)))) (Tropic.fork q5 3
     (fun h => Scale.R.val (Curve.Bundle.vol a) - Scale.R.val (Curve.Bundle.fee a i ⊤)) (Tropic.fork q5 4 (fun h => Scale.R.val (Curve.Bundle.fee a i ⊤)) fun h => Scale.R.val (Curve.Bundle.vol a))) }) false q6 false (Tropic.Pack.spot
     (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) (Tropic.Pack.spot
     (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q38) 0 (@Tropic.checked q5 _ _ 11 rfl rfl)
     (Tropic.Step.cmp_z _ _ _ _ q7) :) :); have q41 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) (Tropic.Step.cmp_z _ _ _ _ q7) :); have q42 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.strong _ _ 2 _ _ _ q37 _ _ q20 q9 q41) _ (@Tropic.Mag.weak q5 _ _ q11 q6 _ q24 _ _ q37 (Classical.byContradiction q40) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q5 2)) :);
     have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q7 (Tropic.Step.cmp_z _ _ _ _ q9) _ q42 (@Tropic.checked q5 _ _ 11 rfl rfl) :);
     (Tropic.Mag.finish _ _ q43 :)
   exact Classical.byContradiction q44)

end OAI.NumberTheory.ShaFiniteness.RC
