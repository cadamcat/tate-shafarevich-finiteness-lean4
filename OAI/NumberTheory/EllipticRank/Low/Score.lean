-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Amounts
public import OAI.NumberTheory.RankCircuits.NSA.ResidueLaw

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

namespace Tune
variable {G L : Scale} {t : Tune G L} {X Y : G.R} {x y : L.R}

def Fits (t : Tune G L) (X : G.R) := L.Mod (X / t.unit).val

def score (t : Tune G L) (X : G.R) : L.R := L.res (X / t.unit).val

theorem Fits.span (h : t.Fits X) : t.Span X (t.score X) :=
  Scale.res_approx h

theorem Span.fits (h : t.Span X x) : t.Fits X := by
  unfold Span Fits at *
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Scale.R.val t.unit
   have q6 := Tropic.Step.inv_good q4 q5 (Tropic.Op.inv q4 q5) rfl true true
   have q7 := Tropic.Step.inv_good q4 q5 (Tropic.Op.inv q4 q5) rfl false false
   have q10 := fun (q2 : Tropic.Good q4 false false q5) => have q8 := (Iff.mp q6 (Tropic.Step.of_zero _ _ true (Iff.mpr q7 q2)) :);
     (@Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (Iff.mp (@RTrop.lt G 0 t.unit) (@pos G L t)) q8 :)
   let q11 := Tropic.Step.one q4
   have q12 := Tropic.Step.cmp_link q4 (Scale.v G) q5 q11 (@Scale.R.mod G t.unit) q10
   let q14 := Tropic.Step.two q4
   let q15 := Scale.R.val X / q5
   have q16 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q11) fun h => q15) (Tropic.fork q4 2 (fun h => Scale.R.val (X / t.unit) - Scale.R.val x) fun h => Scale.R.val x) }) 2 (Scale.R.val
     (X / t.unit) - Scale.R.val x) 7 rfl rfl
   have q17 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q11) fun h => q15) (Tropic.fork q4 2 (fun h => Scale.R.val (X / t.unit) - Scale.R.val x) fun h => Scale.R.val x) }) 3
     (Scale.R.val x) 7 rfl rfl
   have q18 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q11) fun h => q15) (Tropic.fork q4 2 (fun h => Scale.R.val (X / t.unit) - Scale.R.val x) fun h => Scale.R.val x) }) 1 q15 7 rfl rfl
   have q19 := Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q18 (Tropic.Op.subRow q4 q15 (Scale.R.val x))
   have q20 := Tropic.Lin.ofZero _ _ false q15 _ (Tropic.Lin.rzNeg _ _ _ q19)
   have q29 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q11) fun h => q15) (Tropic.fork q4 2 (fun h => Scale.R.val (X / t.unit) - Scale.R.val x) fun h => Scale.R.val x) }) 0 q11 7 rfl rfl
   have q30 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v L) q11 (Scale.R.val (X / t.unit) - Scale.R.val x)) (@Iff.refl _) h
   have q33 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q11) fun h => q15) (Tropic.fork q4 2 (fun h => Scale.R.val (X / t.unit) - Scale.R.val x) fun h => Scale.R.val x) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q35 := fun (q1 : ¬Scale.Mod L (Scale.R.val (X / t.unit))) => have q24 := (fun (q21 : Tropic.Cmp q4 q14 q15 (Scale.R.val x)) => have q22 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q17 q11 _
     (@Tropic.spot_intro q4 _ 0 q11 7 rfl rfl) (@Scale.R.mod L x) (@Tropic.Step.cmp_link q4 q14 q15 _ q21 (@Tropic.Step.cmp_z q4 _ q15 q11 q1)) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q14 q15 _ q18 _ _ q17 q21
     (@Tropic.Step.cmp_z q4 _ q15 q11 q1) (@Tropic.Mag.twoMark q4 _)) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q11 7 rfl rfl) _ _ q18 q1 q12 _ q22 (@Tropic.checked q4 _ _ 7 rfl rfl) :);
     (Tropic.Mag.finish _ _ q23 :) :); have q27 := (fun (q13 : ¬Tropic.Cmp q4 q14 q15 (Scale.R.val (X / t.unit) - Scale.R.val x)) => have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3))
     (Tropic.Lin.ofSmall _ _ false _ false _ _ q17 q24) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q16 q13) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q4 _ 1 q15 7 rfl rfl) _
     (Tropic.Lin.plus _ _ _ _ _ q20 _ q25) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q4 (Scale.v L) q15 q11 q1) :) :); have q28 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) (Tropic.Step.cmp_z q4
     (Scale.v L) q15 q11 q1) :); have q31 := (Tropic.Mag.strong _ _ (Scale.v L) _ _ _ q16 _ _ q29 q30 q28 :); have q32 := (Tropic.Mag.plus _ _ _ _ q31 _ (@Tropic.Mag.weak q4 _ _ q14 q15 _ q18 _ _ q16 (Classical.byContradiction q27)
     (Tropic.Step.cmp_z q4 (Scale.v L) q15 q11 q1) (@Tropic.Mag.twoMark q4 _)) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q18 q1 q12 _ q32 q33 :); (Tropic.Mag.finish _ _ q34 :)
   exact Classical.byContradiction q35)

theorem Span.score (h : t.Span X x) : t.score X = x :=
  Scale.res_eq h

theorem Fits.of_le (h : t.Fits X) (p : 0 ≤ Y) (e : Y ≤ X) : t.Fits Y := by
  unfold Fits at *
  have : Y / t.unit ≤ X / t.unit := by gcongr; exact t.pos.le
  have : 0 ≤ Y / t.unit := div_nonneg p t.pos.le
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Scale.R.val t.unit
   let q6 := Tropic.Op.inv q4 q5
   have q10 := fun (q2 : Tropic.Good q4 false false q5) => have q7 := (Iff.mpr (Tropic.Step.inv_good q4 q5 q6 rfl false false) q2 :); have q8 := (Iff.mp (Tropic.Step.inv_good q4 q5 q6 rfl true true) (Tropic.Step.of_zero _ _ true q7) :);
     (@Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (Iff.mp (@RTrop.lt G 0 t.unit) (@pos G L t)) q8 :)
   let q11 := Tropic.Step.one q4
   have q12 := Tropic.Step.cmp_link q4 (Scale.v G) q5 q11 (@Scale.R.mod G t.unit) q10
   let q14 := Scale.R.val Y / q5
   have q15 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q11) (Tropic.fork q4 1 (fun h => q14) fun h => Scale.R.val Y)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q6) fun h => Scale.R.val X)
     (Tropic.fork q4 5 (fun h => Scale.R.val X / q5) fun h => Tropic.Op.sub q4 (Scale.R.val Y) (Scale.R.val X))) }) 6 (Tropic.Op.sub q4 (Scale.R.val Y) (Scale.R.val X)) 13 rfl rfl
   have q16 := Tropic.Op.leSub q4 (Scale.R.val Y) (Scale.R.val X)
   have q17 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Scale.R.val Y) (Scale.R.val X))) q16 (Iff.mp (@RTrop.le G Y X) e)
   have q18 := Tropic.Lin.ofGood _ _ _ (Scale.R.val Y) _ _ _ q15 q17
   have q19 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q11) (Tropic.fork q4 1 (fun h => q14) fun h => Scale.R.val Y)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q6) fun h => Scale.R.val X)
     (Tropic.fork q4 5 (fun h => Scale.R.val X / q5) fun h => Tropic.Op.sub q4 (Scale.R.val Y) (Scale.R.val X))) }) 4 (Scale.R.val X) 13 rfl rfl
   have q23 := @Iff.mp _ (Tropic.Good q4 true false (Scale.R.val Y)) (@RTrop.le G 0 Y) p
   have q35 := fun (q33 : Tropic.Good q4 false false q6) => @Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (Iff.mp (@RTrop.lt G 0 t.unit)
     (@pos G L t)) (@Iff.mp _ _ (Tropic.Step.inv_good q4 q5 q6 rfl true true) (@Tropic.Step.of_zero q4 q6 _ q33))
   have q37 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q11) (Tropic.fork q4 1 (fun h => q14) fun h => Scale.R.val Y)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q6) fun h => Scale.R.val X)
     (Tropic.fork q4 5 (fun h => Scale.R.val X / q5) fun h => Tropic.Op.sub q4 (Scale.R.val Y) (Scale.R.val X))) }) 3 q6 13 rfl rfl
   have q38 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q11) (Tropic.fork q4 1 (fun h => q14) fun h => Scale.R.val Y)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q6) fun h => Scale.R.val X)
     (Tropic.fork q4 5 (fun h => Scale.R.val X / q5) fun h => Tropic.Op.sub q4 (Scale.R.val Y) (Scale.R.val X))) }) 5 (Scale.R.val X / q5) 13 rfl rfl
   have q43 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q11) (Tropic.fork q4 1 (fun h => q14) fun h => Scale.R.val Y)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q6) fun h => Scale.R.val X)
     (Tropic.fork q4 5 (fun h => Scale.R.val X / q5) fun h => Tropic.Op.sub q4 (Scale.R.val Y) (Scale.R.val X))) }) 0 q11 13 rfl rfl
   have q44 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q11) (Tropic.fork q4 1 (fun h => q14) fun h => Scale.R.val Y)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q6) fun h => Scale.R.val X)
     (Tropic.fork q4 5 (fun h => Scale.R.val X / q5) fun h => Tropic.Op.sub q4 (Scale.R.val Y) (Scale.R.val X))) }) 1 q14 13 rfl rfl
   have q45 := Tropic.checked q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q11) (Tropic.fork q4 1 (fun h => q14) fun h => Scale.R.val Y)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q6) fun h => Scale.R.val X)
     (Tropic.fork q4 5 (fun h => Scale.R.val X / q5) fun h => Tropic.Op.sub q4 (Scale.R.val Y) (Scale.R.val X))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
   have q47 := fun (q1 : ¬Scale.Mod L (Scale.R.val (Y / t.unit))) => have q25 := (fun (q22 : Tropic.Good q4 true true (Scale.R.val Y)) => have q24 := (Tropic.Step.prod_left q4 (Scale.R.val Y) q6 q14 (Tropic.Op.divRow q4 (Scale.R.val Y) q5)
     (Tropic.Step.sign_zero _ _ q23 q22) :); (Tropic.Step.cmp_z q4 (Scale.v L) q14 q11 q1 q24 :) :); have q27 := (fun (q13 : ¬Tropic.Promo q4 true (Scale.R.val Y) (Scale.R.val X)) => have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q19 q13) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q18 :); have q21 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ _ _
     (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 6 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 2 _ 13 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ q20 :); (Tropic.Lin.finish q4
     ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q11) (Tropic.fork q4 1 (fun h => q14) fun h => Scale.R.val Y)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q6) fun h => Scale.R.val X) (Tropic.fork q4 5 (fun h =>
     Scale.R.val X / q5) fun h => Tropic.Op.sub q4 (Scale.R.val Y) (Scale.R.val X))) }) true (Scale.R.val Y) true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q4 _ 2 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 6))))) q21 0 (@Tropic.checked q4 _ _ 13 rfl rfl) q25 :) :); have q28 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27) :); have q31 := (fun (q29 : Tropic.Good q4 false false
     (Scale.R.val Y)) => have q30 := (Tropic.Step.prod_left q4 (Scale.R.val Y) q6 q14 (Tropic.Op.divRow q4 (Scale.R.val Y) q5) q29 :); (Tropic.Step.cmp_z q4 (Scale.v L) q14 q11 q1 q30 :) :); have q32 := (Tropic.Step.cmp_link _
     (Tropic.Step.two q4) _ _ q28 q31 :); have q36 := (Tropic.Step.prod_nz _ (Scale.R.val X) _ (Scale.R.val X / q5) (Tropic.Op.divRow q4 (Scale.R.val X) q5) q32 q35 :); have q39 := (Tropic.Mag.ofMul _ _ _ _ q19 _ _ q37 _ _ q38
     (Tropic.Op.divRow q4 (Scale.R.val X) q5) q36 :); have q40 := (Tropic.Mag.ofUnit _ _ (Scale.v L) _ (Tropic.Mag.negUnit _ _ _ q39) :); have q41 := (Tropic.Mag.ofUnit _ _ (Scale.v L) _ (@Tropic.Mag.ofMul q4 _ _ _
     (@Tropic.spot_intro q4 _ 2 _ 13 rfl rfl) q6 _ q37 q14 _ (@Tropic.spot_intro q4 _ 1 q14 13 rfl rfl) (Tropic.Op.divRow q4 (Scale.R.val Y) q5) (@Tropic.Step.cmp_z q4 _ q14 q11 q1)) :); have q42 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q41 _ q40) _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q38 q11 _ (@Tropic.spot_intro q4 _ 0 q11 13 rfl rfl) h q36 (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ _ _ _
     (@Tropic.spot_intro q4 _ 2 _ 13 rfl rfl) _ _ q19 q28 q31 (@Tropic.Mag.twoMark q4 _))) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ q43 _ _ q44 q1 q12 _ q42 q45 :); (Tropic.Mag.finish _ _ q46 :)
   exact Classical.byContradiction q47)

theorem legal_score {P : Probe} {X : P → G.R} (h : Legal X) (k : ∀ p, t.Fits (X p)) :
    Legal (fun p => t.score (X p)) := by
  obtain ⟨g,hg⟩ := (show Legal (fun p => X p / t.unit) from by exact fun I => plot_fun fun J r x a => Plot.app (Scale.legal_div_const t.unit J) (Plot.app (h J) ‹Plot x›)).approxRes
  refine legal_of_approx (fun p => g p) (by exact fun I => plot_fun fun J r x a => Plot.app (legal_ieval_const g J) ‹Plot x›) (fun p => ?_)
  have hp := (k p).span
  unfold Span at hp
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := ieval g p - Scale.R.val (score t (X p))
   let q7 := Scale.R.val (X p / t.unit)
   let q8 := Scale.R.val t.unit
   have q9 := Tropic.Op.subRow q4 (ieval g p) (Scale.R.val (X p) / q8)
   let q10 := Tropic.Step.one q4
   let q11 := Tropic.Step.cost q4 (Scale.v L)
   have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q13 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7 - Scale.R.val (score t (X p))) fun h => q10) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => Scale.R.val
                                      (score t (X p))) fun h => ieval g p))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => ieval g p - q7) (Tropic.fork q4 6 (fun h => Scale.R.val (X p) / q8) fun h => q11)) (Tropic.fork q4 8 (fun h =>
     Scale.v L) (Tropic.fork q4 9 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v L)))) }
   have q14 := Tropic.spot_intro q4 q13 5 (ieval g p - q7) 13 rfl rfl
   have q15 := Tropic.spot_intro q4 q13 6 (Scale.R.val (X p) / q8) 13 rfl rfl
   have q16 := Tropic.spot_intro q4 q13 4 (ieval g p) 13 rfl rfl
   have q17 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ q16 q9)
   have q18 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 3 _ 13 rfl rfl) _ _ q15 (@Tropic.Op.subRow q4 _ _))
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ q6 _ (@Tropic.spot_intro q4 _ 2 q6 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 13 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _
     (Tropic.Lin.rzPlus _ _ _ q17 _ q18)
   have q21 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q10 (ieval g p - q7)) (@Iff.refl _) (hg p)
   have q25 := Tropic.Step.inv_good q4 q8 (Tropic.Op.inv q4 q8) rfl true true
   have q26 := Tropic.Step.inv_good q4 q8 (Tropic.Op.inv q4 q8) rfl false false
   have q29 := fun (q24 : Tropic.Good q4 false false q8) => have q27 := (Iff.mp q25 (Tropic.Step.of_zero _ _ true (Iff.mpr q26 q24)) :);
     (@Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q8) (¬Tropic.Good q4 true true q8) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q8) (Iff.mp (@RTrop.lt G 0 t.unit) (@pos G L t)) q27 :)
   have q30 := Tropic.Step.cmp_link q4 (Scale.v G) q8 q10 (@Scale.R.mod G t.unit) q29
   have q32 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q13 1 q10 13 rfl rfl)
   have q33 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q32)
   have q34 := Tropic.spot_intro q4 q13 8 (Scale.v L) 13 rfl rfl
   have q38 := fun (q36 : Tropic.Good q4 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q36)
   have q47 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzPlus q4 q13 _ (@Tropic.Lin.rscale q4 q13 _ _ (@Tropic.spot_intro q4 q13 9 _ 13 rfl rfl) q10 _ (Tropic.spot_intro q4 q13 1 q10 13 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _
     (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 10 _ 13 rfl rfl) _ _ q34 _ _ (@Tropic.spot_intro q4 q13 9 _ 13 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
   have q48 := Tropic.spot_intro q4 q13 10 (Tropic.Op.sub q4 2 (Scale.v L)) 13 rfl rfl
   have q49 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v L))) (Tropic.Op.leSub q4 2 (Scale.v L)) (Scale.two_le L)
   have q52 := fun (q46 : ¬Tropic.Promo q4 true q10 (Scale.v L)) => have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q34 q46) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 10))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q48 q49) :); (Tropic.Lin.finish q4 q13 true q10 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q4 q13 1 q10 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 2)))
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9)))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q50) 1
                                                                          (@Tropic.checked q4 q13 _ 13 rfl rfl) (Tropic.Step.pos_one q4) :)
   have q53 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52)
   have q54 := Tropic.Mag.weak _ _ _ _ _ _ q34 _ _ (Tropic.spot_intro q4 q13 1 q10 13 rfl rfl) (@le G L t) (Tropic.Step.cmp_link _ q5 _ _ q53 q30) (Tropic.Mag.rootMark q4 (Scale.v G))
   have q67 := Tropic.spot_intro q4 q13 0 (q7 - Scale.R.val (score t (X p))) 13 rfl rfl
   have q68 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v L) q10 (q7 - Scale.R.val (score t (X p)))) (@Iff.refl _) hp
   have q71 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
   have q73 := fun (q1 : ¬AlmostEq (Scale.v L) (ieval g p) (Scale.R.val (score t (X p)))) => have q23 := (fun (q22 : ¬Tropic.Cmp q4 (Scale.v L) q10 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q22) :); have q31 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q23) q30 :); have q60 := (fun (q20 : Tropic.Cmp q4 q5 q6 (ieval g p - q7)) => have q44 := (fun (q35 : Tropic.Cmp q4 q5 q11 q10) => have q39 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q13 7 q11 13 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q10 13 rfl rfl) q35 q38 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q40 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q13 7 q11 13 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q33 _ q39) (@Tropic.checked q4 q13 _ 13 rfl rfl) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 q10 13 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 q6 13 rfl rfl)
     (Classical.byContradiction q23) q30 q40 :); have q42 := (Tropic.Mag.plus _ _ _ _ q41 _ (@Tropic.Mag.weak q4 q13 _ q5 q6 _ (Tropic.spot_intro q4 q13 2 q6 13 rfl rfl) _ _ q14 q20 q31 (Tropic.Mag.twoMark q4 (Scale.v G))) :);
     have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (Tropic.spot_intro q4 q13 1 q10 13 rfl rfl) q21 (Tropic.Step.cmp_link _ _ _ _ q20 q31) _ q42 (@Tropic.checked q4 q13 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q43 :) :);
     have q45 := (Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q13 7 q11 13 rfl rfl) _ _ q34 (Tropic.Step.cost_ub _ _ q44) q38 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q55 := (Tropic.Mag.plus _ _ _ _ q33 _
     (Tropic.Mag.plus _ _ _ _ q45 _ q54) :); have q56 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q13 7 q11 13 rfl rfl) _ q55 (@Tropic.checked q4 q13 _ 13 rfl rfl) :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q13 1 q10 13 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 q6 13 rfl rfl) (Classical.byContradiction q23) q30 q56 :); have q58 := (Tropic.Mag.plus _ _ _ _ q57 _ (@Tropic.Mag.weak q4 q13 _ q5 q6 _
     (Tropic.spot_intro q4 q13 2 q6 13 rfl rfl) _ _ q14 q20 q31 (Tropic.Mag.twoMark q4 (Scale.v G))) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (Tropic.spot_intro q4 q13 1 q10 13 rfl rfl) q21
     (Tropic.Step.cmp_link _ _ _ _ q20 q31) _ q58 (@Tropic.checked q4 q13 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :) :); have q65 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 (q7 - Scale.R.val (score t (X p)))) =>
     have q61 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q4 q13 0 _ 13 rfl rfl) q2 :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q14 q60)
     (Tropic.Pack.spot (Nat.pow 13 0)) q61 :); have q63 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q6 _ q19) _ q62 :); (Tropic.Lin.finish q4 q13 false q6 false (Tropic.Pack.spot (Nat.pow 13 2))
     (@Tropic.spot_intro q4 _ 2 q6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot
     (Nat.pow 13 0)))) q63 0 (@Tropic.checked q4 q13 _ 13 rfl rfl) q31 :) :); have q66 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q65) q31 :); have q69 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q13 1 q10 13 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 q6 13 rfl rfl) (Classical.byContradiction q23) q30 (Tropic.Mag.rootMark q4 (Scale.v L)) :); have q70 := (Tropic.Mag.plus _ _ _ _ q69 _
     (@Tropic.Mag.weak q4 q13 _ q5 q6 _ (Tropic.spot_intro q4 q13 2 q6 13 rfl rfl) _ _ q67 (Classical.byContradiction q65) q31 (@Tropic.Mag.twoMark q4 _)) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ q67 _ _
     (Tropic.spot_intro q4 q13 1 q10 13 rfl rfl) q68 q66 _ q70 q71 :); (Tropic.Mag.finish _ _ q72 :)
   exact Classical.byContradiction q73)

abbrev zoom (t : Tune G L) (s : Obs L) : Obs G where
  q := s.q
  le := s.le.trans t.le
  unit := G.res s.unit.val * t.unit
  pos := mul_pos (by (set_option backward.isDefEq.respectTransparency false in
                      let q2 := Scale.R.val s.unit
                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                      let q6 := Tropic.Step.one q5
                      have q9 := fun (q7 : Tropic.Good q5 false false q2) => @Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val L 0) q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (Iff.mp
                        (@RTrop.lt L 0 s.unit) (@Obs.pos L s)) (Tropic.Step.of_zero q5 q2 true q7)
                      have q10 := Tropic.Step.cmp_link q5 (Scale.v L) q2 q6 (@Scale.R.mod L s.unit) q9
                      let q11 := Tropic.Step.cost q5 (Scale.v L)
                      let q12 := Scale.R.val (Scale.res G q2)
                      let q13 := q2 - q12
                      let q14 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val L 0) q2
                      have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q16 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q12
                      let q17 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q11) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v L) (Tropic.fork q5 3 (fun h => q13) fun h =>
                                                         q14))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q2) (Tropic.fork q5 6 (fun h => 2) fun h => Tropic.Op.sub q5 2 (Scale.v L))) (Tropic.fork q5 8 (fun h => Tropic.Step.zero q5)
                        (Tropic.fork q5 9 (fun h => q16) fun h => q12))) }
                      have q18 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl)
                      have q19 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q18)
                      have q20 := Tropic.spot_intro q5 q17 2 (Scale.v L) 11 rfl rfl
                      have q22 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q17 _ (@Tropic.Lin.rscale q5 q17 _ _ (@Tropic.spot_intro q5 q17 6 _ 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) 1 2
                        (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 7 _ 11 rfl rfl) _ _ q20 _ _ (@Tropic.spot_intro q5 q17 6 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                      have q23 := Tropic.spot_intro q5 q17 7 (Tropic.Op.sub q5 2 (Scale.v L)) 11 rfl rfl
                      have q24 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v L))) (Tropic.Op.leSub q5 2 (Scale.v L)) (Scale.two_le L)
                      have q27 := fun (q21 : ¬Tropic.Promo q5 true q6 (Scale.v L)) => have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q20 q21) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q23 q24) :); (Tropic.Lin.finish q5 q17 true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                             (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot
                                                                                                             (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                             (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q25) 1
                                                                                                             (@Tropic.checked q5 q17 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
                      have q28 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27)
                      let q29 := Tropic.Step.two q5
                      have q30 := Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) (@le G L t) (Tropic.Step.cmp_link _ q29 _ _ q28 q10) (Tropic.Mag.rootMark q5 (Scale.v G))
                      have q34 := fun (q32 : Tropic.Good q5 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q32)
                      have q45 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q39 := (fun (q31 : Tropic.Cmp q5 q29 q11 q6) => have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 0 q11 11 rfl rfl) _ _
                        (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) q31 q34 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q36 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q17 0 q11 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q19 _ q35)
                        (@Tropic.checked q5 q17 _ 11 rfl rfl) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 5 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) (@Scale.R.mod L s.unit) q9 q36 :);
                        have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q17 5 q2 11 rfl rfl) q3 q10 _ q37 (@Tropic.checked q5 q17 _ 11 rfl rfl) :);
                        (Tropic.Mag.finish _ _ q38 :) :); have q40 := (Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q5 q17 0 q11 11 rfl rfl) _ _ q20 (Tropic.Step.cost_ub _ _ q39) q34 (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                        have q41 := (Tropic.Mag.plus _ _ _ _ q19 _ (Tropic.Mag.plus _ _ _ _ q30 _ q40) :); have q42 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 11 rfl rfl) _ q41 (@Tropic.checked q5 q17 _ 11 rfl rfl) :);
                        have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 5 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) (@Scale.R.mod L s.unit) q9 q42 :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _
                        (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 q2 11 rfl rfl) q3 q10 _ q43 (@Tropic.checked q5 q17 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q44 :)
                      have q46 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q45)
                      have q47 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q13) (@Iff.refl _) q46
                      have q49 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q17 3 q13 11 rfl rfl) _ _ (Tropic.spot_intro q5 q17 10 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q17 5 q2 11 rfl rfl) (Tropic.Op.subRow q5 q2 q12)
                      have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 q16 _ (@Tropic.spot_intro q5 q17 9 q16 11 rfl rfl) q12 _ (@Tropic.spot_intro q5 q17 10 q12 11 rfl rfl) _ _
                        (@Tropic.spot_intro q5 q17 8 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q12))) _ q49
                      have q51 := Tropic.spot_intro q5 q17 8 (Tropic.Step.zero q5) 11 rfl rfl
                      have q52 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
                      have q53 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q50) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q51 q52)
                      have q56 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
                      have q74 := Iff.refl (@Not (@Eq (Obj.El (fixed ℝ)) (@Scale.R.val L 0) q2))
                      have q78 := fun (q75 : @Eq (Obj.El (fixed ℝ)) (@Scale.R.val L 0) q2) => have q76 := (Tropic.Step.of_zero q5 q2 true (@Iff.mp _ _ (@Tropic.Op.eqZero q5 q2) q75) :);
                        (@Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val L 0) q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (Iff.mp (@RTrop.lt L 0 s.unit) (@Obs.pos L s)) q76 :)
                      have q79 := Tropic.Op.impApp _ _ (@Scale.R.gap L 0 s.unit) (Iff.mpr q74 q78)
                      have q81 := fun (q73 : ¬Tropic.Cmp q5 (Scale.v L) q6 q14) => @Iff.mp _ (¬¬Grow (Scale.v L) 1 q14) (@Iff.refl _) q79 (@Iff.mpr _ _ (@Iff.refl _) q73)
                      have q90 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 q14 _ (Tropic.spot_intro q5 q17 4 q14 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q17 5 q2 11 rfl rfl) _ _ q51
                        (@Tropic.Op.subRow q5 _ q2)))
                      have q94 := fun (q89 : ¬Tropic.Promo q5 false q2 q14) => have q91 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q17 4 q14 11 rfl rfl) q89 :); have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q51 q52) (Tropic.Pack.spot (Nat.pow 11 4)) q91 :);
                        (Tropic.Lin.finish q5 q17 true q2 true (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro q5 q17 5 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.spot (Nat.pow 11 4))))
                           (Tropic.Lin.plus _ _ _ _ _ q90 _ q92) 0 (@Tropic.checked q5 q17 _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (Iff.mp (@RTrop.lt L 0 s.unit) (@Obs.pos L s))) :)
                      have q95 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q94)
                      have q97 := fun (q85 : ¬Tropic.Cmp q5 q29 q14 q2) => have q86 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q17 5 q2 11 rfl rfl) q85 :); have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                        (Nat.pow 11 8)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q51 q56) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q86 :); have q88 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q17 _ q14 _
                        (@Tropic.Lin.radd q5 q17 q14 _ (Tropic.spot_intro q5 q17 4 q14 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q17 5 q2 11 rfl rfl) _ _ q51 (@Tropic.Op.subRow q5 _ q2))) _ q87 :);
                        (Tropic.Lin.finish q5 q17 true q14 false (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q5 q17 4 q14 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4))
                           (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) q88 0
                           (@Tropic.checked q5 q17 _ 11 rfl rfl) q95 :)
                      have q98 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) q10
                      have q99 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 4 q14 11 rfl rfl) _ _ (Tropic.spot_intro q5 q17 5 q2 11 rfl rfl) (Classical.byContradiction q97) q98 (Tropic.Mag.twoMark q5 (Scale.v G))
                      have q108 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))))) 11 rfl rfl
                      have q110 := fun (q1 : ¬0 < Scale.res G q2) => have q59 := (fun (q57 : ¬Tropic.Good q5 true true q12) => q1 (@Iff.mpr _ _ (@RTrop.lt G _ _) (@Iff.mpr _ _ (@Tropic.Op.ltNot q5 _ q12) q57)) :);
                        have q60 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q5 q17 10 q12 11 rfl rfl) (Classical.byContradiction q59) :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 8))
                        (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q51 q56) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q17 _ q16 _ (@Tropic.Lin.radd q5 q17 q16 _
                        (Tropic.spot_intro q5 q17 9 q16 11 rfl rfl) q12 _ (Tropic.spot_intro q5 q17 10 q12 11 rfl rfl) _ _ q51 (@Tropic.Op.subRow q5 _ q12))) _ q61 :); have q64 := (fun (q55 : ¬Tropic.Good q5 true false q16) =>
                        Tropic.Lin.finish q5 q17 true q16 false (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.spot_intro q5 q17 9 q16 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9))
                        (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))) q62 0
                        (@Tropic.checked q5 q17 _ 11 rfl rfl) q55 :); have q66 := (fun (q54 : Tropic.Promo q5 false q2 q16) => Tropic.Step.promo_sign _ _ _ _ q54 (Classical.byContradiction q64) :);
                        have q67 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q17 9 q16 11 rfl rfl) q66 :); have q71 := (fun (q48 : ¬Tropic.Promo q5 true q2 q13) => have q68 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                        (Tropic.spot_intro q5 q17 3 q13 11 rfl rfl) q48 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 9)) q67 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q68 :);
                        (Tropic.Lin.finish q5 q17 true q2 true (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro q5 q17 5 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                        (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q69) 0 (@Tropic.checked q5 q17 _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (Iff.mp (@RTrop.lt L 0 s.unit)
                        (@Obs.pos L s))) :) :); have q72 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q71) :); have q84 := (Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q5 q17 5 q2 11 rfl rfl) _ _
                        (Tropic.spot_intro q5 q17 3 q13 11 rfl rfl) q72 q9 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q102 := (fun (q82 : Tropic.Cmp q5 q29 q11 q6) => have q83 := (Tropic.Mag.weak _ _ _ _ _ _
                        (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q17 4 q14 11 rfl rfl) (Classical.byContradiction q81) q10 (@Tropic.Mag.forceMark q5 q17 _ _ _ (Tropic.spot_intro q5 q17 0 q11 11 rfl rfl) _
                        (@Tropic.Mag.plus q5 q17 _ _ q19 _ (@Tropic.Mag.weak q5 q17 _ q29 q11 _ (Tropic.spot_intro q5 q17 0 q11 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) q82 q34 (Tropic.Mag.twoMark q5 (Scale.v G))))
                        (@Tropic.checked q5 q17 _ 11 rfl rfl)) :); have q100 := (Tropic.Mag.plus _ _ _ _ q83 _ (Tropic.Mag.plus _ _ _ _ q84 _ q99) :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _
                        (Tropic.spot_intro q5 q17 3 q13 11 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) q47 (Tropic.Step.cmp_link _ q29 _ _ q72 q9) _ q100 (@Tropic.checked q5 q17 _ 11 rfl rfl) :);
                        (Tropic.Mag.finish _ _ q101 :) :); have q103 := (Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q5 q17 0 q11 11 rfl rfl) _ _ q20 (Tropic.Step.cost_ub _ _ q102) q34 (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                        have q104 := (Tropic.Mag.plus _ _ _ _ q19 _ (Tropic.Mag.plus _ _ _ _ q30 _ q103) :); have q105 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q17 0 q11 11 rfl rfl) _ q104
                        (@Tropic.checked q5 q17 _ 11 rfl rfl) :); have q106 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q17 4 q14 11 rfl rfl)
                        (Classical.byContradiction q81) q10 q105 :); have q107 := (Tropic.Mag.plus _ _ _ _ q106 _ (Tropic.Mag.plus _ _ _ _ q84 _ q99) :); have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _
                        (Tropic.spot_intro q5 q17 3 q13 11 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) q47 (Tropic.Step.cmp_link _ q29 _ _ q72 q9) _ q107 q108 :); (Tropic.Mag.finish _ _ q109 :)
                      exact Classical.byContradiction q110)) t.pos

theorem zoom_top_unit : (t.zoom ⊤).unit = t.unit := by
  change G.res (1 : L.R).val * t.unit = _
  simp

theorem Span.vanish (h : t.Span X x) (s : Obs L) :
    (t.zoom s).Vanish X ↔ s.Vanish x := by
  have v : (t.zoom s).Vanish X ↔
      (X / t.unit).val ≺ₐ[s.q.v] (G.res s.unit.val).val := by
    change X.val ≺ₐ[s.q.v] (G.res s.unit.val * t.unit).val ↔ _
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Scale.v s.q
     let q3 := Scale.R.val (Scale.res G (Scale.R.val s.unit) * t.unit)
     let q4 := Scale.R.val (X / t.unit)
     let q5 := Scale.R.val (Scale.res G (Scale.R.val s.unit))
     have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
     let q11 := Scale.R.val t.unit
     let q12 := q5 * q11
     let q18 := Scale.R.val X / q11
     let q21 := Tropic.Op.inv q10 q11
     have q29 := fun (q25 : Tropic.Good q10 false false q11) => have q26 := (Iff.mpr (Tropic.Step.inv_good q10 q11 q21 rfl false false) q25 :); have q27 := (Iff.mp (Tropic.Step.inv_good q10 q11 q21 rfl true true)
       (Tropic.Step.of_zero _ _ true q26) :); (@Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q11) (¬Tropic.Good q10 true true q11) (Tropic.Op.ltNot q10 (Tropic.Step.zero q10) q11) (Iff.mp (@RTrop.lt G 0 t.unit)
                                                 (@pos G L t)) q27 :)
     have q30 := Tropic.spot_intro q10 ({ base := 13, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => Scale.R.val X) (Tropic.fork q10 1 (fun h => q12) fun h => q5)) (Tropic.fork q10 3 (fun h => q11) (Tropic.fork q10 4 (fun h => q21)
       fun h => q18)) }) 2 q5 13 rfl rfl
     have q31 := Tropic.spot_intro q10 ({ base := 13, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => Scale.R.val X) (Tropic.fork q10 1 (fun h => q12) fun h => q5)) (Tropic.fork q10 3 (fun h => q11) (Tropic.fork q10 4 (fun h => q21)
       fun h => q18)) }) 3 q11 13 rfl rfl
     have q32 := Tropic.spot_intro q10 ({ base := 13, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => Scale.R.val X) (Tropic.fork q10 1 (fun h => q12) fun h => q5)) (Tropic.fork q10 3 (fun h => q11) (Tropic.fork q10 4 (fun h => q21)
       fun h => q18)) }) 1 q12 13 rfl rfl
     have q34 := Tropic.Mag.ofUnit _ _ q2 _ (@Tropic.Mag.negUnit q10 _ _ (@Tropic.Mag.ofInv q10 _ q11 _ q31 q21 _ (@Tropic.spot_intro q10 _ 4 q21 13 rfl rfl) rfl q29))
     have q38 := Tropic.spot_intro q10 ({ base := 13, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => Scale.R.val X) (Tropic.fork q10 1 (fun h => q12) fun h => q5)) (Tropic.fork q10 3 (fun h => q11) (Tropic.fork q10 4 (fun h => q21)
       fun h => q18)) }) 0 (Scale.R.val X) 13 rfl rfl
     have q40 := Tropic.checked q10 ({ base := 13, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => Scale.R.val X) (Tropic.fork q10 1 (fun h => q12) fun h => q5)) (Tropic.fork q10 3 (fun h => q11) (Tropic.fork q10 4 (fun h => q21)
       fun h => q18)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
     have q61 := fun (q59 : Tropic.Good q10 false false q21) => @Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q11) (¬Tropic.Good q10 true true q11) (Tropic.Op.ltNot q10 (Tropic.Step.zero q10) q11) (Iff.mp (@RTrop.lt G 0 t.unit)
       (@pos G L t)) (@Iff.mp _ _ (Tropic.Step.inv_good q10 q11 q21 rfl true true) (@Tropic.Step.of_zero q10 q21 _ q59))
     have q66 := Tropic.spot_intro q10 ({ base := 13, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => Scale.R.val X) (Tropic.fork q10 1 (fun h => q12) fun h => q5)) (Tropic.fork q10 3 (fun h => q11) (Tropic.fork q10 4 (fun h => q21)
       fun h => q18)) }) 5 q18 13 rfl rfl
     have q67 := Tropic.checked q10 ({ base := 13, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => Scale.R.val X) (Tropic.fork q10 1 (fun h => q12) fun h => q5)) (Tropic.fork q10 3 (fun h => q11) (Tropic.fork q10 4 (fun h => q21)
       fun h => q18)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 4)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))))))) 13 rfl rfl
     have q78 := fun (q1 : ¬(Much q2 (Scale.R.val X) q3 ↔ Much q2 q4 q5)) => have q69 := (fun (q13 : ¬Tropic.Good q10 false false q5) => have q33 := (Tropic.Mag.ofMul _ _ _ _ q30 _ _ q31 _ _ q32 (@Eq.refl (Hy ℝ) q12)
       (Tropic.Step.prod_nz q10 q5 q11 q12 rfl q13 q29) :); have q35 := (Tropic.Mag.ofUnit _ _ q2 _ q33 :); have q42 := (fun (q15 : ¬Grow q2 q3 (Scale.R.val X)) => have q20 := (fun (q17 : ¬Tropic.Cmp q10 q2 q5 q18) => q1
       (@Tropic.Op.iffPos _ _ q15 (@Iff.mpr _ _ (@Iff.refl _) q17)) :); have q24 := (fun (q16 : Tropic.Good q10 false false (Scale.R.val X)) => have q22 := (Tropic.Step.prod_left q10 (Scale.R.val X) q21 q18 (Tropic.Op.divRow q10
       (Scale.R.val X) q11) q16 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q13 q22 :) :); have q36 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ q2 _ (@Tropic.Mag.ofMul q10 _ _ _
       (@Tropic.spot_intro q10 _ 0 _ 13 rfl rfl) q21 _ (@Tropic.spot_intro q10 _ 4 q21 13 rfl rfl) q18 _ (@Tropic.spot_intro q10 _ 5 q18 13 rfl rfl) (Tropic.Op.divRow q10 (Scale.R.val X) q11) (@Tropic.Step.cmp_link q10 q2 q5 q18
       (Classical.byContradiction q20) q13))) _ (@Tropic.Mag.weak q10 _ q2 q2 q5 _ q30 q18 _ (@Tropic.spot_intro q10 _ 5 q18 13 rfl rfl) (Classical.byContradiction q20) q13 (@Tropic.Mag.rootMark q10 q2)) :);
       have q37 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q35 _ q34) _ q36 :); have q39 := (@Iff.mp _ (¬Tropic.Cmp q10 q2 q12 (Scale.R.val X)) (@Iff.refl _) q15 :);
       have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q32 q39 q24 _ q37 q40 :); (Tropic.Mag.finish _ _ q41 :) :); have q44 := (fun (q14 : ¬¬Grow q2 q5 q4) => have q43 := (Tropic.Op.iffNeg (Much q2 (Scale.R.val X) q3)
       (Much q2 q4 q5) q42 q14 :); (q1 q43 :) :); have q45 := (@Iff.mp _ (¬Tropic.Cmp q10 q2 q5 q18) (@Iff.refl _) (Classical.byContradiction q44) :); have q57 := (fun (q46 : ¬Tropic.Cmp q10 q2 q12 (Scale.R.val X)) => have q50 := (fun
       (q48 : ¬Tropic.Cmp q10 q2 q5 q18) => q1 (@Tropic.Op.iffPos _ _ (@Iff.mpr _ _ (@Iff.refl _) q46) (@Iff.mpr _ _ (@Iff.refl _) q48)) :); have q53 := (fun (q47 : Tropic.Good q10 false false (Scale.R.val X)) =>
       have q51 := (Tropic.Step.prod_left q10 (Scale.R.val X) q21 q18 (Tropic.Op.divRow q10 (Scale.R.val X) q11) q47 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) q13 q51 :) :); have q54 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q10 _ q2 _ (@Tropic.Mag.ofMul q10 _ _ _ q38 q21 _ (@Tropic.spot_intro q10 _ 4 q21 13 rfl rfl) q18 _ (@Tropic.spot_intro q10 _ 5 q18 13 rfl rfl) (Tropic.Op.divRow q10 (Scale.R.val X) q11)
       (@Tropic.Step.cmp_link q10 q2 q5 q18 (Classical.byContradiction q50) q13))) _ (@Tropic.Mag.weak q10 _ q2 q2 q5 _ q30 q18 _ (@Tropic.spot_intro q10 _ 5 q18 13 rfl rfl) (Classical.byContradiction q50) q13
       (@Tropic.Mag.rootMark q10 q2)) :); have q55 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q35 _ q34) _ q54 :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q32 (@Iff.mp _ _ (@Iff.refl _) (@Iff.mpr _ _
       (@Iff.refl _) q46)) q53 _ q55 q40 :); (Tropic.Mag.finish _ _ q56 :) :); have q58 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) (Tropic.Step.prod_nz q10 q5 q11 q12 rfl q13 q29) :); have q62 := (Tropic.Step.prod_nz _
       (Scale.R.val X) _ q18 (Tropic.Op.divRow q10 (Scale.R.val X) q11) q58 q61 :); have q63 := (Tropic.Mag.ofUnit _ _ q2 _ (@Tropic.Mag.negUnit q10 _ _ (@Tropic.Mag.ofMul q10 _ _ _ q38 q21 _
       (@Tropic.spot_intro q10 _ 4 q21 13 rfl rfl) q18 _ (@Tropic.spot_intro q10 _ 5 q18 13 rfl rfl) (Tropic.Op.divRow q10 (Scale.R.val X) q11) q62)) :); have q64 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ q2 _
       (@Tropic.Mag.ofInv q10 _ q11 _ q31 q21 _ (@Tropic.spot_intro q10 _ 4 q21 13 rfl rfl) rfl q29)) _ q63 :); have q65 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 _ q2 _ (@Tropic.Mag.ofUnit q10 _ q2 _
       (@Tropic.Mag.negUnit q10 _ _ q33)) _ (@Tropic.Mag.weak q10 _ q2 q2 q12 _ q32 _ _ q38 (Classical.byContradiction q57) (Tropic.Step.prod_nz q10 q5 q11 q12 rfl q13 q29) (@Tropic.Mag.rootMark q10 q2))) _ q64 :);
       have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ q66 _ _ q30 q45 q62 _ q65 q67 :); (Tropic.Mag.finish _ _ q68 :) :); have q70 := (Tropic.Step.prod_left q10 q5 q11 q12 rfl (Classical.byContradiction q69) :); have q71 := (fun
       (q8 : ¬Tropic.Cmp q10 q2 q12 (Scale.R.val X)) => Tropic.Step.cmp_z _ _ _ _ q8 q70 :); have q73 := (fun (q7 : ¬Grow q2 q3 (Scale.R.val X)) => @Iff.mp _ (¬Tropic.Cmp q10 q2 q12 (Scale.R.val X)) (@Iff.refl _) q7
       (Classical.byContradiction q71) :); have q75 := (fun (q6 : ¬¬Grow q2 q5 q4) => have q74 := (Tropic.Op.iffNeg (Much q2 (Scale.R.val X) q3) (Much q2 q4 q5) q73 q6 :); (q1 q74 :) :); have q76 := (@Iff.mp _ (¬Tropic.Cmp q10 q2 q5 q18)
       (@Iff.refl _) (Classical.byContradiction q75) :); (Tropic.Step.cmp_z _ _ _ _ q76 (Classical.byContradiction q69) :)
     exact Classical.byContradiction q78)
  rw [v]
  unfold Span at h
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.v s.q
   let q3 := Scale.R.val (X / t.unit)
   let q4 := Scale.R.val s.unit
   let q5 := Scale.R.val (Scale.res G q4)
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Tropic.Step.one q8
   let q11 := q4 - q5
   let q15 := Tropic.Step.two q8
   let q16 := Scale.R.val X / Scale.R.val t.unit
   let q17 := q3 - Scale.R.val x
   let q18 := Tropic.Step.cost q8 (Scale.v L)
   have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q20 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val L 0) q4
   let q21 := Tropic.Step.zero q8
   let q22 := Tropic.Step.cost q8 q2
   let q23 : (Tropic.Basis q8) := { base := 15, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q18) fun h => q9) (Tropic.fork q8 2 (fun h => Scale.v L) fun h => q4)) (Tropic.fork q8 5
                                      (Tropic.fork q8 4 (fun h => 2) fun h => Tropic.Op.sub q8 2 (Scale.v L)) (Tropic.fork q8 6 (fun h => q11) fun h => q20))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h => q5) fun h =>
     q16) (Tropic.fork q8 10 (fun h => Scale.R.val x) fun h => q21)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => q17) fun h => q22) (Tropic.fork q8 14 (fun h => q2) fun h => Tropic.Op.sub q8 2 q2))) }
   have q24 := Tropic.spot_intro q8 q23 10 (Scale.R.val x) 15 rfl rfl
   have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q23 12 q17 15 rfl rfl) _ _ q24 _ _ (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) (Tropic.Op.subRow q8 q16 (Scale.R.val x))
   have q26 := Tropic.Lin.ofZero _ _ false q16 _ (Tropic.Lin.rzNeg _ _ _ q25)
   let q34 := Scale.R.val (zoom t s).unit
   have q35 := Iff.mp (@RTrop.lt G 0 ((zoom t s).unit)) (@Obs.pos G (zoom t s))
   have q37 := fun (q33 : Tropic.Good q8 false false q34) => @Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q34) (¬Tropic.Good q8 true true q34) (Tropic.Op.ltNot q8 q21 q34) q35 (Tropic.Step.of_zero q8 q34 true q33)
   have q38 := Tropic.Step.cmp_link q8 (Scale.v G) q34 q9 (@Scale.R.mod G ((zoom t s).unit)) q37
   have q44 := fun (q42 : Tropic.Good q8 false false q4) => @Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val L 0) q4) (¬Tropic.Good q8 true true q4) (Tropic.Op.ltNot q8 q21 q4) (Iff.mp (@RTrop.lt L 0 s.unit) (@Obs.pos L s))
     (Tropic.Step.of_zero q8 q4 true q42)
   let q46 := Tropic.Mag.join q8 (Scale.v G) q2
   have q48 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q46)
   have q51 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q46)
   have q62 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzNeg q8 q23 _ (@Tropic.Lin.radd q8 q23 q11 _ (Tropic.spot_intro q8 q23 6 q11 15 rfl rfl) q5 _ (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) q4 _
     (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) (@Tropic.Op.subRow q8 q4 q5)))
   have q75 := Iff.refl (@Not (@Eq (Obj.El (fixed ℝ)) (@Scale.R.val L 0) q4))
   have q79 := fun (q76 : @Eq (Obj.El (fixed ℝ)) (@Scale.R.val L 0) q4) => have q77 := (Tropic.Step.of_zero q8 q4 true (@Iff.mp _ _ (@Tropic.Op.eqZero q8 q4) q76) :);
     (@Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val L 0) q4) (¬Tropic.Good q8 true true q4) (Tropic.Op.ltNot q8 q21 q4) (Iff.mp (@RTrop.lt L 0 s.unit) (@Obs.pos L s)) q77 :)
   have q80 := Tropic.Op.impApp _ _ (@Scale.R.gap L 0 s.unit) (Iff.mpr q75 q79)
   have q82 := fun (q74 : ¬Tropic.Cmp q8 (Scale.v L) q9 q20) => @Iff.mp _ (¬¬Grow (Scale.v L) 1 q20) (@Iff.refl _) q80 (@Iff.mpr _ _ (@Iff.refl _) q74)
   have q83 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl)
   have q84 := Tropic.Mag.ofUnit _ _ q46 _ (Tropic.Mag.negUnit _ _ _ q83)
   have q85 := Tropic.spot_intro q8 q23 2 (Scale.v L) 15 rfl rfl
   have q87 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q8 q23 _ (@Tropic.Lin.rscale q8 q23 _ _ (@Tropic.spot_intro q8 q23 4 _ 15 rfl rfl) q9 _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) 1 2 (@Tropic.Op.castRow q8 2)) _
     (@Tropic.Lin.radd q8 q23 _ _ (@Tropic.spot_intro q8 q23 5 _ 15 rfl rfl) _ _ q85 _ _ (@Tropic.spot_intro q8 q23 4 _ 15 rfl rfl) (@Tropic.Op.subRow q8 _ _)))
   have q88 := Tropic.spot_intro q8 q23 5 (Tropic.Op.sub q8 2 (Scale.v L)) 15 rfl rfl
   have q89 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 2 (Scale.v L))) (Tropic.Op.leSub q8 2 (Scale.v L)) (Scale.two_le L)
   have q92 := fun (q86 : ¬Tropic.Promo q8 true q9 (Scale.v L)) => have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q85 q86) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 5))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q88 q89) :); (Tropic.Lin.finish q8 q23 true q9 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Lin.plus _ _ _ _ _ q87 _ q90) 1 (@Tropic.checked q8 q23 _ 15 rfl rfl)
                                                                        (Tropic.Step.pos_one q8) :)
   have q93 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q92)
   have q94 := Tropic.Mag.weak _ _ _ _ _ _ q85 _ _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) (@Tune.le G L t) (Tropic.Step.cmp_link _ q15 _ _ q93 q38) q51
   have q99 := fun (q97 : Tropic.Good q8 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q97)
   have q104 := Tropic.Lin.ofZero _ _ false q20 _ (@Tropic.Lin.rzNeg q8 q23 _ (@Tropic.Lin.radd q8 q23 q20 _ (Tropic.spot_intro q8 q23 7 q20 15 rfl rfl) q4 _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) q21 _
     (@Tropic.spot_intro q8 q23 11 q21 15 rfl rfl) (@Tropic.Op.subRow q8 q21 q4)))
   have q105 := Tropic.Lin.ofGood _ _ false q20 true _ _ (Tropic.spot_intro q8 q23 11 q21 15 rfl rfl) rfl
   have q108 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q82) q38
   have q110 := fun (q103 : ¬Tropic.Cmp q8 q15 q20 q4) => have q106 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) q103 :); have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 11))) q105 (Tropic.Pack.spot (Nat.pow 15 3)) q106 :); (Tropic.Lin.finish q8 q23 false q20 true (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro q8 q23 7 q20 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Lin.plus _ _ _ _ _ q104 _ q107) 0
                                                                          (@Tropic.checked q8 q23 _ 15 rfl rfl) q108 :)
   have q111 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 7 q20 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) (Classical.byContradiction q110) q108 (Tropic.Mag.twoMark q8 q46)
   have q145 := Tropic.Mag.ofUnit _ _ (Scale.v L) _ (Tropic.Mag.negUnit _ _ _ q83)
   have q149 := fun (q147 : Tropic.Good q8 false false q22) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q147)
   have q153 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 7 q20 15 rfl rfl) (Classical.byContradiction q82) q38 (Tropic.Mag.rootMark q8 (Scale.v L))
   have q159 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q8 q23 _ (@Tropic.Lin.rscale q8 q23 _ _ (@Tropic.spot_intro q8 q23 4 _ 15 rfl rfl) q9 _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) 1 2 (@Tropic.Op.castRow q8 2)) _
     (@Tropic.Lin.radd q8 q23 _ _ (@Tropic.spot_intro q8 q23 15 _ 15 rfl rfl) q2 _ (Tropic.spot_intro q8 q23 14 q2 15 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 4 _ 15 rfl rfl) (@Tropic.Op.subRow q8 _ q2)))
   have q161 := Tropic.spot_intro q8 q23 15 (Tropic.Op.sub q8 2 q2) 15 rfl rfl
   have q162 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 2 q2)) (Tropic.Op.leSub q8 2 q2) (Scale.two_le ((zoom t s).q))
   have q165 := fun (q158 : ¬Tropic.Promo q8 true q9 q2) => have q160 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q23 14 q2 15 rfl rfl) q158 :); have q163 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 14))) q160 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q161 q162) :);
     (Tropic.Lin.finish q8 q23 true q9 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 4)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 14))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))))) (Tropic.Lin.plus _ _ _ _ _ q159 _ q163) 1 (@Tropic.checked q8 q23 _ 15 rfl rfl)
        (Tropic.Step.pos_one q8) :)
   have q166 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q165)
   have q167 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 14 q2 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) (@Obs.q_mod L s) (Tropic.Step.cmp_link _ q15 _ _ q166 q38) (Tropic.Mag.rootMark q8 (Scale.v L))
   have q270 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v L) q9 q17) (@Iff.refl _) h
   have q271 := Tropic.checked q8 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))))))) 15 rfl rfl
   have q281 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q83)
   have q282 := Tropic.Mag.weak _ _ _ _ _ _ q85 _ _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) (@Tune.le G L t) (Tropic.Step.cmp_link _ q15 _ _ q93 q38) (Tropic.Mag.rootMark q8 (Scale.v G))
   have q307 := fun (q1 : ¬(Much q2 q3 q5 ↔ Obs.Vanish s x)) => have q273 := (fun (q13 : Tropic.Promo q8 true q4 q5) => have q50 := (Tropic.Step.cmp_link _ q15 _ _ (Tropic.Step.promo_cmp _ _ _ _ q13) q44 :);
     have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) (@Scale.R.mod G (Scale.res G q4)) q50 q51 :); have q173 := (fun (q29 : ¬Grow q2 q5 q3) =>
     have q41 := (fun (q39 : ¬Tropic.Cmp q8 q2 q4 (Scale.R.val x)) => q1 (@Tropic.Op.iffPos _ _ q29 (@Iff.mpr _ _ (@Iff.refl _) q39)) :); have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q44 :);
     have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) _ _ q24 (Classical.byContradiction q41) q44 q48 :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) _ _ q24
     (Classical.byContradiction q41) q44 (Tropic.Mag.rootMark q8 q2) :); have q137 := (fun (q31 : Tropic.Cmp q8 q15 (Scale.R.val x) q16) => have q47 := (Tropic.Mag.strong _ _ q46 _ _ _ (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) _ _
     (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) q29) (Tropic.Step.cmp_link _ _ _ _ q31 q45) :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) q31 q45
     (Tropic.Mag.twoMark q8 q46) :); have q54 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q47 _ q49) _ (Tropic.Mag.plus _ _ _ _ q52 _ q53) :); have q58 := (fun (q32 : ¬Tropic.Cmp q8 (Scale.v G) q4 q9) =>
     have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) q32 q38 _ q54 (@Tropic.checked q8 q23 _ 15 rfl rfl) :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) q29) (Tropic.Step.cmp_link _ _ _ _ q31 q45) _ (@Tropic.Mag.plus q8 q23 q46 _
     (@Tropic.Mag.plus q8 q23 q46 _ q49 _ q52) _ (@Tropic.Mag.plus q8 q23 q46 _ (@Tropic.Mag.strong q8 q23 q46 _ q9 _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) q4 _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) q32 q38) _ q53))
     (@Tropic.checked q8 q23 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q55 q56) :) :); have q59 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (Classical.byContradiction q58) :); have q60 := (@Iff.mp _
     (¬Tropic.Cmp q8 (Scale.v G) q9 q11) (@Iff.refl _) q59 :); have q67 := (fun (q63 : Tropic.Cmp q8 q15 q5 q4) => have q65 := (Tropic.Mag.plus _ _ _ _ q64 _ (@Tropic.Mag.plus q8 q23 q2 _ (@Tropic.Mag.weak q8 q23 q2 q15 _ _ q24 q16 _
     (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) q31 q45 (@Tropic.Mag.twoMark q8 q2)) _ (@Tropic.Mag.weak q8 q23 q2 q15 q5 _ (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) q4 _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) q63 q50
     (@Tropic.Mag.twoMark q8 q2))) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) q29)
     (Tropic.Step.cmp_link _ _ _ _ q31 q45) _ q65 (@Tropic.checked q8 q23 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :) :); have q68 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) q67 :);
     have q72 := (fun (q61 : ¬Tropic.Promo q8 false q5 q11) => have q69 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q23 6 q11 15 rfl rfl) q61 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 3))) q68 (Tropic.Pack.spot (Nat.pow 15 6)) q69 :); (Tropic.Lin.finish q8 q23 true q5 true (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.spot
     (Nat.pow 15 6)))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q70) 0 (@Tropic.checked q8 q23 _ 15 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q13) :) :); have q73 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q72) :);
     have q123 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) q31 q45 (Tropic.Mag.twoMark q8 q2) :); have q124 := (Tropic.Mag.plus _ _ _ _ q123 _ (@Tropic.Mag.plus q8 q23 q2 _
     (@Tropic.Mag.weak q8 q23 q2 q15 q5 _ (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) q11 _ (Tropic.spot_intro q8 q23 6 q11 15 rfl rfl) q73 q50 (Tropic.Mag.twoMark q8 q2)) _ (@Tropic.Mag.weak q8 q23 q2 q15 q20 _
     (Tropic.spot_intro q8 q23 7 q20 15 rfl rfl) q4 _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) (Classical.byContradiction q110) q108 (Tropic.Mag.twoMark q8 q2))) :); have q126 := (fun (q95 : Tropic.Cmp q8 q15 q18 q9) =>
     have q100 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 0 q18 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) q95 q99 (Tropic.Mag.twoMark q8 q46) :); have q101 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q8 q23 0 q18 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q84 _ q100) (@Tropic.checked q8 q23 _ 15 rfl rfl) :); have q102 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) _ _
     (Tropic.spot_intro q8 q23 7 q20 15 rfl rfl) (Classical.byContradiction q82) q38 q101 :); have q112 := (Tropic.Mag.plus _ _ _ _ q102 _ (Tropic.Mag.plus _ _ _ _ q53 _ q111) :); have q113 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q8 q23 q46 _ q49 _ q52) _ q112 :); have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) q29)
     (Tropic.Step.cmp_link _ _ _ _ q31 q45) _ q113 (@Tropic.checked q8 q23 _ 15 rfl rfl) :); have q116 := (fun (q96 : ¬Tropic.Cmp q8 (Scale.v G) q4 q9) => have q115 := (Tropic.Mag.joinOut _ _ _ _ (@Tropic.Mag.forceOut q8 q23 q46 _ q9 _
     (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) q4 _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) q96 q38 _ q54 (@Tropic.checked q8 q23 _ 15 rfl rfl)) q114 :); (Tropic.Mag.finish _ _ q115 :) :); have q117 := (Tropic.Op.impApp _ _
     (@Scale.res_approx G q4) (Classical.byContradiction q116) :); have q118 := (@Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q11) (@Iff.refl _) q117 :); have q119 := (Tropic.Mag.strong _ _ q2 _ _ _
     (Tropic.spot_intro q8 q23 6 q11 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) q118 (Tropic.Step.cmp_link _ q15 _ _ q73 q50) :); have q120 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q23 0 q18 15 rfl rfl) _
     (@Tropic.Mag.plus q8 q23 q2 _ (@Tropic.Mag.ofUnit q8 q23 q2 _ (Tropic.Mag.negUnit _ _ _ q83)) _ (@Tropic.Mag.weak q8 q23 q2 q15 q18 _ (Tropic.spot_intro q8 q23 0 q18 15 rfl rfl) q9 _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) q95 q99
     (@Tropic.Mag.twoMark q8 q2))) (@Tropic.checked q8 q23 _ 15 rfl rfl) :); have q121 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 7 q20 15 rfl rfl)
     (Classical.byContradiction q82) q38 q120 :); have q122 := (Tropic.Mag.plus _ _ _ _ q64 _ (Tropic.Mag.plus _ _ _ _ q119 _ q121) :); have q125 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) _ _
     (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) q29) (Tropic.Step.cmp_link _ _ _ _ q31 q45) _ (Tropic.Mag.plus _ _ _ _ q122 _ q124) (@Tropic.checked q8 q23 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q125 :) :);
     have q127 := (Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q8 q23 0 q18 15 rfl rfl) _ _ q85 (Tropic.Step.cost_ub _ _ q126) q99 (Tropic.Mag.twoMark q8 q46) :); have q128 := (Tropic.Mag.plus _ _ _ _ q84 _
     (Tropic.Mag.plus _ _ _ _ q94 _ q127) :); have q129 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q23 0 q18 15 rfl rfl) _ q128 (@Tropic.checked q8 q23 _ 15 rfl rfl) :); have q130 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 7 q20 15 rfl rfl) (Classical.byContradiction q82) q38 q129 :); have q131 := (Tropic.Mag.plus _ _ _ _ q47 _ (Tropic.Mag.plus _ _ _ _ q49 _ q130) :);
     have q132 := (Tropic.Mag.plus _ _ _ _ q131 _ (@Tropic.Mag.plus q8 q23 q46 _ q53 _ (@Tropic.Mag.plus q8 q23 q46 _ (@Tropic.Mag.weak q8 q23 q46 q15 q5 _ (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) q11 _
     (Tropic.spot_intro q8 q23 6 q11 15 rfl rfl) q73 q50 (Tropic.Mag.twoMark q8 q46)) _ q111)) :); have q133 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q23 6 q11 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) q60
     (Tropic.Step.cmp_link _ q15 _ _ q73 q50) _ q132 (@Tropic.checked q8 q23 _ 15 rfl rfl) :); have q134 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q23 q46 _ q49 _ (@Tropic.Mag.plus q8 q23 q46 _ (@Tropic.Mag.strong q8 q23 q46 _ q11 _
     (Tropic.spot_intro q8 q23 6 q11 15 rfl rfl) q9 _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) q60 (Tropic.Step.cmp_link _ q15 _ _ q73 q50)) _ q130)) _ (@Tropic.Mag.plus q8 q23 q46 _ q53 _ (@Tropic.Mag.plus q8 q23 q46 _
     (@Tropic.Mag.weak q8 q23 q46 q15 q5 _ (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) q11 _ (Tropic.spot_intro q8 q23 6 q11 15 rfl rfl) q73 q50 (Tropic.Mag.twoMark q8 q46)) _ q111)) :); have q135 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) q29) (Tropic.Step.cmp_link _ _ _ _ q31 q45) _ q134 (@Tropic.checked q8 q23 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q133 q135) :) :); have q138 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) q137 :); have q143 := (fun (q30 : ¬Tropic.Cmp q8 q15 (Scale.R.val x) q17) =>
     have q139 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q23 12 q17 15 rfl rfl) q30 :); have q140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) q138 (Tropic.Pack.spot
     (Nat.pow 15 12)) q139 :); have q141 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q23 _ _ _ (Tropic.Lin.rzNeg _ _ _ q25)) _ q140 :); (Tropic.Lin.finish q8 q23 false (Scale.R.val x) true (Tropic.Pack.spot (Nat.pow 15 10)) q24
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.spot (Nat.pow 15 12)))) q141 0 (@Tropic.checked q8 q23 _ 15 rfl rfl) q45 :) :); have q144 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q143) q45 :); have q156 := (fun
     (q146 : Tropic.Cmp q8 q15 q22 q9) => have q150 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 13 q22 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) q146 q149 (Tropic.Mag.twoMark q8 (Scale.v L)) :);
     have q151 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q23 13 q22 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q145 _ q150) (@Tropic.checked q8 q23 _ 15 rfl rfl) :); have q152 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) _ _ q24 (Classical.byContradiction q41) q44 q151 :); have q154 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q152 _ q153) _ (@Tropic.Mag.plus q8 q23 _ _
     (@Tropic.Mag.weak q8 q23 _ q15 _ _ q24 q17 _ (Tropic.spot_intro q8 q23 12 q17 15 rfl rfl) (Classical.byContradiction q143) q45 (Tropic.Mag.twoMark q8 (Scale.v L))) _ (@Tropic.Mag.weak q8 q23 _ q15 q20 _
     (Tropic.spot_intro q8 q23 7 q20 15 rfl rfl) q4 _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) (Classical.byContradiction q110) q108 (Tropic.Mag.twoMark q8 (Scale.v L)))) :); have q155 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q23 12 q17 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q144 _ q154 (@Tropic.checked q8 q23 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q155 :) :);
     have q157 := (Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q8 q23 13 q22 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 14 q2 15 rfl rfl) (Tropic.Step.cost_ub _ _ q156) q149 (Tropic.Mag.twoMark q8 (Scale.v L)) :);
     have q168 := (Tropic.Mag.plus _ _ _ _ q145 _ (Tropic.Mag.plus _ _ _ _ q157 _ q167) :); have q169 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q23 13 q22 15 rfl rfl) _ q168 (@Tropic.checked q8 q23 _ 15 rfl rfl) :);
     have q170 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) _ _ q24 (Classical.byContradiction q41) q44 q169 :); have q171 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q170 _ q153) _
     (@Tropic.Mag.plus q8 q23 _ _ (@Tropic.Mag.weak q8 q23 _ q15 _ _ q24 q17 _ (Tropic.spot_intro q8 q23 12 q17 15 rfl rfl) (Classical.byContradiction q143) q45 (Tropic.Mag.twoMark q8 (Scale.v L))) _ (@Tropic.Mag.weak q8 q23 _ q15 q20 _
     (Tropic.spot_intro q8 q23 7 q20 15 rfl rfl) q4 _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) (Classical.byContradiction q110) q108 (Tropic.Mag.twoMark q8 (Scale.v L)))) :); have q172 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q23 12 q17 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q144 _ q171 (@Tropic.checked q8 q23 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q172 :) :); have q175 := (fun
     (q28 : ¬¬Grow q2 q4 (Scale.R.val x)) => have q174 := (Tropic.Op.iffNeg (Much q2 q3 q5) (Obs.Vanish s x) q173 q28 :); (q1 q174 :) :); have q176 := (@Iff.mp _ (¬Tropic.Cmp q8 q2 q4 (Scale.R.val x)) (@Iff.refl _)
     (Classical.byContradiction q175) :); have q250 := (fun (q177 : ¬Tropic.Cmp q8 q2 q5 q16) => have q183 := (fun (q181 : ¬Tropic.Cmp q8 q2 q4 (Scale.R.val x)) => q1 (@Tropic.Op.iffPos _ _ (@Iff.mpr _ _ (@Iff.refl _) q177) (@Iff.mpr _ _
     (@Iff.refl _) q181)) :); have q184 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q183) q44 :); have q186 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) _ _ q24
     (Classical.byContradiction q183) q44 q48 :); have q205 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) _ _ q24 (Classical.byContradiction q183) q44 (Tropic.Mag.rootMark q8 q2) :); have q231 := (fun
     (q179 : Tropic.Cmp q8 q15 (Scale.R.val x) q16) => have q185 := (Tropic.Mag.strong _ _ q46 _ _ _ (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Iff.mpr _ _
     (@Iff.refl _) q177)) (Tropic.Step.cmp_link _ _ _ _ q179 q184) :); have q187 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q185 _ q186) _ (@Tropic.Mag.plus q8 q23 q46 _ q52 _ (@Tropic.Mag.weak q8 q23 q46 q15 _ _ q24 q16 _
     (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) q179 q184 (Tropic.Mag.twoMark q8 q46))) :); have q191 := (fun (q180 : ¬Tropic.Cmp q8 (Scale.v G) q4 q9) => have q188 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) q180 q38 _ q187 (@Tropic.checked q8 q23 _ 15 rfl rfl) :); have q189 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Iff.mpr _ _ (@Iff.refl _) q177)) (Tropic.Step.cmp_link _ _ _ _ q179 q184) _ (@Tropic.Mag.plus q8 q23 q46 _
     (@Tropic.Mag.plus q8 q23 q46 _ q186 _ q52) _ (@Tropic.Mag.plus q8 q23 q46 _ (@Tropic.Mag.strong q8 q23 q46 _ q9 _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) q4 _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) q180 q38) _
     (@Tropic.Mag.weak q8 q23 q46 q15 _ _ q24 q16 _ (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) q179 q184 (Tropic.Mag.twoMark q8 q46)))) (@Tropic.checked q8 q23 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q188 q189) :) :); have q192 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (Classical.byContradiction q191) :); have q193 := (@Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q11) (@Iff.refl _) q192 :);
     have q197 := (fun (q195 : Tropic.Cmp q8 q15 q5 q4) => have q196 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Iff.mpr _ _
     (@Iff.refl _) q177)) (Tropic.Step.cmp_link _ _ _ _ q179 q184) _ (@Tropic.Mag.plus q8 q23 q2 _ (@Tropic.Mag.weak q8 q23 q2 q2 q4 _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) _ _ q24 (Classical.byContradiction q183) q44
     (Tropic.Mag.rootMark q8 q2)) _ (@Tropic.Mag.plus q8 q23 q2 _ (@Tropic.Mag.weak q8 q23 q2 q15 _ _ q24 q16 _ (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) q179 q184 (Tropic.Mag.twoMark q8 q2)) _ (@Tropic.Mag.weak q8 q23 q2 q15 q5 _
     (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) q4 _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) q195 q50 (Tropic.Mag.twoMark q8 q2)))) (@Tropic.checked q8 q23 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q196 :) :);
     have q198 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) q197 :); have q202 := (fun (q194 : ¬Tropic.Promo q8 false q5 q11) => have q199 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q8 q23 6 q11 15 rfl rfl) q194 :); have q200 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q198 (Tropic.Pack.spot (Nat.pow 15 6)) q199 :); (Tropic.Lin.finish q8 q23 true q5 true
     (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q200) 0 (@Tropic.checked q8 q23 _ 15 rfl rfl)
     (Tropic.Step.promo_sign _ _ _ _ q13) :) :); have q203 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q202) :); have q220 := (fun (q204 : Tropic.Cmp q8 q15 q18 q9) => have q207 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 7 q20 15 rfl rfl) (Classical.byContradiction q82) q38 (@Tropic.Mag.forceMark q8 q23 q46 _ _ (Tropic.spot_intro q8 q23 0 q18 15 rfl rfl) _
     (@Tropic.Mag.plus q8 q23 q46 _ q84 _ (@Tropic.Mag.weak q8 q23 q46 q15 q18 _ (Tropic.spot_intro q8 q23 0 q18 15 rfl rfl) q9 _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) q204 q99 (Tropic.Mag.twoMark q8 q46)))
     (@Tropic.checked q8 q23 _ 15 rfl rfl)) :); have q208 := (Tropic.Mag.plus _ _ _ _ q207 _ (@Tropic.Mag.plus q8 q23 q46 _ (@Tropic.Mag.weak q8 q23 q46 q15 _ _ q24 q16 _ (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) q179 q184
     (Tropic.Mag.twoMark q8 q46)) _ q111) :); have q209 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q23 q46 _ q186 _ q52) _ q208 :); have q210 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) _ _
     (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Iff.mpr _ _ (@Iff.refl _) q177)) (Tropic.Step.cmp_link _ _ _ _ q179 q184) _ q209 (@Tropic.checked q8 q23 _ 15 rfl rfl) :); have q212 := (fun (q206 : ¬Tropic.Cmp q8
     (Scale.v G) q4 q9) => have q211 := (Tropic.Mag.joinOut _ _ _ _ (@Tropic.Mag.forceOut q8 q23 q46 _ q9 _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) q4 _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) q206 q38 _ q187
     (@Tropic.checked q8 q23 _ 15 rfl rfl)) q210 :); (Tropic.Mag.finish _ _ q211 :) :); have q213 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (Classical.byContradiction q212) :); have q214 := (@Iff.mp _ (¬Tropic.Cmp q8
     (Scale.v G) q9 q11) (@Iff.refl _) q213 :); have q215 := (Tropic.Mag.strong _ _ q2 _ _ _ (Tropic.spot_intro q8 q23 6 q11 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) q214 (Tropic.Step.cmp_link _ q15 _ _ q203 q50) :);
     have q216 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 7 q20 15 rfl rfl) (Classical.byContradiction q82) q38 (@Tropic.Mag.forceMark q8 q23 q2 _ _
     (Tropic.spot_intro q8 q23 0 q18 15 rfl rfl) _ (@Tropic.Mag.plus q8 q23 q2 _ (@Tropic.Mag.ofUnit q8 q23 q2 _ (Tropic.Mag.negUnit _ _ _ q83)) _ (@Tropic.Mag.weak q8 q23 q2 q15 q18 _ (Tropic.spot_intro q8 q23 0 q18 15 rfl rfl) q9 _
     (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) q204 q99 (Tropic.Mag.twoMark q8 q2))) (@Tropic.checked q8 q23 _ 15 rfl rfl)) :); have q217 := (Tropic.Mag.plus _ _ _ _ q205 _ (Tropic.Mag.plus _ _ _ _ q215 _ q216) :);
     have q218 := (Tropic.Mag.plus _ _ _ _ q217 _ (@Tropic.Mag.plus q8 q23 q2 _ (@Tropic.Mag.weak q8 q23 q2 q15 _ _ q24 q16 _ (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) q179 q184 (Tropic.Mag.twoMark q8 q2)) _ (@Tropic.Mag.plus q8 q23 q2 _
     (@Tropic.Mag.weak q8 q23 q2 q15 q5 _ (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) q11 _ (Tropic.spot_intro q8 q23 6 q11 15 rfl rfl) q203 q50 (Tropic.Mag.twoMark q8 q2)) _ (@Tropic.Mag.weak q8 q23 q2 q15 q20 _
     (Tropic.spot_intro q8 q23 7 q20 15 rfl rfl) q4 _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) (Classical.byContradiction q110) q108 (Tropic.Mag.twoMark q8 q2)))) :); have q219 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Iff.mpr _ _ (@Iff.refl _) q177)) (Tropic.Step.cmp_link _ _ _ _ q179 q184) _ q218
     (@Tropic.checked q8 q23 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q219 :) :); have q221 := (Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q8 q23 0 q18 15 rfl rfl) _ _ q85 (Tropic.Step.cost_ub _ _ q220) q99
     (Tropic.Mag.twoMark q8 q46) :); have q222 := (Tropic.Mag.plus _ _ _ _ q84 _ (Tropic.Mag.plus _ _ _ _ q94 _ q221) :); have q223 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q23 0 q18 15 rfl rfl) _ q222
     (@Tropic.checked q8 q23 _ 15 rfl rfl) :); have q224 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 7 q20 15 rfl rfl) (Classical.byContradiction q82) q38 q223 :);
     have q225 := (Tropic.Mag.plus _ _ _ _ q185 _ (Tropic.Mag.plus _ _ _ _ q186 _ q224) :); have q226 := (Tropic.Mag.plus _ _ _ _ q225 _ (@Tropic.Mag.plus q8 q23 q46 _ (@Tropic.Mag.weak q8 q23 q46 q15 _ _ q24 q16 _
     (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) q179 q184 (Tropic.Mag.twoMark q8 q46)) _ (@Tropic.Mag.plus q8 q23 q46 _ (@Tropic.Mag.weak q8 q23 q46 q15 q5 _ (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) q11 _
     (Tropic.spot_intro q8 q23 6 q11 15 rfl rfl) q203 q50 (Tropic.Mag.twoMark q8 q46)) _ q111)) :); have q227 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q23 6 q11 15 rfl rfl) _ _
     (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) q193 (Tropic.Step.cmp_link _ q15 _ _ q203 q50) _ q226 (@Tropic.checked q8 q23 _ 15 rfl rfl) :); have q228 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q23 q46 _ q186 _
     (@Tropic.Mag.plus q8 q23 q46 _ (@Tropic.Mag.strong q8 q23 q46 _ q11 _ (Tropic.spot_intro q8 q23 6 q11 15 rfl rfl) q9 _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) q193 (Tropic.Step.cmp_link _ q15 _ _ q203 q50)) _ q224)) _
     (@Tropic.Mag.plus q8 q23 q46 _ (@Tropic.Mag.weak q8 q23 q46 q15 _ _ q24 q16 _ (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) q179 q184 (Tropic.Mag.twoMark q8 q46)) _ (@Tropic.Mag.plus q8 q23 q46 _ (@Tropic.Mag.weak q8 q23 q46 q15 q5 _
     (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) q11 _ (Tropic.spot_intro q8 q23 6 q11 15 rfl rfl) q203 q50 (Tropic.Mag.twoMark q8 q46)) _ q111)) :); have q229 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Iff.mpr _ _ (@Iff.refl _) q177)) (Tropic.Step.cmp_link _ _ _ _ q179 q184) _ q228
     (@Tropic.checked q8 q23 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q227 q229) :) :); have q232 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) q231 :); have q237 := (fun
     (q178 : ¬Tropic.Cmp q8 q15 (Scale.R.val x) q17) => have q233 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q23 12 q17 15 rfl rfl) q178 :); have q234 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 9))) q232 (Tropic.Pack.spot (Nat.pow 15 12)) q233 :); have q235 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q23 _ _ _ (Tropic.Lin.rzNeg _ _ _ q25)) _ q234 :); (Tropic.Lin.finish q8 q23 false (Scale.R.val x) true
     (Tropic.Pack.spot (Nat.pow 15 10)) q24 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.spot (Nat.pow 15 12)))) q235 0 (@Tropic.checked q8 q23 _ 15 rfl rfl) q184 :) :); have q238 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q237) q184 :); have q243 := (fun (q239 : Tropic.Cmp q8 q15 q22 q9) => have q240 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) _ _ q24 (Classical.byContradiction q183) q44
     (@Tropic.Mag.forceMark q8 q23 _ q2 _ (Tropic.spot_intro q8 q23 13 q22 15 rfl rfl) _ (@Tropic.Mag.plus q8 q23 _ _ q145 _ (@Tropic.Mag.weak q8 q23 _ q15 q22 _ (Tropic.spot_intro q8 q23 13 q22 15 rfl rfl) q9 _
     (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) q239 q149 (Tropic.Mag.twoMark q8 (Scale.v L)))) (@Tropic.checked q8 q23 _ 15 rfl rfl)) :); have q241 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q240 _ q153) _
     (@Tropic.Mag.plus q8 q23 _ _ (@Tropic.Mag.weak q8 q23 _ q15 _ _ q24 q17 _ (Tropic.spot_intro q8 q23 12 q17 15 rfl rfl) (Classical.byContradiction q237) q184 (Tropic.Mag.twoMark q8 (Scale.v L))) _ (@Tropic.Mag.weak q8 q23 _ q15 q20 _
     (Tropic.spot_intro q8 q23 7 q20 15 rfl rfl) q4 _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) (Classical.byContradiction q110) q108 (Tropic.Mag.twoMark q8 (Scale.v L)))) :); have q242 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q23 12 q17 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q238 _ q241 (@Tropic.checked q8 q23 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q242 :) :);
     have q244 := (Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q8 q23 13 q22 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 14 q2 15 rfl rfl) (Tropic.Step.cost_ub _ _ q243) q149 (Tropic.Mag.twoMark q8 (Scale.v L)) :);
     have q245 := (Tropic.Mag.plus _ _ _ _ q145 _ (Tropic.Mag.plus _ _ _ _ q244 _ q167) :); have q246 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q23 13 q22 15 rfl rfl) _ q245 (@Tropic.checked q8 q23 _ 15 rfl rfl) :);
     have q247 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) _ _ q24 (Classical.byContradiction q183) q44 q246 :); have q248 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q247 _ q153) _
     (@Tropic.Mag.plus q8 q23 _ _ (@Tropic.Mag.weak q8 q23 _ q15 _ _ q24 q17 _ (Tropic.spot_intro q8 q23 12 q17 15 rfl rfl) (Classical.byContradiction q237) q184 (Tropic.Mag.twoMark q8 (Scale.v L))) _ (@Tropic.Mag.weak q8 q23 _ q15 q20 _
     (Tropic.spot_intro q8 q23 7 q20 15 rfl rfl) q4 _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) (Classical.byContradiction q110) q108 (Tropic.Mag.twoMark q8 (Scale.v L)))) :); have q249 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q23 12 q17 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q238 _ q248 (@Tropic.checked q8 q23 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q249 :) :);
     have q251 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q250) q50 :); have q253 := (fun (q27 : Tropic.Cmp q8 q15 q16 (Scale.R.val x)) => have q252 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _
     (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) q176 (Tropic.Step.cmp_link _ _ _ _ q27 q251) _ (@Tropic.Mag.plus q8 q23 q2 _ (@Tropic.Mag.weak q8 q23 q2 q2 q5 _ (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) q16 _
     (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) (Classical.byContradiction q250) q50 (Tropic.Mag.rootMark q8 q2)) _ (@Tropic.Mag.plus q8 q23 q2 _ (@Tropic.Mag.weak q8 q23 q2 q15 q4 _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) q5 _
     (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q13) q44 (Tropic.Mag.twoMark q8 q2)) _ (@Tropic.Mag.weak q8 q23 q2 q15 q16 _ (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) _ _ q24 q27 q251
     (Tropic.Mag.twoMark q8 q2)))) (@Tropic.checked q8 q23 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q252 :) :); have q254 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q24 q253 :); have q258 := (fun (q14 : ¬Tropic.Cmp q8 q15 q16 q17) =>
     have q255 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q23 12 q17 15 rfl rfl) q14 :); have q256 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 10)) q254 (Tropic.Pack.spot (Nat.pow 15 12)) q255 :);
     (Tropic.Lin.finish q8 q23 false q16 false (Tropic.Pack.spot (Nat.pow 15 9)) (@Tropic.spot_intro q8 _ 9 q16 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12))
     (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 12)))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q256) 0
     (@Tropic.checked q8 q23 _ 15 rfl rfl) q251 :) :); have q259 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q258) q251 :); have q264 := (fun (q260 : Tropic.Cmp q8 q15 q22 q9) => have q261 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) (Classical.byContradiction q250) q50 (@Tropic.Mag.forceMark q8 q23 _ q2 _ (Tropic.spot_intro q8 q23 13 q22 15 rfl rfl) _
     (@Tropic.Mag.plus q8 q23 _ _ q145 _ (@Tropic.Mag.weak q8 q23 _ q15 q22 _ (Tropic.spot_intro q8 q23 13 q22 15 rfl rfl) q9 _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) q260 q149 (Tropic.Mag.twoMark q8 (Scale.v L))))
     (@Tropic.checked q8 q23 _ 15 rfl rfl)) :); have q262 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q261 _ q153) _ (@Tropic.Mag.plus q8 q23 _ _ (@Tropic.Mag.weak q8 q23 _ q15 q4 _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) q5 _
     (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q13) q44 (Tropic.Mag.twoMark q8 (Scale.v L))) _ (@Tropic.Mag.plus q8 q23 _ _ (@Tropic.Mag.weak q8 q23 _ q15 q20 _
     (Tropic.spot_intro q8 q23 7 q20 15 rfl rfl) q4 _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) (Classical.byContradiction q110) q108 (Tropic.Mag.twoMark q8 (Scale.v L))) _ (@Tropic.Mag.weak q8 q23 _ q15 q16 _
     (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) q17 _ (Tropic.spot_intro q8 q23 12 q17 15 rfl rfl) (Classical.byContradiction q258) q251 (Tropic.Mag.twoMark q8 (Scale.v L))))) :); have q263 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q23 12 q17 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q259 _ q262 (@Tropic.checked q8 q23 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q263 :) :);
     have q265 := (Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q8 q23 13 q22 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 14 q2 15 rfl rfl) (Tropic.Step.cost_ub _ _ q264) q149 (Tropic.Mag.twoMark q8 (Scale.v L)) :);
     have q266 := (Tropic.Mag.plus _ _ _ _ q145 _ (Tropic.Mag.plus _ _ _ _ q265 _ q167) :); have q267 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q23 13 q22 15 rfl rfl) _ q266 (@Tropic.checked q8 q23 _ 15 rfl rfl) :);
     have q268 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) (Classical.byContradiction q250) q50 q267 :); have q269 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q268 _ q153) _ (@Tropic.Mag.plus q8 q23 _ _ (@Tropic.Mag.weak q8 q23 _ q15 q4 _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) q5 _ (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q13) q44
     (Tropic.Mag.twoMark q8 (Scale.v L))) _ (@Tropic.Mag.plus q8 q23 _ _ (@Tropic.Mag.weak q8 q23 _ q15 q20 _ (Tropic.spot_intro q8 q23 7 q20 15 rfl rfl) q4 _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) (Classical.byContradiction q110) q108
     (Tropic.Mag.twoMark q8 (Scale.v L))) _ (@Tropic.Mag.weak q8 q23 _ q15 q16 _ (Tropic.spot_intro q8 q23 9 q16 15 rfl rfl) q17 _ (Tropic.spot_intro q8 q23 12 q17 15 rfl rfl) (Classical.byContradiction q258) q251 (Tropic.Mag.twoMark q8
     (Scale.v L))))) :); have q272 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q23 12 q17 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) q270 q259 _ q269 q271 :); (Tropic.Mag.finish _ _ q272 :) :);
     have q274 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q23 8 q5 15 rfl rfl) q273 :); have q279 := (fun (q12 : ¬Tropic.Promo q8 true q4 q11) => have q275 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q8 q23 6 q11 15 rfl rfl) q12 :); have q276 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q274 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q275 :);
     have q277 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 _ _ q4 _ (@Tropic.Lin.radd q8 _ q11 _ (@Tropic.spot_intro q8 _ 6 q11 15 rfl rfl) q5 _ (@Tropic.spot_intro q8 _ 8 q5 15 rfl rfl) q4 _
     (@Tropic.spot_intro q8 _ 3 q4 15 rfl rfl) (@Tropic.Op.subRow q8 q4 q5))) _ q276 :); (Tropic.Lin.finish q8 q23 true q4 true (Tropic.Pack.spot (Nat.pow 15 3)) (@Tropic.spot_intro q8 _ 3 q4 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 6))))) q277 0 (@Tropic.checked q8 q23 _ 15 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q21 q4) (Iff.mp (@RTrop.lt L 0 s.unit) (@Obs.pos L s))) :) :); have q280 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q279) :); have q295 := (fun (q10 : ¬Tropic.Cmp q8 (Scale.v G) q9 q11) => have q288 := (fun (q283 : Tropic.Cmp q8 q15 q18 q9) => have q284 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q8 q23 0 q18 15 rfl rfl) _ (@Tropic.Mag.plus q8 q23 _ _ q281 _ (@Tropic.Mag.weak q8 q23 _ q15 q18 _ (Tropic.spot_intro q8 q23 0 q18 15 rfl rfl) q9 _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) q283 q99
     (@Tropic.Mag.twoMark q8 _))) (@Tropic.checked q8 q23 _ 15 rfl rfl) :); have q285 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 7 q20 15 rfl rfl)
     (Classical.byContradiction q82) q38 q284 :); have q286 := (Tropic.Mag.plus _ _ _ _ q285 _ (@Tropic.Mag.plus q8 q23 _ _ (@Tropic.Mag.weak q8 q23 _ q15 q4 _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) q11 _
     (Tropic.spot_intro q8 q23 6 q11 15 rfl rfl) q280 q44 (@Tropic.Mag.twoMark q8 _)) _ (@Tropic.Mag.weak q8 q23 _ q15 q20 _ (Tropic.spot_intro q8 q23 7 q20 15 rfl rfl) q4 _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl)
     (Classical.byContradiction q110) q108 (@Tropic.Mag.twoMark q8 _))) :); have q287 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q23 6 q11 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) q10
     (Tropic.Step.cmp_link _ q15 _ _ q280 q44) _ q286 (@Tropic.checked q8 q23 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q287 :) :); have q289 := (Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q8 q23 0 q18 15 rfl rfl) _ _ q85
     (Tropic.Step.cost_ub _ _ q288) q99 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q290 := (Tropic.Mag.plus _ _ _ _ q281 _ (Tropic.Mag.plus _ _ _ _ q282 _ q289) :); have q291 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q8 q23 0 q18 15 rfl rfl) _ q290 (@Tropic.checked q8 q23 _ 15 rfl rfl) :); have q292 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 7 q20 15 rfl rfl)
     (Classical.byContradiction q82) q38 q291 :); have q293 := (Tropic.Mag.plus _ _ _ _ q292 _ (@Tropic.Mag.plus q8 q23 _ _ (@Tropic.Mag.weak q8 q23 _ q15 q4 _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) q11 _
     (Tropic.spot_intro q8 q23 6 q11 15 rfl rfl) q280 q44 (Tropic.Mag.twoMark q8 (Scale.v G))) _ (@Tropic.Mag.weak q8 q23 _ q15 q20 _ (Tropic.spot_intro q8 q23 7 q20 15 rfl rfl) q4 _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl)
     (Classical.byContradiction q110) q108 (Tropic.Mag.twoMark q8 (Scale.v G)))) :); have q294 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 6 q11 15 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 1 q9 15 rfl rfl) q10
     (Tropic.Step.cmp_link _ q15 _ _ q280 q44) _ q293 (@Tropic.checked q8 q23 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q294 :) :); have q297 := (fun (q6 : Tropic.Cmp q8 (Scale.v G) q4 q9) => @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q11)
     (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q4) q6) (Classical.byContradiction q295) :); have q301 := (fun (q298 : Tropic.Cmp q8 q15 q18 q9) => have q299 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) (@Scale.R.mod L s.unit) q44 (@Tropic.Mag.forceMark q8 q23 _ _ _ (Tropic.spot_intro q8 q23 0 q18 15 rfl rfl) _ (@Tropic.Mag.plus q8 q23 _ _ q281 _
     (@Tropic.Mag.weak q8 q23 _ q15 q18 _ (Tropic.spot_intro q8 q23 0 q18 15 rfl rfl) q9 _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) q298 q99 (Tropic.Mag.twoMark q8 (Scale.v G)))) (@Tropic.checked q8 q23 _ 15 rfl rfl)) :);
     have q300 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) q297 q38 _ q299 (@Tropic.checked q8 q23 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q300 :) :);
     have q302 := (Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q8 q23 0 q18 15 rfl rfl) _ _ q85 (Tropic.Step.cost_ub _ _ q301) q99 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q303 := (Tropic.Mag.plus _ _ _ _ q281 _
     (Tropic.Mag.plus _ _ _ _ q282 _ q302) :); have q304 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q23 0 q18 15 rfl rfl) _ q303 (@Tropic.checked q8 q23 _ 15 rfl rfl) :); have q305 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q23 3 q4 15 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q9 15 rfl rfl) (@Scale.R.mod L s.unit) q44 q304 :); have q306 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) _ _
     (@Tropic.spot_intro _ _ 3 q4 15 rfl rfl) q297 q38 _ q305 (@Tropic.checked q8 q23 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q306 :)
   exact Classical.byContradiction q307)

end Tune
